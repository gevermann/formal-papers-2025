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

public import Papers.arxiv_2508_03927.TwoDissections
public import Papers.arxiv_2508_03927.Theorem1Base

/-!
# Inductive Dissection of $T_1$ and Congruence $T_1(l_{n, k}) \equiv 0 \pmod{128}$

This module proves Claim `\ref{ClaimT1}` (`\eqref{T1C}`) and the congruence `\eqref{T1l0128}`
from Section 2 of `Overpartitions6-regular.tex`
(`arXiv:2508.03927`):

* `Papers.arxiv_2508_03927.dissect_T1Series_zmod_128`: for every $k \ge 1$,
  $$\sum_{n=0}^{\infty} T_1\left(3^{2k+2} n + \frac{3^{2k+2}-1}{4}\right) q^n \equiv
    \pm 32 q f_1^3 f_3^9 - (16a + 12)\frac{f_1^8 f_3^{18}}{f_2 f_6^9} \pmod{128}$$
  for some sign $\pm 1$ and integer $a$.
* `Papers.arxiv_2508_03927.T1Count_lIndex_mod_128`: for all $n, k \ge 0$,
  $$T_1(l_{n, k}) \equiv 0 \pmod{128},$$
  where $l_{n, k} = 18 \cdot 3^{2k+1} n + (153 \cdot 3^{2k} - 1)/4$.

## Source correspondence

Corresponds to Section 2 (lines 287–384) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* Claim `\ref{ClaimT1}` / `\eqref{T1C}` (lines 288–353):
  `Papers.arxiv_2508_03927.dissect_T1Series_zmod_128`.
* `\eqref{T1l0128}` (lines 355–384):
  `Papers.arxiv_2508_03927.T1Count_lIndex_mod_128`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries

/-! ### Auxiliary Dissection, Frobenius, and Polynomial Helpers in `(ZMod 128)⟦X⟧` -/

private lemma dissect_dissect {R : Type*} [Semiring R] (m₁ r₁ m₂ r₂ : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect m₁ r₁ (PowerSeries.dissect m₂ r₂ f) =
      PowerSeries.dissect (m₂ * m₁) (m₂ * r₁ + r₂) f := by
  ext n; simp only [PowerSeries.coeff_dissect]; rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private lemma dissect_X_pow_eq_zero {R : Type*} [Semiring R] {m r k : ℕ}
    (hk : k < m) (hne : r ≠ k) : PowerSeries.dissect m r (PowerSeries.X ^ k : R⟦X⟧) = 0 := by
  ext n; rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow, map_zero]
  split_ifs with h
  · rcases n with _ | n
    · omega
    · have hle : m ≤ m * (n + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos n); omega
  · rfl

private lemma fSeries_sq_zmod128 (l : ℕ) [NeZero l] :
    64 * fSeries l (ZMod 128) ^ 2 =
      64 * @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ := by
  have h2_pow : fSeries l (ZMod 2) ^ 2 =
      @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 2) _ := by
    have h := fSeries_pow_zmod 2 Nat.prime_two 1 l (by decide)
    norm_num at h
    exact h
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries l ℤ ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 2))
        (@fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ ℤ _) := by
    simpa only [map_pow, map_fSeries] using h2_pow
  have h128 := C_mul_map_eq_of_map_eq (k := 64) (m := 2) (M := 128) (by norm_num) h2
  simpa only [map_pow, map_fSeries, Nat.cast_ofNat, map_ofNat] using h128

private lemma fSeries_pow_four_zmod128 (l : ℕ) [NeZero l] :
    32 * fSeries l (ZMod 128) ^ 4 =
      32 * @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ ^ 2 := by
  have h4_pow : fSeries l (ZMod 4) ^ 4 =
      @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 4) _ ^ 2 :=
    fSeries_pow_zmod 2 Nat.prime_two 2 l (by decide)
  have h4 : PowerSeries.map (Int.castRingHom (ZMod 4)) (fSeries l ℤ ^ 4) =
      PowerSeries.map (Int.castRingHom (ZMod 4))
        (@fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ ℤ _ ^ 2) := by
    simpa only [map_pow, map_fSeries] using h4_pow
  have h128 := C_mul_map_eq_of_map_eq (k := 32) (m := 4) (M := 128) (by norm_num) h4
  simpa only [map_pow, map_fSeries, Nat.cast_ofNat, map_ofNat] using h128

private lemma fSeries_pow_two_mul_zmod128 (l m : ℕ) [NeZero l] :
    64 * fSeries l (ZMod 128) ^ (2 * m) =
      64 * @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 64 * fSeries l (ZMod 128) ^ (2 * (m + 1))
        = (64 * fSeries l (ZMod 128) ^ (2 * m)) * fSeries l (ZMod 128) ^ 2 := by
          rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
      _ = @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ ^ m *
            (64 * fSeries l (ZMod 128) ^ 2) := by rw [ih]; ring
      _ = _ := by rw [fSeries_sq_zmod128 l]; ring

private lemma fSeries_pow_four_mul_zmod128 (l m : ℕ) [NeZero l] :
    32 * fSeries l (ZMod 128) ^ (4 * m) =
      32 * @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 32 * fSeries l (ZMod 128) ^ (4 * (m + 1))
        = (32 * fSeries l (ZMod 128) ^ (4 * m)) * fSeries l (ZMod 128) ^ 4 := by
          rw [show 4 * (m + 1) = 4 * m + 4 by ring, pow_add]; ring
      _ = @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ ^ (2 * m) *
            (32 * fSeries l (ZMod 128) ^ 4) := by rw [ih]; ring
      _ = _ := by
          rw [fSeries_pow_four_zmod128 l, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring

private lemma invFSeries_pow_four_zmod128 (l : ℕ) [NeZero l] :
    32 * invFSeries l (ZMod 128) ^ 4 =
      32 * @invFSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ ^ 2 := by
  have h4_pow : invFSeries l (ZMod 4) ^ 4 =
      @invFSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 4) _ ^ 2 :=
    invFSeries_pow_zmod 2 Nat.prime_two 2 l (by decide)
  have h4 : PowerSeries.map (Int.castRingHom (ZMod 4)) (invFSeries l ℤ ^ 4) =
      PowerSeries.map (Int.castRingHom (ZMod 4))
        (@invFSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ ℤ _ ^ 2) := by
    simpa only [map_pow, map_invFSeries] using h4_pow
  have h128 := C_mul_map_eq_of_map_eq (k := 32) (m := 4) (M := 128) (by norm_num) h4
  simpa only [map_pow, map_invFSeries, Nat.cast_ofNat, map_ofNat] using h128

private lemma fSeries_pow_thirtyTwo_zmod128 (l : ℕ) [NeZero l] :
    4 * fSeries l (ZMod 128) ^ 32 =
      4 * @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 128) _ ^ 16 := by
  have h32_pow : fSeries l (ZMod 32) ^ 32 =
      @fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ (ZMod 32) _ ^ 16 :=
    fSeries_pow_zmod 2 Nat.prime_two 5 l (by decide)
  have h32 : PowerSeries.map (Int.castRingHom (ZMod 32)) (fSeries l ℤ ^ 32) =
      PowerSeries.map (Int.castRingHom (ZMod 32))
        (@fSeries (l * 2) ⟨mul_ne_zero (NeZero.ne l) two_ne_zero⟩ ℤ _ ^ 16) := by
    simpa only [map_pow, map_fSeries] using h32_pow
  have h128 := C_mul_map_eq_of_map_eq (k := 4) (m := 32) (M := 128) (by norm_num) h32
  simpa only [map_pow, map_fSeries, Nat.cast_ofNat, map_ofNat] using h128

private lemma C_natCast_128_eq_zero : ((128 : ℕ) : (ZMod 128)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C : ZMod 128 →+* (ZMod 128)⟦X⟧),
    ZMod.natCast_self 128, map_zero]

private lemma neg_twelve_mul_add_three_cube_zmod128 (A B C : (ZMod 128)⟦X⟧) :
    -12 * (A + 2 * PowerSeries.X * B + 4 * PowerSeries.X ^ 2 * C) ^ 3 =
      (-12 * A ^ 3 + 32 * PowerSeries.X ^ 3 * B ^ 3 + 64 * PowerSeries.X ^ 3 * A * B * C) +
        PowerSeries.X * (-72 * A ^ 2 * B + 64 * PowerSeries.X ^ 3 * (B ^ 2 * C + A * C ^ 2)) +
        PowerSeries.X ^ 2 * (-16 * (A * B ^ 2 + A ^ 2 * C)) := by
  have hdiff :
      -12 * (A + 2 * PowerSeries.X * B + 4 * PowerSeries.X ^ 2 * C) ^ 3 -
        ((-12 * A ^ 3 + 32 * PowerSeries.X ^ 3 * B ^ 3 + 64 * PowerSeries.X ^ 3 * A * B * C) +
          PowerSeries.X * (-72 * A ^ 2 * B + 64 * PowerSeries.X ^ 3 * (B ^ 2 * C + A * C ^ 2)) +
          PowerSeries.X ^ 2 * (-16 * (A * B ^ 2 + A ^ 2 * C))) =
      ((128 : ℕ) : (ZMod 128)⟦X⟧) *
        (-PowerSeries.X ^ 2 * (A * B ^ 2 + A ^ 2 * C) - PowerSeries.X ^ 3 * B ^ 3 -
          5 * PowerSeries.X ^ 3 * A * B * C - 5 * PowerSeries.X ^ 4 * (B ^ 2 * C + A * C ^ 2) -
          9 * PowerSeries.X ^ 5 * B * C ^ 2 - 6 * PowerSeries.X ^ 6 * C ^ 3) := by
    push_cast
    ring
  rw [C_natCast_128_eq_zero, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma four_mul_sub_two_mul_pow_nine_zmod128 (x y : (ZMod 128)⟦X⟧) :
    4 * (x - 2 * y) ^ 9 = 4 * (x ^ 9 - 18 * x ^ 8 * y + 16 * x ^ 7 * y ^ 2) := by
  have hdiff :
      4 * (x - 2 * y) ^ 9 - 4 * (x ^ 9 - 18 * x ^ 8 * y + 16 * x ^ 7 * y ^ 2) =
      ((128 : ℕ) : (ZMod 128)⟦X⟧) *
        (4 * x ^ 7 * y ^ 2 - 21 * x ^ 6 * y ^ 3 + 63 * x ^ 5 * y ^ 4 - 126 * x ^ 4 * y ^ 5 +
          168 * x ^ 3 * y ^ 6 - 144 * x ^ 2 * y ^ 7 + 72 * x * y ^ 8 - 16 * y ^ 9) := by
    push_cast
    ring
  rw [C_natCast_128_eq_zero, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-! ### Base Case `k = 1` and 3-Dissection Step Helpers -/

private lemma dissect_three_zero_T1Series_zmod128 :
    PowerSeries.dissect 9 2 (T1Series (ZMod 128)) =
      -32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 -
        12 * fSeries 1 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 18 *
          invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 := by
  have hf3_32 : 4 * fSeries 3 (ZMod 128) ^ 32 = 4 * fSeries 6 (ZMod 128) ^ 16 := by
    simpa only [Nat.reduceMul] using fSeries_pow_thirtyTwo_zmod128 3
  have hT1_red : T1Series (ZMod 128) =
      4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) ^ 6 := by
    rw [T1Series_def]
    calc 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 26 * invFSeries 6 (ZMod 128) ^ 13
        = (4 * fSeries 3 (ZMod 128) ^ 32) *
            (fSeries 2 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) ^ 6 *
              invFSeries 6 (ZMod 128) ^ 13) := by
          calc 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 26 *
                  invFSeries 6 (ZMod 128) ^ 13
              = 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 26 *
                  invFSeries 6 (ZMod 128) ^ 13 *
                  (fSeries 3 (ZMod 128) * invFSeries 3 (ZMod 128)) ^ 6 := by
                rw [fSeries_mul_invFSeries, one_pow, mul_one]
            _ = _ := by ring
      _ = (4 * fSeries 6 (ZMod 128) ^ 16) *
            (fSeries 2 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) ^ 6 *
              invFSeries 6 (ZMod 128) ^ 13) := by rw [hf3_32]
      _ = 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 *
            invFSeries 3 (ZMod 128) ^ 6 *
            (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 13 := by ring
      _ = 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 *
            invFSeries 3 (ZMod 128) ^ 6 := by
          rw [fSeries_mul_invFSeries, one_pow, mul_one]
  have hf2_cube : fSeries 2 (ZMod 128) ^ 3 =
      PowerSeries.expand 3 (NeZero.ne 3)
          (fSeries 4 (ZMod 128) * fSeries 6 (ZMod 128) ^ 6 *
            invFSeries 2 (ZMod 128) * invFSeries 12 (ZMod 128) ^ 3) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (-3 * fSeries 6 (ZMod 128) ^ 3) +
        PowerSeries.expand 3 (NeZero.ne 3)
          (4 * PowerSeries.X ^ 2 * fSeries 2 (ZMod 128) ^ 2 * fSeries 12 (ZMod 128) ^ 6 *
            invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 3) := by
    have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
      (fSeries_one_cube_dissect_three (ZMod 128))
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
      expand_fSeries, expand_invFSeries, Nat.reduceMul] at h
    rw [h]
    have hX6 : (PowerSeries.X : (ZMod 128)⟦X⟧) ^ 6 =
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.X ^ 2) := by
      rw [map_pow, PowerSeries.expand_X]; ring
    simp only [map_neg, map_mul, map_pow, map_ofNat, expand_fSeries, expand_invFSeries,
      Nat.reduceMul]
    calc fSeries 12 (ZMod 128) * fSeries 18 (ZMod 128) ^ 6 *
            invFSeries 6 (ZMod 128) * invFSeries 36 (ZMod 128) ^ 3 -
          3 * PowerSeries.X ^ 2 * fSeries 18 (ZMod 128) ^ 3 +
          4 * (PowerSeries.X ^ 2) ^ 3 * fSeries 6 (ZMod 128) ^ 2 *
            fSeries 36 (ZMod 128) ^ 6 * invFSeries 12 (ZMod 128) ^ 2 *
            invFSeries 18 (ZMod 128) ^ 3
        = fSeries 12 (ZMod 128) * fSeries 18 (ZMod 128) ^ 6 *
            invFSeries 6 (ZMod 128) * invFSeries 36 (ZMod 128) ^ 3 +
          PowerSeries.X ^ 2 * (-3 * fSeries 18 (ZMod 128) ^ 3) +
          4 * PowerSeries.X ^ 6 * fSeries 6 (ZMod 128) ^ 2 *
            fSeries 36 (ZMod 128) ^ 6 * invFSeries 12 (ZMod 128) ^ 2 *
            invFSeries 18 (ZMod 128) ^ 3 := by ring
      _ = _ := by rw [hX6, map_pow]
  have hx2 : PowerSeries.dissect 3 2 (PowerSeries.X ^ 2 : (ZMod 128)⟦X⟧) = 1 := by
    ext n
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
    split_ifs <;> simp_all
  have hdis32 : PowerSeries.dissect 3 2 (T1Series (ZMod 128)) =
      -12 * fSeries 6 (ZMod 128) ^ 3 *
        (fSeries 2 (ZMod 128) * invFSeries 1 (ZMod 128) ^ 2) ^ 3 := by
    rw [hT1_red, hf2_cube]
    have houter : 4 * fSeries 6 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) ^ 6 =
        PowerSeries.expand 3 (NeZero.ne 3)
          (4 * fSeries 2 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 6) := by
      simp only [map_mul, map_pow, map_ofNat, expand_fSeries, expand_invFSeries, Nat.reduceMul]
    have hrew :
        4 * (PowerSeries.expand 3 (NeZero.ne 3)
              (fSeries 4 (ZMod 128) * fSeries 6 (ZMod 128) ^ 6 *
                invFSeries 2 (ZMod 128) * invFSeries 12 (ZMod 128) ^ 3) +
            PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (-3 * fSeries 6 (ZMod 128) ^ 3) +
            PowerSeries.expand 3 (NeZero.ne 3)
              (4 * PowerSeries.X ^ 2 * fSeries 2 (ZMod 128) ^ 2 * fSeries 12 (ZMod 128) ^ 6 *
                invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 3)) *
          fSeries 6 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) ^ 6 =
          PowerSeries.expand 3 (NeZero.ne 3)
            ((4 * fSeries 2 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 6) *
              (fSeries 4 (ZMod 128) * fSeries 6 (ZMod 128) ^ 6 *
                invFSeries 2 (ZMod 128) * invFSeries 12 (ZMod 128) ^ 3 +
                4 * PowerSeries.X ^ 2 * fSeries 2 (ZMod 128) ^ 2 * fSeries 12 (ZMod 128) ^ 6 *
                  invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 3)) +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
            ((4 * fSeries 2 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 6) *
              (-3 * fSeries 6 (ZMod 128) ^ 3)) := by
      calc 4 * (PowerSeries.expand 3 (NeZero.ne 3)
                (fSeries 4 (ZMod 128) * fSeries 6 (ZMod 128) ^ 6 *
                  invFSeries 2 (ZMod 128) * invFSeries 12 (ZMod 128) ^ 3) +
              PowerSeries.X ^ 2 *
                PowerSeries.expand 3 (NeZero.ne 3) (-3 * fSeries 6 (ZMod 128) ^ 3) +
              PowerSeries.expand 3 (NeZero.ne 3)
                (4 * PowerSeries.X ^ 2 * fSeries 2 (ZMod 128) ^ 2 * fSeries 12 (ZMod 128) ^ 6 *
                  invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 3)) *
            fSeries 6 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) ^ 6
          = (4 * fSeries 6 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) ^ 6) *
              (PowerSeries.expand 3 (NeZero.ne 3)
                (fSeries 4 (ZMod 128) * fSeries 6 (ZMod 128) ^ 6 *
                  invFSeries 2 (ZMod 128) * invFSeries 12 (ZMod 128) ^ 3) +
              PowerSeries.X ^ 2 *
                PowerSeries.expand 3 (NeZero.ne 3) (-3 * fSeries 6 (ZMod 128) ^ 3) +
              PowerSeries.expand 3 (NeZero.ne 3)
                (4 * PowerSeries.X ^ 2 * fSeries 2 (ZMod 128) ^ 2 * fSeries 12 (ZMod 128) ^ 6 *
                  invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 3)) := by ring
        _ = _ := by
            rw [houter]
            simp only [map_add, map_mul]
            ring
    rw [hrew, PowerSeries.dissect_add,
      PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add,
      PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2, one_mul]
    ring
  let A₀ : (ZMod 128)⟦X⟧ :=
    fSeries 2 (ZMod 128) ^ 4 * fSeries 3 (ZMod 128) ^ 6 *
      invFSeries 1 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 3
  let B₀ : (ZMod 128)⟦X⟧ :=
    fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 7
  let C₀ : (ZMod 128)⟦X⟧ :=
    fSeries 2 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 6
  have hABC : fSeries 2 (ZMod 128) * invFSeries 1 (ZMod 128) ^ 2 =
      PowerSeries.expand 3 (NeZero.ne 3) A₀ +
        2 * PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀ +
        4 * PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) C₀ := by
    rw [fSeries_two_mul_invFSeries_one_sq (ZMod 128)]
    dsimp [A₀, B₀, C₀]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
    ring
  have hx1_0 : PowerSeries.dissect 3 0 (PowerSeries.X : (ZMod 128)⟦X⟧) = 0 := by
    simpa only [pow_one] using dissect_X_pow_eq_zero (R := ZMod 128) (k := 1) (m := 3) (r := 0)
      (by decide) (by decide)
  have hx2_0 : PowerSeries.dissect 3 0 (PowerSeries.X ^ 2 : (ZMod 128)⟦X⟧) = 0 :=
    dissect_X_pow_eq_zero (k := 2) (m := 3) (r := 0) (by decide) (by decide)
  have hX3 : (PowerSeries.X : (ZMod 128)⟦X⟧) ^ 3 =
      PowerSeries.expand 3 (NeZero.ne 3) PowerSeries.X := by
    rw [PowerSeries.expand_X]
  have hdis92 : PowerSeries.dissect 9 2 (T1Series (ZMod 128)) =
      -32 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 12 * fSeries 3 (ZMod 128) ^ 9 *
          invFSeries 1 (ZMod 128) ^ 21 -
        12 * fSeries 2 (ZMod 128) ^ 15 * fSeries 3 (ZMod 128) ^ 18 *
          invFSeries 1 (ZMod 128) ^ 24 * invFSeries 6 (ZMod 128) ^ 9 := by
    have hd := congrArg (PowerSeries.dissect 3 0) hdis32
    rw [dissect_dissect] at hd
    simp only [Nat.reduceMul, mul_zero, zero_add] at hd
    rw [hd, hABC]
    have hmul :
        -12 * fSeries 6 (ZMod 128) ^ 3 *
            (PowerSeries.expand 3 (NeZero.ne 3) A₀ +
              2 * PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀ +
              4 * PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) C₀) ^ 3 =
          PowerSeries.expand 3 (NeZero.ne 3)
              (fSeries 2 (ZMod 128) ^ 3 *
                (-12 * A₀ ^ 3 + 32 * PowerSeries.X * B₀ ^ 3 + 64 * PowerSeries.X * A₀ * B₀ * C₀)) +
            PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
              (fSeries 2 (ZMod 128) ^ 3 *
                (-72 * A₀ ^ 2 * B₀ + 64 * PowerSeries.X * (B₀ ^ 2 * C₀ + A₀ * C₀ ^ 2))) +
            PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
              (fSeries 2 (ZMod 128) ^ 3 * (-16 * (A₀ * B₀ ^ 2 + A₀ ^ 2 * C₀))) := by
      have hf6 : fSeries 6 (ZMod 128) ^ 3 =
          PowerSeries.expand 3 (NeZero.ne 3) (fSeries 2 (ZMod 128) ^ 3) := by
        simp only [map_pow, expand_fSeries, Nat.reduceMul]
      calc -12 * fSeries 6 (ZMod 128) ^ 3 *
              (PowerSeries.expand 3 (NeZero.ne 3) A₀ +
                2 * PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀ +
                4 * PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) C₀) ^ 3
          = fSeries 6 (ZMod 128) ^ 3 *
              (-12 * (PowerSeries.expand 3 (NeZero.ne 3) A₀ +
                2 * PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀ +
                4 * PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) C₀) ^ 3) := by ring
        _ = fSeries 6 (ZMod 128) ^ 3 *
              ((-12 * PowerSeries.expand 3 (NeZero.ne 3) A₀ ^ 3 +
                  32 * PowerSeries.X ^ 3 * PowerSeries.expand 3 (NeZero.ne 3) B₀ ^ 3 +
                  64 * PowerSeries.X ^ 3 * PowerSeries.expand 3 (NeZero.ne 3) A₀ *
                    PowerSeries.expand 3 (NeZero.ne 3) B₀ * PowerSeries.expand 3 (NeZero.ne 3) C₀) +
                PowerSeries.X *
                  (-72 * PowerSeries.expand 3 (NeZero.ne 3) A₀ ^ 2 *
                    PowerSeries.expand 3 (NeZero.ne 3) B₀ +
                    64 * PowerSeries.X ^ 3 *
                      (PowerSeries.expand 3 (NeZero.ne 3) B₀ ^ 2 *
                        PowerSeries.expand 3 (NeZero.ne 3) C₀ +
                        PowerSeries.expand 3 (NeZero.ne 3) A₀ *
                          PowerSeries.expand 3 (NeZero.ne 3) C₀ ^ 2)) +
                PowerSeries.X ^ 2 *
                  (-16 * (PowerSeries.expand 3 (NeZero.ne 3) A₀ *
                    PowerSeries.expand 3 (NeZero.ne 3) B₀ ^ 2 +
                    PowerSeries.expand 3 (NeZero.ne 3) A₀ ^ 2 *
                      PowerSeries.expand 3 (NeZero.ne 3) C₀))) := by
            rw [neg_twelve_mul_add_three_cube_zmod128]
        _ = _ := by
            rw [hf6, hX3]; simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]; ring
    rw [hmul, PowerSeries.dissect_add, PowerSeries.dissect_add, PowerSeries.dissect_expand_zero,
      PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1_0, zero_mul, add_zero,
      PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2_0, zero_mul, add_zero]
    have hABC_rel : 64 * PowerSeries.X * A₀ * B₀ * C₀ = 64 * PowerSeries.X * B₀ ^ 3 := by
      have hrel : A₀ * B₀ * C₀ = B₀ ^ 3 := by
        dsimp [A₀, B₀, C₀]
        calc fSeries 2 (ZMod 128) ^ 4 * fSeries 3 (ZMod 128) ^ 6 *
                invFSeries 1 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 3 *
              (fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 7) *
              (fSeries 2 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 6)
            = (fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 3 *
                invFSeries 1 (ZMod 128) ^ 7) ^ 3 *
              (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 3 := by ring
          _ = B₀ ^ 3 := by dsimp [B₀]; rw [fSeries_mul_invFSeries, one_pow, mul_one]
      rw [show 64 * PowerSeries.X * A₀ * B₀ * C₀ =
          64 * PowerSeries.X * (A₀ * B₀ * C₀) by ring, hrel]
    rw [hABC_rel]
    have hcoeff96 : (32 : (ZMod 128)⟦X⟧) + 64 = -32 := by
      rw [← sub_eq_zero,
        show (32 : (ZMod 128)⟦X⟧) + 64 - -32 = ((128 : ℕ) : (ZMod 128)⟦X⟧) by push_cast; ring,
        C_natCast_128_eq_zero]
    have h32_64 : fSeries 2 (ZMod 128) ^ 3 *
        (-12 * A₀ ^ 3 + 32 * PowerSeries.X * B₀ ^ 3 + 64 * PowerSeries.X * B₀ ^ 3) =
        -32 * PowerSeries.X * (fSeries 2 (ZMod 128) ^ 3 * B₀ ^ 3) -
          12 * (fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 3) := by
      calc fSeries 2 (ZMod 128) ^ 3 *
              (-12 * A₀ ^ 3 + 32 * PowerSeries.X * B₀ ^ 3 + 64 * PowerSeries.X * B₀ ^ 3)
          = (32 + 64) * PowerSeries.X * (fSeries 2 (ZMod 128) ^ 3 * B₀ ^ 3) -
              12 * (fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 3) := by ring
        _ = _ := by rw [hcoeff96]
    rw [h32_64]; dsimp [A₀, B₀]; ring
  rw [hdis92]
  have hf1_24 : 32 * fSeries 1 (ZMod 128) ^ 24 = 32 * fSeries 2 (ZMod 128) ^ 12 := by
    simpa only [one_mul, Nat.reduceMul] using fSeries_pow_four_mul_zmod128 1 6
  have hf1_32 : 4 * fSeries 1 (ZMod 128) ^ 32 = 4 * fSeries 2 (ZMod 128) ^ 16 := by
    simpa only [one_mul] using fSeries_pow_thirtyTwo_zmod128 1
  have hterm1 :
      -32 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 12 * fSeries 3 (ZMod 128) ^ 9 *
          invFSeries 1 (ZMod 128) ^ 21 =
        -32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 := by
    calc -32 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 12 * fSeries 3 (ZMod 128) ^ 9 *
            invFSeries 1 (ZMod 128) ^ 21
        = -PowerSeries.X * fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 21 *
            (32 * fSeries 2 (ZMod 128) ^ 12) := by ring
      _ = -PowerSeries.X * fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 21 *
            (32 * fSeries 1 (ZMod 128) ^ 24) := by rw [hf1_24]
      _ = -32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 *
            (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 21 := by ring
      _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
  have hterm2 :
      12 * fSeries 2 (ZMod 128) ^ 15 * fSeries 3 (ZMod 128) ^ 18 *
          invFSeries 1 (ZMod 128) ^ 24 * invFSeries 6 (ZMod 128) ^ 9 =
        12 * fSeries 1 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 18 *
          invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 := by
    have hmul2 :
        12 * fSeries 2 (ZMod 128) ^ 15 * fSeries 3 (ZMod 128) ^ 18 *
            invFSeries 1 (ZMod 128) ^ 24 * invFSeries 6 (ZMod 128) ^ 9 *
            (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) =
          12 * fSeries 2 (ZMod 128) ^ 15 * fSeries 3 (ZMod 128) ^ 18 *
            invFSeries 1 (ZMod 128) ^ 24 * invFSeries 6 (ZMod 128) ^ 9 := by
      rw [fSeries_mul_invFSeries, mul_one]
    rw [← hmul2]
    calc 12 * fSeries 2 (ZMod 128) ^ 15 * fSeries 3 (ZMod 128) ^ 18 *
            invFSeries 1 (ZMod 128) ^ 24 * invFSeries 6 (ZMod 128) ^ 9 *
            (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128))
        = 3 * fSeries 3 (ZMod 128) ^ 18 * invFSeries 1 (ZMod 128) ^ 24 *
            invFSeries 6 (ZMod 128) ^ 9 * (4 * fSeries 2 (ZMod 128) ^ 16) *
            invFSeries 2 (ZMod 128) := by ring
      _ = 3 * fSeries 3 (ZMod 128) ^ 18 * invFSeries 1 (ZMod 128) ^ 24 *
            invFSeries 6 (ZMod 128) ^ 9 * (4 * fSeries 1 (ZMod 128) ^ 32) *
            invFSeries 2 (ZMod 128) := by rw [← hf1_32]
      _ = 12 * fSeries 1 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 18 *
            invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 *
            (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 24 := by ring
      _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
  rw [hterm1, hterm2]

private lemma T1_rhs_part1_zmod128 (s : ZMod 128) :
    let U0 : (ZMod 128)⟦X⟧ :=
      fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
        invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3;
    let W0 : (ZMod 128)⟦X⟧ :=
      fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
        invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3;
    let Q0 : (ZMod 128)⟦X⟧ :=
      fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
        invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128);
    PowerSeries.C s * 32 * U0 * fSeries 1 (ZMod 128) ^ 9 -
        32 * (U0 ^ 2 * Q0 + PowerSeries.X * (U0 * W0 * Q0)) *
          (fSeries 1 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) ^ 9) =
      PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 8 * fSeries 2 (ZMod 128) *
          fSeries 3 (ZMod 128) ^ 6 * invFSeries 6 (ZMod 128) ^ 3 -
        32 * fSeries 1 (ZMod 128) ^ 17 * fSeries 3 (ZMod 128) ^ 11 *
          invFSeries 2 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 4 -
        32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 20 * fSeries 3 (ZMod 128) ^ 2 *
          fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128) ^ 11 := by
  dsimp only
  have h1 := fSeries_mul_invFSeries 1 (ZMod 128)
  have h2 := fSeries_mul_invFSeries 2 (ZMod 128)
  have h3 := fSeries_mul_invFSeries 3 (ZMod 128)
  have h6 := fSeries_mul_invFSeries 6 (ZMod 128)
  generalize fSeries 1 (ZMod 128) = f1, fSeries 2 (ZMod 128) = f2,
    fSeries 3 (ZMod 128) = f3, fSeries 6 (ZMod 128) = f6,
    invFSeries 1 (ZMod 128) = i1, invFSeries 2 (ZMod 128) = i2,
    invFSeries 3 (ZMod 128) = i3, invFSeries 6 (ZMod 128) = i6,
    (PowerSeries.X : (ZMod 128)⟦X⟧) = x, PowerSeries.C s = cs at h1 h2 h3 h6 ⊢
  calc cs * 32 * (f2 * f3 ^ 6 * i1 * i6 ^ 3) * f1 ^ 9 -
        32 * ((f2 * f3 ^ 6 * i1 * i6 ^ 3) ^ 2 * (f1 * f6 ^ 2 * i2 * i3) +
          x * ((f2 * f3 ^ 6 * i1 * i6 ^ 3) * (f1 ^ 2 * f6 ^ 6 * i2 ^ 2 * i3 ^ 3) *
            (f1 * f6 ^ 2 * i2 * i3))) * (f1 ^ 18 * i2 ^ 9)
      = cs * 32 * f1 ^ 8 * f2 * f3 ^ 6 * i6 ^ 3 * (f1 * i1) -
        32 * f1 ^ 17 * f3 ^ 11 * i2 ^ 8 * i6 ^ 4 * (f1 * i1) ^ 2 * (f2 * i2) ^ 2 *
          (f3 * i3) * (f6 * i6) ^ 2 -
        32 * x * f1 ^ 20 * f3 ^ 2 * f6 ^ 5 * i2 ^ 11 * (f1 * i1) * (f2 * i2) *
          (f3 * i3) ^ 4 * (f6 * i6) ^ 3 := by ring
    _ = _ := by rw [h1, h2, h3, h6]; ring

private lemma T1_rhs_part2_sub_zmod128 (a : ℤ) :
    21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
        ((fSeries 3 (ZMod 128) ^ 3) ^ 2 *
          (fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128))) *
        (fSeries 1 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) ^ 9) =
      21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
        (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 9 *
        fSeries 3 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) := by
  generalize fSeries 1 (ZMod 128) = f1, fSeries 3 (ZMod 128) = f3,
    invFSeries 2 (ZMod 128) = i2, invFSeries 6 (ZMod 128) = i6,
    PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) = cc
  ring

private lemma T1_rhs_part2_add_step1 {R : Type*} [CommRing R]
    (f1 f3 f6 i2 i3 x : R) (h3 : f3 * i3 = 1) :
    64 * x * (f3 ^ 3 * (f1 ^ 2 * f6 ^ 6 * i2 ^ 2 * i3 ^ 3) *
        (f1 * f6 ^ 2 * i2 * i3)) =
      64 * x * f1 ^ 3 * f6 ^ 8 * i2 ^ 3 * i3 := by
  calc 64 * x * (f3 ^ 3 * (f1 ^ 2 * f6 ^ 6 * i2 ^ 2 * i3 ^ 3) *
          (f1 * f6 ^ 2 * i2 * i3))
      = 64 * x * f1 ^ 3 * f6 ^ 8 * i2 ^ 3 * i3 * (f3 * i3) ^ 3 := by ring
    _ = _ := by rw [h3]; ring

private lemma T1_rhs_part2_add_step2 {R : Type*} [CommRing R]
    (f1 f6 i2 i3 x : R) (a1 a2 b1 b2 : ℕ) :
    (64 * x * f1 ^ a1 * f6 ^ 8 * i2 ^ b1 * i3) * (f1 ^ a2 * i2 ^ b2) =
      64 * x * f1 ^ (a1 + a2) * f6 ^ 8 * i2 ^ (b1 + b2) * i3 := by
  ring

private lemma T1_rhs_part2_add_aux {R : Type*} [CommRing R]
    (f1 f3 f6 i2 i3 x : R) (h3 : f3 * i3 = 1) :
    64 * x * (f3 ^ 3 * (f1 ^ 2 * f6 ^ 6 * i2 ^ 2 * i3 ^ 3) *
        (f1 * f6 ^ 2 * i2 * i3)) * (f1 ^ 18 * i2 ^ 9) =
      64 * x * f1 ^ 21 * f6 ^ 8 * i2 ^ 12 * i3 := by
  rw [T1_rhs_part2_add_step1 f1 f3 f6 i2 i3 x h3,
    T1_rhs_part2_add_step2 f1 f6 i2 i3 x 3 18 3 9]

private lemma T1_rhs_poly_aux {R : Type*} [CommRing R]
    (u v w p q f9 f18 c0 s0 a0 x : R)
    (hVP : v * p = u * q) (hc_eq : c0 = 16 * a0 + 12) (h128 : (128 : R) = 0) :
    s0 * 32 * x * (u - 3 * x * v + 4 * x ^ 3 * w) * f9 -
        c0 * (u - 3 * x * v + 4 * x ^ 3 * w) ^ 2 * (p - 2 * x * q) * f18 =
      (-c0 * (u ^ 2 * p + x ^ 3 * (8 * u * w * p - 18 * v ^ 2 * q) +
            x ^ 6 * (16 * w ^ 2 * p)) * f18) +
        x * (s0 * 32 * u * f9 - 32 * (u ^ 2 * q + x ^ 3 * (u * w * q)) * f18) +
        x ^ 2 * (s0 * 32 * v * f9 - 21 * c0 * (v ^ 2 * p) * f18 +
          64 * x ^ 3 * (v * w * q) * f18) := by
  have hdiff :
      (s0 * 32 * x * (u - 3 * x * v + 4 * x ^ 3 * w) * f9 -
        c0 * (u - 3 * x * v + 4 * x ^ 3 * w) ^ 2 * (p - 2 * x * q) * f18) -
      ((-c0 * (u ^ 2 * p + x ^ 3 * (8 * u * w * p - 18 * v ^ 2 * q) +
            x ^ 6 * (16 * w ^ 2 * p)) * f18) +
        x * (s0 * 32 * u * f9 - 32 * (u ^ 2 * q + x ^ 3 * (u * w * q)) * f18) +
        x ^ 2 * (s0 * 32 * v * f9 - 21 * c0 * (v ^ 2 * p) * f18 +
          64 * x ^ 3 * (v * w * q) * f18)) = 0 := by
    calc (s0 * 32 * x * (u - 3 * x * v + 4 * x ^ 3 * w) * f9 -
            c0 * (u - 3 * x * v + 4 * x ^ 3 * w) ^ 2 * (p - 2 * x * q) * f18) -
        ((-c0 * (u ^ 2 * p + x ^ 3 * (8 * u * w * p - 18 * v ^ 2 * q) +
              x ^ 6 * (16 * w ^ 2 * p)) * f18) +
          x * (s0 * 32 * u * f9 - 32 * (u ^ 2 * q + x ^ 3 * (u * w * q)) * f18) +
          x ^ 2 * (s0 * 32 * v * f9 - 21 * c0 * (v ^ 2 * p) * f18 +
            64 * x ^ 3 * (v * w * q) * f18))
        = (128 * s0 * x ^ 4 * w * f9 - 128 * s0 * x ^ 2 * v * f9) +
            (x * (6 * c0 * u * (v * p) + (2 * c0 + 32) * u ^ 2 * q) +
              x ^ 4 * (24 * c0 * w * (v * p) + (16 * c0 + 32) * u * w * q) +
              x ^ 7 * (32 * c0) * w ^ 2 * q +
              x ^ 2 * (12 * c0 * v * (v * p) - 12 * c0 * u * v * q) +
              x ^ 5 * (-48 * c0 - 64) * v * w * q) * f18 := by ring
      _ = 0 := by
          rw [hc_eq]
          have h_f9 : 128 * s0 * x ^ 4 * w * f9 - 128 * s0 * x ^ 2 * v * f9 = 0 := by
            rw [show 128 * s0 * x ^ 4 * w * f9 - 128 * s0 * x ^ 2 * v * f9 =
                (128 : R) * (s0 * x ^ 4 * w * f9 - s0 * x ^ 2 * v * f9) by ring, h128, zero_mul]
          have h_t1 : x * (6 * (16 * a0 + 12) * u * (v * p) +
                (2 * (16 * a0 + 12) + 32) * u ^ 2 * q) = 0 := by
            rw [hVP, show x * (6 * (16 * a0 + 12) * u * (u * q) +
                  (2 * (16 * a0 + 12) + 32) * u ^ 2 * q) =
                (128 : R) * (x * (a0 + 1) * u ^ 2 * q) by ring, h128, zero_mul]
          have h_t2 : x ^ 4 * (24 * (16 * a0 + 12) * w * (v * p) +
                (16 * (16 * a0 + 12) + 32) * u * w * q) = 0 := by
            rw [hVP, show x ^ 4 * (24 * (16 * a0 + 12) * w * (u * q) +
                  (16 * (16 * a0 + 12) + 32) * u * w * q) =
                (128 : R) * (x ^ 4 * (5 * a0 + 4) * u * w * q) by ring, h128, zero_mul]
          have h_t3 : x ^ 7 * (32 * (16 * a0 + 12)) * w ^ 2 * q = 0 := by
            rw [show x ^ 7 * (32 * (16 * a0 + 12)) * w ^ 2 * q =
                (128 : R) * (x ^ 7 * (4 * a0 + 3) * w ^ 2 * q) by ring, h128, zero_mul]
          have h_t4 : x ^ 2 * (12 * (16 * a0 + 12) * v * (v * p) -
                12 * (16 * a0 + 12) * u * v * q) = 0 := by
            rw [hVP]; ring
          have h_t5 : x ^ 5 * (-48 * (16 * a0 + 12) - 64) * v * w * q = 0 := by
            rw [show x ^ 5 * (-48 * (16 * a0 + 12) - 64) * v * w * q =
                (128 : R) * (x ^ 5 * (-6 * a0 - 5) * v * w * q) by ring, h128, zero_mul]
          rw [h_f9, h_t1, h_t2, h_t3, h_t4, h_t5]
          simp only [add_zero, zero_mul]
  exact sub_eq_zero.mp hdiff

private lemma U0_mul_Q0_eq_V0_mul_P0 :
    (fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
        invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3) *
      (fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
        invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128)) =
    fSeries 3 (ZMod 128) ^ 3 * (fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128)) := by
  have h1 := fSeries_mul_invFSeries 1 (ZMod 128)
  have h2 := fSeries_mul_invFSeries 2 (ZMod 128)
  have h3 := fSeries_mul_invFSeries 3 (ZMod 128)
  have h6 := fSeries_mul_invFSeries 6 (ZMod 128)
  generalize fSeries 1 (ZMod 128) = f1, fSeries 2 (ZMod 128) = f2,
    fSeries 3 (ZMod 128) = f3, fSeries 6 (ZMod 128) = f6,
    invFSeries 1 (ZMod 128) = i1, invFSeries 2 (ZMod 128) = i2,
    invFSeries 3 (ZMod 128) = i3, invFSeries 6 (ZMod 128) = i6 at h1 h2 h3 h6 ⊢
  calc (f2 * f3 ^ 6 * i1 * i6 ^ 3) * (f1 * f6 ^ 2 * i2 * i3)
      = f3 ^ 3 * (f3 ^ 2 * i6) * (f1 * i1) * (f2 * i2) * (f6 * i6) ^ 2 * (f3 * i3) := by ring
    _ = _ := by rw [h1, h2, h3, h6]; ring

private lemma T1_rhs_expand_form_zmod128 (s : ZMod 128) (a : ℤ) :
    PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 -
        PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
          fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 =
      PowerSeries.expand 3 (NeZero.ne 3)
          (-PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
            (fSeries 1 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) ^ 9) *
            ((fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
                invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3) ^ 2 *
              (fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128)) +
              PowerSeries.X *
                (8 * (fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
                    invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3) *
                  (fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
                    invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3) *
                  (fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128)) -
                18 * (fSeries 3 (ZMod 128) ^ 3) ^ 2 *
                  (fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
                    invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128))) +
              PowerSeries.X ^ 2 *
                (16 * (fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
                    invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3) ^ 2 *
                  (fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128))))) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.C s * 32 *
            (fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
              invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3) *
            fSeries 1 (ZMod 128) ^ 9 -
            32 * ((fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
                invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3) ^ 2 *
              (fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
                invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128)) +
              PowerSeries.X *
                ((fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
                    invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3) *
                  (fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
                    invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3) *
                  (fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
                    invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128)))) *
              (fSeries 1 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) ^ 9)) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.C s * 32 * (fSeries 3 (ZMod 128) ^ 3) * fSeries 1 (ZMod 128) ^ 9 -
            21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
              ((fSeries 3 (ZMod 128) ^ 3) ^ 2 *
                (fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128))) *
              (fSeries 1 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) ^ 9) +
            64 * PowerSeries.X *
              ((fSeries 3 (ZMod 128) ^ 3) *
                (fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
                  invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3) *
                (fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
                  invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128))) *
              (fSeries 1 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) ^ 9)) := by
  set E := PowerSeries.expand (R := ZMod 128) 3 (NeZero.ne 3)
  let U0 : (ZMod 128)⟦X⟧ :=
    fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
      invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3
  let V0 : (ZMod 128)⟦X⟧ := fSeries 3 (ZMod 128) ^ 3
  let W0 : (ZMod 128)⟦X⟧ :=
    fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
      invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3
  let P0 : (ZMod 128)⟦X⟧ := fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128)
  let Q0 : (ZMod 128)⟦X⟧ :=
    fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
      invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128)
  have hf13 : fSeries 1 (ZMod 128) ^ 3 =
      E U0 - 3 * PowerSeries.X * E V0 + 4 * PowerSeries.X ^ 3 * E W0 := by
    rw [fSeries_one_cube_dissect_three (ZMod 128)]
    dsimp [E, U0, V0, W0]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]; ring
  have hf12 : fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128) =
      E P0 - 2 * PowerSeries.X * E Q0 := by
    rw [fSeries_one_sq_mul_invFSeries_two (ZMod 128)]
    dsimp [E, P0, Q0]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]; ring
  have hf39 : fSeries 3 (ZMod 128) ^ 9 = E (fSeries 1 (ZMod 128) ^ 9) := by
    dsimp [E]; simp only [map_pow, expand_fSeries, Nat.reduceMul]
  have hf318 : fSeries 3 (ZMod 128) ^ 18 * invFSeries 6 (ZMod 128) ^ 9 =
      E (fSeries 1 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) ^ 9) := by
    dsimp [E]; simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  have hVP : E V0 * E P0 = E U0 * E Q0 := by
    rw [← map_mul, ← map_mul]
    exact congrArg E U0_mul_Q0_eq_V0_mul_P0.symm
  have hc_eq : PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) =
      16 * (a : (ZMod 128)⟦X⟧) + 12 := by
    rw [map_intCast]; push_cast; ring
  have h128_ofNat : (128 : (ZMod 128)⟦X⟧) = 0 := by
    simpa only [Nat.cast_ofNat] using C_natCast_128_eq_zero
  have hstep1 :
      PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 -
          PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
            fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 =
        PowerSeries.C s * 32 * PowerSeries.X *
            (E U0 - 3 * PowerSeries.X * E V0 + 4 * PowerSeries.X ^ 3 * E W0) *
            fSeries 3 (ZMod 128) ^ 9 -
          PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
            (E U0 - 3 * PowerSeries.X * E V0 + 4 * PowerSeries.X ^ 3 * E W0) ^ 2 *
            (E P0 - 2 * PowerSeries.X * E Q0) *
            (fSeries 3 (ZMod 128) ^ 18 * invFSeries 6 (ZMod 128) ^ 9) := by
    calc PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 9 -
            PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
              fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9
        = PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 9 -
            PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * (fSeries 1 (ZMod 128) ^ 3) ^ 2 *
              (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) *
              (fSeries 3 (ZMod 128) ^ 18 * invFSeries 6 (ZMod 128) ^ 9) := by ring
      _ = _ := by rw [hf13, hf12]
  rw [hstep1,
    T1_rhs_poly_aux (E U0) (E V0) (E W0) (E P0) (E Q0) (fSeries 3 (ZMod 128) ^ 9)
      (fSeries 3 (ZMod 128) ^ 18 * invFSeries 6 (ZMod 128) ^ 9)
      (PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128)) (PowerSeries.C s)
      (a : (ZMod 128)⟦X⟧) PowerSeries.X hVP hc_eq h128_ofNat]
  have hX3 : (PowerSeries.X : (ZMod 128)⟦X⟧) ^ 3 = E PowerSeries.X := by
    dsimp [E]; rw [PowerSeries.expand_X]
  have hX6 : (PowerSeries.X : (ZMod 128)⟦X⟧) ^ 6 = E (PowerSeries.X ^ 2) := by
    dsimp [E]; rw [map_pow, PowerSeries.expand_X]; ring
  have hsz_exp : PowerSeries.C s = E (PowerSeries.C s) := by
    dsimp [E]; rw [PowerSeries.expand_C]
  have hc_exp : PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) =
      E (PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128)) := by
    dsimp [E]; rw [PowerSeries.expand_C]
  rw [hf39, hf318, hX3, hX6, hsz_exp]
  dsimp only [U0, V0, W0, P0, Q0]
  generalize fSeries 1 (ZMod 128) = f1, fSeries 2 (ZMod 128) = f2,
    fSeries 3 (ZMod 128) = f3, fSeries 6 (ZMod 128) = f6,
    invFSeries 1 (ZMod 128) = i1, invFSeries 2 (ZMod 128) = i2,
    invFSeries 3 (ZMod 128) = i3, invFSeries 6 (ZMod 128) = i6,
    (PowerSeries.X : (ZMod 128)⟦X⟧) = x, PowerSeries.C s = cs,
    PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) = cc at hsz_exp hc_exp ⊢
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, ← hc_exp, ← hsz_exp]
  rw [mul_right_comm (-cc) _ (E f1 ^ 18 * E i2 ^ 9)]

private lemma dissect_3_2_T1_rhs_zmod128 (s : ZMod 128) (a : ℤ) :
    PowerSeries.dissect 3 2
        (PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
            fSeries 3 (ZMod 128) ^ 9 -
          PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
            fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9) =
      PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 9 * fSeries 3 (ZMod 128) ^ 3 -
        21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
          (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 9 *
          fSeries 3 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) +
        64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 21 * fSeries 6 (ZMod 128) ^ 8 *
          invFSeries 2 (ZMod 128) ^ 12 * invFSeries 3 (ZMod 128) := by
  have hx1_2 : PowerSeries.dissect 3 2 (PowerSeries.X : (ZMod 128)⟦X⟧) = 0 := by
    simpa only [pow_one] using dissect_X_pow_eq_zero (R := ZMod 128) (k := 1) (m := 3) (r := 2)
      (by decide) (by decide)
  have hx2_2 : PowerSeries.dissect 3 2 (PowerSeries.X ^ 2 : (ZMod 128)⟦X⟧) = 1 := by
    ext n
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
    split_ifs <;> simp_all
  rw [T1_rhs_expand_form_zmod128, PowerSeries.dissect_add, PowerSeries.dissect_add,
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1_2, zero_mul, zero_add,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2_2, one_mul,
    mul_right_comm (PowerSeries.C s * 32) (fSeries 3 (ZMod 128) ^ 3) (fSeries 1 (ZMod 128) ^ 9),
    T1_rhs_part2_sub_zmod128 a,
    T1_rhs_part2_add_aux (fSeries 1 (ZMod 128)) (fSeries 3 (ZMod 128))
      (fSeries 6 (ZMod 128)) (invFSeries 2 (ZMod 128)) (invFSeries 3 (ZMod 128))
      PowerSeries.X (fSeries_mul_invFSeries 3 (ZMod 128))]

private lemma dissect_3_1_T1_rhs_zmod128 (s : ZMod 128) (a : ℤ) :
    PowerSeries.dissect 3 1
        (PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
            fSeries 3 (ZMod 128) ^ 9 -
          PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
            fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9) =
      PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 8 * fSeries 2 (ZMod 128) *
          fSeries 3 (ZMod 128) ^ 6 * invFSeries 6 (ZMod 128) ^ 3 -
        32 * fSeries 1 (ZMod 128) ^ 17 * fSeries 3 (ZMod 128) ^ 11 *
          invFSeries 2 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 4 -
        32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 20 * fSeries 3 (ZMod 128) ^ 2 *
          fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128) ^ 11 := by
  have hx1_1 : PowerSeries.dissect 3 1 (PowerSeries.X : (ZMod 128)⟦X⟧) = 1 := by
    ext m
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X, PowerSeries.coeff_one]
    split_ifs <;> simp_all
  have hx2_1 : PowerSeries.dissect 3 1 (PowerSeries.X ^ 2 : (ZMod 128)⟦X⟧) = 0 :=
    dissect_X_pow_eq_zero (k := 2) (m := 3) (r := 1) (by decide) (by decide)
  rw [T1_rhs_expand_form_zmod128, PowerSeries.dissect_add, PowerSeries.dissect_add,
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1_1, one_mul,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2_1, zero_mul, add_zero]
  exact T1_rhs_part1_zmod128 s

/-! ### Claim `\ref{ClaimT1}` (`\eqref{T1C}`): Inductive Dissection of `T1Series` Modulo `128` -/

/-- **Claim `\ref{ClaimT1}` (`\eqref{T1C}`)**: for every $k \ge 1$, there exist a sign
$s \in \{1, -1\} \subset \mathbb{Z}/128\mathbb{Z}$ and an integer $a \in \mathbb{Z}$ such that
$$\sum_{n=0}^{\infty} T_1\left(3^{2k+2}n + \frac{3^{2k+2}-1}{4}\right) q^n \equiv
  s \cdot 32 q f_1^3 f_3^9 - (16a + 12) \frac{f_1^8 f_3^{18}}{f_2 f_6^9} \pmod{128}.$$ -/
theorem dissect_T1Series_zmod_128 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (s : ZMod 128) (a : ℤ), (s = 1 ∨ s = -1) ∧
      PowerSeries.dissect (3 ^ (2 * k)) ((3 ^ (2 * k) - 1) / 4) (T1Series (ZMod 128)) =
        PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
            fSeries 3 (ZMod 128) ^ 9 -
          PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
            fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m]
  induction m with
  | zero =>
    refine ⟨-1, 0, Or.inr rfl, ?_⟩
    have h9 : 3 ^ (2 * (0 + 1)) = 9 := by decide
    have h2 : (9 - 1) / 4 = 2 := by decide
    have hc12 : PowerSeries.C ((16 * (0 : ℤ) + 12 : ℤ) : ZMod 128) = 12 := by
      rw [map_intCast]; push_cast; ring
    rw [h9, h2, hc12, dissect_three_zero_T1Series_zmod128]
    simp only [map_neg, map_one, neg_one_mul]
  | succ m ih =>
    rcases ih (by omega) with ⟨s, a, hs, hih⟩
    have hdis32_ih :
        PowerSeries.dissect 3 2
            (PowerSeries.dissect (3 ^ (2 * (m + 1))) ((3 ^ (2 * (m + 1)) - 1) / 4)
              (T1Series (ZMod 128))) =
          PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 9 * fSeries 3 (ZMod 128) ^ 3 -
            21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
              (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 9 *
              fSeries 3 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) +
            64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 21 * fSeries 6 (ZMod 128) ^ 8 *
              invFSeries 2 (ZMod 128) ^ 12 * invFSeries 3 (ZMod 128) := by
      rw [hih]
      exact dissect_3_2_T1_rhs_zmod128 s a
    have hf1_24_64 : 64 * fSeries 1 (ZMod 128) ^ 24 = 64 * fSeries 2 (ZMod 128) ^ 12 := by
      simpa only [one_mul, Nat.reduceMul] using fSeries_pow_two_mul_zmod128 1 12
    have hterm3_lift :
        64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 21 * fSeries 6 (ZMod 128) ^ 8 *
            invFSeries 2 (ZMod 128) ^ 12 * invFSeries 3 (ZMod 128) =
          64 * PowerSeries.X * fSeries 6 (ZMod 128) ^ 8 *
            invFSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) := by
      have h1 : (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 3 = 1 := by
        rw [fSeries_mul_invFSeries, one_pow]
      calc 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 21 * fSeries 6 (ZMod 128) ^ 8 *
              invFSeries 2 (ZMod 128) ^ 12 * invFSeries 3 (ZMod 128)
          = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 21 * fSeries 6 (ZMod 128) ^ 8 *
              invFSeries 2 (ZMod 128) ^ 12 * invFSeries 3 (ZMod 128) *
              (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 3 := by rw [h1, mul_one]
        _ = PowerSeries.X * fSeries 6 (ZMod 128) ^ 8 * invFSeries 1 (ZMod 128) ^ 3 *
              invFSeries 2 (ZMod 128) ^ 12 * invFSeries 3 (ZMod 128) *
              (64 * fSeries 1 (ZMod 128) ^ 24) := by ring
        _ = PowerSeries.X * fSeries 6 (ZMod 128) ^ 8 * invFSeries 1 (ZMod 128) ^ 3 *
              invFSeries 2 (ZMod 128) ^ 12 * invFSeries 3 (ZMod 128) *
              (64 * fSeries 2 (ZMod 128) ^ 12) := by rw [hf1_24_64]
        _ = 64 * PowerSeries.X * fSeries 6 (ZMod 128) ^ 8 *
              invFSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) *
              (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) ^ 12 := by ring
        _ = 64 * PowerSeries.X * fSeries 6 (ZMod 128) ^ 8 *
              invFSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) := by
            rw [fSeries_mul_invFSeries, one_pow, mul_one]
    rw [hterm3_lift] at hdis32_ih
    let U0 : (ZMod 128)⟦X⟧ :=
      fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
        invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3
    let V0 : (ZMod 128)⟦X⟧ := fSeries 3 (ZMod 128) ^ 3
    let P0 : (ZMod 128)⟦X⟧ := fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128)
    let Q0 : (ZMod 128)⟦X⟧ :=
      fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
        invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128)
    let U : (ZMod 128)⟦X⟧ := PowerSeries.expand 3 (NeZero.ne 3) U0
    let V : (ZMod 128)⟦X⟧ := PowerSeries.expand 3 (NeZero.ne 3) V0
    let P : (ZMod 128)⟦X⟧ := PowerSeries.expand 3 (NeZero.ne 3) P0
    let Q : (ZMod 128)⟦X⟧ := PowerSeries.expand 3 (NeZero.ne 3) Q0
    have h128_0 : (128 : (ZMod 128)⟦X⟧) = 0 := C_natCast_128_eq_zero
    have hf1_cube_UV : fSeries 1 (ZMod 128) ^ 3 =
        (U - 3 * PowerSeries.X * V) +
          4 * (PowerSeries.X ^ 3 * fSeries 3 (ZMod 128) ^ 2 * fSeries 18 (ZMod 128) ^ 6 *
            invFSeries 6 (ZMod 128) ^ 2 * invFSeries 9 (ZMod 128) ^ 3) := by
      rw [fSeries_one_cube_dissect_three (ZMod 128)]
      dsimp [U, V, U0, V0]
      simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
      ring
    have h32_f13 : 32 * fSeries 1 (ZMod 128) ^ 3 = 32 * (U - 3 * PowerSeries.X * V) := by
      have h128_w : (32 : (ZMod 128)⟦X⟧) * 4 = 0 := by
        rw [show (32 : (ZMod 128)⟦X⟧) * 4 = (128 : (ZMod 128)⟦X⟧) by ring, h128_0]
      rw [hf1_cube_UV]
      generalize U - 3 * PowerSeries.X * V = A,
        PowerSeries.X ^ 3 * fSeries 3 (ZMod 128) ^ 2 * fSeries 18 (ZMod 128) ^ 6 *
          invFSeries 6 (ZMod 128) ^ 2 * invFSeries 9 (ZMod 128) ^ 3 = B
      calc 32 * (A + 4 * B) = 32 * A + (32 * 4) * B := by ring
        _ = 32 * A := by rw [h128_w, zero_mul, add_zero]
    have h32_f19 : 32 * fSeries 1 (ZMod 128) ^ 9 = 32 * (U - 3 * PowerSeries.X * V) ^ 3 := by
      have hpow9 : fSeries 1 (ZMod 128) ^ 9 = (fSeries 1 (ZMod 128) ^ 3) ^ 3 := by ring
      rw [hpow9, hf1_cube_UV]
      generalize U - 3 * PowerSeries.X * V = A,
        PowerSeries.X ^ 3 * fSeries 3 (ZMod 128) ^ 2 * fSeries 18 (ZMod 128) ^ 6 *
          invFSeries 6 (ZMod 128) ^ 2 * invFSeries 9 (ZMod 128) ^ 3 = B
      have hdiff : 32 * (A + 4 * B) ^ 3 - 32 * A ^ 3 =
          (128 : (ZMod 128)⟦X⟧) * (3 * A ^ 2 * B + 12 * A * B ^ 2 + 16 * B ^ 3) := by ring
      rw [h128_0, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    have hc_f12_9 :
        PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
            (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 9 =
          PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
            (P ^ 9 - 18 * P ^ 8 * (PowerSeries.X * Q) + 16 * P ^ 7 * (PowerSeries.X * Q) ^ 2) := by
      have hf12_eq : fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128) =
          P - 2 * (PowerSeries.X * Q) := by
        rw [fSeries_one_sq_mul_invFSeries_two (ZMod 128)]
        dsimp [P, Q, P0, Q0]
        simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
        ring
      have hcast : PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) =
          PowerSeries.C ((4 * a + 3 : ℤ) : ZMod 128) * 4 := by
        rw [map_intCast, map_intCast]
        push_cast
        ring
      rw [hf12_eq, hcast, mul_assoc, four_mul_sub_two_mul_pow_nine_zmod128]
      ring
    have h64_i13 : 64 * invFSeries 1 (ZMod 128) ^ 3 =
        64 * (PowerSeries.expand 3 (NeZero.ne 3)
            (fSeries 2 (ZMod 128) ^ 2 * fSeries 3 (ZMod 128) ^ 15 *
              invFSeries 1 (ZMod 128) ^ 14 * invFSeries 6 (ZMod 128) ^ 6) +
          3 * PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
            (fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 12 *
              invFSeries 1 (ZMod 128) ^ 13 * invFSeries 6 (ZMod 128) ^ 3) +
          9 * PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
            (fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 12)) := by
      simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
      rw [invFSeries_one_cube (ZMod 128)]
      have h64_8 : (64 : (ZMod 128)⟦X⟧) * 8 = 0 := by
        have h : ((64 * 8 : ℕ) : (ZMod 128)⟦X⟧) = ((128 * 4 : ℕ) : (ZMod 128)⟦X⟧) := rfl
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h128_0, zero_mul] using h
      have h64_12 : (64 : (ZMod 128)⟦X⟧) * 12 = 0 := by
        have h : ((64 * 12 : ℕ) : (ZMod 128)⟦X⟧) = ((128 * 6 : ℕ) : (ZMod 128)⟦X⟧) := rfl
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h128_0, zero_mul] using h
      have h64_16 : (64 : (ZMod 128)⟦X⟧) * 16 = 0 := by
        have h : ((64 * 16 : ℕ) : (ZMod 128)⟦X⟧) = ((128 * 8 : ℕ) : (ZMod 128)⟦X⟧) := rfl
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h128_0, zero_mul] using h
      rw [mul_assoc (3 * PowerSeries.X), mul_assoc (3 * PowerSeries.X),
        mul_assoc (3 * PowerSeries.X), mul_assoc (9 * PowerSeries.X ^ 2),
        mul_assoc (8 : (ZMod 128)⟦X⟧), mul_assoc (8 : (ZMod 128)⟦X⟧),
        mul_assoc (8 : (ZMod 128)⟦X⟧), mul_assoc (8 : (ZMod 128)⟦X⟧),
        mul_assoc (12 : (ZMod 128)⟦X⟧), mul_assoc (12 : (ZMod 128)⟦X⟧),
        mul_assoc (12 : (ZMod 128)⟦X⟧), mul_assoc (12 : (ZMod 128)⟦X⟧),
        mul_assoc (16 : (ZMod 128)⟦X⟧), mul_assoc (16 : (ZMod 128)⟦X⟧),
        mul_assoc (16 : (ZMod 128)⟦X⟧), mul_assoc (16 : (ZMod 128)⟦X⟧),
        mul_add, mul_add, mul_add,
        ← mul_assoc (64 : (ZMod 128)⟦X⟧) 8, ← mul_assoc (64 : (ZMod 128)⟦X⟧) 12,
        ← mul_assoc (64 : (ZMod 128)⟦X⟧) 16,
        h64_8, h64_12, h64_16, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
    have hx1_0 : PowerSeries.dissect 3 0 (PowerSeries.X : (ZMod 128)⟦X⟧) = 0 := by
      simpa only [pow_one] using dissect_X_pow_eq_zero (R := ZMod 128) (k := 1) (m := 3) (r := 0)
        (by decide) (by decide)
    have hx2_0 : PowerSeries.dissect 3 0 (PowerSeries.X ^ 2 : (ZMod 128)⟦X⟧) = 0 :=
      dissect_X_pow_eq_zero (k := 2) (m := 3) (r := 0) (by decide) (by decide)
    have hX3 : (PowerSeries.X : (ZMod 128)⟦X⟧) ^ 3 =
        PowerSeries.expand 3 (NeZero.ne 3) PowerSeries.X := by
      rw [PowerSeries.expand_X]
    have hdis90_ih :
        PowerSeries.dissect (3 ^ (2 * (m + 1 + 1))) ((3 ^ (2 * (m + 1 + 1)) - 1) / 4)
            (T1Series (ZMod 128)) =
          PowerSeries.C s * 32 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 18 *
              invFSeries 6 (ZMod 128) ^ 9 +
            PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 9 -
            21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
              fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 +
            64 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 9 *
              invFSeries 1 (ZMod 128) ^ 13 := by
      have hd := congrArg (PowerSeries.dissect 3 0) hdis32_ih
      rw [dissect_dissect, dissect_dissect] at hd
      have hpow_eq : 3 ^ (2 * (m + 1)) * (3 * 3) = 3 ^ (2 * (m + 1 + 1)) := by
        rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring, pow_add]
        ring
      have hoff_eq :
          3 ^ (2 * (m + 1)) * (3 * 0 + 2) + (3 ^ (2 * (m + 1)) - 1) / 4 =
            (3 ^ (2 * (m + 1 + 1)) - 1) / 4 := by
        refine Nat.mul_left_cancel (by decide : 0 < 4) ?_
        rw [Nat.mul_add, four_mul_pow_three_offset, four_mul_pow_three_offset]
        have hp : 3 ^ (2 * (m + 1 + 1)) = 9 * 3 ^ (2 * (m + 1)) := by
          rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring, pow_add]; ring
        have h1 : 1 ≤ 3 ^ (2 * (m + 1)) := Nat.one_le_pow _ _ (by decide)
        rw [hp]
        omega
      rw [hpow_eq, hoff_eq] at hd
      rw [hd]
      have hrew :
          PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 9 * fSeries 3 (ZMod 128) ^ 3 -
              21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
                (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 9 *
                fSeries 3 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) +
              64 * PowerSeries.X * fSeries 6 (ZMod 128) ^ 8 *
                invFSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) =
            PowerSeries.expand 3 (NeZero.ne 3)
                (PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 *
                    (U0 ^ 3 - 27 * PowerSeries.X * V0 ^ 3) -
                  21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * P0 ^ 9 *
                    (fSeries 1 (ZMod 128) ^ 8 * invFSeries 2 (ZMod 128)) +
                  576 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 8 *
                    fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 13) +
              PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
                (PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 * (-9 * U0 ^ 2 * V0) +
                  378 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * P0 ^ 8 * Q0 *
                    (fSeries 1 (ZMod 128) ^ 8 * invFSeries 2 (ZMod 128)) +
                  64 * fSeries 2 (ZMod 128) ^ 10 * fSeries 3 (ZMod 128) ^ 15 *
                    invFSeries 1 (ZMod 128) ^ 15 * invFSeries 6 (ZMod 128) ^ 6) +
              PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
                (PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 * (27 * U0 * V0 ^ 2) -
                  336 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * P0 ^ 7 * Q0 ^ 2 *
                    (fSeries 1 (ZMod 128) ^ 8 * invFSeries 2 (ZMod 128)) +
                  192 * fSeries 2 (ZMod 128) ^ 9 * fSeries 3 (ZMod 128) ^ 12 *
                    invFSeries 1 (ZMod 128) ^ 14 * invFSeries 6 (ZMod 128) ^ 3) := by
        have h1 : PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 9 * fSeries 3 (ZMod 128) ^ 3 =
            PowerSeries.C s * fSeries 3 (ZMod 128) ^ 3 * (32 * fSeries 1 (ZMod 128) ^ 9) := by ring
        have h2 : 21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
              (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 9 *
              fSeries 3 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) =
            21 * (PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) *
              (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 9) *
              (fSeries 3 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128)) := by ring
        have h3 : 64 * PowerSeries.X * fSeries 6 (ZMod 128) ^ 8 *
              invFSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) =
            PowerSeries.X * (fSeries 6 (ZMod 128) ^ 8 * invFSeries 3 (ZMod 128)) *
              (64 * invFSeries 1 (ZMod 128) ^ 3) := by ring
        rw [h1, h32_f19, h2, hc_f12_9, h3, h64_i13]
        set E := PowerSeries.expand (R := ZMod 128) 3 (NeZero.ne 3)
        have hf3_3 : fSeries 3 (ZMod 128) ^ 3 = E (fSeries 1 (ZMod 128)) ^ 3 := by
          dsimp [E]; simp only [expand_fSeries, Nat.reduceMul]
        have hf3_8 : fSeries 3 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) =
            E (fSeries 1 (ZMod 128)) ^ 8 * E (invFSeries 2 (ZMod 128)) := by
          dsimp [E]; simp only [expand_fSeries, expand_invFSeries, Nat.reduceMul]
        have hf6_8 : fSeries 6 (ZMod 128) ^ 8 * invFSeries 3 (ZMod 128) =
            E (fSeries 2 (ZMod 128)) ^ 8 * E (invFSeries 1 (ZMod 128)) := by
          dsimp [E]; simp only [expand_fSeries, expand_invFSeries, Nat.reduceMul]
        have hcs_exp : PowerSeries.C s = E (PowerSeries.C s) := by
          dsimp [E]; rw [PowerSeries.expand_C]
        have hc_exp : PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) =
            E (PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128)) := by
          dsimp [E]; rw [PowerSeries.expand_C]
        have hX3E : (PowerSeries.X : (ZMod 128)⟦X⟧) ^ 3 = E PowerSeries.X := by
          dsimp [E]; rw [PowerSeries.expand_X]
        dsimp [U, V, P, Q]
        rw [show PowerSeries.expand 3 (NeZero.ne 3) = E from rfl]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
        rw [hf3_3, hf3_8, hf6_8]
        generalize E U0 = u, E V0 = v, E P0 = p, E Q0 = q,
          E (fSeries 1 (ZMod 128)) = ef1, E (fSeries 2 (ZMod 128)) = ef2,
          E (fSeries 3 (ZMod 128)) = ef3, E (invFSeries 1 (ZMod 128)) = ei1,
          E (invFSeries 2 (ZMod 128)) = ei2, E (invFSeries 6 (ZMod 128)) = ei6,
          E (PowerSeries.C s) = ecs, PowerSeries.C s = cs,
          E (PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128)) = ecc,
          PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) = cc,
          E PowerSeries.X = ex, (PowerSeries.X : (ZMod 128)⟦X⟧) = x at hcs_exp hc_exp hX3E ⊢
        rw [← hcs_exp, ← hc_exp, ← hX3E]
        ring
      rw [hrew, PowerSeries.dissect_add, PowerSeries.dissect_add, PowerSeries.dissect_expand_zero,
        PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1_0, zero_mul, add_zero,
        PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2_0, zero_mul, add_zero]
      have h32_27 : (32 : (ZMod 128)⟦X⟧) * (-27) = 32 := by
        rw [← sub_eq_zero,
          show (32 : (ZMod 128)⟦X⟧) * (-27) - 32 = (128 : (ZMod 128)⟦X⟧) * (-7) by ring,
          h128_0, zero_mul]
      have h576 : (576 : (ZMod 128)⟦X⟧) = 64 := by
        rw [← sub_eq_zero,
          show (576 : (ZMod 128)⟦X⟧) - 64 = (128 : (ZMod 128)⟦X⟧) * 4 by ring,
          h128_0, zero_mul]
      have hU0 : PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 * U0 ^ 3 =
          PowerSeries.C s * 32 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 18 *
            invFSeries 6 (ZMod 128) ^ 9 := by
        dsimp [U0]
        calc PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 *
                (fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
                  invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3) ^ 3
            = PowerSeries.C s * 32 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 18 *
                invFSeries 6 (ZMod 128) ^ 9 *
                (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 3 := by ring
          _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
      have hV0 : PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 * (-27 * PowerSeries.X * V0 ^ 3) =
          PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
            fSeries 3 (ZMod 128) ^ 9 := by
        dsimp [V0]
        calc PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 *
                (-27 * PowerSeries.X * (fSeries 3 (ZMod 128) ^ 3) ^ 3)
            = PowerSeries.C s * (32 * (-27)) * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
                fSeries 3 (ZMod 128) ^ 9 := by ring
          _ = PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
                fSeries 3 (ZMod 128) ^ 9 := by rw [h32_27]
      have hP0 : 21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * P0 ^ 9 *
            (fSeries 1 (ZMod 128) ^ 8 * invFSeries 2 (ZMod 128)) =
          21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
            fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 := by
        dsimp [P0]; ring
      calc PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 *
              (U0 ^ 3 - 27 * PowerSeries.X * V0 ^ 3) -
            21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * P0 ^ 9 *
              (fSeries 1 (ZMod 128) ^ 8 * invFSeries 2 (ZMod 128)) +
            576 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 8 *
              fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 13
          = PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 * U0 ^ 3 +
              PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 3 * (-27 * PowerSeries.X * V0 ^ 3) -
              21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * P0 ^ 9 *
                (fSeries 1 (ZMod 128) ^ 8 * invFSeries 2 (ZMod 128)) +
              576 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 8 *
                fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 13 := by ring
        _ = _ := by rw [hU0, hV0, hP0, h576]
    have hf1_8 : 32 * fSeries 1 (ZMod 128) ^ 8 = 32 * fSeries 2 (ZMod 128) ^ 4 := by
      simpa only [one_mul, Nat.reduceMul] using fSeries_pow_four_mul_zmod128 1 2
    have hf1_16 : 64 * fSeries 1 (ZMod 128) ^ 16 = 64 * fSeries 2 (ZMod 128) ^ 8 := by
      simpa only [one_mul, Nat.reduceMul] using fSeries_pow_two_mul_zmod128 1 8
    have hterm_a :
        PowerSeries.C s * 32 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 18 *
            invFSeries 6 (ZMod 128) ^ 9 =
          PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 18 *
            invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 := by
      have h2 : fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128) = 1 :=
        fSeries_mul_invFSeries 2 (ZMod 128)
      calc PowerSeries.C s * 32 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 18 *
              invFSeries 6 (ZMod 128) ^ 9
          = PowerSeries.C s * 32 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 18 *
              invFSeries 6 (ZMod 128) ^ 9 *
              (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) := by rw [h2, mul_one]
        _ = PowerSeries.C s * fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) *
              invFSeries 6 (ZMod 128) ^ 9 * (32 * fSeries 2 (ZMod 128) ^ 4) := by ring
        _ = PowerSeries.C s * fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) *
              invFSeries 6 (ZMod 128) ^ 9 * (32 * fSeries 1 (ZMod 128) ^ 8) := by rw [← hf1_8]
        _ = _ := by ring
    have hterm_b :
        64 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 9 *
            invFSeries 1 (ZMod 128) ^ 13 =
          64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 := by
      calc 64 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 9 *
              invFSeries 1 (ZMod 128) ^ 13
          = PowerSeries.X * fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 13 *
              (64 * fSeries 2 (ZMod 128) ^ 8) := by ring
        _ = PowerSeries.X * fSeries 3 (ZMod 128) ^ 9 * invFSeries 1 (ZMod 128) ^ 13 *
              (64 * fSeries 1 (ZMod 128) ^ 16) := by rw [← hf1_16]
        _ = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 *
              (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 13 := by ring
        _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
    rw [hterm_a, hterm_b] at hdis90_ih
    refine ⟨-s, if s = 1 then 5 * a + 5 else 5 * a + 1, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by decide)
    · rw [hdis90_ih]
      have hs_coeff : PowerSeries.C s * 32 + 64 = PowerSeries.C (-s) * 32 := by
        have h : s * 32 + 64 = (-s) * 32 := by
          rcases hs with rfl | rfl <;> decide
        calc PowerSeries.C s * 32 + 64
            = PowerSeries.C (s * 32 + 64) := by simp only [map_add, map_mul, map_ofNat]
          _ = PowerSeries.C ((-s) * 32) := by rw [h]
          _ = PowerSeries.C (-s) * 32 := by simp only [map_mul, map_ofNat]
      have ha_coeff :
          21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) - PowerSeries.C s * 32 =
            PowerSeries.C
              ((16 * (if s = 1 then 5 * a + 5 else 5 * a + 1) + 12 : ℤ) : ZMod 128) := by
        rcases hs with rfl | rfl
        · simp only [↓reduceIte, map_one, map_intCast]
          rw [← sub_eq_zero]
          have h128 :
              (21 * ((16 * a + 12 : ℤ) : (ZMod 128)⟦X⟧) - 1 * 32) -
                ((16 * (5 * a + 5) + 12 : ℤ) : (ZMod 128)⟦X⟧) =
              ((128 : ℕ) : (ZMod 128)⟦X⟧) * (2 * (a : (ZMod 128)⟦X⟧) + 1) := by
            push_cast; ring
          rw [h128, C_natCast_128_eq_zero, zero_mul]
        · have hne : ((-1 : ZMod 128) = 1) = False := by decide
          simp only [hne, ↓reduceIte, map_neg, map_one, map_intCast]
          rw [← sub_eq_zero]
          have h128 :
              (21 * ((16 * a + 12 : ℤ) : (ZMod 128)⟦X⟧) - -1 * 32) -
                ((16 * (5 * a + 1) + 12 : ℤ) : (ZMod 128)⟦X⟧) =
              ((128 : ℕ) : (ZMod 128)⟦X⟧) * (2 * (a : (ZMod 128)⟦X⟧) + 2) := by
            push_cast; ring
          rw [h128, C_natCast_128_eq_zero, zero_mul]
      calc PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 18 *
              invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 +
            PowerSeries.C s * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 9 -
            21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) * fSeries 1 (ZMod 128) ^ 8 *
              fSeries 3 (ZMod 128) ^ 18 * invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 +
            64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9
          = (PowerSeries.C s * 32 + 64) * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 9 -
            (21 * PowerSeries.C ((16 * a + 12 : ℤ) : ZMod 128) - PowerSeries.C s * 32) *
              fSeries 1 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 18 *
              invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 := by ring
        _ = PowerSeries.C (-s) * 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 9 -
            PowerSeries.C ((16 * (if s = 1 then 5 * a + 5 else 5 * a + 1) + 12 : ℤ) : ZMod 128) *
              fSeries 1 (ZMod 128) ^ 8 * fSeries 3 (ZMod 128) ^ 18 *
              invFSeries 2 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 9 := by
            rw [hs_coeff, ha_coeff]

/-! ### Equation `\eqref{T1l0128}`: Vanishing of $T_1(l_{n, k}) \pmod{128}$ -/

/-- **Equation `\eqref{T1l0128}`**: for all $n \ge 0$ and $k \ge 0$,
$$T_1(l_{n, k}) \equiv 0 \pmod{128},$$
where $l_{n, k} = 18 \cdot 3^{2k+1} n + \frac{153 \cdot 3^{2k} - 1}{4}$. -/
theorem T1Count_lIndex_mod_128 (n k : ℕ) : T1Count (lIndex n k) ≡ 0 [ZMOD 128] := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact T1Count_lIndex_zero_mod_128 n
  · obtain ⟨s, a, hs, hdis⟩ := dissect_T1Series_zmod_128 k hk
    have hd31 :
        PowerSeries.dissect (3 ^ (2 * k + 1)) ((5 * 3 ^ (2 * k) - 1) / 4)
            (T1Series (ZMod 128)) =
          PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 8 * fSeries 2 (ZMod 128) *
              fSeries 3 (ZMod 128) ^ 6 * invFSeries 6 (ZMod 128) ^ 3 -
            32 * fSeries 1 (ZMod 128) ^ 17 * fSeries 3 (ZMod 128) ^ 11 *
              invFSeries 2 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 4 -
            32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 20 * fSeries 3 (ZMod 128) ^ 2 *
              fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128) ^ 11 := by
      have h := congrArg (PowerSeries.dissect 3 1) hdis
      rw [dissect_dissect] at h
      have hpow_eq : 3 ^ (2 * k) * 3 = 3 ^ (2 * k + 1) := by
        rw [pow_succ]
      have hoff_eq : 3 ^ (2 * k) * 1 + (3 ^ (2 * k) - 1) / 4 = (5 * 3 ^ (2 * k) - 1) / 4 := by
        refine Nat.mul_left_cancel (by decide : 0 < 4) ?_
        rw [Nat.mul_add, four_mul_pow_three_offset, four_mul_five_pow_three_offset]
        have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
        omega
      rw [hpow_eq, hoff_eq] at h
      rw [h]
      exact dissect_3_1_T1_rhs_zmod128 s a
    have hf1_8 : 32 * fSeries 1 (ZMod 128) ^ 8 = 32 * fSeries 2 (ZMod 128) ^ 4 := by
      simpa only [one_mul, Nat.reduceMul] using fSeries_pow_four_mul_zmod128 1 2
    have hf1_16 : 32 * fSeries 1 (ZMod 128) ^ 16 = 32 * fSeries 2 (ZMod 128) ^ 8 := by
      simpa only [one_mul, Nat.reduceMul] using fSeries_pow_four_mul_zmod128 1 4
    have hf1_20 : 32 * fSeries 1 (ZMod 128) ^ 20 = 32 * fSeries 2 (ZMod 128) ^ 10 := by
      simpa only [one_mul, Nat.reduceMul] using fSeries_pow_four_mul_zmod128 1 5
    have hf3_4 : 32 * fSeries 3 (ZMod 128) ^ 4 = 32 * fSeries 6 (ZMod 128) ^ 2 := by
      simpa only [Nat.reduceMul] using fSeries_pow_four_zmod128 3
    have hf3_12 : 32 * fSeries 3 (ZMod 128) ^ 12 = 32 * fSeries 6 (ZMod 128) ^ 6 := by
      simpa only [Nat.reduceMul] using fSeries_pow_four_mul_zmod128 3 3
    have ht1 :
        PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 8 * fSeries 2 (ZMod 128) *
            fSeries 3 (ZMod 128) ^ 6 * invFSeries 6 (ZMod 128) ^ 3 =
          32 * fSeries 3 (ZMod 128) ^ 2 *
            (PowerSeries.C s * fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128)) := by
      calc PowerSeries.C s * 32 * fSeries 1 (ZMod 128) ^ 8 * fSeries 2 (ZMod 128) *
              fSeries 3 (ZMod 128) ^ 6 * invFSeries 6 (ZMod 128) ^ 3
          = PowerSeries.C s * fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
              invFSeries 6 (ZMod 128) ^ 3 * (32 * fSeries 1 (ZMod 128) ^ 8) := by ring
        _ = PowerSeries.C s * fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
              invFSeries 6 (ZMod 128) ^ 3 * (32 * fSeries 2 (ZMod 128) ^ 4) := by rw [hf1_8]
        _ = PowerSeries.C s * fSeries 2 (ZMod 128) ^ 5 * fSeries 3 (ZMod 128) ^ 2 *
              invFSeries 6 (ZMod 128) ^ 3 * (32 * fSeries 3 (ZMod 128) ^ 4) := by ring
        _ = PowerSeries.C s * fSeries 2 (ZMod 128) ^ 5 * fSeries 3 (ZMod 128) ^ 2 *
              invFSeries 6 (ZMod 128) ^ 3 * (32 * fSeries 6 (ZMod 128) ^ 2) := by rw [hf3_4]
        _ = 32 * fSeries 3 (ZMod 128) ^ 2 *
              (PowerSeries.C s * fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128)) *
              (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 2 := by ring
        _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
    have ht2 :
        32 * fSeries 1 (ZMod 128) ^ 17 * fSeries 3 (ZMod 128) ^ 11 *
            invFSeries 2 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 4 =
          32 * fSeries 3 (ZMod 128) ^ 2 *
            ((fSeries 1 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 3) *
              fSeries 6 (ZMod 128) ^ 2) := by
      calc 32 * fSeries 1 (ZMod 128) ^ 17 * fSeries 3 (ZMod 128) ^ 11 *
              invFSeries 2 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 4
          = fSeries 1 (ZMod 128) * fSeries 3 (ZMod 128) ^ 11 *
              invFSeries 2 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 4 *
              (32 * fSeries 1 (ZMod 128) ^ 16) := by ring
        _ = fSeries 1 (ZMod 128) * fSeries 3 (ZMod 128) ^ 11 *
              invFSeries 2 (ZMod 128) ^ 8 * invFSeries 6 (ZMod 128) ^ 4 *
              (32 * fSeries 2 (ZMod 128) ^ 8) := by rw [hf1_16]
        _ = 32 * fSeries 1 (ZMod 128) * fSeries 3 (ZMod 128) ^ 11 *
              invFSeries 6 (ZMod 128) ^ 4 *
              (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) ^ 8 := by ring
        _ = 32 * fSeries 1 (ZMod 128) * fSeries 3 (ZMod 128) ^ 11 *
              invFSeries 6 (ZMod 128) ^ 4 *
              (fSeries 3 (ZMod 128) * invFSeries 3 (ZMod 128)) ^ 3 := by
            rw [fSeries_mul_invFSeries (k := 2), fSeries_mul_invFSeries (k := 3), one_pow, one_pow]
        _ = fSeries 1 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 4 *
              (32 * fSeries 3 (ZMod 128) ^ 12) := by ring
        _ = fSeries 1 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 3 *
              fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 4 *
              (32 * fSeries 6 (ZMod 128) ^ 6) := by rw [hf3_12]
        _ = 32 * fSeries 3 (ZMod 128) ^ 2 *
              ((fSeries 1 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 3) *
                fSeries 6 (ZMod 128) ^ 2) *
              (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 4 := by ring
        _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
    have ht3 :
        32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 20 * fSeries 3 (ZMod 128) ^ 2 *
            fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128) ^ 11 =
          32 * fSeries 3 (ZMod 128) ^ 2 *
            (PowerSeries.X * fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128)) := by
      calc 32 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 20 * fSeries 3 (ZMod 128) ^ 2 *
              fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128) ^ 11
          = PowerSeries.X * fSeries 3 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 5 *
              invFSeries 2 (ZMod 128) ^ 11 * (32 * fSeries 1 (ZMod 128) ^ 20) := by ring
        _ = PowerSeries.X * fSeries 3 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 5 *
              invFSeries 2 (ZMod 128) ^ 11 * (32 * fSeries 2 (ZMod 128) ^ 10) := by rw [hf1_20]
        _ = 32 * fSeries 3 (ZMod 128) ^ 2 *
              (PowerSeries.X * fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128)) *
              (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) ^ 10 := by ring
        _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
    have hf4_2 : 32 * fSeries 4 (ZMod 128) ^ 2 = 32 * fSeries 2 (ZMod 128) ^ 4 := by
      simpa only [Nat.reduceMul] using (fSeries_pow_four_zmod128 2).symm
    have hinv4_2 : 32 * invFSeries 4 (ZMod 128) ^ 2 = 32 * invFSeries 2 (ZMod 128) ^ 4 := by
      simpa only [Nat.reduceMul] using (invFSeries_pow_four_zmod128 2).symm
    have hf12_2 : 32 * fSeries 12 (ZMod 128) ^ 2 = 32 * fSeries 6 (ZMod 128) ^ 4 := by
      simpa only [Nat.reduceMul] using (fSeries_pow_four_zmod128 6).symm
    have hf12_6 : 32 * fSeries 12 (ZMod 128) ^ 6 = 32 * fSeries 6 (ZMod 128) ^ 12 := by
      simpa only [Nat.reduceMul] using (fSeries_pow_four_mul_zmod128 6 3).symm
    have hf1_i33 :
        32 * ((fSeries 1 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 3) * fSeries 6 (ZMod 128) ^ 2) =
          32 * (fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128)) -
            32 * (PowerSeries.X * fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128)) := by
      rw [fSeries_one_mul_invFSeries_three_cube (ZMod 128)]
      have hp1 :
          32 * (fSeries 2 (ZMod 128) * fSeries 4 (ZMod 128) ^ 2 *
              fSeries 12 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 7 *
              fSeries 6 (ZMod 128) ^ 2) =
            32 * (fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128)) := by
        calc 32 * (fSeries 2 (ZMod 128) * fSeries 4 (ZMod 128) ^ 2 *
                fSeries 12 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 7 *
                fSeries 6 (ZMod 128) ^ 2)
            = fSeries 2 (ZMod 128) * (32 * fSeries 4 (ZMod 128) ^ 2) *
                fSeries 12 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 5 *
                (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 2 := by ring
          _ = fSeries 2 (ZMod 128) * (32 * fSeries 2 (ZMod 128) ^ 4) *
                fSeries 12 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 5 * 1 := by
              rw [hf4_2, fSeries_mul_invFSeries, one_pow]
          _ = fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128) ^ 5 *
                (32 * fSeries 12 (ZMod 128) ^ 2) := by ring
          _ = fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128) ^ 5 *
                (32 * fSeries 6 (ZMod 128) ^ 4) := by rw [hf12_2]
          _ = 32 * (fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128)) *
                (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 4 := by ring
          _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
      have hp2 :
          32 * (PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * fSeries 12 (ZMod 128) ^ 6 *
              invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 9 *
              fSeries 6 (ZMod 128) ^ 2) =
            32 * (PowerSeries.X * fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128)) := by
        calc 32 * (PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * fSeries 12 (ZMod 128) ^ 6 *
                invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 9 *
                fSeries 6 (ZMod 128) ^ 2)
            = PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * (32 * fSeries 12 (ZMod 128) ^ 6) *
                invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 7 *
                (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 2 := by ring
          _ = PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * (32 * fSeries 6 (ZMod 128) ^ 12) *
                invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 7 * 1 := by
              rw [hf12_6, fSeries_mul_invFSeries, one_pow]
          _ = PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 5 *
                (32 * invFSeries 4 (ZMod 128) ^ 2) *
                (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 7 := by ring
          _ = PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 5 *
                (32 * invFSeries 2 (ZMod 128) ^ 4) * 1 := by
              rw [hinv4_2, fSeries_mul_invFSeries, one_pow]
          _ = 32 * (PowerSeries.X * fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128)) *
                (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) ^ 3 := by ring
          _ = _ := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
      calc 32 * ((fSeries 2 (ZMod 128) * fSeries 4 (ZMod 128) ^ 2 *
              fSeries 12 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 7 -
            PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * fSeries 12 (ZMod 128) ^ 6 *
              invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 9) *
            fSeries 6 (ZMod 128) ^ 2)
          = 32 * (fSeries 2 (ZMod 128) * fSeries 4 (ZMod 128) ^ 2 *
              fSeries 12 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 7 *
              fSeries 6 (ZMod 128) ^ 2) -
            32 * (PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * fSeries 12 (ZMod 128) ^ 6 *
              invFSeries 4 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128) ^ 9 *
              fSeries 6 (ZMod 128) ^ 2) := by ring
        _ = _ := by rw [hp1, hp2]
    have hd31_simp :
        PowerSeries.dissect (3 ^ (2 * k + 1)) ((5 * 3 ^ (2 * k) - 1) / 4)
            (T1Series (ZMod 128)) =
          (PowerSeries.C s - 1) * 32 * fSeries 3 (ZMod 128) ^ 2 *
            fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128) := by
      rw [hd31, ht1, ht2, ht3]
      calc 32 * fSeries 3 (ZMod 128) ^ 2 *
              (PowerSeries.C s * fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128)) -
            32 * fSeries 3 (ZMod 128) ^ 2 *
              ((fSeries 1 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 3) * fSeries 6 (ZMod 128) ^ 2) -
            32 * fSeries 3 (ZMod 128) ^ 2 *
              (PowerSeries.X * fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128))
          = fSeries 3 (ZMod 128) ^ 2 *
              (PowerSeries.C s * (32 * (fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128))) -
                32 * ((fSeries 1 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 3) *
                  fSeries 6 (ZMod 128) ^ 2) -
                32 * (PowerSeries.X * fSeries 6 (ZMod 128) ^ 5 * invFSeries 2 (ZMod 128))) := by
              ring
        _ = _ := by rw [hf1_i33]; ring
    have hcoeff0 :
        (PowerSeries.dissect (3 ^ (2 * k + 1)) ((5 * 3 ^ (2 * k) - 1) / 4)
          (T1Series (ZMod 128))).coeff (2 * n + 1) = 0 := by
      rw [hd31_simp]
      rcases hs with rfl | rfl
      · simp
      · have hf3_2 : 64 * fSeries 3 (ZMod 128) ^ 2 = 64 * fSeries 6 (ZMod 128) := by
          simpa only [Nat.reduceMul] using fSeries_sq_zmod128 3
        have heq64 :
            (PowerSeries.C (-1 : ZMod 128) - 1) * 32 * fSeries 3 (ZMod 128) ^ 2 *
              fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128) =
            -(PowerSeries.expand 2 (NeZero.ne 2) (64 * fSeries 1 (ZMod 128) ^ 5)) := by
          have h2_32 : (PowerSeries.C (-1 : ZMod 128) - 1) * 32 = -64 := by
            simp only [map_neg, map_one]; ring
          have hexp2 : PowerSeries.expand 2 (NeZero.ne 2) (64 * fSeries 1 (ZMod 128) ^ 5) =
              64 * fSeries 2 (ZMod 128) ^ 5 := by
            simp only [map_mul, map_pow, map_ofNat, expand_fSeries, Nat.reduceMul]
          rw [hexp2]
          calc (PowerSeries.C (-1 : ZMod 128) - 1) * 32 * fSeries 3 (ZMod 128) ^ 2 *
                  fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128)
              = -(fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128) *
                  (64 * fSeries 3 (ZMod 128) ^ 2)) := by rw [h2_32]; ring
            _ = -(fSeries 2 (ZMod 128) ^ 5 * invFSeries 6 (ZMod 128) *
                  (64 * fSeries 6 (ZMod 128))) := by rw [hf3_2]
            _ = -(64 * fSeries 2 (ZMod 128) ^ 5 *
                  (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128))) := by ring
            _ = _ := by rw [fSeries_mul_invFSeries, mul_one]
        rw [heq64, map_neg,
          PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega), neg_zero]
    rw [PowerSeries.coeff_dissect] at hcoeff0
    have hl_div : lIndex n k / 9 =
        3 ^ (2 * k + 1) * (2 * n + 1) + (5 * 3 ^ (2 * k) - 1) / 4 := by
      have hl_step := lIndex_eq_T1_step n k
      have hl_mod9 := lIndex_mod_nine n k
      have h9_eq :
          9 * (3 ^ (2 * k + 1) * (2 * n + 1) + (5 * 3 ^ (2 * k) - 1) / 4) + 2 =
            3 ^ (2 * k + 3) * (2 * n + 1) + (5 * 3 ^ (2 * k + 2) - 1) / 4 := by
        refine Nat.mul_left_cancel (by decide : 0 < 4) ?_
        have h4l :
            4 * (9 * (3 ^ (2 * k + 1) * (2 * n + 1) + (5 * 3 ^ (2 * k) - 1) / 4) + 2) =
              36 * 3 ^ (2 * k + 1) * (2 * n + 1) + 9 * (4 * ((5 * 3 ^ (2 * k) - 1) / 4)) + 8 := by
          ring
        have h4r :
            4 * (3 ^ (2 * k + 3) * (2 * n + 1) + (5 * 3 ^ (2 * k + 2) - 1) / 4) =
              4 * 3 ^ (2 * k + 3) * (2 * n + 1) + 4 * ((5 * 3 ^ (2 * (k + 1)) - 1) / 4) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring]; ring
        rw [h4l, h4r, four_mul_five_pow_three_offset k, four_mul_five_pow_three_offset (k + 1)]
        have hp2 : 3 ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
        have hp3 : 4 * 3 ^ (2 * k + 3) * (2 * n + 1) = 36 * 3 ^ (2 * k + 1) * (2 * n + 1) := by
          rw [show 2 * k + 3 = (2 * k + 1) + 2 by ring, pow_add]; ring
        have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
        rw [hp2, hp3]; omega
      omega
    have hm := congrArg (PowerSeries.coeff (lIndex n k / 9))
      (map_T1Series (Int.castRingHom (ZMod 128)))
    rw [PowerSeries.coeff_map, hl_div, hcoeff0] at hm
    have hl_mod9 := lIndex_mod_nine n k
    have hl_eq : lIndex n k = 9 * (lIndex n k / 9) + 2 := by omega
    have hcnt : T1Count (lIndex n k) = (T1Series ℤ).coeff (lIndex n k / 9) := by
      conv_lhs => rw [hl_eq]
      exact T1Count_nine_mul_add_two _
    have hcast : ((T1Count (lIndex n k) : ℤ) : ZMod 128) = ((0 : ℤ) : ZMod 128) := by
      rw [hcnt, hl_div]
      simpa only [Int.coe_castRingHom, eq_intCast, Int.cast_zero] using hm
    exact (ZMod.intCast_eq_intCast_iff _ 0 128).mp hcast

end Papers.arxiv_2508_03927
