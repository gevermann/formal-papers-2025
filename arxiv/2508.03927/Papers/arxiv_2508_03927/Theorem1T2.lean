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
# Inductive `T2` Dissections and Congruence $T_2(l_{n, k}) \equiv 0 \pmod{128}$

This module formalizes Claim 2.2 (`\ref{T2C}` / `\eqref{T2final}`) and the congruence
$T_2(l_{n, k}) \equiv 0 \pmod{128}$ (`\eqref{T2l0128}`) from Section 2 of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`), completing the
$T_2$ half of the proof of Theorem 1.1 modulo `128`.

## Main declarations

* `Papers.arxiv_2508_03927.dissect_T2Series_zmod_128`: Claim 2.2
  (`\ref{T2C}` / `\eqref{T2final}`), establishing by induction on $k \ge 0$ that
  $$\sum_{n \ge 0} T_2\!\left(2 \cdot 3^{2k+2} n + \frac{3^{2k+2} - 1}{4}\right) X^n
    \equiv \lambda \cdot 64 f_1^3 + 64 X f_3^3 f_6^3 \pmod{128}$$
  for some $\lambda \in \{0, 1\}$.
* `Papers.arxiv_2508_03927.T2Count_lIndex_mod_128`: congruence `\eqref{T2l0128}`, proving
  $T_2(l_{n, k}) \equiv 0 \pmod{128}$ for all $n, k \ge 0$ by extracting coefficients at
  exponents $3n + 2$ from `dissect_T2Series_zmod_128` and the 3-dissection of $f_1^3$.

## Method of proof

1. **Base case ($k = 0$)**: Starting from `T2Series_zmod_128` ($T_2 \equiv 64 X f_1^3 f_3^9
   \pmod{128}$), Frobenius mod `2` lifted by `64` gives $64 f_3^{10} = 64 f_6^5$ in
   `(ZMod 128)⟦X⟧`. Substituting the 2-dissection `fSeries_one_cube_mul_invFSeries_three` for
   $f_1^3 / f_3$, extracting even-power terms (`dissect 2 0`), and simplifying $64 f_1^2 / f_2 = 64$
   yields $64 X f_3^3 f_6^3$ ($\lambda = 0$).
2. **Inductive step ($k \to k + 1$)**: Substituting `fSeries_one_cube_dissect_three` into
   $\lambda \cdot 64 f_1^3 + 64 X f_3^3 f_6^3$ and extracting the $(3n + 1)$-dissection produces
   $\lambda \cdot 64 f_3^3 + 64 (f_1 f_2)^3$. Substituting `fSeries_one_mul_fSeries_two`
   ($f_1 f_2 = a - X b_0 - 2 X^2 c_0$), using the identity
   $64 (a - b - 2c)^3 = 64 (a^3 + a^2 b + a b^2 + b^3)$ in `(ZMod 128)⟦X⟧`, extracting the
   $(3n)$-dissection, and reducing $64 f_2^3 f_3^{12} / (f_1^3 f_6^6) = 64 f_1^3$ via Frobenius
   mod `2` toggles $\lambda \in \{0, 1\}$.
3. **Coefficient extraction**: Substituting `fSeries_one_cube_dissect_three` into
   `dissect_T2Series_zmod_128 k` shows every term on the right-hand side lies in
   $(\mathbb{Z}/128\mathbb{Z})\llbracket X^3\rrbracket +
   X\,(\mathbb{Z}/128\mathbb{Z})\llbracket X^3\rrbracket$,
   so its $(3n + 2)$-th coefficient vanishes, giving $T_2(l_{n, k}) \equiv 0 \pmod{128}$.

## Source correspondence

Corresponds to Section 2 (lines 385–442) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* Claim `\ref{T2C}` / `\eqref{T2final}` (lines 387–429):
  `Papers.arxiv_2508_03927.dissect_T2Series_zmod_128`.
* `\eqref{T2l0128}` (lines 433–441):
  `Papers.arxiv_2508_03927.T2Count_lIndex_mod_128`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries

/-! ### Auxiliary Dissection and Coefficient Extraction Helpers -/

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

private lemma dissect_three_zero_decomp {R : Type*} [CommRing R] (A B C : R⟦X⟧) :
    PowerSeries.dissect 3 0
        (PowerSeries.expand 3 (NeZero.ne 3) A +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) C) = A := by
  have hx1 : PowerSeries.dissect 3 0 (PowerSeries.X : R⟦X⟧) = 0 := by
    simpa only [pow_one] using dissect_X_pow_eq_zero (R := R) (k := 1) (m := 3) (r := 0)
      (by decide) (by decide)
  have hx2 : PowerSeries.dissect 3 0 (PowerSeries.X ^ 2 : R⟦X⟧) = 0 :=
    dissect_X_pow_eq_zero (k := 2) (m := 3) (r := 0) (by decide) (by decide)
  rw [PowerSeries.dissect_add, PowerSeries.dissect_add, PowerSeries.dissect_expand_zero,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1, zero_mul, add_zero,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2, zero_mul, add_zero]

private lemma dissect_three_one_decomp {R : Type*} [CommRing R] (A B C : R⟦X⟧) :
    PowerSeries.dissect 3 1
        (PowerSeries.expand 3 (NeZero.ne 3) A +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) C) = B := by
  have hx0 : PowerSeries.dissect 3 1 (1 : R⟦X⟧) = 0 := by
    simpa only [pow_zero] using dissect_X_pow_eq_zero (R := R) (k := 0) (m := 3) (r := 1)
      (by decide) (by decide)
  have hx2 : PowerSeries.dissect 3 1 (PowerSeries.X ^ 2 : R⟦X⟧) = 0 :=
    dissect_X_pow_eq_zero (k := 2) (m := 3) (r := 1) (by decide) (by decide)
  have hA : PowerSeries.dissect 3 1 (PowerSeries.expand 3 (NeZero.ne 3) A) = 0 := by
    rw [← one_mul (PowerSeries.expand 3 (NeZero.ne 3) A),
      PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx0, zero_mul]
  have hB : PowerSeries.dissect 3 1 (PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B) = B := by
    ext n
    rw [PowerSeries.coeff_dissect, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul]
  rw [PowerSeries.dissect_add, PowerSeries.dissect_add, hA, zero_add, hB,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2, zero_mul, add_zero]

private lemma coeff_three_mul_add_two_expand_add_X_mul_expand {R : Type*} [CommRing R]
    (A B : R⟦X⟧) (n : ℕ) :
    (PowerSeries.expand 3 (NeZero.ne 3) A +
      PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B).coeff (3 * n + 2) = 0 := by
  rw [map_add,
    PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) A (by omega), zero_add,
    show 3 * n + 2 = (3 * n + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) B (by omega)]

/-! ### Frobenius Lifts and Modular Polynomial Reductions in `(ZMod 128)⟦X⟧` -/

private lemma sixtyFour_mul_fSeries_three_pow_ten :
    (64 : (ZMod 128)⟦X⟧) * fSeries 3 (ZMod 128) ^ 10 = 64 * fSeries 6 (ZMod 128) ^ 5 := by
  have hpow : fSeries 3 (ZMod 2) ^ 2 = fSeries 6 (ZMod 2) ^ 1 :=
    fSeries_pow_zmod 2 Nat.prime_two 1 3 (le_refl 1)
  rw [pow_one] at hpow
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries 3 ℤ ^ 10) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries 6 ℤ ^ 5) := by
    simp only [map_pow, map_fSeries]
    calc fSeries 3 (ZMod 2) ^ 10
        = (fSeries 3 (ZMod 2) ^ 2) ^ 5 := by ring
      _ = fSeries 6 (ZMod 2) ^ 5 := by rw [hpow]
  have h128 := C_mul_map_eq_of_map_eq (k := 64) (m := 2) (M := 128) (by norm_num) h2
  simpa only [map_pow, map_fSeries, Nat.cast_ofNat, map_ofNat] using h128

private lemma sixtyFour_mul_fSeries_one_sq_mul_invFSeries_two :
    (64 : (ZMod 128)⟦X⟧) * fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128) = 64 := by
  have hpow : fSeries 1 (ZMod 2) ^ 2 = fSeries 2 (ZMod 2) ^ 1 :=
    fSeries_pow_zmod 2 Nat.prime_two 1 1 (le_refl 1)
  rw [pow_one] at hpow
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries 1 ℤ ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries 2 ℤ) := by
    simp only [map_pow, map_fSeries, hpow]
  have h128 := C_mul_map_eq_of_map_eq (k := 64) (m := 2) (M := 128) (by norm_num) h2
  simp only [map_pow, map_fSeries, Nat.cast_ofNat, map_ofNat] at h128
  calc (64 : (ZMod 128)⟦X⟧) * fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)
      = (64 * fSeries 2 (ZMod 128)) * invFSeries 2 (ZMod 128) := by rw [h128]
    _ = 64 * (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) := by ring
    _ = 64 := by rw [fSeries_mul_invFSeries, mul_one]

private lemma sixtyFour_mul_fSeries_two_cube_mul_fSeries_three_pow_twelve :
    (64 : (ZMod 128)⟦X⟧) * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 12 *
        invFSeries 1 (ZMod 128) ^ 3 * invFSeries 6 (ZMod 128) ^ 6 =
      64 * fSeries 1 (ZMod 128) ^ 3 := by
  have hp1 : fSeries 1 (ZMod 2) ^ 2 = fSeries 2 (ZMod 2) ^ 1 :=
    fSeries_pow_zmod 2 Nat.prime_two 1 1 (le_refl 1)
  have hp3 : fSeries 3 (ZMod 2) ^ 2 = fSeries 6 (ZMod 2) ^ 1 :=
    fSeries_pow_zmod 2 Nat.prime_two 1 3 (le_refl 1)
  rw [pow_one] at hp1 hp3
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries 2 ℤ ^ 3 * fSeries 3 ℤ ^ 12) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries 1 ℤ ^ 6 * fSeries 6 ℤ ^ 6) := by
    simp only [map_mul, map_pow, map_fSeries]
    calc fSeries 2 (ZMod 2) ^ 3 * fSeries 3 (ZMod 2) ^ 12
        = (fSeries 1 (ZMod 2) ^ 2) ^ 3 * (fSeries 3 (ZMod 2) ^ 2) ^ 6 := by rw [hp1]; ring
      _ = fSeries 1 (ZMod 2) ^ 6 * fSeries 6 (ZMod 2) ^ 6 := by rw [hp3]; ring
  have h128 := C_mul_map_eq_of_map_eq (k := 64) (m := 2) (M := 128) (by norm_num) h2
  simp only [map_mul, map_pow, map_fSeries, Nat.cast_ofNat, map_ofNat] at h128
  calc (64 : (ZMod 128)⟦X⟧) * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 12 *
          invFSeries 1 (ZMod 128) ^ 3 * invFSeries 6 (ZMod 128) ^ 6
      = (64 * (fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 12)) *
          invFSeries 1 (ZMod 128) ^ 3 * invFSeries 6 (ZMod 128) ^ 6 := by ring
    _ = (64 * (fSeries 1 (ZMod 128) ^ 6 * fSeries 6 (ZMod 128) ^ 6)) *
          invFSeries 1 (ZMod 128) ^ 3 * invFSeries 6 (ZMod 128) ^ 6 := by rw [h128]
    _ = 64 * fSeries 1 (ZMod 128) ^ 3 *
          (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 3 *
          (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 6 := by ring
    _ = 64 * fSeries 1 (ZMod 128) ^ 3 := by
        simp only [fSeries_mul_invFSeries, one_pow, mul_one]

private lemma sixtyFour_mul_sub_sub_two_cube_zmod128 (a b c : (ZMod 128)⟦X⟧) :
    64 * (a - b - 2 * c) ^ 3 = 64 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
  have h128 : ((128 : ℕ) : (ZMod 128)⟦X⟧) = 0 := by
    rw [← map_natCast (PowerSeries.C : ZMod 128 →+* (ZMod 128)⟦X⟧),
      ZMod.natCast_self 128, map_zero]
  have hdiff :
      64 * (a - b - 2 * c) ^ 3 - 64 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) =
        ((128 : ℕ) : (ZMod 128)⟦X⟧) *
          (-2 * a ^ 2 * b + a * b ^ 2 - b ^ 3 -
            3 * (a - b) ^ 2 * c + 6 * (a - b) * c ^ 2 - 4 * c ^ 3) := by
    push_cast
    ring
  rw [h128, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-! ### Base Case and Inductive Step Building Blocks for `T2Series (ZMod 128)` -/

private lemma dissect_two_zero_T2Series_zmod_128 :
    PowerSeries.dissect 2 0 (T2Series (ZMod 128)) =
      64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 := by
  have hrew : T2Series (ZMod 128) =
      PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2)
          (64 * fSeries 2 (ZMod 128) ^ 3 * invFSeries 6 (ZMod 128) * fSeries 3 (ZMod 128) ^ 5) +
        PowerSeries.expand 2 (NeZero.ne 2)
          (64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 2 *
            fSeries 6 (ZMod 128) ^ 3 * invFSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 3) := by
    have hsplit : T2Series (ZMod 128) =
        64 * PowerSeries.X * (fSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128)) *
          fSeries 6 (ZMod 128) ^ 5 := by
      calc T2Series (ZMod 128)
          = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 :=
            T2Series_zmod_128
        _ = (64 * fSeries 3 (ZMod 128) ^ 10) *
              PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128) := by
            calc 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9
                = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 *
                    (fSeries 3 (ZMod 128) * invFSeries 3 (ZMod 128)) := by
                  rw [fSeries_mul_invFSeries, mul_one]
              _ = _ := by ring
        _ = 64 * PowerSeries.X * (fSeries 1 (ZMod 128) ^ 3 * invFSeries 3 (ZMod 128)) *
              fSeries 6 (ZMod 128) ^ 5 := by
            rw [sixtyFour_mul_fSeries_three_pow_ten]; ring
    have hneg192 : (-192 : (ZMod 128)⟦X⟧) = 64 := by
      have h128 : ((128 : ℕ) : (ZMod 128)⟦X⟧) = 0 := by
        rw [← map_natCast (PowerSeries.C : ZMod 128 →+* (ZMod 128)⟦X⟧),
          ZMod.natCast_self 128, map_zero]
      have hdiff : (-192 : (ZMod 128)⟦X⟧) - 64 = ((128 : ℕ) : (ZMod 128)⟦X⟧) * (-2) := by
        push_cast; ring
      rw [h128, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    rw [hsplit, fSeries_one_cube_mul_invFSeries_three (ZMod 128)]
    simp only [map_mul, map_pow, map_ofNat, PowerSeries.expand_X, expand_fSeries,
      expand_invFSeries, Nat.reduceMul]
    calc 64 * PowerSeries.X *
            (fSeries 4 (ZMod 128) ^ 3 * invFSeries 12 (ZMod 128) -
              3 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 2 * fSeries 12 (ZMod 128) ^ 3 *
                invFSeries 4 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 2) *
            fSeries 6 (ZMod 128) ^ 5
        = PowerSeries.X *
              (64 * fSeries 4 (ZMod 128) ^ 3 * invFSeries 12 (ZMod 128) *
                fSeries 6 (ZMod 128) ^ 5) +
            (-192 : (ZMod 128)⟦X⟧) * PowerSeries.X ^ 2 * fSeries 2 (ZMod 128) ^ 2 *
              fSeries 12 (ZMod 128) ^ 3 * invFSeries 4 (ZMod 128) * fSeries 6 (ZMod 128) ^ 3 *
              (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 2 := by ring
      _ = PowerSeries.X *
              (64 * fSeries 4 (ZMod 128) ^ 3 * invFSeries 12 (ZMod 128) *
                fSeries 6 (ZMod 128) ^ 5) +
            64 * PowerSeries.X ^ 2 * fSeries 2 (ZMod 128) ^ 2 *
              fSeries 12 (ZMod 128) ^ 3 * invFSeries 4 (ZMod 128) * fSeries 6 (ZMod 128) ^ 3 := by
          rw [hneg192, fSeries_mul_invFSeries, one_pow, mul_one]
  have hx : PowerSeries.dissect 2 0 (PowerSeries.X : (ZMod 128)⟦X⟧) = 0 := by
    simpa only [pow_one] using dissect_X_pow_eq_zero (R := ZMod 128) (k := 1) (m := 2) (r := 0)
      (by decide) (by decide)
  rw [hrew, PowerSeries.dissect_add, PowerSeries.dissect_mul_expand (NeZero.ne 2) (by decide),
    hx, zero_mul, zero_add, PowerSeries.dissect_expand_zero]
  calc 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 2 *
          fSeries 6 (ZMod 128) ^ 3 * invFSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 3
      = (64 * fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) *
          PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 := by ring
    _ = 64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 := by
        rw [sixtyFour_mul_fSeries_one_sq_mul_invFSeries_two]

private lemma expand_three_C_zmod128 (c : ZMod 128) :
    PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp [PowerSeries.coeff_expand, PowerSeries.coeff_C]
  omega

private lemma dissect_three_one_step_rhs {lam : ZMod 128} (hlam : lam = 0 ∨ lam = 1) :
    PowerSeries.dissect 3 1
        (PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 +
          64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3) =
      PowerSeries.C lam * 64 * fSeries 3 (ZMod 128) ^ 3 +
        64 * (fSeries 1 (ZMod 128) * fSeries 2 (ZMod 128)) ^ 3 := by
  let A : (ZMod 128)⟦X⟧ :=
    PowerSeries.C lam * 64 *
      (fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
        invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3 +
        4 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
          invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3)
  let B : (ZMod 128)⟦X⟧ :=
    PowerSeries.C lam * 64 * (-3 * fSeries 3 (ZMod 128) ^ 3) +
      64 * fSeries 1 (ZMod 128) ^ 3 * fSeries 2 (ZMod 128) ^ 3
  have hexp :
      PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 +
          64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 =
        PowerSeries.expand 3 (NeZero.ne 3) A +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) 0 := by
    rw [fSeries_one_cube_dissect_three (ZMod 128)]
    dsimp [A, B]
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero,
      expand_three_C_zmod128, PowerSeries.expand_X, expand_fSeries, expand_invFSeries,
      Nat.reduceMul]
    ring
  rw [hexp, dissect_three_one_decomp]
  dsimp [B]
  have hneg3 : PowerSeries.C lam * 64 * (-3 : (ZMod 128)⟦X⟧) = PowerSeries.C lam * 64 := by
    rcases hlam with rfl | rfl
    · simp
    · rw [map_one]
      have h128 : ((128 : ℕ) : (ZMod 128)⟦X⟧) = 0 := by
        rw [← map_natCast (PowerSeries.C : ZMod 128 →+* (ZMod 128)⟦X⟧),
          ZMod.natCast_self 128, map_zero]
      have hdiff : (1 : (ZMod 128)⟦X⟧) * 64 * (-3 : (ZMod 128)⟦X⟧) -
            (1 : (ZMod 128)⟦X⟧) * 64 =
          ((128 : ℕ) : (ZMod 128)⟦X⟧) * (-2) := by
        push_cast; ring
      rw [h128, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
  calc PowerSeries.C lam * 64 * (-3 * fSeries 3 (ZMod 128) ^ 3) +
          64 * fSeries 1 (ZMod 128) ^ 3 * fSeries 2 (ZMod 128) ^ 3
      = (PowerSeries.C lam * 64 * (-3 : (ZMod 128)⟦X⟧)) * fSeries 3 (ZMod 128) ^ 3 +
          64 * (fSeries 1 (ZMod 128) * fSeries 2 (ZMod 128)) ^ 3 := by ring
    _ = PowerSeries.C lam * 64 * fSeries 3 (ZMod 128) ^ 3 +
          64 * (fSeries 1 (ZMod 128) * fSeries 2 (ZMod 128)) ^ 3 := by rw [hneg3]

private lemma dissect_three_zero_step_rhs {lam : ZMod 128} (hlam : lam = 0 ∨ lam = 1) :
    PowerSeries.dissect 3 0
        (PowerSeries.C lam * 64 * fSeries 3 (ZMod 128) ^ 3 +
          64 * (fSeries 1 (ZMod 128) * fSeries 2 (ZMod 128)) ^ 3) =
      PowerSeries.C (if lam = 0 then (1 : ZMod 128) else 0) * 64 * fSeries 1 (ZMod 128) ^ 3 +
        64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 := by
  let a₀ : (ZMod 128)⟦X⟧ :=
    fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 4 *
      invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 2
  let b₀ : (ZMod 128)⟦X⟧ := fSeries 3 (ZMod 128) * fSeries 6 (ZMod 128)
  let c₀ : (ZMod 128)⟦X⟧ :=
    fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 4 *
      invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128) ^ 2
  have hexp :
      PowerSeries.C lam * 64 * fSeries 3 (ZMod 128) ^ 3 +
          64 * (fSeries 1 (ZMod 128) * fSeries 2 (ZMod 128)) ^ 3 =
        PowerSeries.expand 3 (NeZero.ne 3)
            (PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 +
              64 * (a₀ ^ 3 + PowerSeries.X * b₀ ^ 3)) +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (64 * (a₀ ^ 2 * b₀)) +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (64 * (a₀ * b₀ ^ 2)) := by
    rw [fSeries_one_mul_fSeries_two (ZMod 128)]
    have hprod :
        fSeries 6 (ZMod 128) * fSeries 9 (ZMod 128) ^ 4 *
            invFSeries 3 (ZMod 128) * invFSeries 18 (ZMod 128) ^ 2 -
          PowerSeries.X * fSeries 9 (ZMod 128) * fSeries 18 (ZMod 128) -
          2 * PowerSeries.X ^ 2 * fSeries 3 (ZMod 128) * fSeries 18 (ZMod 128) ^ 4 *
            invFSeries 6 (ZMod 128) * invFSeries 9 (ZMod 128) ^ 2 =
          PowerSeries.expand 3 (NeZero.ne 3) a₀ -
            PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) b₀ -
            2 * (PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) c₀) := by
      dsimp [a₀, b₀, c₀]
      simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
      ring
    rw [hprod, sixtyFour_mul_sub_sub_two_cube_zmod128]
    have hf3 : PowerSeries.C lam * 64 * fSeries 3 (ZMod 128) ^ 3 =
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3) := by
      simp only [map_mul, map_pow, map_ofNat, expand_three_C_zmod128, expand_fSeries, Nat.reduceMul]
    rw [hf3]
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]
    ring
  rw [hexp, dissect_three_zero_decomp]
  have ha0 : 64 * a₀ ^ 3 = 64 * fSeries 1 (ZMod 128) ^ 3 := by
    calc 64 * a₀ ^ 3
        = 64 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 12 *
            invFSeries 1 (ZMod 128) ^ 3 * invFSeries 6 (ZMod 128) ^ 6 := by dsimp [a₀]; ring
      _ = 64 * fSeries 1 (ZMod 128) ^ 3 :=
          sixtyFour_mul_fSeries_two_cube_mul_fSeries_three_pow_twelve
  have hlam' : PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 +
        64 * fSeries 1 (ZMod 128) ^ 3 =
      PowerSeries.C (if lam = 0 then (1 : ZMod 128) else 0) * 64 * fSeries 1 (ZMod 128) ^ 3 := by
    rcases hlam with rfl | rfl
    · simp
    · split_ifs with h
      · exact absurd h (by decide)
      · rw [map_one, map_zero, zero_mul, zero_mul]
        have h128 : ((128 : ℕ) : (ZMod 128)⟦X⟧) = 0 := by
          rw [← map_natCast (PowerSeries.C : ZMod 128 →+* (ZMod 128)⟦X⟧),
            ZMod.natCast_self 128, map_zero]
        have hdiff : (1 : (ZMod 128)⟦X⟧) * 64 * fSeries 1 (ZMod 128) ^ 3 +
              64 * fSeries 1 (ZMod 128) ^ 3 =
            ((128 : ℕ) : (ZMod 128)⟦X⟧) * fSeries 1 (ZMod 128) ^ 3 := by
          push_cast; ring
        rwa [h128, zero_mul] at hdiff
  calc PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 +
          64 * (a₀ ^ 3 + PowerSeries.X * b₀ ^ 3)
      = (PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 + 64 * a₀ ^ 3) +
          64 * (PowerSeries.X * b₀ ^ 3) := by ring
    _ = PowerSeries.C (if lam = 0 then (1 : ZMod 128) else 0) * 64 * fSeries 1 (ZMod 128) ^ 3 +
          64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 := by
        rw [ha0, hlam']; dsimp [b₀]; ring

private lemma dissect_step_offset (k : ℕ) :
    2 * 3 ^ (2 * k) * 1 + (3 ^ (2 * k) - 1) / 4 = (3 ^ (2 * (k + 1)) - 1) / 4 := by
  refine Nat.mul_left_cancel (by decide : 0 < 4) ?_
  rw [Nat.mul_add, four_mul_pow_three_offset k, four_mul_pow_three_offset (k + 1)]
  have hpow : 3 ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by rw [Nat.mul_add, pow_add]; ring
  have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  rw [hpow]
  omega

private lemma lIndex_eq_nine_mul_T2_dissect_index_add_two (n k : ℕ) :
    lIndex n k = 9 * (2 * 3 ^ (2 * k) * (3 * n + 2) + (3 ^ (2 * k) - 1) / 4) + 2 := by
  rw [lIndex_eq_T2_step]
  refine Nat.mul_left_cancel (by decide : 0 < 4) ?_
  have h4_k1 := four_mul_pow_three_offset (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h4_k1
  have hlhs : 4 * (2 * 3 ^ (2 * k + 2) * (3 * n + 2) + (3 ^ (2 * k + 2) - 1) / 4) =
      8 * 3 ^ (2 * k + 2) * (3 * n + 2) + 4 * ((3 ^ (2 * k + 2) - 1) / 4) := by ring
  have hrhs : 4 * (9 * (2 * 3 ^ (2 * k) * (3 * n + 2) + (3 ^ (2 * k) - 1) / 4) + 2) =
      72 * 3 ^ (2 * k) * (3 * n + 2) + 9 * (4 * ((3 ^ (2 * k) - 1) / 4)) + 8 := by ring
  rw [hlhs, hrhs, h4_k1, four_mul_pow_three_offset k]
  have hpow : 3 ^ (2 * k + 2) = 9 * 3 ^ (2 * k) := by rw [pow_add]; ring
  have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  rw [hpow]
  have hmul : 8 * (9 * 3 ^ (2 * k)) * (3 * n + 2) = 72 * 3 ^ (2 * k) * (3 * n + 2) := by ring
  rw [hmul]
  omega

/-! ### Claim 2.2 (`\ref{T2C}` / `\eqref{T2final}`) and Congruence `\eqref{T2l0128}` -/

/-- **Claim 2.2** (`\ref{T2C}` / `\eqref{T2final}`): for every $k \ge 0$, there exists
$\lambda \in \{0, 1\} \subset \mathbb{Z}/128\mathbb{Z}$ such that
$$\sum_{n=0}^{\infty} T_2\!\left(2 \cdot 3^{2k+2} n + \frac{3^{2k+2} - 1}{4}\right) X^n
  \equiv \lambda \cdot 64 f_1^3 + 64 X f_3^3 f_6^3 \pmod{128}.$$ -/
theorem dissect_T2Series_zmod_128 (k : ℕ) :
    ∃ lam : ZMod 128, (lam = 0 ∨ lam = 1) ∧
      PowerSeries.dissect (2 * 3 ^ (2 * k)) ((3 ^ (2 * k) - 1) / 4) (T2Series (ZMod 128)) =
        PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 +
          64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 := by
  induction k with
  | zero =>
    refine ⟨0, Or.inl rfl, ?_⟩
    simpa only [mul_zero, pow_zero, mul_one, Nat.sub_self, Nat.zero_div, map_zero,
      zero_mul, zero_add] using dissect_two_zero_T2Series_zmod_128
  | succ k ih =>
    obtain ⟨lam, hlam, hdis⟩ := ih
    refine ⟨if lam = 0 then 1 else 0, by rcases hlam with rfl | rfl <;> simp, ?_⟩
    have hstep1 := congrArg (PowerSeries.dissect 3 1) hdis
    rw [dissect_dissect, dissect_step_offset k, dissect_three_one_step_rhs hlam] at hstep1
    have hstep2 := congrArg (PowerSeries.dissect 3 0) hstep1
    rw [dissect_dissect, mul_zero, zero_add, dissect_three_zero_step_rhs hlam] at hstep2
    have hm : 2 * 3 ^ (2 * k) * 3 * 3 = 2 * 3 ^ (2 * (k + 1)) := by
      rw [Nat.mul_add, pow_add]; ring
    rwa [hm] at hstep2

/-- **Congruence `\eqref{T2l0128}`**: for all $n, k \ge 0$,
$$T_2(l_{n, k}) \equiv 0 \pmod{128}.$$ -/
theorem T2Count_lIndex_mod_128 (n k : ℕ) : T2Count (lIndex n k) ≡ 0 [ZMOD 128] := by
  obtain ⟨lam, _, hdis⟩ := dissect_T2Series_zmod_128 k
  let A : (ZMod 128)⟦X⟧ :=
    PowerSeries.C lam * 64 *
      (fSeries 2 (ZMod 128) * fSeries 3 (ZMod 128) ^ 6 *
        invFSeries 1 (ZMod 128) * invFSeries 6 (ZMod 128) ^ 3 +
        4 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 2 * fSeries 6 (ZMod 128) ^ 6 *
          invFSeries 2 (ZMod 128) ^ 2 * invFSeries 3 (ZMod 128) ^ 3)
  let B : (ZMod 128)⟦X⟧ :=
    PowerSeries.C lam * 64 * (-3 * fSeries 3 (ZMod 128) ^ 3) +
      64 * fSeries 1 (ZMod 128) ^ 3 * fSeries 2 (ZMod 128) ^ 3
  have hrhs :
      PowerSeries.C lam * 64 * fSeries 1 (ZMod 128) ^ 3 +
          64 * PowerSeries.X * fSeries 3 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 =
        PowerSeries.expand 3 (NeZero.ne 3) A +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B := by
    rw [fSeries_one_cube_dissect_three (ZMod 128)]
    dsimp [A, B]
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat,
      expand_three_C_zmod128, PowerSeries.expand_X, expand_fSeries, expand_invFSeries,
      Nat.reduceMul]
    ring
  rw [hrhs] at hdis
  have hcoeff := congrArg (PowerSeries.coeff (3 * n + 2)) hdis
  rw [PowerSeries.coeff_dissect, coeff_three_mul_add_two_expand_add_X_mul_expand] at hcoeff
  set idx := 2 * 3 ^ (2 * k) * (3 * n + 2) + (3 ^ (2 * k) - 1) / 4
  have hm := congrArg (PowerSeries.coeff idx) (map_T2Series (Int.castRingHom (ZMod 128)))
  rw [PowerSeries.coeff_map] at hm
  rw [← hm, ← T2Count_nine_mul_add_two idx, ← lIndex_eq_nine_mul_T2_dissect_index_add_two] at hcoeff
  have hcast : (T2Count (lIndex n k) : ZMod 128) = ((0 : ℤ) : ZMod 128) := by
    simpa only [eq_intCast, Int.cast_zero] using hcoeff
  exact (ZMod.intCast_eq_intCast_iff (T2Count (lIndex n k)) 0 128).mp hcast

end Papers.arxiv_2508_03927
