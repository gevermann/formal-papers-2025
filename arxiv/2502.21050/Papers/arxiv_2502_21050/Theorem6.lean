module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Yingrui Zhang, "Hankel
   determinants for convolution powers of Motzkin numbers", arXiv:2502.21050,
   https://arxiv.org/abs/2502.21050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21050.Theorem6SegA
public import Papers.arxiv_2502_21050.Theorem6SegB
public import Papers.arxiv_2502_21050.Theorem6SegC

/-!
# Theorem 6 ($r = 7$)

This module combines the three Sulanke–Xin segments (`Theorem6SegA`, `Theorem6SegB`,
`Theorem6SegC`) to prove **Theorem 6** (`\label{example-F7}`, `main.tex:259-315`) of Wang and
Zhang, *Hankel determinants for convolution powers of Motzkin numbers* (`arXiv:2502.21050v1`).

## Errata note (Theorem 6, `main.tex:296`)

In the compiled theorem statement (`main.tex:296`), the authors wrote
`H_{21n+13}(F(x,7)) = H_{21n+16}(F(x,7)) = (-1)^{n+1} 537824 (n+1)^5`, whereas the true signs
are opposite:
$$H_{21n+13}(F(x, 7)) = (-1)^n \cdot 537824 (n + 1)^5, \qquad
  H_{21n+16}(F(x, 7)) = (-1)^{n+1} \cdot 537824 (n + 1)^5.$$
All other twenty residue classes modulo $21$ match `main.tex:260-314` verbatim. We prove the
sharp repaired Theorem 6 over $\mathbb{Q}$ (`theorem6_rat`) and denominator-cleared over every
commutative ring $R$ (`theorem6`), together with a disproof (`not_theorem6_literal_compiled`) of
the literal line-296 sign typo.
-/

namespace Papers.arxiv_2502_21050

open PowerSeries

public section

/-- Full one-period Hankel shift for $r = 7$: for all $k, m \in \mathbb{N}$,
$H_{m+21}(F_1^{(k+1)}) = -H_m(F_1^{(k+2)})$. -/
theorem sec2_F7_recursion (k m : ℕ) :
    hankelDet (m + 21) (sec2_F7_F1 ((k : ℚ) + 1)) =
      -hankelDet m (sec2_F7_F1 (((k + 1 : ℕ) : ℚ) + 1)) := by
  have hp : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hA := sec2_F7_segA_hankel k rfl (m + 14)
  have hB := sec2_F7_segB_hankel k rfl (m + 6)
  have hC := sec2_F7_segC_hankel k rfl m
  have hidx1 : m + 21 = m + 14 + 7 := by omega
  have hidx2 : m + 14 = m + 6 + 8 := by omega
  rw [hidx1, hA, hidx2, hB, hC]
  have hcast : ((k : ℚ) + 1) + 1 = ((k + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
  rw [hcast]
  field_simp [hp]

/-- Iterated Hankel shift for $r = 7$: for all $n, m \in \mathbb{N}$,
$H_{21n + m + 1}(F(x, 7)) = (-1)^n H_m(F_1^{(n+1)})$. -/
theorem sec2_F7_shift (n : ℕ) : ∀ m : ℕ,
    hankelDet (21 * n + m + 1) (motzkinPowSeries ℚ 7) =
      (-1 : ℚ) ^ n * hankelDet m (sec2_F7_F1 ((n : ℚ) + 1)) := by
  induction n with
  | zero =>
    intro m
    simp only [Nat.mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero]
    exact sec2_F7_eq_G0 m
  | succ k ih =>
    intro m
    have hidx : 21 * (k + 1) + m + 1 = 21 * k + (m + 21) + 1 := by omega
    rw [hidx, ih (m + 21), sec2_F7_recursion k m, pow_succ]
    ring

/-- **Theorem 6** (`\label{example-F7}`, `main.tex:259-315`) over $\mathbb{Q}$, with the sharp
repaired sign $H_{21n+13}(F(x, 7)) = (-1)^n \cdot 537824 (n+1)^5$ and
$H_{21n+16}(F(x, 7)) = (-1)^{n+1} \cdot 537824 (n+1)^5$. -/
theorem theorem6_rat (n : ℕ) :
    let q : ℚ := (n : ℚ)
    let F := motzkinPowSeries ℚ 7
    hankelDet (21 * n) F = (-1 : ℚ) ^ n ∧
    hankelDet (21 * n + 1) F = (-1 : ℚ) ^ n ∧
    hankelDet (21 * n + 2) F = (-1 : ℚ) ^ (n + 1) * (7 / 30) * (2 * q + 1) *
      (374556 * q ^ 4 + 385532 * q ^ 3 + 127449 * q ^ 2 + 13363 * q + 60) ∧
    hankelDet (21 * n + 3) F = (-1 : ℚ) ^ n * (49 / 180) *
      (29647548 * q ^ 6 + 54252996 * q ^ 5 + 27993259 * q ^ 4 + 2344748 * q ^ 3 -
        1393217 * q ^ 2 - 227934 * q - 1080) * (2 * q + 1) ^ 2 ∧
    hankelDet (21 * n + 4) F = (-1 : ℚ) ^ (n + 1) * (343 / 180) * (2 * q + 1) ^ 3 *
      (4235364 * q ^ 6 + 12706092 * q ^ 5 + 12161065 * q ^ 4 + 3145310 * q ^ 3 -
        906059 * q ^ 2 - 361032 * q + 3420) ∧
    hankelDet (21 * n + 5) F = (-1 : ℚ) ^ (n + 1) * (49 / 180) *
      (29647548 * q ^ 6 + 123632292 * q ^ 5 + 201441499 * q ^ 4 + 160049288 * q ^ 3 +
        61715353 * q ^ 2 + 9000600 * q - 123300) * (2 * q + 1) ^ 2 ∧
    hankelDet (21 * n + 6) F = (-1 : ℚ) ^ (n + 1) * (7 / 30) *
      (374556 * q ^ 4 + 1112692 * q ^ 3 + 1218189 * q ^ 2 + 583163 * q + 103170) *
      (2 * q + 1) ∧
    hankelDet (21 * n + 7) F = (-1 : ℚ) ^ (n + 1) ∧
    hankelDet (21 * n + 8) F = (-1 : ℚ) ^ (n + 1) ∧
    hankelDet (21 * n + 9) F = (-1 : ℚ) ^ n * (7 / 30) * (q + 1) *
      (749112 * q ^ 4 + 1850828 * q ^ 3 + 1698242 * q ^ 2 + 686273 * q + 103230) ∧
    hankelDet (21 * n + 10) F = (-1 : ℚ) ^ (n + 1) * (49 / 180) * (q + 1) ^ 2 *
      (118590192 * q ^ 6 + 375938976 * q ^ 5 + 459474568 * q ^ 4 + 261223312 * q ^ 3 +
        59779951 * q ^ 2 - 1682814 * q - 1959840) ∧
    hankelDet (21 * n + 11) F = (-1 : ℚ) ^ n * (343 / 90) * (q + 1) ^ 3 *
      (16941456 * q ^ 6 + 84707280 * q ^ 5 + 148881208 * q ^ 4 + 115228792 * q ^ 3 +
        34672057 * q ^ 2 - 1047963 * q - 1697400) ∧
    hankelDet (21 * n + 12) F = (-1 : ℚ) ^ n * (2401 / 15) * (q + 1) ^ 4 *
      (115248 * q ^ 4 + 460992 * q ^ 3 + 587608 * q ^ 2 + 288512 * q + 43695) ∧
    hankelDet (21 * n + 13) F = (-1 : ℚ) ^ n * 537824 * (q + 1) ^ 5 ∧
    hankelDet (21 * n + 14) F = 0 ∧
    hankelDet (21 * n + 15) F = 0 ∧
    hankelDet (21 * n + 16) F = (-1 : ℚ) ^ (n + 1) * 537824 * (q + 1) ^ 5 ∧
    hankelDet (21 * n + 17) F = (-1 : ℚ) ^ n * (2401 / 15) * (q + 1) ^ 4 *
      (115248 * q ^ 4 + 460992 * q ^ 3 + 587608 * q ^ 2 + 217952 * q - 26865) ∧
    hankelDet (21 * n + 18) F = (-1 : ℚ) ^ (n + 1) * (343 / 90) * (q + 1) ^ 3 *
      (16941456 * q ^ 6 + 118590192 * q ^ 5 + 318295768 * q ^ 4 + 398162632 * q ^ 3 +
        205815337 * q ^ 2 - 2633505 * q - 27024030) ∧
    hankelDet (21 * n + 19) F = (-1 : ℚ) ^ (n + 1) * (49 / 180) * (q + 1) ^ 2 *
      (118590192 * q ^ 6 + 1047143328 * q ^ 5 + 3815496328 * q ^ 4 + 7351444912 * q ^ 3 +
        7906357711 * q ^ 2 + 4503507834 * q + 1062057240) ∧
    hankelDet (21 * n + 20) F = (-1 : ℚ) ^ (n + 1) * (7 / 30) * (q + 1) *
      (749112 * q ^ 4 + 4142068 * q ^ 3 + 8571962 * q ^ 2 + 7868343 * q + 2702820) := by
  dsimp only
  set p : ℚ := (n : ℚ) + 1
  have hp0 : p ≠ 0 := by positivity
  obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩ := sec2_F7_segA_initial n (p := p) rfl
  obtain ⟨hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := sec2_F7_segB_initial n (p := p) rfl
  obtain ⟨hC0, hC1, hC2, hC3, hC4, hC5⟩ := sec2_F7_segC_initial n (p := p) rfl
  have hshiftA : ∀ j, hankelDet (21 * n + (j + 7) + 1) (motzkinPowSeries ℚ 7) =
      (-1 : ℚ) ^ (n + 1) * hankelDet j (sec2_F7_F8 p) := by
    intro j
    rw [sec2_F7_shift n (j + 7), sec2_F7_segA_hankel n (p := p) rfl j, pow_succ]
    ring
  have hshiftB : ∀ j, hankelDet (21 * n + (j + 15) + 1) (motzkinPowSeries ℚ 7) =
      (-1 : ℚ) ^ (n + 1) * (537824 * p ^ 5) * hankelDet j (sec2_F7_F14 p) := by
    intro j
    have h1 := hshiftA (j + 8)
    rw [show j + 8 + 7 = j + 15 by omega] at h1
    rw [h1, sec2_F7_segB_hankel n (p := p) rfl j]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases n with
    | zero => simp [hankelDet_zero]
    | succ m =>
      have hidx : 21 * (m + 1) = 21 * m + 20 + 1 := by omega
      have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hA_m := sec2_F7_segA_hankel m rfl 13
      have hB_m := sec2_F7_segB_hankel m rfl 5
      have hC_m := (sec2_F7_segC_initial m rfl).2.2.2.2.2
      rw [hidx, sec2_F7_shift m 20, show (20 : ℕ) = 13 + 7 from rfl, hA_m,
        show (13 : ℕ) = 5 + 8 from rfl, hB_m, hC_m, pow_succ]
      field_simp [hm0]
      ring
  · rw [show 21 * n + 1 = 21 * n + 0 + 1 by omega, sec2_F7_shift n 0, hA0, mul_one]
  · rw [show 21 * n + 2 = 21 * n + 1 + 1 by omega, sec2_F7_shift n 1, hA1, F7_A1_def, pow_succ]
    ring
  · rw [show 21 * n + 3 = 21 * n + 2 + 1 by omega, sec2_F7_shift n 2, hA2, F7_A2_def]
    ring
  · rw [show 21 * n + 4 = 21 * n + 3 + 1 by omega, sec2_F7_shift n 3, hA3, F7_A3_def, pow_succ]
    ring
  · rw [show 21 * n + 5 = 21 * n + 4 + 1 by omega, sec2_F7_shift n 4, hA4, F7_A4_def, pow_succ]
    ring
  · rw [show 21 * n + 6 = 21 * n + 5 + 1 by omega, sec2_F7_shift n 5, hA5, F7_A5_def, pow_succ]
    ring
  · rw [show 21 * n + 7 = 21 * n + 6 + 1 by omega, sec2_F7_shift n 6, hA6, pow_succ]
  · rw [show 21 * n + 8 = 21 * n + (0 + 7) + 1 by omega, hshiftA 0, hB0, mul_one]
  · rw [show 21 * n + 9 = 21 * n + (1 + 7) + 1 by omega, hshiftA 1, hB1, F7_B1_def, pow_succ]
    ring
  · rw [show 21 * n + 10 = 21 * n + (2 + 7) + 1 by omega, hshiftA 2, hB2, F7_B2_def]
    ring
  · rw [show 21 * n + 11 = 21 * n + (3 + 7) + 1 by omega, hshiftA 3, hB3, F7_B3_def, pow_succ]
    ring
  · rw [show 21 * n + 12 = 21 * n + (4 + 7) + 1 by omega, hshiftA 4, hB4, F7_B4_def, pow_succ]
    ring
  · rw [show 21 * n + 13 = 21 * n + (5 + 7) + 1 by omega, hshiftA 5, hB5, pow_succ]
    ring
  · rw [show 21 * n + 14 = 21 * n + (6 + 7) + 1 by omega, hshiftA 6, hB6, mul_zero]
  · rw [show 21 * n + 15 = 21 * n + (7 + 7) + 1 by omega, hshiftA 7, hB7, mul_zero]
  · rw [show 21 * n + 16 = 21 * n + (0 + 15) + 1 by omega, hshiftB 0, hC0]
    ring
  · rw [show 21 * n + 17 = 21 * n + (1 + 15) + 1 by omega, hshiftB 1, hC1, F7_C4_def, pow_succ]
    field_simp [hp0]; ring
  · rw [show 21 * n + 18 = 21 * n + (2 + 15) + 1 by omega, hshiftB 2, hC2, F7_C3_def]
    field_simp [hp0]; ring
  · rw [show 21 * n + 19 = 21 * n + (3 + 15) + 1 by omega, hshiftB 3, hC3, F7_C2_def]
    field_simp [hp0]; ring
  · rw [show 21 * n + 20 = 21 * n + (4 + 15) + 1 by omega, hshiftB 4, hC4, F7_C1_def]
    field_simp [hp0]; ring

private lemma cast_ring_of_rat_scaled {R : Type*} [CommRing R] (c : ℕ) [c.AtLeastTwo]
    (m : ℕ) (v : ℤ)
    (h : (OfNat.ofNat c : ℚ) * hankelDet m (motzkinPowSeries ℚ 7) = (v : ℚ)) :
    (OfNat.ofNat c : R) * hankelDet m (motzkinPowSeries R 7) = (v : R) := by
  have hcQ : (OfNat.ofNat c : ℚ) = (c : ℚ) := (Nat.cast_ofNat (R := ℚ) (n := c)).symm
  have hcR : (OfNat.ofNat c : R) = (c : R) := (Nat.cast_ofNat (R := R) (n := c)).symm
  have hZ : (c : ℤ) * hankelDet m (motzkinPowSeries ℤ 7) = v := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 7 m
    push_cast
    change (c : ℚ) * (Int.castRingHom ℚ) (hankelDet m (motzkinPowSeries ℤ 7)) = (v : ℚ)
    rw [hmap, ← hcQ, h]
  have hR := congrArg (Int.castRingHom R) hZ
  have hmapR := map_hankelDet_motzkinPowSeries (Int.castRingHom R) 7 m
  rw [map_mul, hmapR] at hR
  rw [hcR]
  simpa [Int.castRingHom] using hR

private lemma cast_ring_of_rat_one {R : Type*} [CommRing R] (m : ℕ) (v : ℤ)
    (h : hankelDet m (motzkinPowSeries ℚ 7) = (v : ℚ)) :
    hankelDet m (motzkinPowSeries R 7) = (v : R) := by
  have hZ : hankelDet m (motzkinPowSeries ℤ 7) = v := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 7 m
    change (Int.castRingHom ℚ) (hankelDet m (motzkinPowSeries ℤ 7)) = (v : ℚ)
    rw [hmap, h]
  have hR := congrArg (Int.castRingHom R) hZ
  have hmapR := map_hankelDet_motzkinPowSeries (Int.castRingHom R) 7 m
  simpa [hmapR] using hR

/-- Denominator-cleared **Theorem 6** (`\label{example-F7}`, `main.tex:259-315`, repaired sign at
line 296) valid over any commutative ring $R$. -/
theorem theorem6 (R : Type*) [CommRing R] (n : ℕ) :
    let z : ℤ := (n : ℤ)
    let F := motzkinPowSeries R 7
    hankelDet (21 * n) F = (-1 : R) ^ n ∧
    hankelDet (21 * n + 1) F = (-1 : R) ^ n ∧
    30 * hankelDet (21 * n + 2) F = ((-1 : ℤ) ^ (n + 1) * 7 * (2 * z + 1) *
      (374556 * z ^ 4 + 385532 * z ^ 3 + 127449 * z ^ 2 + 13363 * z + 60) : ℤ) ∧
    180 * hankelDet (21 * n + 3) F = ((-1 : ℤ) ^ n * 49 *
      (29647548 * z ^ 6 + 54252996 * z ^ 5 + 27993259 * z ^ 4 + 2344748 * z ^ 3 -
        1393217 * z ^ 2 - 227934 * z - 1080) * (2 * z + 1) ^ 2 : ℤ) ∧
    180 * hankelDet (21 * n + 4) F = ((-1 : ℤ) ^ (n + 1) * 343 * (2 * z + 1) ^ 3 *
      (4235364 * z ^ 6 + 12706092 * z ^ 5 + 12161065 * z ^ 4 + 3145310 * z ^ 3 -
        906059 * z ^ 2 - 361032 * z + 3420) : ℤ) ∧
    180 * hankelDet (21 * n + 5) F = ((-1 : ℤ) ^ (n + 1) * 49 *
      (29647548 * z ^ 6 + 123632292 * z ^ 5 + 201441499 * z ^ 4 + 160049288 * z ^ 3 +
        61715353 * z ^ 2 + 9000600 * z - 123300) * (2 * z + 1) ^ 2 : ℤ) ∧
    30 * hankelDet (21 * n + 6) F = ((-1 : ℤ) ^ (n + 1) * 7 *
      (374556 * z ^ 4 + 1112692 * z ^ 3 + 1218189 * z ^ 2 + 583163 * z + 103170) *
      (2 * z + 1) : ℤ) ∧
    hankelDet (21 * n + 7) F = (-1 : R) ^ (n + 1) ∧
    hankelDet (21 * n + 8) F = (-1 : R) ^ (n + 1) ∧
    30 * hankelDet (21 * n + 9) F = ((-1 : ℤ) ^ n * 7 * (z + 1) *
      (749112 * z ^ 4 + 1850828 * z ^ 3 + 1698242 * z ^ 2 + 686273 * z + 103230) : ℤ) ∧
    180 * hankelDet (21 * n + 10) F = ((-1 : ℤ) ^ (n + 1) * 49 * (z + 1) ^ 2 *
      (118590192 * z ^ 6 + 375938976 * z ^ 5 + 459474568 * z ^ 4 + 261223312 * z ^ 3 +
        59779951 * z ^ 2 - 1682814 * z - 1959840) : ℤ) ∧
    90 * hankelDet (21 * n + 11) F = ((-1 : ℤ) ^ n * 343 * (z + 1) ^ 3 *
      (16941456 * z ^ 6 + 84707280 * z ^ 5 + 148881208 * z ^ 4 + 115228792 * z ^ 3 +
        34672057 * z ^ 2 - 1047963 * z - 1697400) : ℤ) ∧
    15 * hankelDet (21 * n + 12) F = ((-1 : ℤ) ^ n * 2401 * (z + 1) ^ 4 *
      (115248 * z ^ 4 + 460992 * z ^ 3 + 587608 * z ^ 2 + 288512 * z + 43695) : ℤ) ∧
    hankelDet (21 * n + 13) F = ((-1 : ℤ) ^ n * 537824 * (z + 1) ^ 5 : ℤ) ∧
    hankelDet (21 * n + 14) F = 0 ∧
    hankelDet (21 * n + 15) F = 0 ∧
    hankelDet (21 * n + 16) F = ((-1 : ℤ) ^ (n + 1) * 537824 * (z + 1) ^ 5 : ℤ) ∧
    15 * hankelDet (21 * n + 17) F = ((-1 : ℤ) ^ n * 2401 * (z + 1) ^ 4 *
      (115248 * z ^ 4 + 460992 * z ^ 3 + 587608 * z ^ 2 + 217952 * z - 26865) : ℤ) ∧
    90 * hankelDet (21 * n + 18) F = ((-1 : ℤ) ^ (n + 1) * 343 * (z + 1) ^ 3 *
      (16941456 * z ^ 6 + 118590192 * z ^ 5 + 318295768 * z ^ 4 + 398162632 * z ^ 3 +
        205815337 * z ^ 2 - 2633505 * z - 27024030) : ℤ) ∧
    180 * hankelDet (21 * n + 19) F = ((-1 : ℤ) ^ (n + 1) * 49 * (z + 1) ^ 2 *
      (118590192 * z ^ 6 + 1047143328 * z ^ 5 + 3815496328 * z ^ 4 + 7351444912 * z ^ 3 +
        7906357711 * z ^ 2 + 4503507834 * z + 1062057240) : ℤ) ∧
    30 * hankelDet (21 * n + 20) F = ((-1 : ℤ) ^ (n + 1) * 7 * (z + 1) *
      (749112 * z ^ 4 + 4142068 * z ^ 3 + 8571962 * z ^ 2 + 7868343 * z + 2702820) : ℤ) := by
  dsimp only
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := theorem6_rat n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using cast_ring_of_rat_one (R := R) (21 * n) ((-1 : ℤ) ^ n) (by push_cast; exact h0)
  · simpa using cast_ring_of_rat_one (R := R) (21 * n + 1) ((-1 : ℤ) ^ n) (by push_cast; exact h1)
  · refine cast_ring_of_rat_scaled 30 _ _ ?_; rw [h2]; push_cast; ring
  · refine cast_ring_of_rat_scaled 180 _ _ ?_; rw [h3]; push_cast; ring
  · refine cast_ring_of_rat_scaled 180 _ _ ?_; rw [h4]; push_cast; ring
  · refine cast_ring_of_rat_scaled 180 _ _ ?_; rw [h5]; push_cast; ring
  · refine cast_ring_of_rat_scaled 30 _ _ ?_; rw [h6]; push_cast; ring
  · simpa using cast_ring_of_rat_one (R := R) (21 * n + 7) ((-1 : ℤ) ^ (n + 1))
      (by push_cast; exact h7)
  · simpa using cast_ring_of_rat_one (R := R) (21 * n + 8) ((-1 : ℤ) ^ (n + 1))
      (by push_cast; exact h8)
  · refine cast_ring_of_rat_scaled 30 _ _ ?_; rw [h9]; push_cast; ring
  · refine cast_ring_of_rat_scaled 180 _ _ ?_; rw [h10]; push_cast; ring
  · refine cast_ring_of_rat_scaled 90 _ _ ?_; rw [h11]; push_cast; ring
  · refine cast_ring_of_rat_scaled 15 _ _ ?_; rw [h12]; push_cast; ring
  · refine cast_ring_of_rat_one _ _ ?_; push_cast; exact h13
  · simpa using cast_ring_of_rat_one (R := R) (21 * n + 14) 0 (by simpa using h14)
  · simpa using cast_ring_of_rat_one (R := R) (21 * n + 15) 0 (by simpa using h15)
  · refine cast_ring_of_rat_one _ _ ?_; push_cast; exact h16
  · refine cast_ring_of_rat_scaled 15 _ _ ?_; rw [h17]; push_cast; ring
  · refine cast_ring_of_rat_scaled 90 _ _ ?_; rw [h18]; push_cast; ring
  · refine cast_ring_of_rat_scaled 180 _ _ ?_; rw [h19]; push_cast; ring
  · refine cast_ring_of_rat_scaled 30 _ _ ?_; rw [h20]; push_cast; ring

/-- Exact cancellation identity for $r = 7$ in Conjecture 7 (`main.tex:323`): for every $n \ge 1$,
$$H_{21n+2}(F(x, 7)) + H_{21n-1}(F(x, 7)) = (-1)^{n+1} \cdot 14.$$ -/
theorem hankelDet_motzkinPowSeries_seven_add_two_add_sub_one {n : ℕ} (hn : 1 ≤ n) :
    hankelDet (21 * n + 2) (motzkinPowSeries ℚ 7) +
      hankelDet (21 * n - 1) (motzkinPowSeries ℚ 7) =
    (-1 : ℚ) ^ (n + 1) * 14 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hidx : 21 * (m + 1) - 1 = 21 * m + 20 := by omega
  rw [hidx, (theorem6_rat (m + 1)).2.2.1, (theorem6_rat m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  push_cast
  rw [pow_succ (-1 : ℚ) (m + 1), pow_succ (-1 : ℚ) m]
  ring

/-- Disproof of the literal compiled line-296 statement of Theorem 6 (`main.tex:296`,
`arXiv:2502.21050v1`), which claims $H_{21n+13}(F(x, 7)) = (-1)^{n+1} 537824 (n+1)^5$: at $n = 0$,
$H_{13}(F(x, 7)) = +537824 \neq -537824$. -/
theorem not_theorem6_literal_compiled :
    ¬ (∀ n : ℕ,
      hankelDet (21 * n + 13) (motzkinPowSeries ℤ 7) =
        (-1 : ℤ) ^ (n + 1) * 537824 * ((n : ℤ) + 1) ^ 5) := by
  intro h
  have h0 := h 0
  have htrue : hankelDet 13 (motzkinPowSeries ℤ 7) = 537824 := by
    have ht := (theorem6 ℤ 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa using ht
  norm_num at h0
  omega

end

end Papers.arxiv_2502_21050
