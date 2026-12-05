module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.FourTangleSpectral
import Mathlib.Tactic.Ring

/-!
# Recurrence Solver and Eigenvalue Power Identities for $M_{14}$

Eigenvalue quadratic and power-reduction identities for $r^2 = 2x + 3$ and
$q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$, uniqueness of solutions to the 6-step characteristic
recurrence of $M_{14}$, and initial-step evaluation helpers for `fundamentalTangle.iterConcat`.
-/

public section

namespace Papers.arxiv_2508_10410

open Polynomial Matrix

section RecurrenceSolver

private theorem eig_r_quad_eq {R : Type*} [CommRing R] (x r : R) (hr : r ^ 2 = 2 * x + 3)
    (ε : R) (hε : ε ^ 2 = 1) :
    let lam := x + 2 + ε * r
    lam ^ 2 = (2 * x + 4) * lam - (x ^ 2 + 2 * x + 1) := by
  intro lam
  dsimp only [lam]
  calc
    (x + 2 + ε * r) ^ 2 = (x + 2) ^ 2 + 2 * (x + 2) * ε * r + ε ^ 2 * r ^ 2 := by ring
    _ = (x + 2) ^ 2 + 2 * (x + 2) * ε * r + 1 * (2 * x + 3) := by rw [hε, hr]
    _ = (2 * x + 4) * (x + 2 + ε * r) - (x ^ 2 + 2 * x + 1) := by ring

private theorem eig_r_pows_pm {R : Type*} [CommRing R] (x r : R) (hr : r ^ 2 = 2 * x + 3)
    (ε : R) (hε : ε ^ 2 = 1) :
    let lam := x + 2 + ε * r
    lam ^ 2 = (x ^ 2 + 6 * x + 7) + ε * (2 * x + 4) * r ∧
    lam ^ 3 = (x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + ε * (3 * x ^ 2 + 14 * x + 15) * r ∧
    lam ^ 4 = (x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
      ε * (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r ∧
    lam ^ 5 = (x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
      ε * (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r := by
  intro lam
  have hr_quad : lam ^ 2 = (2 * x + 4) * lam - (x ^ 2 + 2 * x + 1) :=
    eig_r_quad_eq x r hr ε hε
  have hl2 : lam ^ 2 = (x ^ 2 + 6 * x + 7) + ε * (2 * x + 4) * r := by
    rw [hr_quad]; dsimp only [lam]; ring
  have hl3 : lam ^ 3 = (x ^ 3 + 12 * x ^ 2 + 33 * x + 26) +
      ε * (3 * x ^ 2 + 14 * x + 15) * r := by
    calc
      lam ^ 3 = (2 * x + 4) * lam ^ 2 - (x ^ 2 + 2 * x + 1) * lam := by
        calc
          lam ^ 3 = lam * lam ^ 2 := by ring
          _ = lam * ((2 * x + 4) * lam - (x ^ 2 + 2 * x + 1)) := by rw [hr_quad]
          _ = (2 * x + 4) * lam ^ 2 - (x ^ 2 + 2 * x + 1) * lam := by ring
      _ = (x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + ε * (3 * x ^ 2 + 14 * x + 15) * r := by
        rw [hl2]; dsimp only [lam]; ring
  have hl4 : lam ^ 4 = (x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
      ε * (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r := by
    calc
      lam ^ 4 = (2 * x + 4) * lam ^ 3 - (x ^ 2 + 2 * x + 1) * lam ^ 2 := by
        calc
          lam ^ 4 = lam ^ 2 * lam ^ 2 := by ring
          _ = lam ^ 2 * ((2 * x + 4) * lam - (x ^ 2 + 2 * x + 1)) := by rw [hr_quad]
          _ = (2 * x + 4) * lam ^ 3 - (x ^ 2 + 2 * x + 1) * lam ^ 2 := by ring
      _ = (x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
            ε * (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r := by
        rw [hl3, hl2]; ring
  have hl5 : lam ^ 5 = (x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
      ε * (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r := by
    calc
      lam ^ 5 = (2 * x + 4) * lam ^ 4 - (x ^ 2 + 2 * x + 1) * lam ^ 3 := by
        calc
          lam ^ 5 = lam ^ 3 * lam ^ 2 := by ring
          _ = lam ^ 3 * ((2 * x + 4) * lam - (x ^ 2 + 2 * x + 1)) := by rw [hr_quad]
          _ = (2 * x + 4) * lam ^ 4 - (x ^ 2 + 2 * x + 1) * lam ^ 3 := by ring
      _ = (x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
            ε * (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r := by
        rw [hl4, hl3]; ring
  exact ⟨hl2, hl3, hl4, hl5⟩

private theorem eig_q_quad_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (ε : R)
    (hε : ε ^ 2 = 1) :
    let p := x ^ 2 + 4 * x + 4
    let lam := (p + ε * q) * ⅟2
    lam ^ 2 = (x + 2) ^ 2 * lam - (x + 1) ^ 3 := by
  intro p lam
  have h1 : 4 * lam ^ 2 = (p + ε * q) ^ 2 * (2 * ⅟2) * (2 * ⅟2) := by
    dsimp only [lam]; ring
  rw [mul_invOf_self, mul_one, mul_one] at h1
  have h4lam : 4 * lam = 2 * (p + ε * q) * (2 * ⅟2) := by dsimp only [lam]; ring
  rw [mul_invOf_self, mul_one] at h4lam
  have h2 : 4 * lam ^ 2 = 4 * ((x + 2) ^ 2 * lam - (x + 1) ^ 3) := by
    calc
      4 * lam ^ 2 = p ^ 2 + 2 * p * ε * q + ε ^ 2 * q ^ 2 := by rw [h1]; ring
      _ = p ^ 2 + 2 * p * ε * q + 1 * (x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) := by
          rw [hε, hq]
      _ = (x + 2) ^ 2 * (2 * (p + ε * q)) - 4 * (x + 1) ^ 3 := by dsimp only [p]; ring
      _ = 4 * ((x + 2) ^ 2 * lam - (x + 1) ^ 3) := by rw [← h4lam]; ring
  calc
    lam ^ 2 = (4 * lam ^ 2) * (⅟2 * ⅟2) := by
      have h0 : lam ^ 2 = lam ^ 2 * (2 * ⅟2) * (2 * ⅟2) := by rw [mul_invOf_self, mul_one, mul_one]
      calc
        lam ^ 2 = lam ^ 2 * (2 * ⅟2) * (2 * ⅟2) := h0
        _ = (4 * lam ^ 2) * (⅟2 * ⅟2) := by ring
    _ = (4 * ((x + 2) ^ 2 * lam - (x + 1) ^ 3)) * (⅟2 * ⅟2) := by rw [h2]
    _ = ((x + 2) ^ 2 * lam - (x + 1) ^ 3) * (2 * ⅟2) * (2 * ⅟2) := by ring
    _ = (x + 2) ^ 2 * lam - (x + 1) ^ 3 := by rw [mul_invOf_self, mul_one, mul_one]

private theorem eig_q_pows_pm {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (ε : R)
    (hε : ε ^ 2 = 1) :
    let lam := (x ^ 2 + 4 * x + 4 + ε * q) * ⅟2
    lam ^ 2 = ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) +
      ε * (x ^ 2 + 4 * x + 4) * q) * ⅟2 ∧
    lam ^ 3 = ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) +
      ε * (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) * ⅟2 ∧
    lam ^ 4 = ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
        1150 * x ^ 2 + 716 * x + 194) +
      ε * (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) * ⅟2 ∧
    lam ^ 5 = ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
        6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) +
      ε * (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
        1303 * x ^ 2 + 790 * x + 209) * q) * ⅟2 := by
  intro lam
  have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  have hq_quad : lam ^ 2 = (x + 2) ^ 2 * lam - (x + 1) ^ 3 :=
    eig_q_quad_eq x q hq ε hε
  have hl2 : lam ^ 2 = ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) +
      ε * (x ^ 2 + 4 * x + 4) * q) * ⅟2 := by
    calc
      lam ^ 2 = (x + 2) ^ 2 * ((x ^ 2 + 4 * x + 4 + ε * q) * ⅟2) -
          (x + 1) ^ 3 * (2 * ⅟2) := by rw [hq_quad, h22, mul_one]
      _ = ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) +
            ε * (x ^ 2 + 4 * x + 4) * q) * ⅟2 := by ring
  have hl3 : lam ^ 3 = ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 +
      144 * x + 52) + ε * (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) * ⅟2 := by
    calc
      lam ^ 3 = (x + 2) ^ 2 * lam ^ 2 - (x + 1) ^ 3 * lam := by
        calc
          lam ^ 3 = lam * lam ^ 2 := by ring
          _ = lam * ((x + 2) ^ 2 * lam - (x + 1) ^ 3) := by rw [hq_quad]
          _ = (x + 2) ^ 2 * lam ^ 2 - (x + 1) ^ 3 * lam := by ring
      _ = ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) +
            ε * (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) * ⅟2 := by
        rw [hl2]; dsimp only [lam]; ring
  have hl4 : lam ^ 4 = ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 +
      1064 * x ^ 3 + 1150 * x ^ 2 + 716 * x + 194) +
      ε * (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 +
        160 * x + 56) * q) * ⅟2 := by
    calc
      lam ^ 4 = (x + 2) ^ 2 * lam ^ 3 - (x + 1) ^ 3 * lam ^ 2 := by
        calc
          lam ^ 4 = lam ^ 2 * lam ^ 2 := by ring
          _ = lam ^ 2 * ((x + 2) ^ 2 * lam - (x + 1) ^ 3) := by rw [hq_quad]
          _ = (x + 2) ^ 2 * lam ^ 3 - (x + 1) ^ 3 * lam ^ 2 := by ring
      _ = ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
            1150 * x ^ 2 + 716 * x + 194) +
          ε * (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) *
            ⅟2 := by
        rw [hl3, hl2]; ring
  have hl5 : lam ^ 5 = ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 +
      4024 * x ^ 5 + 6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) +
      ε * (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
        1303 * x ^ 2 + 790 * x + 209) * q) * ⅟2 := by
    calc
      lam ^ 5 = (x + 2) ^ 2 * lam ^ 4 - (x + 1) ^ 3 * lam ^ 3 := by
        calc
          lam ^ 5 = lam ^ 3 * lam ^ 2 := by ring
          _ = lam ^ 3 * ((x + 2) ^ 2 * lam - (x + 1) ^ 3) := by rw [hq_quad]
          _ = (x + 2) ^ 2 * lam ^ 4 - (x + 1) ^ 3 * lam ^ 3 := by ring
      _ = ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
            6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) +
          ε * (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
            1303 * x ^ 2 + 790 * x + 209) * q) * ⅟2 := by
        rw [hl4, hl3]; ring
  exact ⟨hl2, hl3, hl4, hl5⟩

private theorem eig_r_pow6_pm {R : Type*} [CommRing R] (x r : R) (hr : r ^ 2 = 2 * x + 3)
    (ε : R) (hε : ε ^ 2 = 1) :
    let lam := x + 2 + ε * r
    lam ^ 6 = (x ^ 6 + 42 * x ^ 5 + 405 * x ^ 4 + 1668 * x ^ 3 + 3411 * x ^ 2 +
      3426 * x + 1351) +
      ε * (6 * x ^ 5 + 100 * x ^ 4 + 564 * x ^ 3 + 1440 * x ^ 2 + 1718 * x + 780) * r := by
  intro lam
  have hr_quad := eig_r_quad_eq x r hr ε hε
  rcases eig_r_pows_pm x r hr ε hε with ⟨_, _, hl4, hl5⟩
  calc
    lam ^ 6 = (2 * x + 4) * lam ^ 5 - (x ^ 2 + 2 * x + 1) * lam ^ 4 := by
      calc
        lam ^ 6 = lam ^ 4 * lam ^ 2 := by ring
        _ = lam ^ 4 * ((2 * x + 4) * lam - (x ^ 2 + 2 * x + 1)) := by rw [hr_quad]
        _ = (2 * x + 4) * lam ^ 5 - (x ^ 2 + 2 * x + 1) * lam ^ 4 := by ring
    _ = _ := by rw [hl5, hl4]; ring

private theorem eig_q_pow6_pm {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (ε : R)
    (hε : ε ^ 2 = 1) :
    let lam := (x ^ 2 + 4 * x + 4 + ε * q) * ⅟2
    lam ^ 6 = ((x ^ 12 + 18 * x ^ 11 + 159 * x ^ 10 + 906 * x ^ 9 + 3687 * x ^ 8 +
        11220 * x ^ 7 + 26007 * x ^ 6 + 45906 * x ^ 5 + 60693 * x ^ 4 + 58064 * x ^ 3 +
        37824 * x ^ 2 + 14958 * x + 2702) +
      ε * (x ^ 10 + 16 * x ^ 9 + 123 * x ^ 8 + 594 * x ^ 7 + 1981 * x ^ 6 + 4728 * x ^ 5 +
        8097 * x ^ 4 + 9718 * x ^ 3 + 7743 * x ^ 2 + 3668 * x + 780) * q) * ⅟2 := by
  intro lam
  have hq_quad := eig_q_quad_eq x q hq ε hε
  rcases eig_q_pows_pm x q hq ε hε with ⟨_, _, hl4, hl5⟩
  calc
    lam ^ 6 = (x + 2) ^ 2 * lam ^ 5 - (x + 1) ^ 3 * lam ^ 4 := by
      calc
        lam ^ 6 = lam ^ 4 * lam ^ 2 := by ring
        _ = lam ^ 4 * ((x + 2) ^ 2 * lam - (x + 1) ^ 3) := by rw [hq_quad]
        _ = (x + 2) ^ 2 * lam ^ 5 - (x + 1) ^ 3 * lam ^ 4 := by ring
    _ = _ := by rw [hl5, hl4]; ring

private theorem rec6_unique {R : Type*} [CommRing R] (e5 e4 e3 e2 e1 e0 : R) (u v : ℕ → R)
    (hu : ∀ n, u (n + 6) = e5 * u (n + 5) + e4 * u (n + 4) + e3 * u (n + 3) +
      e2 * u (n + 2) + e1 * u (n + 1) + e0 * u n)
    (hv : ∀ n, v (n + 6) = e5 * v (n + 5) + e4 * v (n + 4) + e3 * v (n + 3) +
      e2 * v (n + 2) + e1 * v (n + 1) + e0 * v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3)
    (h4 : u 4 = v 4) (h5 : u 5 = v 5)
    (n : ℕ) : u n = v n := by
  have h6 : ∀ k, u k = v k ∧ u (k + 1) = v (k + 1) ∧ u (k + 2) = v (k + 2) ∧
      u (k + 3) = v (k + 3) ∧ u (k + 4) = v (k + 4) ∧ u (k + 5) = v (k + 5) := by
    intro k; induction k with
    | zero => exact ⟨h0, h1, h2, h3, h4, h5⟩
    | succ k ih =>
      rcases ih with ⟨a0, a1, a2, a3, a4, a5⟩
      refine ⟨a1, a2, a3, a4, a5, ?_⟩
      rw [hu k, hv k, a0, a1, a2, a3, a4, a5]
  exact (h6 n).1

private theorem spectral_comb_rec6 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (C0 C1 C2 C3 C4 C5 : R) (n : ℕ) :
    let l4 := (x ^ 2 + 4 * x + 4 - q) * ⅟2
    let l5 := (x ^ 2 + 4 * x + 4 + q) * ⅟2
    let f : ℕ → R :=
      fun k ↦ C0 + C1 * (x + 1) ^ k + C2 * (x + 2 - r) ^ k + C3 * (x + 2 + r) ^ k +
        C4 * l4 ^ k + C5 * l5 ^ k
    let e5 := x ^ 2 + 7 * x + 10
    let e4 := -(4 * x ^ 3 + 24 * x ^ 2 + 50 * x + 35)
    let e3 := 6 * x ^ 4 + 39 * x ^ 3 + 99 * x ^ 2 + 116 * x + 52
    let e2 := -(4 * x ^ 5 + 30 * x ^ 4 + 92 * x ^ 3 + 143 * x ^ 2 + 112 * x + 35)
    let e1 := x ^ 6 + 10 * x ^ 5 + 39 * x ^ 4 + 77 * x ^ 3 + 82 * x ^ 2 + 45 * x + 10
    let e0 := -(x + 1) ^ 6
    f (n + 6) = e5 * f (n + 5) + e4 * f (n + 4) + e3 * f (n + 3) +
      e2 * f (n + 2) + e1 * f (n + 1) + e0 * f n := by
  intro l4 l5 f e5 e4 e3 e2 e1 e0
  have hl2 : (x + 2 - r) ^ 2 = (2 * x + 4) * (x + 2 - r) - (x ^ 2 + 2 * x + 1) := by
    simpa [sub_eq_add_neg] using eig_r_quad_eq x r hr (-1) neg_one_sq
  have hl3 : (x + 2 + r) ^ 2 = (2 * x + 4) * (x + 2 + r) - (x ^ 2 + 2 * x + 1) := by
    simpa using eig_r_quad_eq x r hr 1 (one_pow 2)
  have hl4 : l4 ^ 2 = (x + 2) ^ 2 * l4 - (x + 1) ^ 3 := by
    simpa [l4, sub_eq_add_neg] using eig_q_quad_eq x q hq (-1) neg_one_sq
  have hl5 : l5 ^ 2 = (x + 2) ^ 2 * l5 - (x + 1) ^ 3 := by
    simpa [l5] using eig_q_quad_eq x q hq 1 (one_pow 2)
  have hpoly_r : ∀ lam : R,
      lam ^ 6 - (e5 * lam ^ 5 + e4 * lam ^ 4 + e3 * lam ^ 3 +
        e2 * lam ^ 2 + e1 * lam + e0) =
        (lam ^ 2 - ((2 * x + 4) * lam - (x ^ 2 + 2 * x + 1))) *
          ((lam - 1) * (lam - (x + 1)) * (lam ^ 2 - (x + 2) ^ 2 * lam + (x + 1) ^ 3)) := by
    intro lam; dsimp only [e5, e4, e3, e2, e1, e0]; ring
  have hpoly_q : ∀ lam : R,
      lam ^ 6 - (e5 * lam ^ 5 + e4 * lam ^ 4 + e3 * lam ^ 3 +
        e2 * lam ^ 2 + e1 * lam + e0) =
        (lam ^ 2 - ((x + 2) ^ 2 * lam - (x + 1) ^ 3)) *
          ((lam - 1) * (lam - (x + 1)) * (lam ^ 2 - (2 * x + 4) * lam + (x ^ 2 + 2 * x + 1))) := by
    intro lam; dsimp only [e5, e4, e3, e2, e1, e0]; ring
  have hroot : ∀ (lam : R),
      lam ^ 6 = e5 * lam ^ 5 + e4 * lam ^ 4 + e3 * lam ^ 3 +
        e2 * lam ^ 2 + e1 * lam + e0 →
      lam ^ (n + 6) = e5 * lam ^ (n + 5) + e4 * lam ^ (n + 4) + e3 * lam ^ (n + 3) +
        e2 * lam ^ (n + 2) + e1 * lam ^ (n + 1) + e0 * lam ^ n := by
    intro lam h6
    calc
      lam ^ (n + 6) = lam ^ n * lam ^ 6 := by ring
      _ = lam ^ n * (e5 * lam ^ 5 + e4 * lam ^ 4 + e3 * lam ^ 3 +
            e2 * lam ^ 2 + e1 * lam + e0) := by rw [h6]
      _ = e5 * lam ^ (n + 5) + e4 * lam ^ (n + 4) + e3 * lam ^ (n + 3) +
            e2 * lam ^ (n + 2) + e1 * lam ^ (n + 1) + e0 * lam ^ n := by ring
  have h0_6 : (1 : R) ^ 6 = e5 * 1 ^ 5 + e4 * 1 ^ 4 + e3 * 1 ^ 3 +
      e2 * 1 ^ 2 + e1 * 1 + e0 := by
    dsimp only [e5, e4, e3, e2, e1, e0]; ring
  have hl1_6 : (x + 1) ^ 6 = e5 * (x + 1) ^ 5 + e4 * (x + 1) ^ 4 + e3 * (x + 1) ^ 3 +
      e2 * (x + 1) ^ 2 + e1 * (x + 1) + e0 := by
    dsimp only [e5, e4, e3, e2, e1, e0]; ring
  have hl2_6 : (x + 2 - r) ^ 6 = e5 * (x + 2 - r) ^ 5 + e4 * (x + 2 - r) ^ 4 +
      e3 * (x + 2 - r) ^ 3 + e2 * (x + 2 - r) ^ 2 + e1 * (x + 2 - r) + e0 := by
    apply sub_eq_zero.mp; rw [hpoly_r (x + 2 - r), hl2, sub_self, zero_mul]
  have hl3_6 : (x + 2 + r) ^ 6 = e5 * (x + 2 + r) ^ 5 + e4 * (x + 2 + r) ^ 4 +
      e3 * (x + 2 + r) ^ 3 + e2 * (x + 2 + r) ^ 2 + e1 * (x + 2 + r) + e0 := by
    apply sub_eq_zero.mp; rw [hpoly_r (x + 2 + r), hl3, sub_self, zero_mul]
  have hl4_6 : l4 ^ 6 = e5 * l4 ^ 5 + e4 * l4 ^ 4 + e3 * l4 ^ 3 +
      e2 * l4 ^ 2 + e1 * l4 + e0 := by
    apply sub_eq_zero.mp; rw [hpoly_q l4, hl4, sub_self, zero_mul]
  have hl5_6 : l5 ^ 6 = e5 * l5 ^ 5 + e4 * l5 ^ 4 + e3 * l5 ^ 3 +
      e2 * l5 ^ 2 + e1 * l5 + e0 := by
    apply sub_eq_zero.mp; rw [hpoly_q l5, hl5, sub_self, zero_mul]
  dsimp only [f]
  have r0 := hroot 1 h0_6
  have r1 := hroot (x + 1) hl1_6
  have r2 := hroot (x + 2 - r) hl2_6
  have r3 := hroot (x + 2 + r) hl3_6
  have r4 := hroot l4 hl4_6
  have r5 := hroot l5 hl5_6
  simp only [one_pow] at r0
  have r0' : C0 * 1 = C0 * (e5 * 1 + e4 * 1 + e3 * 1 + e2 * 1 + e1 * 1 + e0 * 1) :=
    congrArg (C0 * ·) r0
  calc
    C0 + C1 * (x + 1) ^ (n + 6) + C2 * (x + 2 - r) ^ (n + 6) + C3 * (x + 2 + r) ^ (n + 6) +
        C4 * l4 ^ (n + 6) + C5 * l5 ^ (n + 6)
      = C0 * 1 + C1 * (x + 1) ^ (n + 6) + C2 * (x + 2 - r) ^ (n + 6) +
          C3 * (x + 2 + r) ^ (n + 6) + C4 * l4 ^ (n + 6) + C5 * l5 ^ (n + 6) := by ring
    _ = C0 * (e5 * 1 + e4 * 1 + e3 * 1 + e2 * 1 + e1 * 1 + e0 * 1) +
          C1 * (e5 * (x + 1) ^ (n + 5) + e4 * (x + 1) ^ (n + 4) + e3 * (x + 1) ^ (n + 3) +
            e2 * (x + 1) ^ (n + 2) + e1 * (x + 1) ^ (n + 1) + e0 * (x + 1) ^ n) +
          C2 * (e5 * (x + 2 - r) ^ (n + 5) + e4 * (x + 2 - r) ^ (n + 4) +
            e3 * (x + 2 - r) ^ (n + 3) + e2 * (x + 2 - r) ^ (n + 2) +
            e1 * (x + 2 - r) ^ (n + 1) + e0 * (x + 2 - r) ^ n) +
          C3 * (e5 * (x + 2 + r) ^ (n + 5) + e4 * (x + 2 + r) ^ (n + 4) +
            e3 * (x + 2 + r) ^ (n + 3) + e2 * (x + 2 + r) ^ (n + 2) +
            e1 * (x + 2 + r) ^ (n + 1) + e0 * (x + 2 + r) ^ n) +
          C4 * (e5 * l4 ^ (n + 5) + e4 * l4 ^ (n + 4) + e3 * l4 ^ (n + 3) +
            e2 * l4 ^ (n + 2) + e1 * l4 ^ (n + 1) + e0 * l4 ^ n) +
          C5 * (e5 * l5 ^ (n + 5) + e4 * l5 ^ (n + 4) + e3 * l5 ^ (n + 3) +
            e2 * l5 ^ (n + 2) + e1 * l5 ^ (n + 1) + e0 * l5 ^ n) := by
          rw [r0', r1, r2, r3, r4, r5]
    _ = e5 * (C0 + C1 * (x + 1) ^ (n + 5) + C2 * (x + 2 - r) ^ (n + 5) +
          C3 * (x + 2 + r) ^ (n + 5) + C4 * l4 ^ (n + 5) + C5 * l5 ^ (n + 5)) +
        e4 * (C0 + C1 * (x + 1) ^ (n + 4) + C2 * (x + 2 - r) ^ (n + 4) +
          C3 * (x + 2 + r) ^ (n + 4) + C4 * l4 ^ (n + 4) + C5 * l5 ^ (n + 4)) +
        e3 * (C0 + C1 * (x + 1) ^ (n + 3) + C2 * (x + 2 - r) ^ (n + 3) +
          C3 * (x + 2 + r) ^ (n + 3) + C4 * l4 ^ (n + 3) + C5 * l5 ^ (n + 3)) +
        e2 * (C0 + C1 * (x + 1) ^ (n + 2) + C2 * (x + 2 - r) ^ (n + 2) +
          C3 * (x + 2 + r) ^ (n + 2) + C4 * l4 ^ (n + 2) + C5 * l5 ^ (n + 2)) +
        e1 * (C0 + C1 * (x + 1) ^ (n + 1) + C2 * (x + 2 - r) ^ (n + 1) +
          C3 * (x + 2 + r) ^ (n + 1) + C4 * l4 ^ (n + 1) + C5 * l5 ^ (n + 1)) +
        e0 * (C0 + C1 * (x + 1) ^ n + C2 * (x + 2 - r) ^ n +
          C3 * (x + 2 + r) ^ n + C4 * l4 ^ n + C5 * l5 ^ n) := by ring

private theorem iterConcat_coeffs_0_to_5 (j : Fin 14) :
    (fundamentalTangle.iterConcat 0).coeff j = fundamentalInitVec14 j ∧
    (fundamentalTangle.iterConcat 1).coeff j = initVec14Step1 Polynomial.X j ∧
    (fundamentalTangle.iterConcat 2).coeff j = initVec14Step2 Polynomial.X j ∧
    (fundamentalTangle.iterConcat 3).coeff j = initVec14Step3 Polynomial.X j ∧
    (fundamentalTangle.iterConcat 4).coeff j = initVec14Step4 Polynomial.X j ∧
    (fundamentalTangle.iterConcat 5).coeff j = initVec14Step5 Polynomial.X j := by
  have hv0 : (fundamentalTangle.iterConcat 0).coeff j = fundamentalInitVec14 j :=
    congrFun fundamentalTangle_iterConcat_bracketVec_zero j
  have hv1' : (fundamentalTangle.iterConcat 1).bracketVec = initVec14Step1 Polynomial.X := by
    change (fundamentalTangle.iterConcat (0 + 1)).bracketVec = initVec14Step1 Polynomial.X
    rw [fundamentalTangle_iterConcat_bracketVec_succ 0,
      fundamentalTangle_iterConcat_bracketVec_zero, statesMatrix14_mulVec_step1]
  have hv2' : (fundamentalTangle.iterConcat 2).bracketVec = initVec14Step2 Polynomial.X := by
    change (fundamentalTangle.iterConcat (1 + 1)).bracketVec = initVec14Step2 Polynomial.X
    rw [fundamentalTangle_iterConcat_bracketVec_succ 1, hv1', statesMatrix14_mulVec_step2]
  have hv3' : (fundamentalTangle.iterConcat 3).bracketVec = initVec14Step3 Polynomial.X := by
    change (fundamentalTangle.iterConcat (2 + 1)).bracketVec = initVec14Step3 Polynomial.X
    rw [fundamentalTangle_iterConcat_bracketVec_succ 2, hv2', statesMatrix14_mulVec_step3]
  have hv4' : (fundamentalTangle.iterConcat 4).bracketVec = initVec14Step4 Polynomial.X := by
    change (fundamentalTangle.iterConcat (3 + 1)).bracketVec = initVec14Step4 Polynomial.X
    rw [fundamentalTangle_iterConcat_bracketVec_succ 3, hv3', statesMatrix14_mulVec_step4]
  have hv5' : (fundamentalTangle.iterConcat 5).bracketVec = initVec14Step5 Polynomial.X := by
    change (fundamentalTangle.iterConcat (4 + 1)).bracketVec = initVec14Step5 Polynomial.X
    rw [fundamentalTangle_iterConcat_bracketVec_succ 4, hv4', statesMatrix14_mulVec_step5]
  exact ⟨hv0, congrFun hv1' j, congrFun hv2' j, congrFun hv3' j, congrFun hv4' j, congrFun hv5' j⟩

private theorem fundamentalCoeff_solve_rec6 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C1 C2 C3 C4 C5 : R) (n : ℕ)
    (h0 : W * Polynomial.aeval x (fundamentalInitVec14 j) = C0 + C1 + C2 + C3 + C4 + C5)
    (h1 : W * Polynomial.aeval x (initVec14Step1 Polynomial.X j) =
      C0 + C1 * (x + 1) + C2 * (x + 2 - r) + C3 * (x + 2 + r) +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) + C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2))
    (h2 : W * Polynomial.aeval x (initVec14Step2 Polynomial.X j) =
      C0 + C1 * (x + 1) ^ 2 + C2 * (x + 2 - r) ^ 2 + C3 * (x + 2 + r) ^ 2 +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ 2 +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ 2)
    (h3 : W * Polynomial.aeval x (initVec14Step3 Polynomial.X j) =
      C0 + C1 * (x + 1) ^ 3 + C2 * (x + 2 - r) ^ 3 + C3 * (x + 2 + r) ^ 3 +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ 3 +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ 3)
    (h4 : W * Polynomial.aeval x (initVec14Step4 Polynomial.X j) =
      C0 + C1 * (x + 1) ^ 4 + C2 * (x + 2 - r) ^ 4 + C3 * (x + 2 + r) ^ 4 +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ 4 +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ 4)
    (h5 : W * Polynomial.aeval x (initVec14Step5 Polynomial.X j) =
      C0 + C1 * (x + 1) ^ 5 + C2 * (x + 2 - r) ^ 5 + C3 * (x + 2 + r) ^ 5 +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ 5 +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ 5) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff j) =
      C0 + C1 * (x + 1) ^ n + C2 * (x + 2 - r) ^ n + C3 * (x + 2 + r) ^ n +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n := by
  rcases iterConcat_coeffs_0_to_5 j with ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩
  refine rec6_unique (x ^ 2 + 7 * x + 10)
    (-(4 * x ^ 3 + 24 * x ^ 2 + 50 * x + 35))
    (6 * x ^ 4 + 39 * x ^ 3 + 99 * x ^ 2 + 116 * x + 52)
    (-(4 * x ^ 5 + 30 * x ^ 4 + 92 * x ^ 3 + 143 * x ^ 2 + 112 * x + 35))
    (x ^ 6 + 10 * x ^ 5 + 39 * x ^ 4 + 77 * x ^ 3 + 82 * x ^ 2 + 45 * x + 10)
    (-(x + 1) ^ 6)
    (fun k ↦ W * Polynomial.aeval x ((fundamentalTangle.iterConcat k).coeff j))
    (fun k ↦ C0 + C1 * (x + 1) ^ k + C2 * (x + 2 - r) ^ k + C3 * (x + 2 + r) ^ k +
      C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ k + C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ k)
    (fun k ↦ by
      have hvec : ∀ m, (fundamentalTangle.iterConcat m).coeff j =
          (((statesMatrix14 Polynomial.X) ^ m).mulVec fundamentalInitVec14) j := fun m ↦
        congrFun (fundamentalTangle_iterConcat_bracketVec m) j
      rw [hvec (k + 6), hvec (k + 5), hvec (k + 4), hvec (k + 3), hvec (k + 2), hvec (k + 1),
        hvec k, statesMatrix14_rec6 Polynomial.X j k]
      simp only [map_add, map_neg, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one]
      ring)
    (fun k ↦ spectral_comb_rec6 x r q hr hq C0 C1 C2 C3 C4 C5 k)
    (by rw [hv0]; simpa only [pow_zero, mul_one] using h0)
    (by rw [hv1]; simpa only [pow_one] using h1)
    (by rw [hv2]; exact h2)
    (by rw [hv3]; exact h3)
    (by rw [hv4]; exact h4)
    (by rw [hv5]; exact h5)
    n

private theorem aeval_vec_eval {R : Type*} [CommRing R] (x : R)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Polynomial ℤ) :
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 1) =
      Polynomial.aeval x p1 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 2) =
      Polynomial.aeval x p2 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 4) =
      Polynomial.aeval x p4 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 5) =
      Polynomial.aeval x p5 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 8) =
      Polynomial.aeval x p8 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 9) =
      Polynomial.aeval x p9 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 10) =
      Polynomial.aeval x p10 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 11) =
      Polynomial.aeval x p11 ∧
    Polynomial.aeval x
      ((![p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] : Fin 14 → Polynomial ℤ) 12) =
      Polynomial.aeval x p12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fundamentalCoeff_solve_rec6_r {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C1 C2 C3 : R) (n : ℕ)
    (P0 P1 P2 P3 P4 P5 : R)
    (e0 : Polynomial.aeval x (fundamentalInitVec14 j) = P0)
    (e1 : Polynomial.aeval x (initVec14Step1 Polynomial.X j) = P1)
    (e2 : Polynomial.aeval x (initVec14Step2 Polynomial.X j) = P2)
    (e3 : Polynomial.aeval x (initVec14Step3 Polynomial.X j) = P3)
    (e4 : Polynomial.aeval x (initVec14Step4 Polynomial.X j) = P4)
    (e5 : Polynomial.aeval x (initVec14Step5 Polynomial.X j) = P5)
    (h0 : W * P0 = C0 + C1 + C2 + C3)
    (h1 : W * P1 = C0 + C1 * (x + 1) + C2 * (x + 2 - r) + C3 * (x + 2 + r))
    (h2 : W * P2 =
      C0 + C1 * (x + 1) ^ 2 +
        C2 * ((x ^ 2 + 6 * x + 7) - (2 * x + 4) * r) +
        C3 * ((x ^ 2 + 6 * x + 7) + (2 * x + 4) * r))
    (h3 : W * P3 =
      C0 + C1 * (x + 1) ^ 3 +
        C2 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) - (3 * x ^ 2 + 14 * x + 15) * r) +
        C3 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + (3 * x ^ 2 + 14 * x + 15) * r))
    (h4 : W * P4 =
      C0 + C1 * (x + 1) ^ 4 +
        C2 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) -
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        C3 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r))
    (h5 : W * P5 =
      C0 + C1 * (x + 1) ^ 5 +
        C2 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) -
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        C3 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r)) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff j) =
      C0 + C1 * (x + 1) ^ n + C2 * (x + 2 - r) ^ n + C3 * (x + 2 + r) ^ n := by
  rcases eig_r_pows_pm x r hr (-1) neg_one_sq with ⟨hl2_2, hl2_3, hl2_4, hl2_5⟩
  rcases eig_r_pows_pm x r hr 1 (one_pow 2) with ⟨hl3_2, hl3_3, hl3_4, hl3_5⟩
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hl2_2 hl2_3 hl2_4 hl2_5
  simp only [one_mul] at hl3_2 hl3_3 hl3_4 hl3_5
  have hs := fundamentalCoeff_solve_rec6 x r q hr hq j W C0 C1 C2 C3 0 0 n
    (by rw [e0, h0]; ring)
    (by rw [e1, h1]; ring)
    (by rw [e2, h2, hl2_2, hl3_2]; ring)
    (by rw [e3, h3, hl2_3, hl3_3]; ring)
    (by rw [e4, h4, hl2_4, hl3_4]; ring)
    (by rw [e5, h5, hl2_5, hl3_5]; ring)
  simpa only [zero_mul, add_zero] using hs

private theorem fundamentalCoeff_solve_rec6_rq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C2 C3 C4 C5 : R) (n : ℕ)
    (P0 P1 P2 P3 P4 P5 : R)
    (e0 : Polynomial.aeval x (fundamentalInitVec14 j) = P0)
    (e1 : Polynomial.aeval x (initVec14Step1 Polynomial.X j) = P1)
    (e2 : Polynomial.aeval x (initVec14Step2 Polynomial.X j) = P2)
    (e3 : Polynomial.aeval x (initVec14Step3 Polynomial.X j) = P3)
    (e4 : Polynomial.aeval x (initVec14Step4 Polynomial.X j) = P4)
    (e5 : Polynomial.aeval x (initVec14Step5 Polynomial.X j) = P5)
    (h0 : W * P0 = C0 + C2 + C3 + C4 + C5)
    (h1 : W * P1 =
      C0 + C2 * (x + 2 - r) + C3 * (x + 2 + r) +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) + C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2))
    (h2 : W * P2 =
      C0 +
        C2 * ((x ^ 2 + 6 * x + 7) - (2 * x + 4) * r) +
        C3 * ((x ^ 2 + 6 * x + 7) + (2 * x + 4) * r) +
        C4 * (((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) -
          (x ^ 2 + 4 * x + 4) * q) * ⅟2) +
        C5 * (((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) +
          (x ^ 2 + 4 * x + 4) * q) * ⅟2))
    (h3 : W * P3 =
      C0 +
        C2 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) - (3 * x ^ 2 + 14 * x + 15) * r) +
        C3 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + (3 * x ^ 2 + 14 * x + 15) * r) +
        C4 * (((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) -
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) * ⅟2) +
        C5 * (((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) +
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) * ⅟2))
    (h4 : W * P4 =
      C0 +
        C2 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) -
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        C3 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        C4 * (((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
            1150 * x ^ 2 + 716 * x + 194) -
          (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) * ⅟2) +
        C5 * (((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
            1150 * x ^ 2 + 716 * x + 194) +
          (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) * ⅟2))
    (h5 : W * P5 =
      C0 +
        C2 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) -
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        C3 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        C4 * (((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
            6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) -
          (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
            1303 * x ^ 2 + 790 * x + 209) * q) * ⅟2) +
        C5 * (((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
            6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) +
          (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
            1303 * x ^ 2 + 790 * x + 209) * q) * ⅟2)) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff j) =
      C0 + C2 * (x + 2 - r) ^ n + C3 * (x + 2 + r) ^ n +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n := by
  rcases eig_r_pows_pm x r hr (-1) neg_one_sq with ⟨hl2_2, hl2_3, hl2_4, hl2_5⟩
  rcases eig_r_pows_pm x r hr 1 (one_pow 2) with ⟨hl3_2, hl3_3, hl3_4, hl3_5⟩
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hl2_2 hl2_3 hl2_4 hl2_5
  simp only [one_mul] at hl3_2 hl3_3 hl3_4 hl3_5
  rcases eig_q_pows_pm x q hq (-1) neg_one_sq with ⟨hl4_2, hl4_3, hl4_4, hl4_5⟩
  rcases eig_q_pows_pm x q hq 1 (one_pow 2) with ⟨hl5_2, hl5_3, hl5_4, hl5_5⟩
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hl4_2 hl4_3 hl4_4 hl4_5
  simp only [one_mul] at hl5_2 hl5_3 hl5_4 hl5_5
  have hs := fundamentalCoeff_solve_rec6 x r q hr hq j W C0 0 C2 C3 C4 C5 n
    (by rw [e0, h0]; ring)
    (by rw [e1, h1]; ring)
    (by rw [e2, h2, hl2_2, hl3_2, hl4_2, hl5_2]; ring)
    (by rw [e3, h3, hl2_3, hl3_3, hl4_3, hl5_3]; ring)
    (by rw [e4, h4, hl2_4, hl3_4, hl4_4, hl5_4]; ring)
    (by rw [e5, h5, hl2_5, hl3_5, hl4_5, hl5_5]; ring)
  simpa only [zero_mul, add_zero] using hs

theorem stepEval_1 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 1) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 1) = 1 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 1) = x + 3 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 1) = x ^ 2 + 6 * x + 9 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 1) = x ^ 3 + 10 * x ^ 2 + 31 * x + 30 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 1) =
      x ^ 4 + 15 * x ^ 3 + 76 * x ^ 2 + 153 * x + 107 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_2 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 2) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 2) = 1 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 2) = x + 4 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 2) = x ^ 2 + 9 * x + 15 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 2) = x ^ 3 + 16 * x ^ 2 + 56 * x + 56 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 2) =
      x ^ 4 + 25 * x ^ 3 + 142 * x ^ 2 + 296 * x + 209 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_4 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 4) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 4) = 1 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 4) = 2 * x + 5 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 4) = 3 * x ^ 2 + 16 * x + 20 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 4) = 4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 4) =
      5 * x ^ 4 + 64 * x ^ 3 + 269 * x ^ 2 + 464 * x + 285 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_5 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 5) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 5) = 0 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 5) = 1 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 5) = 2 * x + 5 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 5) = 3 * x ^ 2 + 16 * x + 20 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 5) = 4 * x ^ 3 + 35 * x ^ 2 + 92 * x + 76 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_8 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 8) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 8) = 1 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 8) = x ^ 2 + 6 * x + 9 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 8) =
      x ^ 4 + 9 * x ^ 3 + 36 * x ^ 2 + 71 * x + 54 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 8) =
      x ^ 6 + 12 * x ^ 5 + 67 * x ^ 4 + 223 * x ^ 3 + 462 * x ^ 2 + 547 * x + 278 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 8) =
      x ^ 8 + 15 * x ^ 7 + 107 * x ^ 6 + 473 * x ^ 5 + 1417 * x ^ 4 + 2945 * x ^ 3 +
        4117 * x ^ 2 + 3475 * x + 1323 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_9 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 9) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 9) = 0 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 9) = 1 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 9) = x ^ 2 + 7 * x + 10 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 9) =
      x ^ 4 + 10 * x ^ 3 + 44 * x ^ 2 + 88 * x + 64 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 9) =
      x ^ 6 + 13 * x ^ 5 + 78 * x ^ 4 + 277 * x ^ 3 + 594 * x ^ 2 + 699 * x + 342 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_10 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 10) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 10) = 1 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 10) = x ^ 2 + 5 * x + 8 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 10) =
      x ^ 4 + 8 * x ^ 3 + 29 * x ^ 2 + 56 * x + 45 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 10) =
      x ^ 6 + 11 * x ^ 5 + 57 * x ^ 4 + 178 * x ^ 3 + 355 * x ^ 2 + 422 * x + 224 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 10) =
      x ^ 8 + 14 * x ^ 7 + 94 * x ^ 6 + 394 * x ^ 5 + 1127 * x ^ 4 + 2260 * x ^ 3 +
        3108 * x ^ 2 + 2650 * x + 1045 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_11 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 11) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 11) = 0 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 11) = 1 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 11) = x ^ 2 + 6 * x + 9 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 11) =
      x ^ 4 + 9 * x ^ 3 + 36 * x ^ 2 + 71 * x + 54 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 11) =
      x ^ 6 + 12 * x ^ 5 + 67 * x ^ 4 + 223 * x ^ 3 + 462 * x ^ 2 + 547 * x + 278 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem stepEval_12 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x (fundamentalInitVec14 12) = 0 ∧
    Polynomial.aeval x (initVec14Step1 Polynomial.X 12) = 0 ∧
    Polynomial.aeval x (initVec14Step2 Polynomial.X 12) = 1 ∧
    Polynomial.aeval x (initVec14Step3 Polynomial.X 12) = 3 * x + 6 ∧
    Polynomial.aeval x (initVec14Step4 Polynomial.X 12) = 6 * x ^ 2 + 25 * x + 26 ∧
    Polynomial.aeval x (initVec14Step5 Polynomial.X 12) =
      10 * x ^ 3 + 66 * x ^ 2 + 143 * x + 102 := by
  rw [fundamentalInitVec14_def, initVec14Step1_def, initVec14Step2_def, initVec14Step3_def,
    initVec14Step4_def, initVec14Step5_def]
  simp only [aeval_vec_eval, map_add, map_mul, map_pow, Polynomial.aeval_X,
    map_ofNat, map_one, map_zero, and_self]

theorem solve_rec6_r_coord {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C1 C2 C3 : R) (n : ℕ)
    (P0 P1 P2 P3 P4 P5 : R)
    (hst : Polynomial.aeval x (fundamentalInitVec14 j) = P0 ∧
      Polynomial.aeval x (initVec14Step1 Polynomial.X j) = P1 ∧
      Polynomial.aeval x (initVec14Step2 Polynomial.X j) = P2 ∧
      Polynomial.aeval x (initVec14Step3 Polynomial.X j) = P3 ∧
      Polynomial.aeval x (initVec14Step4 Polynomial.X j) = P4 ∧
      Polynomial.aeval x (initVec14Step5 Polynomial.X j) = P5)
    (h0 : W * P0 = C0 + C1 + C2 + C3)
    (h1 : W * P1 = C0 + C1 * (x + 1) + C2 * (x + 2 - r) + C3 * (x + 2 + r))
    (h2 : W * P2 =
      C0 + C1 * (x + 1) ^ 2 +
        C2 * ((x ^ 2 + 6 * x + 7) - (2 * x + 4) * r) +
        C3 * ((x ^ 2 + 6 * x + 7) + (2 * x + 4) * r))
    (h3 : W * P3 =
      C0 + C1 * (x + 1) ^ 3 +
        C2 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) - (3 * x ^ 2 + 14 * x + 15) * r) +
        C3 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + (3 * x ^ 2 + 14 * x + 15) * r))
    (h4 : W * P4 =
      C0 + C1 * (x + 1) ^ 4 +
        C2 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) -
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        C3 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r))
    (h5 : W * P5 =
      C0 + C1 * (x + 1) ^ 5 +
        C2 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) -
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        C3 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r)) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff j) =
      C0 + C1 * (x + 1) ^ n + C2 * (x + 2 - r) ^ n + C3 * (x + 2 + r) ^ n :=
  fundamentalCoeff_solve_rec6_r x r q hr hq j W C0 C1 C2 C3 n P0 P1 P2 P3 P4 P5
    hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2 h0 h1 h2 h3 h4 h5

theorem solve_rec6_rq_coord {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C2 C3 C4 C5 : R) (n : ℕ)
    (P0 P1 P2 P3 P4 P5 : R)
    (hst : Polynomial.aeval x (fundamentalInitVec14 j) = P0 ∧
      Polynomial.aeval x (initVec14Step1 Polynomial.X j) = P1 ∧
      Polynomial.aeval x (initVec14Step2 Polynomial.X j) = P2 ∧
      Polynomial.aeval x (initVec14Step3 Polynomial.X j) = P3 ∧
      Polynomial.aeval x (initVec14Step4 Polynomial.X j) = P4 ∧
      Polynomial.aeval x (initVec14Step5 Polynomial.X j) = P5)
    (h0 : W * P0 = C0 + C2 + C3 + C4 + C5)
    (h1 : 2 * (W * P1) =
      2 * C0 + 2 * C2 * (x + 2 - r) + 2 * C3 * (x + 2 + r) +
        C4 * (x ^ 2 + 4 * x + 4 - q) + C5 * (x ^ 2 + 4 * x + 4 + q))
    (h2 : 2 * (W * P2) =
      2 * C0 +
        2 * C2 * ((x ^ 2 + 6 * x + 7) - (2 * x + 4) * r) +
        2 * C3 * ((x ^ 2 + 6 * x + 7) + (2 * x + 4) * r) +
        C4 * ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) - (x ^ 2 + 4 * x + 4) * q) +
        C5 * ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) + (x ^ 2 + 4 * x + 4) * q))
    (h3 : 2 * (W * P3) =
      2 * C0 +
        2 * C2 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) - (3 * x ^ 2 + 14 * x + 15) * r) +
        2 * C3 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + (3 * x ^ 2 + 14 * x + 15) * r) +
        C4 * ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) -
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) +
        C5 * ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) +
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q))
    (h4 : 2 * (W * P4) =
      2 * C0 +
        2 * C2 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) -
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        2 * C3 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        C4 * ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
            1150 * x ^ 2 + 716 * x + 194) -
          (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) +
        C5 * ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
            1150 * x ^ 2 + 716 * x + 194) +
          (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q))
    (h5 : 2 * (W * P5) =
      2 * C0 +
        2 * C2 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) -
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        2 * C3 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        C4 * ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
            6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) -
          (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
            1303 * x ^ 2 + 790 * x + 209) * q) +
        C5 * ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
            6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) +
          (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
            1303 * x ^ 2 + 790 * x + 209) * q)) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff j) =
      C0 + C2 * (x + 2 - r) ^ n + C3 * (x + 2 + r) ^ n +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n := by
  have hhalf : ∀ A B : R, 2 * A = B → A = B * ⅟2 := fun A B hAB ↦ by
    calc
      A = (2 * A) * ⅟2 := by
        calc
          A = A * (2 * ⅟2) := by rw [mul_invOf_self, mul_one]
          _ = (2 * A) * ⅟2 := by ring
      _ = B * ⅟2 := by rw [hAB]
  have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  have hdistribute : ∀ A B C D1 D2 E1 E2 F1 F2 : R,
      (2 * A + 2 * B * C + 2 * D1 * D2 + E1 * E2 + F1 * F2) * ⅟2 =
        A + B * C + D1 * D2 + E1 * (E2 * ⅟2) + F1 * (F2 * ⅟2) := fun A B C D1 D2 E1 E2 F1 F2 ↦ by
    calc
      (2 * A + 2 * B * C + 2 * D1 * D2 + E1 * E2 + F1 * F2) * ⅟2
        = A * (2 * ⅟2) + (B * C) * (2 * ⅟2) + (D1 * D2) * (2 * ⅟2) +
            E1 * (E2 * ⅟2) + F1 * (F2 * ⅟2) := by ring
      _ = A + B * C + D1 * D2 + E1 * (E2 * ⅟2) + F1 * (F2 * ⅟2) := by
            rw [h22, mul_one, mul_one, mul_one]
  exact fundamentalCoeff_solve_rec6_rq x r q hr hq j W C0 C2 C3 C4 C5 n P0 P1 P2 P3 P4 P5
    hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2 h0
    (by rw [hhalf _ _ h1]; exact hdistribute _ _ _ _ _ _ _ _ _)
    (by rw [hhalf _ _ h2]; exact hdistribute _ _ _ _ _ _ _ _ _)
    (by rw [hhalf _ _ h3]; exact hdistribute _ _ _ _ _ _ _ _ _)
    (by rw [hhalf _ _ h4]; exact hdistribute _ _ _ _ _ _ _ _ _)
    (by rw [hhalf _ _ h5]; exact hdistribute _ _ _ _ _ _ _ _ _)

/-- Step-4 spectral target RHS for `solve_rec6_rq_coord_succ`. -/
@[expose] def rec6Step4Rhs {R : Type*} [CommRing R] (x r q C0 C2 C3 C4 C5 : R) : R :=
  2 * C0 +
    2 * C2 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) -
      (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
    2 * C3 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
      (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
    C4 * ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
        1150 * x ^ 2 + 716 * x + 194) -
      (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) +
    C5 * ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
        1150 * x ^ 2 + 716 * x + 194) +
      (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q)

/-- Unfolding equation for `rec6Step4Rhs`. -/
theorem rec6Step4Rhs_def {R : Type*} [CommRing R] (x r q C0 C2 C3 C4 C5 : R) :
    rec6Step4Rhs x r q C0 C2 C3 C4 C5 =
      2 * C0 +
        2 * C2 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) -
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        2 * C3 * ((x ^ 4 + 20 * x ^ 3 + 94 * x ^ 2 + 164 * x + 97) +
          (4 * x ^ 3 + 32 * x ^ 2 + 76 * x + 56) * r) +
        C4 * ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
            1150 * x ^ 2 + 716 * x + 194) -
          (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) +
        C5 * ((x ^ 8 + 12 * x ^ 7 + 70 * x ^ 6 + 256 * x ^ 5 + 634 * x ^ 4 + 1064 * x ^ 3 +
            1150 * x ^ 2 + 716 * x + 194) +
          (x ^ 6 + 10 * x ^ 5 + 46 * x ^ 4 + 122 * x ^ 3 + 190 * x ^ 2 + 160 * x + 56) * q) :=
  rfl

/-- Step-5 spectral target RHS for `solve_rec6_rq_coord_succ`. -/
@[expose] def rec6Step5Rhs {R : Type*} [CommRing R] (x r q C0 C2 C3 C4 C5 : R) : R :=
  2 * C0 +
    2 * C2 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) -
      (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
    2 * C3 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
      (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
    C4 * ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
        6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) -
      (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
        1303 * x ^ 2 + 790 * x + 209) * q) +
    C5 * ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
        6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) +
      (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
        1303 * x ^ 2 + 790 * x + 209) * q)

/-- Unfolding equation for `rec6Step5Rhs`. -/
theorem rec6Step5Rhs_def {R : Type*} [CommRing R] (x r q C0 C2 C3 C4 C5 : R) :
    rec6Step5Rhs x r q C0 C2 C3 C4 C5 =
      2 * C0 +
        2 * C2 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) -
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        2 * C3 * ((x ^ 5 + 30 * x ^ 4 + 210 * x ^ 3 + 600 * x ^ 2 + 765 * x + 362) +
          (5 * x ^ 4 + 60 * x ^ 3 + 234 * x ^ 2 + 372 * x + 209) * r) +
        C4 * ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
            6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) -
          (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
            1303 * x ^ 2 + 790 * x + 209) * q) +
        C5 * ((x ^ 10 + 15 * x ^ 9 + 110 * x ^ 8 + 515 * x ^ 7 + 1690 * x ^ 6 + 4024 * x ^ 5 +
            6955 * x ^ 4 + 8490 * x ^ 3 + 6905 * x ^ 2 + 3340 * x + 724) +
          (x ^ 8 + 13 * x ^ 7 + 80 * x ^ 6 + 301 * x ^ 5 + 748 * x ^ 4 + 1236 * x ^ 3 +
            1303 * x ^ 2 + 790 * x + 209) * q) :=
  rfl

/-- Step-6 spectral target RHS for `solve_rec6_rq_coord_succ`, factored out as a standalone
definition to keep theorem signatures compact. -/
@[expose] def rec6Step6Rhs {R : Type*} [CommRing R] (x r q C0 C2 C3 C4 C5 : R) : R :=
  2 * C0 +
    2 * C2 * ((x ^ 6 + 42 * x ^ 5 + 405 * x ^ 4 + 1668 * x ^ 3 + 3411 * x ^ 2 +
        3426 * x + 1351) -
      (6 * x ^ 5 + 100 * x ^ 4 + 564 * x ^ 3 + 1440 * x ^ 2 + 1718 * x + 780) * r) +
    2 * C3 * ((x ^ 6 + 42 * x ^ 5 + 405 * x ^ 4 + 1668 * x ^ 3 + 3411 * x ^ 2 +
        3426 * x + 1351) +
      (6 * x ^ 5 + 100 * x ^ 4 + 564 * x ^ 3 + 1440 * x ^ 2 + 1718 * x + 780) * r) +
    C4 * ((x ^ 12 + 18 * x ^ 11 + 159 * x ^ 10 + 906 * x ^ 9 + 3687 * x ^ 8 + 11220 * x ^ 7 +
        26007 * x ^ 6 + 45906 * x ^ 5 + 60693 * x ^ 4 + 58064 * x ^ 3 +
        37824 * x ^ 2 + 14958 * x + 2702) -
      (x ^ 10 + 16 * x ^ 9 + 123 * x ^ 8 + 594 * x ^ 7 + 1981 * x ^ 6 + 4728 * x ^ 5 +
        8097 * x ^ 4 + 9718 * x ^ 3 + 7743 * x ^ 2 + 3668 * x + 780) * q) +
    C5 * ((x ^ 12 + 18 * x ^ 11 + 159 * x ^ 10 + 906 * x ^ 9 + 3687 * x ^ 8 + 11220 * x ^ 7 +
        26007 * x ^ 6 + 45906 * x ^ 5 + 60693 * x ^ 4 + 58064 * x ^ 3 +
        37824 * x ^ 2 + 14958 * x + 2702) +
      (x ^ 10 + 16 * x ^ 9 + 123 * x ^ 8 + 594 * x ^ 7 + 1981 * x ^ 6 + 4728 * x ^ 5 +
        8097 * x ^ 4 + 9718 * x ^ 3 + 7743 * x ^ 2 + 3668 * x + 780) * q)

/-- Unfolding equation for `rec6Step6Rhs`. -/
theorem rec6Step6Rhs_def {R : Type*} [CommRing R] (x r q C0 C2 C3 C4 C5 : R) :
    rec6Step6Rhs x r q C0 C2 C3 C4 C5 =
      2 * C0 +
        2 * C2 * ((x ^ 6 + 42 * x ^ 5 + 405 * x ^ 4 + 1668 * x ^ 3 + 3411 * x ^ 2 +
            3426 * x + 1351) -
          (6 * x ^ 5 + 100 * x ^ 4 + 564 * x ^ 3 + 1440 * x ^ 2 + 1718 * x + 780) * r) +
        2 * C3 * ((x ^ 6 + 42 * x ^ 5 + 405 * x ^ 4 + 1668 * x ^ 3 + 3411 * x ^ 2 +
            3426 * x + 1351) +
          (6 * x ^ 5 + 100 * x ^ 4 + 564 * x ^ 3 + 1440 * x ^ 2 + 1718 * x + 780) * r) +
        C4 * ((x ^ 12 + 18 * x ^ 11 + 159 * x ^ 10 + 906 * x ^ 9 + 3687 * x ^ 8 + 11220 * x ^ 7 +
            26007 * x ^ 6 + 45906 * x ^ 5 + 60693 * x ^ 4 + 58064 * x ^ 3 +
            37824 * x ^ 2 + 14958 * x + 2702) -
          (x ^ 10 + 16 * x ^ 9 + 123 * x ^ 8 + 594 * x ^ 7 + 1981 * x ^ 6 + 4728 * x ^ 5 +
            8097 * x ^ 4 + 9718 * x ^ 3 + 7743 * x ^ 2 + 3668 * x + 780) * q) +
        C5 * ((x ^ 12 + 18 * x ^ 11 + 159 * x ^ 10 + 906 * x ^ 9 + 3687 * x ^ 8 + 11220 * x ^ 7 +
            26007 * x ^ 6 + 45906 * x ^ 5 + 60693 * x ^ 4 + 58064 * x ^ 3 +
            37824 * x ^ 2 + 14958 * x + 2702) +
          (x ^ 10 + 16 * x ^ 9 + 123 * x ^ 8 + 594 * x ^ 7 + 1981 * x ^ 6 + 4728 * x ^ 5 +
            8097 * x ^ 4 + 9718 * x ^ 3 + 7743 * x ^ 2 + 3668 * x + 780) * q) :=
  rfl

private theorem solve_rec6_rq_succ_base123 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C2 C3 C4 C5 l2 l3 l4 l5 : R)
    (hl2 : l2 = x + 2 - r) (hl3 : l3 = x + 2 + r)
    (hl4 : l4 = (x ^ 2 + 4 * x + 4 - q) * ⅟2)
    (hl5 : l5 = (x ^ 2 + 4 * x + 4 + q) * ⅟2)
    (P1 P2 P3 : R)
    (e1 : Polynomial.aeval x (initVec14Step1 Polynomial.X j) = P1)
    (e2 : Polynomial.aeval x (initVec14Step2 Polynomial.X j) = P2)
    (e3 : Polynomial.aeval x (initVec14Step3 Polynomial.X j) = P3)
    (h1 : 2 * (W * P1) =
      2 * C0 + 2 * C2 * (x + 2 - r) + 2 * C3 * (x + 2 + r) +
        C4 * (x ^ 2 + 4 * x + 4 - q) + C5 * (x ^ 2 + 4 * x + 4 + q))
    (h2 : 2 * (W * P2) =
      2 * C0 +
        2 * C2 * ((x ^ 2 + 6 * x + 7) - (2 * x + 4) * r) +
        2 * C3 * ((x ^ 2 + 6 * x + 7) + (2 * x + 4) * r) +
        C4 * ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) - (x ^ 2 + 4 * x + 4) * q) +
        C5 * ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) + (x ^ 2 + 4 * x + 4) * q))
    (h3 : 2 * (W * P3) =
      2 * C0 +
        2 * C2 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) - (3 * x ^ 2 + 14 * x + 15) * r) +
        2 * C3 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + (3 * x ^ 2 + 14 * x + 15) * r) +
        C4 * ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) -
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) +
        C5 * ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) +
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q)) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat 1).coeff j) =
      C0 + 0 * (x + 1) ^ 0 + (C2 * l2) * l2 ^ 0 + (C3 * l3) * l3 ^ 0 +
        (C4 * l4) * l4 ^ 0 + (C5 * l5) * l5 ^ 0 ∧
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat 2).coeff j) =
      C0 + 0 * (x + 1) ^ 1 + (C2 * l2) * l2 ^ 1 + (C3 * l3) * l3 ^ 1 +
        (C4 * l4) * l4 ^ 1 + (C5 * l5) * l5 ^ 1 ∧
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat 3).coeff j) =
      C0 + 0 * (x + 1) ^ 2 + (C2 * l2) * l2 ^ 2 + (C3 * l3) * l3 ^ 2 +
        (C4 * l4) * l4 ^ 2 + (C5 * l5) * l5 ^ 2 := by
  have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  have hhalf : ∀ A B : R, 2 * A = 2 * B → A = B := fun A B hAB ↦ by
    calc
      A = A * (2 * ⅟2) := by rw [h22, mul_one]
      _ = (2 * A) * ⅟2 := by ring
      _ = (2 * B) * ⅟2 := by rw [hAB]
      _ = B * (2 * ⅟2) := by ring
      _ = B := by rw [h22, mul_one]
  have hclear4 : ∀ E : R, C4 * (2 * (E * ⅟2)) = C4 * E := fun E ↦ by
    calc
      C4 * (2 * (E * ⅟2)) = C4 * E * (2 * ⅟2) := by ring
      _ = C4 * E := by rw [h22, mul_one]
  have hclear5 : ∀ E : R, C5 * (2 * (E * ⅟2)) = C5 * E := fun E ↦ by
    calc
      C5 * (2 * (E * ⅟2)) = C5 * E * (2 * ⅟2) := by ring
      _ = C5 * E := by rw [h22, mul_one]
  rcases eig_r_pows_pm x r hr (-1) neg_one_sq with ⟨hl2_2, hl2_3, _, _⟩
  rcases eig_r_pows_pm x r hr 1 (one_pow 2) with ⟨hl3_2, hl3_3, _, _⟩
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, ← hl2] at hl2_2 hl2_3
  simp only [one_mul, ← hl3] at hl3_2 hl3_3
  rcases eig_q_pows_pm x q hq (-1) neg_one_sq with ⟨hl4_2, hl4_3, _, _⟩
  rcases eig_q_pows_pm x q hq 1 (one_pow 2) with ⟨hl5_2, hl5_3, _, _⟩
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, ← hl4] at hl4_2 hl4_3
  simp only [one_mul, ← hl5] at hl5_2 hl5_3
  rcases iterConcat_coeffs_0_to_5 j with ⟨_, hv1c, hv2c, hv3c, _, _⟩
  have hdist : ∀ A B C D E : R,
      2 * (A + B + C + D + E) = 2 * A + 2 * B + 2 * C + 2 * D + 2 * E := fun A B C D E ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · apply hhalf
    rw [hv1c, e1, h1]
    have h4' : 2 * ((C4 * l4) * l4 ^ 0) = C4 * (x ^ 2 + 4 * x + 4 - q) := by
      calc
        2 * ((C4 * l4) * l4 ^ 0) = C4 * (x ^ 2 + 4 * x + 4 - q) * (2 * ⅟2) := by
          rw [hl4]; ring
        _ = C4 * (x ^ 2 + 4 * x + 4 - q) := by rw [h22, mul_one]
    have h5' : 2 * ((C5 * l5) * l5 ^ 0) = C5 * (x ^ 2 + 4 * x + 4 + q) := by
      calc
        2 * ((C5 * l5) * l5 ^ 0) = C5 * (x ^ 2 + 4 * x + 4 + q) * (2 * ⅟2) := by
          rw [hl5]; ring
        _ = C5 * (x ^ 2 + 4 * x + 4 + q) := by rw [h22, mul_one]
    rw [hdist, h4', h5', hl2, hl3]
    ring
  · apply hhalf
    rw [hv2c, e2, h2]
    have h2' : 2 * ((C2 * l2) * l2 ^ 1) = 2 * C2 * l2 ^ 2 := by ring
    have h3' : 2 * ((C3 * l3) * l3 ^ 1) = 2 * C3 * l3 ^ 2 := by ring
    have h4' : 2 * ((C4 * l4) * l4 ^ 1) = C4 * (2 * l4 ^ 2) := by ring
    have h5' : 2 * ((C5 * l5) * l5 ^ 1) = C5 * (2 * l5 ^ 2) := by ring
    rw [hdist, h2', h3', h4', h5', hl2_2, hl3_2, hl4_2, hl5_2, hclear4, hclear5]
    ring
  · apply hhalf
    rw [hv3c, e3, h3]
    have h2' : 2 * ((C2 * l2) * l2 ^ 2) = 2 * C2 * l2 ^ 3 := by ring
    have h3' : 2 * ((C3 * l3) * l3 ^ 2) = 2 * C3 * l3 ^ 3 := by ring
    have h4' : 2 * ((C4 * l4) * l4 ^ 2) = C4 * (2 * l4 ^ 3) := by ring
    have h5' : 2 * ((C5 * l5) * l5 ^ 2) = C5 * (2 * l5 ^ 3) := by ring
    rw [hdist, h2', h3', h4', h5', hl2_3, hl3_3, hl4_3, hl5_3, hclear4, hclear5]
    ring

private theorem solve_rec6_rq_succ_base456 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C2 C3 C4 C5 l2 l3 l4 l5 : R)
    (hl2 : l2 = x + 2 - r) (hl3 : l3 = x + 2 + r)
    (hl4 : l4 = (x ^ 2 + 4 * x + 4 - q) * ⅟2)
    (hl5 : l5 = (x ^ 2 + 4 * x + 4 + q) * ⅟2)
    (P0 P1 P2 P3 P4 P5 : R)
    (hst : Polynomial.aeval x (fundamentalInitVec14 j) = P0 ∧
      Polynomial.aeval x (initVec14Step1 Polynomial.X j) = P1 ∧
      Polynomial.aeval x (initVec14Step2 Polynomial.X j) = P2 ∧
      Polynomial.aeval x (initVec14Step3 Polynomial.X j) = P3 ∧
      Polynomial.aeval x (initVec14Step4 Polynomial.X j) = P4 ∧
      Polynomial.aeval x (initVec14Step5 Polynomial.X j) = P5)
    (h4 : 2 * (W * P4) = rec6Step4Rhs x r q C0 C2 C3 C4 C5)
    (h5 : 2 * (W * P5) = rec6Step5Rhs x r q C0 C2 C3 C4 C5)
    (h6 : 2 * (W * ((x ^ 2 + 7 * x + 10) * P5 - (4 * x ^ 3 + 24 * x ^ 2 + 50 * x + 35) * P4 +
        (6 * x ^ 4 + 39 * x ^ 3 + 99 * x ^ 2 + 116 * x + 52) * P3 -
        (4 * x ^ 5 + 30 * x ^ 4 + 92 * x ^ 3 + 143 * x ^ 2 + 112 * x + 35) * P2 +
        (x ^ 6 + 10 * x ^ 5 + 39 * x ^ 4 + 77 * x ^ 3 + 82 * x ^ 2 + 45 * x + 10) * P1 -
        (x + 1) ^ 6 * P0)) = rec6Step6Rhs x r q C0 C2 C3 C4 C5) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat 4).coeff j) =
      C0 + 0 * (x + 1) ^ 3 + (C2 * l2) * l2 ^ 3 + (C3 * l3) * l3 ^ 3 +
        (C4 * l4) * l4 ^ 3 + (C5 * l5) * l5 ^ 3 ∧
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat 5).coeff j) =
      C0 + 0 * (x + 1) ^ 4 + (C2 * l2) * l2 ^ 4 + (C3 * l3) * l3 ^ 4 +
        (C4 * l4) * l4 ^ 4 + (C5 * l5) * l5 ^ 4 ∧
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat 6).coeff j) =
      C0 + 0 * (x + 1) ^ 5 + (C2 * l2) * l2 ^ 5 + (C3 * l3) * l3 ^ 5 +
        (C4 * l4) * l4 ^ 5 + (C5 * l5) * l5 ^ 5 := by
  have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  have hhalf : ∀ A B : R, 2 * A = 2 * B → A = B := fun A B hAB ↦ by
    calc
      A = A * (2 * ⅟2) := by rw [h22, mul_one]
      _ = (2 * A) * ⅟2 := by ring
      _ = (2 * B) * ⅟2 := by rw [hAB]
      _ = B * (2 * ⅟2) := by ring
      _ = B := by rw [h22, mul_one]
  have hclear4 : ∀ E : R, C4 * (2 * (E * ⅟2)) = C4 * E := fun E ↦ by
    calc
      C4 * (2 * (E * ⅟2)) = C4 * E * (2 * ⅟2) := by ring
      _ = C4 * E := by rw [h22, mul_one]
  have hclear5 : ∀ E : R, C5 * (2 * (E * ⅟2)) = C5 * E := fun E ↦ by
    calc
      C5 * (2 * (E * ⅟2)) = C5 * E * (2 * ⅟2) := by ring
      _ = C5 * E := by rw [h22, mul_one]
  rcases eig_r_pows_pm x r hr (-1) neg_one_sq with ⟨_, _, hl2_4, hl2_5⟩
  rcases eig_r_pows_pm x r hr 1 (one_pow 2) with ⟨_, _, hl3_4, hl3_5⟩
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, ← hl2] at hl2_4 hl2_5
  simp only [one_mul, ← hl3] at hl3_4 hl3_5
  rcases eig_q_pows_pm x q hq (-1) neg_one_sq with ⟨_, _, hl4_4, hl4_5⟩
  rcases eig_q_pows_pm x q hq 1 (one_pow 2) with ⟨_, _, hl5_4, hl5_5⟩
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, ← hl4] at hl4_4 hl4_5
  simp only [one_mul, ← hl5] at hl5_4 hl5_5
  have hl2_6 := eig_r_pow6_pm x r hr (-1) neg_one_sq
  have hl3_6 := eig_r_pow6_pm x r hr 1 (one_pow 2)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, ← hl2] at hl2_6
  simp only [one_mul, ← hl3] at hl3_6
  have hl4_6 := eig_q_pow6_pm x q hq (-1) neg_one_sq
  have hl5_6 := eig_q_pow6_pm x q hq 1 (one_pow 2)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, ← hl4] at hl4_6
  simp only [one_mul, ← hl5] at hl5_6
  rcases iterConcat_coeffs_0_to_5 j with ⟨hv0, hv1c, hv2c, hv3c, hv4c, hv5c⟩
  have hv6 : (fundamentalTangle.iterConcat 6).coeff j =
      (Polynomial.X ^ 2 + 7 * Polynomial.X + 10) * (fundamentalTangle.iterConcat 5).coeff j +
      -(4 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 + 50 * Polynomial.X + 35) *
        (fundamentalTangle.iterConcat 4).coeff j +
      (6 * Polynomial.X ^ 4 + 39 * Polynomial.X ^ 3 + 99 * Polynomial.X ^ 2 +
        116 * Polynomial.X + 52) * (fundamentalTangle.iterConcat 3).coeff j +
      -(4 * Polynomial.X ^ 5 + 30 * Polynomial.X ^ 4 + 92 * Polynomial.X ^ 3 +
        143 * Polynomial.X ^ 2 + 112 * Polynomial.X + 35) *
        (fundamentalTangle.iterConcat 2).coeff j +
      (Polynomial.X ^ 6 + 10 * Polynomial.X ^ 5 + 39 * Polynomial.X ^ 4 +
        77 * Polynomial.X ^ 3 + 82 * Polynomial.X ^ 2 + 45 * Polynomial.X + 10) *
        (fundamentalTangle.iterConcat 1).coeff j +
      -(Polynomial.X + 1) ^ 6 * (fundamentalTangle.iterConcat 0).coeff j := by
    have hvec : ∀ m, (fundamentalTangle.iterConcat m).coeff j =
        (((statesMatrix14 Polynomial.X) ^ m).mulVec fundamentalInitVec14) j := fun m ↦
      congrFun (fundamentalTangle_iterConcat_bracketVec m) j
    rw [hvec 6, hvec 5, hvec 4, hvec 3, hvec 2, hvec 1, hvec 0]
    simpa only [Nat.zero_add] using statesMatrix14_rec6 Polynomial.X j 0
  have hdist : ∀ A B C D E : R,
      2 * (A + B + C + D + E) = 2 * A + 2 * B + 2 * C + 2 * D + 2 * E := fun A B C D E ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · apply hhalf
    rw [hv4c, hst.2.2.2.2.1, h4, rec6Step4Rhs_def]
    have h2' : 2 * ((C2 * l2) * l2 ^ 3) = 2 * C2 * l2 ^ 4 := by ring
    have h3' : 2 * ((C3 * l3) * l3 ^ 3) = 2 * C3 * l3 ^ 4 := by ring
    have h4' : 2 * ((C4 * l4) * l4 ^ 3) = C4 * (2 * l4 ^ 4) := by ring
    have h5' : 2 * ((C5 * l5) * l5 ^ 3) = C5 * (2 * l5 ^ 4) := by ring
    rw [hdist, h2', h3', h4', h5', hl2_4, hl3_4, hl4_4, hl5_4, hclear4, hclear5]
    ring
  · apply hhalf
    rw [hv5c, hst.2.2.2.2.2, h5, rec6Step5Rhs_def]
    have h2' : 2 * ((C2 * l2) * l2 ^ 4) = 2 * C2 * l2 ^ 5 := by ring
    have h3' : 2 * ((C3 * l3) * l3 ^ 4) = 2 * C3 * l3 ^ 5 := by ring
    have h4' : 2 * ((C4 * l4) * l4 ^ 4) = C4 * (2 * l4 ^ 5) := by ring
    have h5' : 2 * ((C5 * l5) * l5 ^ 4) = C5 * (2 * l5 ^ 5) := by ring
    rw [hdist, h2', h3', h4', h5', hl2_5, hl3_5, hl4_5, hl5_5, hclear4, hclear5]
    ring
  · apply hhalf
    have hv6x := congrArg (Polynomial.aeval x) hv6
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
      map_ofNat, map_one, neg_mul, ← sub_eq_add_neg] at hv6x
    rw [hv0, hv1c, hv2c, hv3c, hv4c, hv5c,
      hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2] at hv6x
    rw [hv6x, h6, rec6Step6Rhs_def]
    have h2' : 2 * ((C2 * l2) * l2 ^ 5) = 2 * C2 * l2 ^ 6 := by ring
    have h3' : 2 * ((C3 * l3) * l3 ^ 5) = 2 * C3 * l3 ^ 6 := by ring
    have h4' : 2 * ((C4 * l4) * l4 ^ 5) = C4 * (2 * l4 ^ 6) := by ring
    have h5' : 2 * ((C5 * l5) * l5 ^ 5) = C5 * (2 * l5 ^ 6) := by ring
    rw [hdist, h2', h3', h4', h5', hl2_6, hl3_6, hl4_6, hl5_6, hclear4, hclear5]
    ring

/-- Shifted (`n + 1`) spectral closed-form solver for the 6-term recurrence when `q`-eigenvalues
appear and `n = 0` has a generalized-eigenspace boundary term. -/
theorem solve_rec6_rq_coord_succ {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12)
    (j : Fin 14) (W C0 C2 C3 C4 C5 : R) (n : ℕ)
    (P0 P1 P2 P3 P4 P5 : R)
    (hst : Polynomial.aeval x (fundamentalInitVec14 j) = P0 ∧
      Polynomial.aeval x (initVec14Step1 Polynomial.X j) = P1 ∧
      Polynomial.aeval x (initVec14Step2 Polynomial.X j) = P2 ∧
      Polynomial.aeval x (initVec14Step3 Polynomial.X j) = P3 ∧
      Polynomial.aeval x (initVec14Step4 Polynomial.X j) = P4 ∧
      Polynomial.aeval x (initVec14Step5 Polynomial.X j) = P5)
    (h1 : 2 * (W * P1) =
      2 * C0 + 2 * C2 * (x + 2 - r) + 2 * C3 * (x + 2 + r) +
        C4 * (x ^ 2 + 4 * x + 4 - q) + C5 * (x ^ 2 + 4 * x + 4 + q))
    (h2 : 2 * (W * P2) =
      2 * C0 +
        2 * C2 * ((x ^ 2 + 6 * x + 7) - (2 * x + 4) * r) +
        2 * C3 * ((x ^ 2 + 6 * x + 7) + (2 * x + 4) * r) +
        C4 * ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) - (x ^ 2 + 4 * x + 4) * q) +
        C5 * ((x ^ 4 + 6 * x ^ 3 + 18 * x ^ 2 + 26 * x + 14) + (x ^ 2 + 4 * x + 4) * q))
    (h3 : 2 * (W * P3) =
      2 * C0 +
        2 * C2 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) - (3 * x ^ 2 + 14 * x + 15) * r) +
        2 * C3 * ((x ^ 3 + 12 * x ^ 2 + 33 * x + 26) + (3 * x ^ 2 + 14 * x + 15) * r) +
        C4 * ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) -
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q) +
        C5 * ((x ^ 6 + 9 * x ^ 5 + 39 * x ^ 4 + 103 * x ^ 3 + 165 * x ^ 2 + 144 * x + 52) +
          (x ^ 4 + 7 * x ^ 3 + 21 * x ^ 2 + 29 * x + 15) * q))
    (h4 : 2 * (W * P4) = rec6Step4Rhs x r q C0 C2 C3 C4 C5)
    (h5 : 2 * (W * P5) = rec6Step5Rhs x r q C0 C2 C3 C4 C5)
    (h6 : 2 * (W * ((x ^ 2 + 7 * x + 10) * P5 - (4 * x ^ 3 + 24 * x ^ 2 + 50 * x + 35) * P4 +
        (6 * x ^ 4 + 39 * x ^ 3 + 99 * x ^ 2 + 116 * x + 52) * P3 -
        (4 * x ^ 5 + 30 * x ^ 4 + 92 * x ^ 3 + 143 * x ^ 2 + 112 * x + 35) * P2 +
        (x ^ 6 + 10 * x ^ 5 + 39 * x ^ 4 + 77 * x ^ 3 + 82 * x ^ 2 + 45 * x + 10) * P1 -
        (x + 1) ^ 6 * P0)) = rec6Step6Rhs x r q C0 C2 C3 C4 C5) :
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat (n + 1)).coeff j) =
      C0 + C2 * (x + 2 - r) ^ (n + 1) + C3 * (x + 2 + r) ^ (n + 1) +
        C4 * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ (n + 1) +
        C5 * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ (n + 1) := by
  generalize hl2 : x + 2 - r = l2, hl3 : x + 2 + r = l3,
    hl4 : (x ^ 2 + 4 * x + 4 - q) * ⅟2 = l4, hl5 : (x ^ 2 + 4 * x + 4 + q) * ⅟2 = l5
  rcases solve_rec6_rq_succ_base123 x r q hr hq j W C0 C2 C3 C4 C5 l2 l3 l4 l5
    hl2.symm hl3.symm hl4.symm hl5.symm P1 P2 P3
    hst.2.1 hst.2.2.1 hst.2.2.2.1 h1 h2 h3 with ⟨hb0, hb1, hb2⟩
  rcases solve_rec6_rq_succ_base456 x r q hr hq j W C0 C2 C3 C4 C5 l2 l3 l4 l5
    hl2.symm hl3.symm hl4.symm hl5.symm P0 P1 P2 P3 P4 P5
    hst h4 h5 h6 with ⟨hb3, hb4, hb5⟩
  have hs := rec6_unique (x ^ 2 + 7 * x + 10)
    (-(4 * x ^ 3 + 24 * x ^ 2 + 50 * x + 35))
    (6 * x ^ 4 + 39 * x ^ 3 + 99 * x ^ 2 + 116 * x + 52)
    (-(4 * x ^ 5 + 30 * x ^ 4 + 92 * x ^ 3 + 143 * x ^ 2 + 112 * x + 35))
    (x ^ 6 + 10 * x ^ 5 + 39 * x ^ 4 + 77 * x ^ 3 + 82 * x ^ 2 + 45 * x + 10)
    (-(x + 1) ^ 6)
    (fun k ↦ W * Polynomial.aeval x ((fundamentalTangle.iterConcat (k + 1)).coeff j))
    (fun k ↦ C0 + 0 * (x + 1) ^ k + (C2 * l2) * l2 ^ k + (C3 * l3) * l3 ^ k +
      (C4 * l4) * l4 ^ k + (C5 * l5) * l5 ^ k)
    (fun k ↦ by
      have hvec : ∀ m, (fundamentalTangle.iterConcat m).coeff j =
          (((statesMatrix14 Polynomial.X) ^ m).mulVec fundamentalInitVec14) j := fun m ↦
        congrFun (fundamentalTangle_iterConcat_bracketVec m) j
      have hrec := statesMatrix14_rec6 Polynomial.X j (k + 1)
      have hrec' : (fundamentalTangle.iterConcat (k + 6 + 1)).coeff j =
          (Polynomial.X ^ 2 + 7 * Polynomial.X + 10) *
            (fundamentalTangle.iterConcat (k + 5 + 1)).coeff j +
          -(4 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 + 50 * Polynomial.X + 35) *
            (fundamentalTangle.iterConcat (k + 4 + 1)).coeff j +
          (6 * Polynomial.X ^ 4 + 39 * Polynomial.X ^ 3 + 99 * Polynomial.X ^ 2 +
            116 * Polynomial.X + 52) *
            (fundamentalTangle.iterConcat (k + 3 + 1)).coeff j +
          -(4 * Polynomial.X ^ 5 + 30 * Polynomial.X ^ 4 + 92 * Polynomial.X ^ 3 +
            143 * Polynomial.X ^ 2 + 112 * Polynomial.X + 35) *
            (fundamentalTangle.iterConcat (k + 2 + 1)).coeff j +
          (Polynomial.X ^ 6 + 10 * Polynomial.X ^ 5 + 39 * Polynomial.X ^ 4 +
            77 * Polynomial.X ^ 3 + 82 * Polynomial.X ^ 2 + 45 * Polynomial.X + 10) *
            (fundamentalTangle.iterConcat (k + 1 + 1)).coeff j +
          -(Polynomial.X + 1) ^ 6 * (fundamentalTangle.iterConcat (k + 1)).coeff j := by
        rw [hvec (k + 6 + 1), hvec (k + 5 + 1), hvec (k + 4 + 1), hvec (k + 3 + 1),
          hvec (k + 2 + 1), hvec (k + 1 + 1), hvec (k + 1)]
        simpa only [Nat.add_right_comm] using hrec
      have hrecx := congrArg (Polynomial.aeval x) hrec'
      simp only [map_add, map_neg, map_mul, map_pow, Polynomial.aeval_X,
        map_ofNat, map_one] at hrecx
      rw [hrecx]; ring)
    (fun k ↦ by
      simpa only [hl2, hl3, hl4, hl5] using
        spectral_comb_rec6 x r q hr hq C0 0 (C2 * l2) (C3 * l3) (C4 * l4) (C5 * l5) k)
    hb0 hb1 hb2 hb3 hb4 hb5 n
  calc
    W * Polynomial.aeval x ((fundamentalTangle.iterConcat (n + 1)).coeff j)
      = C0 + 0 * (x + 1) ^ n + (C2 * l2) * l2 ^ n + (C3 * l3) * l3 ^ n +
          (C4 * l4) * l4 ^ n + (C5 * l5) * l5 ^ n := hs
    _ = C0 + C2 * l2 ^ (n + 1) + C3 * l3 ^ (n + 1) +
          C4 * l4 ^ (n + 1) + C5 * l5 ^ (n + 1) := by ring


end RecurrenceSolver

end Papers.arxiv_2508_10410
