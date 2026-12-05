module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengya He, Yaping Mao, "On the set-coloring
   Ramsey numbers of graphs", arXiv:2505.20652 (v1), https://arxiv.org/abs/2505.20652v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Quadratic and Degree-Sum Bounds for the Path Turán Induction

This module proves under standard Lean axioms the elementary quadratic and degree-sum inequalities
used in the Chvátal non-Hamiltonian and longest-cycle case analyses of
`Papers.arxiv_2505_20652.PathTuran`, `Papers.arxiv_2505_20652.PathTuranCycles`, and
`Papers.arxiv_2505_20652.PathTuranLongCycle`.

## Main declarations

- `Papers.arxiv_2505_20652.chvatal_i_lt_p`
- `Papers.arxiv_2505_20652.card_B_le_pred`
- `Papers.arxiv_2505_20652.chvatal_HB_one_contradiction`
- `Papers.arxiv_2505_20652.chvatal_HB_two_contradiction`
- `Papers.arxiv_2505_20652.chvatal_HB_contradiction`
- `Papers.arxiv_2505_20652.cycle_R_core_arith`
- `Papers.arxiv_2505_20652.cycle_R_large_n_arith`

## Source correspondence

Internal arithmetic helpers supporting `Papers.arxiv_2505_20652.two_mul_extremalNumber_pathGraph`
for Section 2.1, `\label{Kopylov 1977}` (lines 265–268) of
`main.tex` (`arXiv:2505.20652v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_20652

private lemma nat_le_int {a b : ℕ} (h : a ≤ b) : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr h

/-- If a graph on `k - 1` vertices has `twoE > (k - 1) * (k - 2) - p * (k - 1 - p)` twice-edges and
`u ≥ i` vertices of degree at most `i` (`1 ≤ i`, `2 * i < k - 1`) satisfying the missing-degree
bound `hmiss`, then `i < p`. -/
lemma chvatal_i_lt_p {k p i u twoE : ℕ}
    (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hi1 : 1 ≤ i) (hi2 : 2 * i < k - 1) (hiu : i ≤ u) (hu_le : u ≤ k - 1)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) < twoE)
    (hmiss : u * (k - 2 - i) + ((k - 1 - u) * u - u * i) ≤ (k - 1) * (k - 2) - twoE) :
    i < p := by
  have hp_ub : 2 * p ≤ k - 2 := by clear hgt hmiss; omega
  have hi_le_k2 : i ≤ k - 2 := by clear hgt hmiss; omega
  have h3i_le : 3 * i ≤ 2 * k - 3 := by clear hgt hmiss; omega
  have htwoE_le : twoE ≤ (k - 1) * (k - 2) := by
    by_contra hbig; push Not at hbig
    have h0 : (k - 1) * (k - 2) - twoE = 0 := Nat.sub_eq_zero_of_le (by clear hgt hmiss; omega)
    rw [h0] at hmiss
    have hpos : 0 < u * (k - 2 - i) :=
      Nat.mul_pos (by clear hgt hmiss; omega) (by clear hgt hmiss; omega)
    clear hgt; omega
  have hmiss_ge_quad : i * (2 * k - 3 - 3 * i) ≤ (k - 1) * (k - 2) - twoE := by
    have hstep2 : i * (2 * k - 3 - 3 * i) ≤
        u * (k - 2 - i) + ((k - 1 - u) * u - u * i) := by
      have hz_i0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
      by_cases hdiff2 : i ≤ k - 1 - u
      · have hsub_ui : u * i ≤ (k - 1 - u) * u := by
          calc u * i ≤ u * (k - 1 - u) := Nat.mul_le_mul_left u hdiff2
            _ = (k - 1 - u) * u := mul_comm _ _
        have hz1 : (i : ℤ) ≤ (u : ℤ) := nat_le_int hiu
        have hz2 : (i : ℤ) ≤ (k : ℤ) - 1 - (u : ℤ) := by
          have := nat_le_int hdiff2
          zify [(show 1 ≤ k by clear hgt hmiss; omega), hu_le] at this
          linarith
        have hz_2i : 2 * (i : ℤ) ≤ (k : ℤ) - 2 := by
          have := nat_le_int (show 2 * i ≤ k - 2 by clear hgt hmiss; omega)
          zify [(show 2 ≤ k by clear hgt hmiss; omega)] at this; exact this
        by_contra hlt; push Not at hlt
        zify [hi1, hiu, hu_le, hi_le_k2, h3i_le, hsub_ui,
          (show 1 ≤ k by clear hgt hmiss; omega), (show 2 ≤ k by clear hgt hmiss; omega),
          (show 3 ≤ 2 * k by clear hgt hmiss; omega)] at hlt
        clear hk hp2 hp_lt hi1 hi2 hiu hu_le hgt hmiss hp_ub hi_le_k2 h3i_le
          htwoE_le hdiff2 hsub_ui
        nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2),
          mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz_2i)]
      · have hu_big : k - i ≤ u := by clear hgt hmiss; omega
        have h1 : (k - i) * (k - 2 - i) ≤ u * (k - 2 - i) := Nat.mul_le_mul_right _ hu_big
        have h2 : i * (2 * k - 3 - 3 * i) ≤ (k - i) * (k - 2 - i) := by
          have hi_k : i ≤ k := by clear hgt hmiss; omega
          have hz_k2i : 2 * (i : ℤ) ≤ (k : ℤ) - 2 := by
            have := nat_le_int (show 2 * i ≤ k - 2 by clear hgt hmiss; omega)
            zify [(show 2 ≤ k by clear hgt hmiss; omega)] at this; exact this
          by_contra hlt; push Not at hlt
          zify [hi1, hi_k, hi_le_k2, h3i_le,
            (show 2 ≤ k by clear hgt hmiss; omega), (show 3 ≤ 2 * k by clear hgt hmiss; omega)]
            at hlt
          clear hk hp2 hp_lt hi1 hi2 hiu hu_le hgt hmiss hp_ub hi_le_k2 h3i_le
            htwoE_le hdiff2 hu_big h1 hi_k
          nlinarith [mul_nonneg (sub_nonneg.mpr hz_k2i)
            (show (0 : ℤ) ≤ (k : ℤ) - 2 * (i : ℤ) - 1 by linarith)]
        omega
    exact hstep2.trans hmiss
  have hp_quad_le : p * (k - 1 - p) ≤ (k - 1) * (k - 2) :=
    (Nat.mul_le_mul (by clear hgt hmiss; omega : p ≤ k - 2)
      (by clear hgt hmiss; omega : k - 1 - p ≤ k - 1)).trans (mul_comm _ _).le
  have hgt' : (k - 1) * (k - 2) < twoE + p * (k - 1 - p) :=
    (Nat.sub_lt_iff_lt_add hp_quad_le).mp hgt
  have hmiss' : i * (2 * k - 3 - 3 * i) + twoE ≤ (k - 1) * (k - 2) :=
    (Nat.le_sub_iff_add_le htwoE_le).mp hmiss_ge_quad
  by_contra hle_p; push Not at hle_p
  have hk1 : 1 ≤ k := by clear hgt hmiss hgt' hmiss'; omega
  have hk2 : 2 ≤ k := by clear hgt hmiss hgt' hmiss'; omega
  have h2k3 : 3 ≤ 2 * k := by clear hgt hmiss hgt' hmiss'; omega
  have hpk1 : p ≤ k - 1 := by clear hgt hmiss hgt' hmiss'; omega
  have h2i_ub : 2 * i ≤ k - 2 := by clear hgt hmiss hgt' hmiss'; omega
  have hz_2p : 2 * (p : ℤ) ≤ (k : ℤ) - 2 := by
    have := nat_le_int hp_ub; zify [hk2] at this; exact this
  have hz_2i : 2 * (i : ℤ) ≤ (k : ℤ) - 2 := by
    have := nat_le_int h2i_ub; zify [hk2] at this; exact this
  have hz_pi : (p : ℤ) ≤ (i : ℤ) := nat_le_int hle_p
  have hz_p2 : (2 : ℤ) ≤ (p : ℤ) := nat_le_int hp2
  zify [hi1, hp2, h3i_le, hpk1, hk1, hk2, h2k3] at hgt' hmiss'
  clear hk hp2 hp_lt hi1 hi2 hiu hu_le hgt hmiss hp_ub hi_le_k2 h3i_le
    htwoE_le hmiss_ge_quad hp_quad_le hle_p hk1 hk2 h2k3 hpk1 h2i_ub
  nlinarith [sq_nonneg ((i : ℤ) - (p : ℤ)),
    mul_nonneg (show (0 : ℤ) ≤ 2 * (i : ℤ) - (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (i : ℤ) by linarith)]

/-- Upper bound `b ≤ p - 1` on the cardinality `b` of vertices of degree at most `p - 1` in a
graph on `k - 1` vertices whose twice-edge count exceeds `(k - 1) * (k - 2) - p * (k - 1 - p)`. -/
lemma card_B_le_pred {k p b twoE : ℕ}
    (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2) (hb1 : 1 ≤ b) (hb_le : b ≤ k - 1)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) < twoE)
    (hmiss : b * (k - 2 - (p - 1)) + ((k - 1 - b) * b - b * (p - 1)) ≤ (k - 1) * (k - 2) - twoE) :
    b ≤ p - 1 := by
  have hp_ub : 2 * p ≤ k - 2 := by clear hgt hmiss; omega
  have htwoE_le : twoE ≤ (k - 1) * (k - 2) := by
    by_contra hbig; push Not at hbig
    have h0 : (k - 1) * (k - 2) - twoE = 0 := Nat.sub_eq_zero_of_le (by clear hgt hmiss; omega)
    rw [h0] at hmiss
    have hpos : 0 < b * (k - 2 - (p - 1)) :=
      Nat.mul_pos (by clear hgt hmiss; omega) (by clear hgt hmiss; omega)
    clear hgt; omega
  have hp_quad_le : p * (k - 1 - p) ≤ (k - 1) * (k - 2) :=
    (Nat.mul_le_mul (by clear hgt hmiss; omega : p ≤ k - 2)
      (by clear hgt hmiss; omega : k - 1 - p ≤ k - 1)).trans (mul_comm _ _).le
  have hgt' : (k - 1) * (k - 2) < twoE + p * (k - 1 - p) :=
    (Nat.sub_lt_iff_lt_add hp_quad_le).mp hgt
  by_contra hge_p; push Not at hge_p
  have hk1 : 1 ≤ k := by clear hgt hmiss hgt'; omega
  have hk2 : 2 ≤ k := by clear hgt hmiss hgt'; omega
  have hpk1 : p ≤ k - 1 := by clear hgt hmiss hgt'; omega
  have hz_2p : 2 * (p : ℤ) ≤ (k : ℤ) - 2 := by
    have := nat_le_int hp_ub; zify [hk2] at this; exact this
  have hz_pk1 : (p : ℤ) ≤ (k : ℤ) - 1 := by
    have := nat_le_int hpk1; zify [hk1] at this; exact this
  by_cases hb_big : k - p + 1 ≤ b
  · have h1 : (k - p + 1) * (k - 1 - p) ≤ (k - 1) * (k - 2) - twoE := by
      have : (k - p + 1) * (k - 1 - p) ≤ b * (k - 2 - (p - 1)) :=
        Nat.mul_le_mul hb_big (by clear hgt hmiss hgt'; omega)
      clear hgt hgt'; omega
    have h1' : (k - p + 1) * (k - 1 - p) + twoE ≤ (k - 1) * (k - 2) :=
      (Nat.le_sub_iff_add_le htwoE_le).mp h1
    zify [hp2, hpk1, hk1, hk2, (show p ≤ k by clear hgt hmiss hgt' h1 h1'; omega)] at hgt' h1'
    clear hk hp2 hp_lt hb1 hb_le hgt hmiss hp_ub htwoE_le hp_quad_le hge_p
      hk1 hk2 hpk1 hb_big h1
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (k : ℤ) - 1 - (p : ℤ) by linarith)]
  · have hsub_le : b * (p - 1) ≤ (k - 1 - b) * b := by
      calc b * (p - 1) ≤ b * (k - 1 - b) := Nat.mul_le_mul_left b (by clear hgt hmiss hgt'; omega)
        _ = (k - 1 - b) * b := mul_comm _ _
    have hmiss' : b * (k - 2 - (p - 1)) + ((k - 1 - b) * b - b * (p - 1)) + twoE ≤
        (k - 1) * (k - 2) := (Nat.le_sub_iff_add_le htwoE_le).mp hmiss
    have hp1 : 1 ≤ p := by clear hgt hmiss hgt' hmiss'; omega
    have hp1_k2 : p - 1 ≤ k - 2 := by clear hgt hmiss hgt' hmiss'; omega
    have hz_pb : (p : ℤ) ≤ (b : ℤ) := nat_le_int (by clear hgt hmiss hgt' hmiss'; omega)
    have hz_kpb : (b : ℤ) ≤ (k : ℤ) - (p : ℤ) := by
      have := nat_le_int (show b ≤ k - p by clear hgt hmiss hgt' hmiss'; omega)
      zify [(show p ≤ k by clear hgt hmiss hgt' hmiss'; omega)] at this; exact this
    have hz_b0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    have hz_p2 : (2 : ℤ) ≤ (p : ℤ) := nat_le_int hp2
    zify [hp2, hp1, hb_le, hsub_le, hpk1, hk1, hk2, hp1_k2] at hgt' hmiss'
    clear hk hp2 hp_lt hb1 hb_le hgt hmiss hp_ub htwoE_le hp_quad_le hge_p
      hk1 hk2 hpk1 hb_big hsub_le hp1 hp1_k2
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (k : ℤ) - 1 - (p : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) by linarith)
      (show (0 : ℤ) ≤ (k : ℤ) - (p : ℤ) - (b : ℤ) by linarith)]

private lemma chvatal_p_bounds {k p : ℕ} (hk : 5 ≤ k) (_hp2 : 2 ≤ p) (hp_lt : p < k / 2) :
    1 ≤ k ∧ 2 ≤ k ∧ 3 ≤ k ∧ 1 ≤ p ∧ p ≤ k - 1 ∧
      2 * (p : ℤ) ≤ (k : ℤ) - 2 ∧ (0 : ℤ) ≤ (p : ℤ) := by
  have hp_ub : 2 * p ≤ k - 2 := by omega
  have hk2 : 2 ≤ k := by omega
  have hz_2p : 2 * (p : ℤ) ≤ (k : ℤ) - 2 := by
    have := nat_le_int hp_ub; zify [hk2] at this; exact this
  exact ⟨by omega, hk2, by omega, by omega, by omega, hz_2p, Int.natCast_nonneg p⟩

/-- Degree-sum contradiction for Chvátal's condition on a `(k - 2)`-vertex residual graph after
removing one vertex of degree at most `p - 1`. -/
lemma chvatal_HB_one_contradiction {k p j twoEB : ℕ}
    (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hj2 : 2 * j < k - 2) (hj_ge : p - 1 ≤ j)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (p - 1) < twoEB)
    (hub : twoEB ≤ (k - 2) * (k - 3))
    (hmiss : j * (k - 3 - j) ≤ (k - 2) * (k - 3) - twoEB) :
    False := by
  obtain ⟨hk1, hk2, hk3, hp1, hpk1, hz_2p, hz_p0⟩ := chvatal_p_bounds hk hp2 hp_lt
  have hz_p2 : (2 : ℤ) ≤ (p : ℤ) := nat_le_int hp2
  have hquad_le : p * (k - 1 - p) + 2 * (p - 1) ≤ (k - 1) * (k - 2) := by
    zify [hp2, hp1, hpk1, hk1, hk2, hk3]
    clear hk hp2 hp_lt hj2 hj_ge hgt hub hmiss hk1 hk2 hk3 hp1 hpk1
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (p : ℤ) by linarith),
      sq_nonneg ((p : ℤ) - 2)]
  have hgt' : (k - 1) * (k - 2) < twoEB + (p * (k - 1 - p) + 2 * (p - 1)) := by
    rw [Nat.sub_sub] at hgt
    exact (Nat.sub_lt_iff_lt_add hquad_le).mp hgt
  have hmiss' : j * (k - 3 - j) + twoEB ≤ (k - 2) * (k - 3) :=
    (Nat.le_sub_iff_add_le hub).mp hmiss
  have hjk3 : j ≤ k - 3 := by clear hgt hub hmiss hgt' hmiss'; omega
  have hz_jp1 : (p : ℤ) - 1 ≤ (j : ℤ) := by
    have := nat_le_int hj_ge; zify [hp1] at this; exact this
  have hz_2j : 2 * (j : ℤ) ≤ (k : ℤ) - 3 := by
    have := nat_le_int (show 2 * j ≤ k - 3 by clear hgt hub hmiss hgt' hmiss'; omega)
    zify [hk3] at this; exact this
  zify [hp2, hp1, hj_ge, hpk1, hk1, hk2, hk3, hjk3] at hgt' hmiss'
  clear hk hp2 hp_lt hj2 hj_ge hgt hub hmiss hk1 hk2 hk3 hp1 hpk1 hquad_le hjk3
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (j : ℤ) - ((p : ℤ) - 1) by linarith)
    (show (0 : ℤ) ≤ (k : ℤ) - 3 - (j : ℤ) - ((p : ℤ) - 1) by linarith)]

/-- Degree-sum contradiction for Chvátal's condition on a `(k - 3)`-vertex residual graph after
removing two vertices of degree at most `p - 1`. -/
lemma chvatal_HB_two_contradiction {k p r twoEB : ℕ}
    (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hr1 : 1 ≤ r) (hr2 : 2 * r < k - 2) (hr_ge : p - 2 ≤ r)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 4 * (p - 1) < twoEB)
    (hub : twoEB ≤ (k - 3) * (k - 4))
    (hmiss : (r - 1) * (k - 4 - r) ≤ (k - 3) * (k - 4) - twoEB) :
    False := by
  obtain ⟨hk1, hk2, hk3, hp1, hpk1, hz_2p, hz_p0⟩ := chvatal_p_bounds hk hp2 hp_lt
  have hk4 : 4 ≤ k := by clear hgt hub hmiss; omega
  have hz_p2 : (2 : ℤ) ≤ (p : ℤ) := nat_le_int hp2
  have hquad_le : p * (k - 1 - p) + 4 * (p - 1) ≤ (k - 1) * (k - 2) := by
    zify [hp2, hp1, hpk1, hk1, hk2, hk3]
    clear hk hp2 hp_lt hr1 hr2 hr_ge hgt hub hmiss hk1 hk2 hk3 hk4 hp1 hpk1
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (p : ℤ) by linarith),
      sq_nonneg ((p : ℤ) - 2)]
  have hgt' : (k - 1) * (k - 2) < twoEB + (p * (k - 1 - p) + 4 * (p - 1)) := by
    rw [Nat.sub_sub] at hgt
    exact (Nat.sub_lt_iff_lt_add hquad_le).mp hgt
  have hmiss' : (r - 1) * (k - 4 - r) + twoEB ≤ (k - 3) * (k - 4) :=
    (Nat.le_sub_iff_add_le hub).mp hmiss
  have hrk4 : r ≤ k - 4 := by clear hgt hub hmiss hgt' hmiss'; omega
  have hz_rp2 : (p : ℤ) - 2 ≤ (r : ℤ) := by
    have := nat_le_int hr_ge; zify [hp2] at this; exact this
  have hz_2r : 2 * (r : ℤ) ≤ (k : ℤ) - 3 := by
    have := nat_le_int (show 2 * r ≤ k - 3 by clear hgt hub hmiss hgt' hmiss'; omega)
    zify [hk3] at this; exact this
  zify [hp2, hp1, hr1, hr_ge, hpk1, hk1, hk2, hk3, hk4, hrk4] at hgt' hmiss'
  clear hk hp2 hp_lt hr1 hr2 hr_ge hgt hub hmiss hk1 hk2 hk3 hk4 hp1 hpk1 hquad_le hrk4
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) - ((p : ℤ) - 2) by linarith)
    (show (0 : ℤ) ≤ (k : ℤ) - 4 - (r : ℤ) - ((p : ℤ) - 2) by linarith)]

/-- Degree-sum contradiction for Chvátal's condition on a `(k - 1 - b)`-vertex residual graph after
removing `3 ≤ b ≤ p - 1` vertices of degree at most `p - 1`. -/
lemma chvatal_HB_contradiction {k p b j twoEB : ℕ}
    (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hb3 : 3 ≤ b) (hb_lt : b ≤ p - 1)
    (hj1 : 1 ≤ j) (hj2 : 2 * j < k - 1 - b) (hj_ge : p - b ≤ j)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (b * (p - 1)) < twoEB)
    (hub : twoEB ≤ (k - 1 - b) * (k - 2 - b))
    (hmiss : j * (k - 2 - b - j) ≤ (k - 1 - b) * (k - 2 - b) - twoEB) :
    False := by
  obtain ⟨hk1, hk2, hk3, hp1, hpk1, hz_2p, hz_p0⟩ := chvatal_p_bounds hk hp2 hp_lt
  have hz_p1 : (1 : ℤ) ≤ (p : ℤ) := nat_le_int hp1
  have hz_bp1 : (b : ℤ) ≤ (p : ℤ) - 1 := by
    have := nat_le_int hb_lt; zify [hp1] at this; exact this
  have hz_b3 : (3 : ℤ) ≤ (b : ℤ) := nat_le_int hb3
  have hquad_le : p * (k - 1 - p) + 2 * (b * (p - 1)) ≤ (k - 1) * (k - 2) := by
    zify [hp2, hp1, hb3, hb_lt, hpk1, hk1, hk2, hk3]
    clear hk hp2 hp_lt hb3 hb_lt hj1 hj2 hj_ge hgt hub hmiss hk1 hk2 hk3 hp1 hpk1
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (p : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 1 - (b : ℤ) by linarith)
      (show (0 : ℤ) ≤ (p : ℤ) - 1 by linarith),
      sq_nonneg ((p : ℤ) - 2)]
  have hgt' : (k - 1) * (k - 2) < twoEB + (p * (k - 1 - p) + 2 * (b * (p - 1))) := by
    rw [Nat.sub_sub] at hgt
    exact (Nat.sub_lt_iff_lt_add hquad_le).mp hgt
  have hmiss' : j * (k - 2 - b - j) + twoEB ≤ (k - 1 - b) * (k - 2 - b) :=
    (Nat.le_sub_iff_add_le hub).mp hmiss
  have hbk2 : b ≤ k - 2 := by clear hgt hub hmiss hgt' hmiss'; omega
  have hbk1 : b ≤ k - 1 := by clear hgt hub hmiss hgt' hmiss'; omega
  have hjk2b : j ≤ k - 2 - b := by clear hgt hub hmiss hgt' hmiss'; omega
  have hbp_le : b ≤ p := by clear hgt hub hmiss hgt' hmiss'; omega
  have hz_jpb : (p : ℤ) - (b : ℤ) ≤ (j : ℤ) := by
    have := nat_le_int hj_ge; zify [hbp_le] at this; exact this
  have hz_2j : 2 * (j : ℤ) ≤ (k : ℤ) - 2 - (b : ℤ) := by
    have := nat_le_int (show 2 * j ≤ k - 2 - b by clear hgt hub hmiss hgt' hmiss'; omega)
    zify [hk2, hbk2] at this; exact this
  zify [hb3, hp2, hp1, hj1, hb_lt, hj_ge, hbp_le, hpk1, hk1, hk2, hk3, hbk2, hbk1, hjk2b]
    at hgt' hmiss'
  clear hk hp2 hp_lt hb3 hb_lt hj1 hj2 hj_ge hgt hub hmiss hk1 hk2 hk3 hp1 hpk1
    hquad_le hbk2 hbk1 hjk2b hbp_le
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (j : ℤ) - ((p : ℤ) - (b : ℤ)) by linarith)
    (show (0 : ℤ) ≤ (k : ℤ) - 2 - (b : ℤ) - (j : ℤ) - ((p : ℤ) - (b : ℤ)) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 3 by linarith)
    (show (0 : ℤ) ≤ (p : ℤ) - 1 - (b : ℤ) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ (b : ℤ) - 3 by linarith)
    (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)]

/-- Core quadratic bound on twice the edge count of a `(k + p - 1)`-vertex graph partitioned into a
longest cycle of length `L` (`k - p ≤ L ≤ k - 2`) and its complement. -/
lemma cycle_R_core_arith {k p L m_R D : ℕ}
    (hk : 10 ≤ k) (hp4 : 4 ≤ p) (hp_lt : p < k / 2)
    (hL_lo : k - p ≤ L) (hL_hi : L ≤ k - 2)
    (hm_le : m_R ≤ k - 2 - L)
    (hD_lo : p ≤ m_R + D) (h2D_L : 2 * D ≤ L)
    (hD_alt : p ≤ D ∨ (2 * D + p ≤ L + m_R ∧ (m_R = p - 2 → 2 * D + p + 1 ≤ L + m_R))) :
    L * (L - 1) - D * (D - 1) + (min m_R L + 2 * D) * (p + 1 + (k - 2 - L)) ≤
      (k - 1) * (k - 2) + p * (p - 1) := by
  have hp_ub : 2 * p ≤ k - 2 := by omega
  have hD_le_L : D ≤ L := by omega
  have hDquad_le : D * (D - 1) ≤ L * (L - 1) :=
    Nat.mul_le_mul hD_le_L (by omega)
  set u := k - 2 - L
  have hL_eq : L = k - 2 - u := by dsimp [u]; omega
  have hu_le_p2 : u ≤ p - 2 := by dsimp [u]; omega
  have hm_le_u : m_R ≤ u := hm_le
  have h2D_u : 2 * D ≤ k - 2 - u := by dsimp [u]; omega
  have h1_le_k : 1 ≤ k := by omega
  have h2_le_k : 2 ≤ k := by omega
  have h3_le_k : 3 ≤ k := by omega
  have hp_le_k1 : p ≤ k - 1 := by omega
  have hu_le_k2 : u ≤ k - 2 := by dsimp [u]; omega
  have hu_le_k3 : u ≤ k - 3 := by dsimp [u]; omega
  have hD_le_k2u : D ≤ k - 2 - u := by omega
  have hD_le_k3u : D ≤ k - 3 - u := by omega
  have hDquad_u : D * (D - 1) ≤ (k - 2 - u) * (k - 3 - u) :=
    Nat.mul_le_mul hD_le_k2u (by omega)
  have hL_sub : (k - 2 - u) * (k - 3 - u) - D * (D - 1) +
      (min m_R (k - 2 - u) + 2 * D) * (p + 1 + u) ≤
      (k - 1) * (k - 2) + p * (p - 1) →
      L * (L - 1) - D * (D - 1) + (min m_R L + 2 * D) * (p + 1 + u) ≤
        (k - 1) * (k - 2) + p * (p - 1) := by
    rw [hL_eq, show k - 2 - u - 1 = k - 3 - u by omega]; exact id
  apply hL_sub
  by_cases hu0 : u = 0
  · rw [hu0] at hm_le_u h2D_u hDquad_u ⊢
    have hm0 : m_R = 0 := by omega
    subst hm0
    have hmin0 : min 0 (k - 2 - 0) = 0 := Nat.zero_min _
    rw [hmin0]
    simp only [Nat.sub_zero, add_zero, zero_add] at hD_lo h2D_u hDquad_u ⊢
    have h1_le_p : 1 ≤ p := by omega
    have h1_le_D : 1 ≤ D := by omega
    zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, h1_le_p, h1_le_D, hDquad_u] at h2D_u hD_lo ⊢
    clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_alt hp_ub hD_le_L hDquad_le u hL_eq hu_le_p2
      hm_le_u hp_le_k1 hu_le_k2 hu_le_k3 hD_le_k2u hD_le_k3u hDquad_u hL_sub hu0
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D : ℤ) - (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (D : ℤ) - ((p : ℤ) - 3) by linarith)]
  by_cases hu1 : u = 1
  · rw [hu1] at hm_le_u h2D_u hDquad_u ⊢
    have hmin_le1 : min m_R (k - 2 - 1) ≤ 1 := (Nat.min_le_left _ _).trans hm_le_u
    have h1_le_D : 1 ≤ D := by omega
    have h1_le_p : 1 ≤ p := by omega
    have h4_le_k : 4 ≤ k := by omega
    rw [show k - 2 - 1 = k - 3 by omega] at h2D_u
    rw [show k - 2 - 1 = k - 3 by omega, show k - 3 - 1 = k - 4 by omega] at hDquad_u ⊢
    have hD_ge1 : p - 1 ≤ D := by omega
    have hstep : (k - 3) * (k - 4) - D * (D - 1) +
        (1 + 2 * D) * (p + 1 + 1) ≤ (k - 1) * (k - 2) + p * (p - 1) := by
      zify [h1_le_k, h2_le_k, h3_le_k, h4_le_k, hp_le_k1,
        h1_le_p, h1_le_D, hDquad_u] at h2D_u hD_ge1 ⊢
      clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_alt hp_ub hD_le_L hDquad_le u hL_eq hu_le_p2
        hm_le_u hp_le_k1 hu_le_k2 hu_le_k3 hD_le_k2u hD_le_k3u hDquad_u hL_sub hu0 hu1
        hmin_le1 hD_lo
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D : ℤ) - ((p : ℤ) - 1) by linarith)
        (show (0 : ℤ) ≤ (D : ℤ) - ((p : ℤ) - 4) by linarith)]
    have hmono : (min m_R (k - 3) + 2 * D) * (p + 1 + 1) ≤ (1 + 2 * D) * (p + 1 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hu2 : 2 ≤ u := by omega
  have h1_le_p : 1 ≤ p := by omega
  have h2_le_p : 2 ≤ p := by omega
  have h1_le_D : 1 ≤ D := by omega
  have hmin_le_u : min m_R (k - 2 - u) ≤ u := (Nat.min_le_left _ _).trans hm_le_u
  have hmono_u : (min m_R (k - 2 - u) + 2 * D) * (p + 1 + u) ≤
      (u + 2 * D) * (p + 1 + u) :=
    Nat.mul_le_mul_right _ (by omega)
  suffices hsuff : (k - 2 - u) * (k - 3 - u) - D * (D - 1) +
      (u + 2 * D) * (p + 1 + u) ≤ (k - 1) * (k - 2) + p * (p - 1) by
    omega
  rcases hD_alt with hD_ge_p | ⟨hD_chain0, hD_chain_eq⟩
  · zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, hu_le_k2, hu_le_k3, hD_le_k3u, h1_le_p, h2_le_p,
      h1_le_D, hDquad_u, hp_ub] at hD_ge_p h2D_u hu_le_p2 hu2 hp4 ⊢
    clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hp_ub hD_le_L hDquad_le hL_eq hm_le_u
      hp_le_k1 hu_le_k2 hu_le_k3 hD_le_k2u hD_le_k3u hDquad_u hL_sub hu0 hu1 hmin_le_u hmono_u
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D : ℤ) - (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ ((D : ℤ) - (p : ℤ)) + 1 + 2 * (u : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (u : ℤ) by linarith)
      (show (0 : ℤ) ≤ 2 * (p : ℤ) - (u : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (u : ℤ) by linarith)
      (show (0 : ℤ) ≤ ((k : ℤ) - 2 - (u : ℤ)) - 2 * (D : ℤ) by linarith)]
  · by_cases hu_p3 : m_R = u ∧ u ≤ p - 3
    · have hu_le_p3 : u ≤ p - 3 := hu_p3.2
      have h3_le_p : 3 ≤ p := by omega
      have hchain_w : 2 * D + p ≤ k - 2 := by dsimp [u] at hD_chain0 hm_le_u; omega
      by_cases hDp : p ≤ D
      · zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, hu_le_k2, hu_le_k3, hD_le_k3u, h1_le_p,
          h2_le_p, h1_le_D, hDquad_u, hp_ub] at hDp h2D_u hu_le_p2 hu2 hp4 ⊢
        clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_chain0 hD_chain_eq hu_p3 hu_le_p3 h3_le_p
          hchain_w hp_ub hD_le_L hDquad_le hL_eq hm_le_u hp_le_k1 hu_le_k2 hu_le_k3
          hD_le_k2u hD_le_k3u hDquad_u hL_sub hu0 hu1 hmin_le_u hmono_u
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D : ℤ) - (p : ℤ) by linarith)
          (show (0 : ℤ) ≤ ((D : ℤ) - (p : ℤ)) + 1 + 2 * (u : ℤ) by linarith),
          mul_nonneg (show (0 : ℤ) ≤ (u : ℤ) by linarith)
          (show (0 : ℤ) ≤ 2 * (p : ℤ) - (u : ℤ) by linarith),
          mul_nonneg (show (0 : ℤ) ≤ (u : ℤ) by linarith)
          (show (0 : ℤ) ≤ ((k : ℤ) - 2 - (u : ℤ)) - 2 * (D : ℤ) by linarith)]
      · have hD_le_p1 : D ≤ p - 1 := by omega
        by_cases h2Dp0 : 2 * D ≤ p
        · zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, hu_le_k2, hu_le_k3, hD_le_k3u, h1_le_p,
            h2_le_p, h3_le_p, h1_le_D, hDquad_u] at h2Dp0 hu_le_p3 hu2 hp4 hp_ub ⊢
          clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_chain0 hD_chain_eq hu_p3 hu_le_p2 hchain_w
            hDp hD_le_p1 hD_le_L hDquad_le hL_eq hm_le_u h2D_u hp_le_k1 hu_le_k2 hu_le_k3
            hD_le_k2u hD_le_k3u hDquad_u hL_sub hu0 hu1 hmin_le_u hmono_u
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 3 - (u : ℤ) by linarith)
            (show (0 : ℤ) ≤ (u : ℤ) by linarith),
            mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 2 * (D : ℤ) by linarith)
            (show (0 : ℤ) ≤ (D : ℤ) by linarith),
            mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 4 by linarith)
            (show (0 : ℤ) ≤ (p : ℤ) - 2 * (D : ℤ) by linarith)]
        · have hp_le_2D : p ≤ 2 * D := by omega
          zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, hu_le_k2, hu_le_k3, hD_le_k3u,
            h1_le_p, h2_le_p, h3_le_p, h1_le_D, hDquad_u, hp_ub]
            at hD_le_p1 hchain_w hp_le_2D hu_le_p3 hu2 hp4 ⊢
          clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_chain0 hD_chain_eq hu_p3 hu_le_p2 hDp
            h2Dp0 hp_ub hD_le_L hDquad_le hL_eq hm_le_u h2D_u hp_le_k1 hu_le_k2 hu_le_k3
            hD_le_k2u hD_le_k3u hDquad_u hL_sub hu0 hu1 hmin_le_u hmono_u
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 3 - (u : ℤ) by linarith)
            (show (0 : ℤ) ≤ (u : ℤ) by linarith),
            mul_nonneg (show (0 : ℤ) ≤ 2 * (D : ℤ) - (p : ℤ) by linarith)
            (show (0 : ℤ) ≤ (u : ℤ) by linarith),
            sq_nonneg ((p : ℤ) - 1 - (D : ℤ)),
            mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 4 by linarith)
            (show (0 : ℤ) ≤ (p : ℤ) - 1 - (D : ℤ) by linarith)]
    · have hchain_u : 2 * D + p + 1 ≤ k - 2 := by
        by_cases hmu : m_R < u
        · dsimp [u] at hD_chain0 hm_le_u; omega
        · have hmeq : m_R = p - 2 := by omega
          have := hD_chain_eq hmeq
          dsimp [u] at this hm_le_u; omega
      by_cases h2Dp : 2 * D + 1 ≤ p
      · zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, hu_le_k2, hu_le_k3, hD_le_k3u, h1_le_p, h2_le_p,
          h1_le_D, hDquad_u] at h2Dp hu_le_p2 hu2 hp4 hp_ub ⊢
        clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_chain0 hD_chain_eq hu_p3 hchain_u
          hD_le_L hDquad_le hL_eq hm_le_u h2D_u hp_le_k1 hu_le_k2 hu_le_k3 hD_le_k2u hD_le_k3u
          hDquad_u hL_sub hu0 hu1 hmin_le_u hmono_u
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 2 - (u : ℤ) by linarith)
          (show (0 : ℤ) ≤ (u : ℤ) by linarith),
          mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 1 - 2 * (D : ℤ) by linarith)
          (show (0 : ℤ) ≤ (D : ℤ) by linarith),
          mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 4 by linarith)
          (show (0 : ℤ) ≤ (p : ℤ) - 1 - 2 * (D : ℤ) by linarith)]
      · have hp_le_2D : p ≤ 2 * D := by omega
        by_cases hDp : p ≤ D
        · zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, hu_le_k2, hu_le_k3, hD_le_k3u, h1_le_p,
            h2_le_p, h1_le_D, hDquad_u, hp_ub] at hDp h2D_u hu_le_p2 hu2 hp4 ⊢
          clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_chain0 hD_chain_eq hu_p3 hchain_u h2Dp
            hp_le_2D hp_ub hD_le_L hDquad_le hL_eq hm_le_u hp_le_k1 hu_le_k2 hu_le_k3 hD_le_k2u
            hD_le_k3u hDquad_u hL_sub hu0 hu1 hmin_le_u hmono_u
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (D : ℤ) - (p : ℤ) by linarith)
            (show (0 : ℤ) ≤ ((D : ℤ) - (p : ℤ)) + 1 + 2 * (u : ℤ) by linarith),
            mul_nonneg (show (0 : ℤ) ≤ (u : ℤ) by linarith)
            (show (0 : ℤ) ≤ 2 * (p : ℤ) - (u : ℤ) by linarith),
            mul_nonneg (show (0 : ℤ) ≤ (u : ℤ) by linarith)
            (show (0 : ℤ) ≤ ((k : ℤ) - 2 - (u : ℤ)) - 2 * (D : ℤ) by linarith)]
        · have hD_le_p1 : D ≤ p - 1 := by omega
          zify [h1_le_k, h2_le_k, h3_le_k, hp_le_k1, hu_le_k2, hu_le_k3, hD_le_k3u, h1_le_p,
            h2_le_p, h1_le_D, hDquad_u, hp_ub] at hD_le_p1 hchain_u hp_le_2D hu_le_p2 hu2 hp4 ⊢
          clear hk hp4 hp_lt hL_lo hL_hi hm_le h2D_L hD_chain0 hD_chain_eq hu_p3 h2Dp hDp hp_ub
            hD_le_L hDquad_le hL_eq hm_le_u h2D_u hp_le_k1 hu_le_k2 hu_le_k3 hD_le_k2u hD_le_k3u
            hDquad_u hL_sub hu0 hu1 hmin_le_u hmono_u
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 2 - (u : ℤ) by linarith)
            (show (0 : ℤ) ≤ (u : ℤ) by linarith),
            mul_nonneg (show (0 : ℤ) ≤ 2 * (D : ℤ) - (p : ℤ) by linarith)
            (show (0 : ℤ) ≤ (u : ℤ) by linarith),
            sq_nonneg ((p : ℤ) - 1 - (D : ℤ)),
            mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 4 by linarith)
            (show (0 : ℤ) ≤ (p : ℤ) - 1 - (D : ℤ) by linarith)]

/-- Quadratic twice-edge upper bound for `2 * k - 1 ≤ n` when `G` contains a longest cycle of
length `L` (`k - n % (k - 1) ≤ L ≤ k - 2`). -/
lemma cycle_R_large_n_arith {k n L m_R D : ℕ}
    (hk : 10 ≤ k) (hn : 2 * k - 1 ≤ n)
    (hp4 : 4 ≤ n % (k - 1)) (hp_lt : n % (k - 1) < k / 2)
    (hL_lo : k - n % (k - 1) ≤ L) (hL_hi : L ≤ k - 2)
    (hm_le : m_R ≤ k - 2 - L) (h2D_L : 2 * D ≤ L)
    (hD_alt : n % (k - 1) ≤ D ∨ 2 * D + n % (k - 1) ≤ L + m_R) :
    L * (L - 1) - D * (D - 1) + (min m_R L + 2 * D) * (n - L) ≤
      (k - 2) * n - (n % (k - 1)) * (k - 1 - n % (k - 1)) := by
  set p := n % (k - 1)
  have hp_ub : 2 * p ≤ k - 2 := by omega
  have hD_le_L : D ≤ L := by omega
  have hDquad : D * (D - 1) ≤ L * (L - 1) := Nat.mul_le_mul hD_le_L (by omega)
  have hmin_le : min m_R L ≤ k - 2 - L := (Nat.min_le_left _ _).trans hm_le
  have hsub2 : p * (k - 1 - p) ≤ (k - 2) * n :=
    (Nat.mul_le_mul_left _ (by omega)).trans
      ((Nat.mul_le_mul_right _ (Nat.mod_le n (k - 1))).trans (mul_comm _ _).le)
  have h1_le_n : 1 ≤ n := by omega
  have hL_le_n : L ≤ n := by omega
  have h1_le_k : 1 ≤ k := by omega
  have h2_le_k : 2 ≤ k := by omega
  have h1_le_2k : 1 ≤ 2 * k := by omega
  have hp_le_k1 : p ≤ k - 1 := by omega
  have hp_le_k : p ≤ k := by omega
  rcases hD_alt with hDp | hD_chain
  · have h1_le_D : 1 ≤ D := by omega
    have h1_le_p : 1 ≤ p := by omega
    have hmono : (min m_R L + 2 * D) * (n - L) ≤ (k - 2 - L + 2 * D) * (n - L) :=
      Nat.mul_le_mul_right _ (by omega)
    suffices hsuff : L * (L - 1) - D * (D - 1) + (k - 2 - L + 2 * D) * (n - L) ≤
        (k - 2) * n - p * (k - 1 - p) by
      omega
    have hL_le_k2 : L ≤ k - 2 := hL_hi
    zify [hDquad, hsub2, h1_le_n, hL_le_n, h1_le_k, h2_le_k, h1_le_2k,
      hp_le_k1, hp_le_k, h1_le_D, h1_le_p,
      (show 1 ≤ L by omega), hL_le_k2] at hp_ub hL_lo hn h2D_L hDp hp4 ⊢
    have hL_hi' : (L : ℤ) ≤ (k : ℤ) - 2 := by
      have := Int.ofNat_le.mpr hL_le_k2; zify [h2_le_k] at this; exact this
    clear hk hp_lt hD_le_L hDquad hmin_le hsub2 h1_le_n hL_le_n h1_le_k h2_le_k h1_le_2k
      hp_le_k1 hp_le_k h1_le_D h1_le_p hmono hm_le hL_le_k2 hL_hi
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (L : ℤ) - 2 * (D : ℤ) by linarith)
      (show (0 : ℤ) ≤ (n : ℤ) - (L : ℤ) - (L : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (L : ℤ) - 2 * (D : ℤ) by linarith)
      (show (0 : ℤ) ≤ 2 * (k : ℤ) - 3 - 2 * (D : ℤ) - (L : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (D : ℤ) - (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ 2 * (k : ℤ) - 3 - 3 * (D : ℤ) - (p : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)]
  · have hm2D_le : min m_R L + 2 * D ≤ 2 * k - 4 - L - p := by omega
    have h4_le_k : 4 ≤ k := by omega
    have hsub0 : L * (L - 1) - D * (D - 1) ≤ L * (L - 1) := Nat.sub_le _ _
    have hmono : (min m_R L + 2 * D) * (n - L) ≤ (2 * k - 4 - L - p) * (n - L) :=
      Nat.mul_le_mul_right _ hm2D_le
    suffices hsuff : L * (L - 1) + (2 * k - 4 - L - p) * (n - L) ≤
        (k - 2) * n - p * (k - 1 - p) by
      omega
    have h1_le_p : 1 ≤ p := by omega
    have hL_le_2k4 : L ≤ 2 * k - 4 := by omega
    have hp_le_rem : p ≤ 2 * k - 4 - L := by omega
    have h4_le_2k : 4 ≤ 2 * k := by omega
    zify [hsub2, h1_le_n, hL_le_n, h1_le_k, h2_le_k, h1_le_2k, h4_le_2k, hL_le_2k4, hp_le_rem,
      h4_le_k, hp_le_k1, hp_le_k, h1_le_p, (show 1 ≤ L by omega)] at hp_ub hL_lo hL_hi hn hp4 ⊢
    clear hk hp_lt hD_le_L hDquad hmin_le hsub2 h1_le_n hL_le_n h1_le_k h2_le_k h1_le_2k
      h4_le_2k hL_le_2k4 hp_le_rem h4_le_k hp_le_k1 hp_le_k h1_le_p hm_le h2D_L hD_chain
      hm2D_le hsub0 hmono
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (L : ℤ) - ((k : ℤ) - (p : ℤ)) by linarith)
      (show (0 : ℤ) ≤ 2 * (k : ℤ) - 1 - (p : ℤ) - (L : ℤ) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (L : ℤ) + (p : ℤ) - ((k : ℤ) - 2) by linarith)
      (show (0 : ℤ) ≤ (n : ℤ) - (L : ℤ) - ((k : ℤ) + 1) by linarith),
      mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ (p : ℤ) + 2 by linarith)]

end Papers.arxiv_2505_20652
