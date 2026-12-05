module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10077.ExampleHn3Base

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example 3.2 (`H_{n,3}`): Exact Proximity and Refutations of Claimed Formula and Gap

Completes the formalization of Example 3.2 of `arXiv:2508.10077` ("Proximity and radius in
outerplanar graphs with bounded faces" by Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu),
proved under standard Lean axioms.

Using the `1`-Lipschitz signed coordinates `HThreeU` and `HThreeW` from `ExampleHn3Base`, proves
the universal sharp lower bound on vertex transmissions, computes the exact transmissions of `b₁`
and `b₂`, determines the exact graph weight and proximity of `H_{n,3}` for all `n ≥ 10`, and
refutes the median claim for `a₀`, the claimed proximity formula, and the claimed asymptotic gap
to the Corollary 3.8 upper bound.

## Main declarations

- **Exact transmissions and graph weight**:
  `distWeight_HThree_b1`, `distWeight_HThree_b2`, `graphWeight_HThree`.
- **Exact proximity and refutations**:
  `not_isMedian_HThree_a0`, `proximity_HThree_eq`,
  `claimedHThreeFormula`, `proximity_HThree_ne_claimed`,
  `cor38Bound`, `cor38Bound_sub_proximity_HThree_gt_quarter`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Pairwise Potential Lower Bound and Closed-Form Sum -/

section HThreeMetric

/-- Universal `1`-Lipschitz pairwise lower bound from the `(U, W)` coordinates on `H_{n,3}`. -/
private def HThreePot (n : ℕ) (v u : Fin n) : ℕ :=
  if u = v then 0 else max 1 (max (HThreeU n v - HThreeU n u).natAbs
    (HThreeW n v - HThreeW n u).natAbs)

private lemma HThreePot_le_dist {n : ℕ} (hn : 10 ≤ n) (v u : Fin n) :
    HThreePot n v u ≤ (HThree n hn).dist v u := by
  dsimp [HThreePot]
  split_ifs with h
  · exact Nat.zero_le _
  · have h1 : 1 ≤ (HThree n hn).dist v u := by
      by_contra h0
      have hd0 : (HThree n hn).dist v u = 0 := by omega
      exact h ((HThree_connected hn).dist_eq_zero_iff.mp hd0).symm
    have hU := int_lipschitz_dist_le (HThreeU n) (HThreeU_lip hn) (HThree_connected hn)
      (u := v) (v := u)
    have hW := int_lipschitz_dist_le (HThreeW n) (HThreeW_lip hn) (HThree_connected hn)
      (u := v) (v := u)
    exact max_le h1 (max_le hU hW)

/-- Raw pairwise potential cost between coordinate pair `(t + ε, t)` and `(m + δ, m)`. -/
private def HThreeCost (t ε m δ : ℤ) : ℤ :=
  max 1 (max |t + ε - (m + δ)| |t - m|)

private lemma HThreeCost_pair_lt {t ε m : ℤ} (hε : ε = 0 ∨ ε = 1) (hm : m < t) :
    HThreeCost t ε m 0 + HThreeCost t ε m 1 = 2 * (t - m) + ε := by
  dsimp [HThreeCost]
  rcases hε with rfl | rfl
  · rw [abs_of_nonneg (by omega : 0 ≤ t + 0 - (m + 0)),
      abs_of_nonneg (by omega : 0 ≤ t - m),
      abs_of_nonneg (by omega : 0 ≤ t + 0 - (m + 1))]
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ t + 1 - (m + 0)),
      abs_of_nonneg (by omega : 0 ≤ t - m),
      abs_of_nonneg (by omega : 0 ≤ t + 1 - (m + 1))]
    omega

private lemma HThreeCost_pair_gt {t ε m : ℤ} (hε : ε = 0 ∨ ε = 1) (hm : t < m) :
    HThreeCost t ε m 0 + HThreeCost t ε m 1 = 2 * (m - t) + (1 - ε) := by
  dsimp [HThreeCost]
  rcases hε with rfl | rfl
  · rw [abs_of_neg (by omega : t + 0 - (m + 0) < 0),
      abs_of_neg (by omega : t - m < 0),
      abs_of_neg (by omega : t + 0 - (m + 1) < 0)]
    omega
  · rw [abs_of_nonpos (by omega : t + 1 - (m + 0) ≤ 0),
      abs_of_neg (by omega : t - m < 0),
      abs_of_neg (by omega : t + 1 - (m + 1) < 0)]
    omega

private lemma HThreeCost_pair_eq {t ε : ℤ} (hε : ε = 0 ∨ ε = 1) :
    HThreeCost t ε t 0 + HThreeCost t ε t 1 = 2 := by
  dsimp [HThreeCost]
  rcases hε with rfl | rfl <;> simp

private lemma sum_two_mul_succ_int (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * ((i : ℤ) + 1))) = (m : ℤ) * ((m : ℤ) + 1) := by
  have h1 : (∑ i ∈ Finset.range m, (2 * ((i : ℤ) + 1))) =
      2 * ((∑ i ∈ Finset.range m, (i + 1) : ℕ) : ℤ) := by
    rw [← Finset.mul_sum]; push_cast; rfl
  rw [h1, sum_range_succ_nat]
  have hd : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have hmul : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' hd
  exact_mod_cast hmul

private lemma sum_HThreeCost_left {t ε : ℤ} (hε : ε = 0 ∨ ε = 1) {k a : ℕ}
    (ha : (a : ℤ) = t + ((k : ℤ) - 1)) :
    ∑ r ∈ Finset.range a,
      (HThreeCost t ε ((r : ℤ) - ((k : ℤ) - 1)) 0 +
        HThreeCost t ε ((r : ℤ) - ((k : ℤ) - 1)) 1) =
      (a : ℤ) * ((a : ℤ) + 1) + (a : ℤ) * ε := by
  have h1 : ∑ r ∈ Finset.range a,
      (HThreeCost t ε ((r : ℤ) - ((k : ℤ) - 1)) 0 +
        HThreeCost t ε ((r : ℤ) - ((k : ℤ) - 1)) 1) =
      ∑ r ∈ Finset.range a, (2 * (t - ((r : ℤ) - ((k : ℤ) - 1))) + ε) :=
    Finset.sum_congr rfl fun r hr ↦ HThreeCost_pair_lt hε (by rw [Finset.mem_range] at hr; omega)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  rw [← Finset.sum_range_reflect (fun r ↦ 2 * (t - ((r : ℤ) - ((k : ℤ) - 1))))]
  have h2 : ∑ r ∈ Finset.range a,
      2 * (t - (((a - 1 - r : ℕ) : ℤ) - ((k : ℤ) - 1))) =
      ∑ r ∈ Finset.range a, 2 * ((r : ℤ) + 1) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; omega
  rw [h2, sum_two_mul_succ_int]

private lemma sum_HThreeCost_blocks {n : ℕ} (hn : 10 ≤ n) (t ε : ℤ) :
    ∑ u : Fin n, HThreeCost t ε (HThreeW n u) (HThreeU n u - HThreeW n u) =
      (∑ r ∈ Finset.range (2 * HThreeK n - 2),
        (HThreeCost t ε ((r : ℤ) - ((HThreeK n : ℤ) - 1)) 0 +
          HThreeCost t ε ((r : ℤ) - ((HThreeK n : ℤ) - 1)) 1)) +
        HThreeCost t ε ((HThreeK n : ℤ) - 1) 1 +
        ((HThreeK' n : ℤ) - 1) * HThreeCost t ε ((HThreeK n : ℤ) - 1) 0 := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  rw [sum_fin_HThree hn (fun u ↦ HThreeCost t ε (HThreeW n u) (HThreeU n u - HThreeW n u))]
  set k := HThreeK n
  set kp := HThreeK' n
  have h0_c : HThreeCost t ε (HThreeW n ⟨0, by omega⟩)
      (HThreeU n ⟨0, by omega⟩ - HThreeW n ⟨0, by omega⟩) = HThreeCost t ε (-1) 1 := by
    rw [HThreeW_zero rfl, HThreeU_zero rfl]; ring_nf
  have ha_c : ∑ i : Fin (k - 1),
      HThreeCost t ε (HThreeW n ⟨i.val + 1, by have := i.isLt; omega⟩)
        (HThreeU n ⟨i.val + 1, by have := i.isLt; omega⟩ -
          HThreeW n ⟨i.val + 1, by have := i.isLt; omega⟩) =
      ∑ i ∈ Finset.range (k - 1), HThreeCost t ε (i : ℤ) 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ HThreeCost t ε (i : ℤ) 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeW_a_val (by dsimp; omega) (by dsimp; omega),
      HThreeU_a_val (by dsimp; omega) (by dsimp; omega)]
    push_cast; ring_nf
  have hx_c : ∑ j : Fin kp,
      HThreeCost t ε (HThreeW n ⟨k + j.val, by have := j.isLt; omega⟩)
        (HThreeU n ⟨k + j.val, by have := j.isLt; omega⟩ -
          HThreeW n ⟨k + j.val, by have := j.isLt; omega⟩) =
      HThreeCost t ε ((k : ℤ) - 1) 1 + ((kp : ℤ) - 1) * HThreeCost t ε ((k : ℤ) - 1) 0 := by
    have hsum_rng : ∑ j : Fin kp,
        HThreeCost t ε (HThreeW n ⟨k + j.val, by have := j.isLt; omega⟩)
          (HThreeU n ⟨k + j.val, by have := j.isLt; omega⟩ -
            HThreeW n ⟨k + j.val, by have := j.isLt; omega⟩) =
        ∑ j ∈ Finset.range kp,
          if j = 0 then HThreeCost t ε ((k : ℤ) - 1) 1 else HThreeCost t ε ((k : ℤ) - 1) 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.isLt
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        rw [HThreeW_x_val hn (by dsimp; omega) (by dsimp; omega),
          HThreeU_x1_val hn rfl]
        dsimp only [k]; congr 1; ring
      · simp only [hj0, ↓reduceIte]
        rw [HThreeW_x_val hn (by dsimp; omega) (by dsimp; omega),
          HThreeU_x_gt_val hn (by dsimp; omega) (by dsimp; omega), sub_self]
    rw [hsum_rng]
    have hkp_sp : kp = 1 + (kp - 1) := by omega
    conv_lhs => rw [hkp_sp, Finset.sum_range_add, Finset.sum_range_one]
    simp only [↓reduceIte, show ∀ j, 1 + j ≠ 0 from fun _ ↦ by omega]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hb_c : ∑ i : Fin (k - 1),
      HThreeCost t ε (HThreeW n ⟨HThreeB0 n - 1 - i.val, by have := i.isLt; omega⟩)
        (HThreeU n ⟨HThreeB0 n - 1 - i.val, by have := i.isLt; omega⟩ -
          HThreeW n ⟨HThreeB0 n - 1 - i.val, by have := i.isLt; omega⟩) =
      ∑ i ∈ Finset.range (k - 1), HThreeCost t ε (i : ℤ) 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ HThreeCost t ε (i : ℤ) 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeW_b_val hn (by dsimp; omega) (by dsimp; omega),
      HThreeU_b_val hn (by dsimp; omega) (by dsimp; omega), sub_self]
    congr 1; dsimp; omega
  have hc_c : ∑ i : Fin (k - 1),
      HThreeCost t ε (HThreeW n ⟨HThreeB0 n + i.val, by have := i.isLt; omega⟩)
        (HThreeU n ⟨HThreeB0 n + i.val, by have := i.isLt; omega⟩ -
          HThreeW n ⟨HThreeB0 n + i.val, by have := i.isLt; omega⟩) =
      ∑ i ∈ Finset.range (k - 1), HThreeCost t ε (-((i : ℤ) + 1)) 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ HThreeCost t ε (-((i : ℤ) + 1)) 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeW_c_val hn (by dsimp; omega) (by dsimp; omega),
      HThreeU_c_val hn (by dsimp; omega) (by dsimp; omega), sub_self]
    congr 1; dsimp; omega
  have hd_c : ∑ i : Fin (k - 2),
      HThreeCost t ε (HThreeW n ⟨n - 1 - i.val, by have := i.isLt; omega⟩)
        (HThreeU n ⟨n - 1 - i.val, by have := i.isLt; omega⟩ -
          HThreeW n ⟨n - 1 - i.val, by have := i.isLt; omega⟩) =
      ∑ i ∈ Finset.range (k - 2), HThreeCost t ε (-((i : ℤ) + 2)) 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ HThreeCost t ε (-((i : ℤ) + 2)) 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [HThreeW_d_val hn (by dsimp; omega), HThreeU_d_val hn (by dsimp; omega)]
    congr 1 <;> (dsimp; omega)
  rw [h0_c, ha_c, hx_c, hb_c, hc_c, hd_c]
  have h2k : 2 * k - 2 = (k - 1) + (k - 1) := by omega
  rw [h2k, Finset.sum_range_add, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hneg0 : ∑ r ∈ Finset.range (k - 1), HThreeCost t ε ((r : ℤ) - ((k : ℤ) - 1)) 0 =
      ∑ i ∈ Finset.range (k - 1), HThreeCost t ε (-((i : ℤ) + 1)) 0 := by
    rw [← Finset.sum_range_reflect (fun i ↦ HThreeCost t ε (-((i : ℤ) + 1)) 0)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; congr 1; omega
  have hneg1 : ∑ r ∈ Finset.range (k - 1), HThreeCost t ε ((r : ℤ) - ((k : ℤ) - 1)) 1 =
      HThreeCost t ε (-1) 1 + ∑ i ∈ Finset.range (k - 2), HThreeCost t ε (-((i : ℤ) + 2)) 1 := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Finset.sum_range_succ]
    have hlast : HThreeCost t ε (((k - 2 : ℕ) : ℤ) - ((k : ℤ) - 1)) 1 = HThreeCost t ε (-1) 1 := by
      congr 1; omega
    rw [hlast, add_comm]
    congr 1
    rw [← Finset.sum_range_reflect (fun i ↦ HThreeCost t ε (-((i : ℤ) + 2)) 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; congr 1; omega
  have hpos0 : ∑ r ∈ Finset.range (k - 1),
      HThreeCost t ε (((k - 1 + r : ℕ) : ℤ) - ((k : ℤ) - 1)) 0 =
      ∑ i ∈ Finset.range (k - 1), HThreeCost t ε (i : ℤ) 0 :=
    Finset.sum_congr rfl fun r _ ↦ by congr 1; omega
  have hpos1 : ∑ r ∈ Finset.range (k - 1),
      HThreeCost t ε (((k - 1 + r : ℕ) : ℤ) - ((k : ℤ) - 1)) 1 =
      ∑ i ∈ Finset.range (k - 1), HThreeCost t ε (i : ℤ) 1 :=
    Finset.sum_congr rfl fun r _ ↦ by congr 1; omega
  rw [hneg0, hneg1, hpos0, hpos1]
  ring

/-- Exact closed-form evaluation of `∑ u : Fin n, HThreePot n v u` for any vertex `v`. -/
private lemma sum_HThreePot_eq {n : ℕ} (hn : 10 ≤ n) (v : Fin n) :
    ((∑ u : Fin n, HThreePot n v u : ℕ) : ℤ) =
      if HThreeW n v < (HThreeK n : ℤ) - 1 then
        if HThreeU n v = HThreeW n v then
          2 * HThreeW n v ^ 2 + (1 - (HThreeK' n : ℤ)) * HThreeW n v +
            (2 * (HThreeK n : ℤ) ^ 2 - 3 * (HThreeK n : ℤ) +
              (HThreeK' n : ℤ) * (HThreeK n : ℤ) - (HThreeK' n : ℤ) + 2)
        else
          2 * HThreeW n v ^ 2 + (3 - (HThreeK' n : ℤ)) * HThreeW n v +
            (2 * (HThreeK n : ℤ) ^ 2 - 3 * (HThreeK n : ℤ) +
              (HThreeK' n : ℤ) * (HThreeK n : ℤ) - (HThreeK' n : ℤ) + 2)
      else
        if HThreeU n v = HThreeW n v then
          4 * (HThreeK n : ℤ) ^ 2 - 6 * (HThreeK n : ℤ) + (HThreeK' n : ℤ) + 1
        else
          4 * (HThreeK n : ℤ) ^ 2 - 4 * (HThreeK n : ℤ) + (HThreeK' n : ℤ) - 1 := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  set k := HThreeK n
  set kp := HThreeK' n
  set t := HThreeW n v
  set ε : ℤ := HThreeU n v - t
  have hε : ε = 0 ∨ ε = 1 := HThreeU_sub_HThreeW_eq_zero_or_one hn v
  have ht_bounds : -((k : ℤ) - 1) ≤ t ∧ t ≤ (k : ℤ) - 1 := HThreeW_bounds hn v
  have hpot_eq : ∀ u : Fin n,
      (HThreePot n v u : ℤ) =
        HThreeCost t ε (HThreeW n u) (HThreeU n u - HThreeW n u) - if u = v then 1 else 0 := by
    intro u
    dsimp [HThreePot, HThreeCost, ε, t]
    split_ifs with huv
    · subst huv; simp
    · rw [sub_zero]
      have h1 : ((HThreeU n v - HThreeU n u).natAbs : ℤ) = |HThreeU n v - HThreeU n u| :=
        Int.natCast_natAbs _
      have h2 : ((HThreeW n v - HThreeW n u).natAbs : ℤ) = |HThreeW n v - HThreeW n u| :=
        Int.natCast_natAbs _
      have hU : HThreeW n v + (HThreeU n v - HThreeW n v) -
          (HThreeW n u + (HThreeU n u - HThreeW n u)) = HThreeU n v - HThreeU n u := by ring
      rw [hU, ← h1, ← h2]
      push_cast; rfl
  have hsum_cast : ((∑ u : Fin n, HThreePot n v u : ℕ) : ℤ) =
      (∑ u : Fin n, HThreeCost t ε (HThreeW n u) (HThreeU n u - HThreeW n u)) - 1 := by
    rw [Nat.cast_sum]
    simp_rw [hpot_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  rw [hsum_cast, sum_HThreeCost_blocks hn t ε]
  by_cases ht_lt : t < (k : ℤ) - 1
  · let a : ℕ := (t + ((k : ℤ) - 1)).toNat
    let b : ℕ := ((k : ℤ) - 2 - t).toNat
    have ha_eq : (a : ℤ) = t + ((k : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
    have hb_eq : (b : ℤ) = (k : ℤ) - 2 - t := Int.toNat_of_nonneg (by omega)
    have hab : 2 * k - 2 = a + 1 + b := by omega
    rw [hab, Finset.sum_range_add, Finset.sum_range_succ, sum_HThreeCost_left hε ha_eq]
    have hmid : HThreeCost t ε ((a : ℤ) - ((k : ℤ) - 1)) 0 +
        HThreeCost t ε ((a : ℤ) - ((k : ℤ) - 1)) 1 = 2 := by
      rw [show (a : ℤ) - ((k : ℤ) - 1) = t by omega]
      exact HThreeCost_pair_eq hε
    have hright : ∑ r ∈ Finset.range b,
        (HThreeCost t ε (((a + 1 + r : ℕ) : ℤ) - ((k : ℤ) - 1)) 0 +
          HThreeCost t ε (((a + 1 + r : ℕ) : ℤ) - ((k : ℤ) - 1)) 1) =
        (b : ℤ) * ((b : ℤ) + 1) + (b : ℤ) * (1 - ε) := by
      have h1 : ∑ r ∈ Finset.range b,
          (HThreeCost t ε (((a + 1 + r : ℕ) : ℤ) - ((k : ℤ) - 1)) 0 +
            HThreeCost t ε (((a + 1 + r : ℕ) : ℤ) - ((k : ℤ) - 1)) 1) =
          ∑ r ∈ Finset.range b, (2 * ((r : ℤ) + 1) + (1 - ε)) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_range] at hr
          rw [HThreeCost_pair_gt hε (by omega)]
          omega
      rw [h1, Finset.sum_add_distrib, sum_two_mul_succ_int, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hmid, hright]
    simp only [ht_lt, ↓reduceIte]
    rcases hε with h0 | h1
    · have hUt : HThreeU n v = t := by omega
      simp only [hUt, ↓reduceIte]
      have htop1 : HThreeCost t ε ((k : ℤ) - 1) 1 = (k : ℤ) - t := by
        dsimp [HThreeCost]; rw [h0, abs_of_neg (by omega), abs_of_neg (by omega)]; omega
      have htop0 : HThreeCost t ε ((k : ℤ) - 1) 0 = (k : ℤ) - 1 - t := by
        dsimp [HThreeCost]; rw [h0, abs_of_neg (by omega), abs_of_neg (by omega)]; omega
      rw [htop1, htop0, h0, ha_eq, hb_eq]; ring
    · have hUt : HThreeU n v ≠ t := by omega
      simp only [hUt, ↓reduceIte]
      have htop1 : HThreeCost t ε ((k : ℤ) - 1) 1 = (k : ℤ) - 1 - t := by
        dsimp [HThreeCost]; rw [h1, abs_of_neg (by omega), abs_of_neg (by omega)]; omega
      have htop0 : HThreeCost t ε ((k : ℤ) - 1) 0 = (k : ℤ) - 1 - t := by
        dsimp [HThreeCost]; rw [h1, abs_of_nonpos (by omega), abs_of_neg (by omega)]; omega
      rw [htop1, htop0, h1, ha_eq, hb_eq]; ring
  · have ht_eq : t = (k : ℤ) - 1 := by omega
    have h2k_eq : ((2 * k - 2 : ℕ) : ℤ) = t + ((k : ℤ) - 1) := by omega
    rw [sum_HThreeCost_left hε h2k_eq]
    simp only [ht_lt, ↓reduceIte]
    have h2k_cast : ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 := by omega
    rw [h2k_cast]
    rcases hε with h0 | h1
    · have hUt : HThreeU n v = t := by omega
      simp only [hUt, ↓reduceIte]
      have htop1 : HThreeCost t ε ((k : ℤ) - 1) 1 = 1 := by
        dsimp [HThreeCost]; rw [h0, ht_eq]; simp
      have htop0 : HThreeCost t ε ((k : ℤ) - 1) 0 = 1 := by
        dsimp [HThreeCost]; rw [h0, ht_eq]; simp
      rw [htop1, htop0, h0]; ring
    · have hUt : HThreeU n v ≠ t := by omega
      simp only [hUt, ↓reduceIte]
      have htop1 : HThreeCost t ε ((k : ℤ) - 1) 1 = 1 := by
        dsimp [HThreeCost]; rw [h1, ht_eq]; simp
      have htop0 : HThreeCost t ε ((k : ℤ) - 1) 0 = 1 := by
        dsimp [HThreeCost]; rw [h1, ht_eq]; simp
      rw [htop1, htop0, h1]; ring

/-- Universal sharp lower bound on `distWeight v` for every vertex `v` of `H_{n,3}`. -/
private lemma distWeight_HThree_ge_min {n : ℕ} (hn : 10 ≤ n) (v : Fin n) :
    (if HThreeK' n = 2 then
      2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n - HThreeK' n + 2
    else
      2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n - 2 * HThreeK' n + 5) ≤
      (HThree n hn).distWeight v := by
  have hk := three_le_HThreeK hn
  have hkp := HThreeK'_bounds hn
  have hpot_le : ∑ u : Fin n, HThreePot n v u ≤ (HThree n hn).distWeight v := by
    rw [SimpleGraph.distWeight_def]
    exact Finset.sum_le_sum fun u _ ↦ HThreePot_le_dist hn v u
  have heq := sum_HThreePot_eq hn v
  set k := HThreeK n
  set kp := HThreeK' n
  set t := HThreeW n v
  have hpot_z : (if kp = 2 then
      2 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + (kp : ℤ) * (k : ℤ) - (kp : ℤ) + 2
    else
      2 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + (kp : ℤ) * (k : ℤ) - 2 * (kp : ℤ) + 5) ≤
      ((∑ u : Fin n, HThreePot n v u : ℕ) : ℤ) := by
    rw [heq]
    have hkp_cases : kp = 2 ∨ kp = 3 ∨ kp = 4 ∨ kp = 5 := by omega
    rcases hkp_cases with h2 | h3 | h4 | h5
    · simp only [h2, ↓reduceIte, Nat.cast_ofNat]
      split_ifs <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1), sq_nonneg (t + 1)]
    · simp only [h3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.cast_ofNat]
      split_ifs <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1)]
    · simp only [h4, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.cast_ofNat]
      split_ifs <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1), sq_nonneg (2 * t - 1)]
    · simp only [h5, show (5 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.cast_ofNat]
      split_ifs <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1), sq_nonneg (t - 2)]
  have hle_z : ((if kp = 2 then
      2 * k ^ 2 - 3 * k + kp * k - kp + 2
    else
      2 * k ^ 2 - 3 * k + kp * k - 2 * kp + 5 : ℕ) : ℤ) ≤
      ((HThree n hn).distWeight v : ℤ) := by
    refine le_trans ?_ (hpot_z.trans (Int.ofNat_le.mpr hpot_le))
    have h1 : 3 * k ≤ 2 * k ^ 2 := by nlinarith
    have h2 : kp ≤ 2 * k ^ 2 - 3 * k + kp * k := by nlinarith
    have h3 : 2 * kp ≤ 2 * k ^ 2 - 3 * k + kp * k := by nlinarith
    split_ifs <;> zify [h1, h2, h3] <;> linarith
  exact Int.ofNat_le.mp hle_z

/-! ### Exact Distances and Transmissions for `b₁` and `b₂` -/

/-- Exact distance from `b₁` in `H_{n,3}` equals `HThreePot n (HThree_b1 n hn) u`. -/
private lemma dist_HThree_b1 {n : ℕ} (hn : 10 ≤ n) (u : Fin n) :
    (HThree n hn).dist (HThree_b1 n hn) u = HThreePot n (HThree_b1 n hn) u := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  refine le_antisymm ?_ (HThreePot_le_dist hn _ u)
  have hb1_val : (HThree_b1 n hn).val = HThreeB0 n - 1 := rfl
  have hb1_U := HThreeU_b1 hn
  have hb1_W := HThreeW_b1 hn
  have hb : ∀ i (hi1 : 1 ≤ i) (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_b1 n hn) ⟨HThreeB0 n - i, by omega⟩ ≤ i - 1 := by
    intro i
    induction i with
    | zero => intro hi1; omega
    | succ i ih =>
      intro _ hi
      rcases i with _ | i
      · have heq : (⟨HThreeB0 n - 1, by omega⟩ : Fin n) = HThree_b1 n hn := Fin.ext rfl
        rw [heq, SimpleGraph.dist_self]
      · have hstep : (HThree n hn).Adj ⟨HThreeB0 n - (i + 1), by omega⟩
            ⟨HThreeB0 n - (i + 1 + 1), by omega⟩ :=
          ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))).symm
        have := dist_HThree_adj_step hn (u := HThree_b1 n hn) hstep
        have := ih (by omega) (by omega)
        omega
  have ha0 : (HThree n hn).dist (HThree_b1 n hn) (HThree_a0 n hn) ≤ 1 := by
    have ha0_val : (HThree_a0 n hn).val = 0 := rfl
    have hadj : (HThree n hn).Adj (HThree_a0 n hn) (HThree_b1 n hn) :=
      (HThree_adj_lt_iff hn (by rw [ha0_val, hb1_val]; omega)).mpr
        (Or.inr (Or.inr (HThreeChord_a0_b1 rfl hb1_val)))
    exact ((HThree n hn).dist_eq_one_iff_adj.mpr hadj.symm).le
  have ha : ∀ i (hi1 : 1 ≤ i) (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_b1 n hn) ⟨i, by omega⟩ ≤ i := by
    intro i hi1 hi
    have hstep : (HThree n hn).Adj ⟨HThreeB0 n - i, by omega⟩ ⟨i, by omega⟩ :=
      ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr
        (Or.inr (Or.inr (HThreeChord_ab hi1 hi rfl)))).symm
    have := dist_HThree_adj_step hn (u := HThree_b1 n hn) hstep
    have := hb i hi1 hi
    omega
  have hc : ∀ i (hi1 : 1 ≤ i) (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_b1 n hn) ⟨HThreeB0 n - 1 + i, by omega⟩ ≤ i := by
    intro i
    induction i with
    | zero => intro hi1; omega
    | succ i ih =>
      intro _ hi
      rcases i with _ | i
      · have hadj : (HThree n hn).Adj (HThree_b1 n hn) ⟨HThreeB0 n - 1 + 1, by omega⟩ :=
          (HThree_adj_lt_iff hn (by rw [hb1_val]; dsimp; omega)).mpr (Or.inl (by rw [hb1_val]))
        exact ((HThree n hn).dist_eq_one_iff_adj.mpr hadj).le
      · have hstep : (HThree n hn).Adj ⟨HThreeB0 n - 1 + (i + 1), by omega⟩
            ⟨HThreeB0 n - 1 + (i + 1 + 1), by omega⟩ :=
          (HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))
        have := dist_HThree_adj_step hn (u := HThree_b1 n hn) hstep
        have := ih (by omega) (by omega)
        omega
  have hd : ∀ i (hi1 : 1 ≤ i) (hi : i + 1 < HThreeK n),
      (HThree n hn).dist (HThree_b1 n hn) ⟨n - i, by omega⟩ ≤ i + 1 := by
    intro i hi1 hi
    have hstep : (HThree n hn).Adj ⟨HThreeB0 n - 1 + i, by omega⟩ ⟨n - i, by omega⟩ :=
      (HThree_adj_lt_iff hn (by dsimp; omega)).mpr
        (Or.inr (Or.inr (HThreeChord_cd (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))))
    have := dist_HThree_adj_step hn (u := HThree_b1 n hn) hstep
    have := hc i hi1 (by omega)
    omega
  have hult := u.isLt
  by_cases huv : u = HThree_b1 n hn
  · subst huv; simp [HThreePot]
  · have hpot_val : HThreePot n (HThree_b1 n hn) u =
        max 1 (max (-HThreeU n u).natAbs (-HThreeW n u).natAbs) := by
      simp [HThreePot, huv, hb1_U, hb1_W]
    rw [hpot_val]
    by_cases h0 : u.val = 0
    · have hu : u = HThree_a0 n hn := Fin.ext h0
      rw [hu, HThreeU_zero rfl, HThreeW_zero rfl]
      simpa using ha0
    · by_cases ha_lt : u.val < HThreeK n
      · rw [HThreeU_a_val (by omega) ha_lt, HThreeW_a_val (by omega) ha_lt]
        have h := ha u.val (by omega) ha_lt
        have : max 1 (max (-(u.val : ℤ)).natAbs (-((u.val : ℤ) - 1)).natAbs) = u.val := by omega
        rw [this]; exact h
      · by_cases hx1 : u.val = HThreeK n
        · rw [HThreeU_x1_val hn hx1, HThreeW_x_val hn (by omega) (by omega)]
          have hstep : (HThree n hn).Adj ⟨HThreeK n - 1, by omega⟩ u :=
            (HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))
          have := dist_HThree_adj_step hn (u := HThree_b1 n hn) hstep
          have := ha (HThreeK n - 1) (by omega) (by omega)
          omega
        · by_cases hx_lt : u.val < HThreeK n + HThreeK' n
          · rw [HThreeU_x_gt_val hn (by omega) hx_lt, HThreeW_x_val hn (by omega) hx_lt]
            have hstep := HThree_adj_bk1_x hn (u := u) (by omega) hx_lt
            have hb_last := hb (HThreeK n - 1) (by omega) (by omega)
            have heq : (⟨HThreeB0 n - (HThreeK n - 1), by omega⟩ : Fin n) =
                ⟨HThreeK n + HThreeK' n, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hb_last
            have := dist_HThree_adj_step hn (u := HThree_b1 n hn) hstep
            omega
          · by_cases hb_lt : u.val < HThreeB0 n
            · have hne1 : u.val ≠ HThreeB0 n - 1 := fun h ↦ huv (Fin.ext (h.trans hb1_val.symm))
              rw [HThreeU_b_val hn (by omega) hb_lt, HThreeW_b_val hn (by omega) hb_lt]
              have h := hb (HThreeB0 n - u.val) (by omega) (by omega)
              have heq : (⟨HThreeB0 n - (HThreeB0 n - u.val), by omega⟩ : Fin n) = u :=
                Fin.ext (by dsimp; omega)
              rw [heq] at h; omega
            · by_cases hc_lt : u.val < HThreeB0 n + HThreeK n - 1
              · rw [HThreeU_c_val hn (by omega) hc_lt, HThreeW_c_val hn (by omega) hc_lt]
                have h := hc (u.val + 1 - HThreeB0 n) (by omega) (by omega)
                have heq : (⟨HThreeB0 n - 1 + (u.val + 1 - HThreeB0 n), by omega⟩ : Fin n) = u :=
                  Fin.ext (by dsimp; omega)
                rw [heq] at h; omega
              · rw [HThreeU_d_val hn (by omega), HThreeW_d_val hn (by omega)]
                have h := hd (n - u.val) (by omega) (by omega)
                have heq : (⟨n - (n - u.val), by omega⟩ : Fin n) = u :=
                  Fin.ext (by dsimp; omega)
                rw [heq] at h; omega

/-- Exact distance from `b₂` in `H_{n,3}` equals `HThreePot n (HThree_b2 n hn) u`. -/
private lemma dist_HThree_b2 {n : ℕ} (hn : 10 ≤ n) (u : Fin n) :
    (HThree n hn).dist (HThree_b2 n hn) u = HThreePot n (HThree_b2 n hn) u := by
  obtain ⟨hk, hkp1, hkp2, hne, hB0⟩ := HThree_params hn
  refine le_antisymm ?_ (HThreePot_le_dist hn _ u)
  have hb2_val : (HThree_b2 n hn).val = HThreeB0 n - 2 := rfl
  have hb1_val : (HThree_b1 n hn).val = HThreeB0 n - 1 := rfl
  have hb2_U := HThreeU_b2 hn
  have hb2_W := HThreeW_b2 hn
  have hb2_b1 : (HThree n hn).Adj (HThree_b2 n hn) (HThree_b1 n hn) :=
    (HThree_adj_lt_iff hn (by rw [hb2_val, hb1_val]; omega)).mpr
      (Or.inl (by rw [hb2_val, hb1_val]; omega))
  have hb_ge2 : ∀ i (hi2 : 2 ≤ i) (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_b2 n hn) ⟨HThreeB0 n - i, by omega⟩ ≤ i - 2 := by
    intro i
    induction i with
    | zero => intro hi2; omega
    | succ i ih =>
      intro hi2 hi
      rcases eq_or_lt_of_le hi2 with heq | hgt
      · have : (⟨HThreeB0 n - (i + 1), by omega⟩ : Fin n) = HThree_b2 n hn :=
          Fin.ext (by dsimp; rw [hb2_val]; omega)
        rw [this, SimpleGraph.dist_self]
        exact Nat.zero_le _
      · have hstep : (HThree n hn).Adj ⟨HThreeB0 n - i, by omega⟩
            ⟨HThreeB0 n - (i + 1), by omega⟩ :=
          ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))).symm
        have := dist_HThree_adj_step hn (u := HThree_b2 n hn) hstep
        have := ih (by omega) (by omega)
        omega
  have ha1 : (HThree n hn).dist (HThree_b2 n hn) ⟨1, by omega⟩ ≤ 1 := by
    have hadj : (HThree n hn).Adj ⟨1, by omega⟩ (HThree_b2 n hn) :=
      (HThree_adj_lt_iff hn (by dsimp; rw [hb2_val]; omega)).mpr
        (Or.inr (Or.inr
          (HThreeChord_ab_pred le_rfl (by dsimp; omega) (by dsimp; rw [hb2_val]; omega))))
    exact ((HThree n hn).dist_eq_one_iff_adj.mpr hadj.symm).le
  have ha_ge2 : ∀ i (hi2 : 2 ≤ i) (hi : i < HThreeK n),
      (HThree n hn).dist (HThree_b2 n hn) ⟨i, by omega⟩ ≤ i - 1 := by
    intro i hi2 hi
    have hstep : (HThree n hn).Adj ⟨HThreeB0 n - i, by omega⟩ ⟨i, by omega⟩ :=
      ((HThree_adj_lt_iff hn (by dsimp; omega)).mpr
        (Or.inr (Or.inr (HThreeChord_ab (by dsimp; omega) hi rfl)))).symm
    have := dist_HThree_adj_step hn (u := HThree_b2 n hn) hstep
    have := hb_ge2 i hi2 hi
    omega
  have hvia_b1 : ∀ w : Fin n,
      (HThree n hn).dist (HThree_b2 n hn) w ≤
        1 + (HThree n hn).dist (HThree_b1 n hn) w := fun w ↦ by
    have htri := (HThree_connected hn).dist_triangle
      (u := HThree_b2 n hn) (v := HThree_b1 n hn) (w := w)
    have h1 : (HThree n hn).dist (HThree_b2 n hn) (HThree_b1 n hn) = 1 :=
      (HThree n hn).dist_eq_one_iff_adj.mpr hb2_b1
    omega
  have hult := u.isLt
  by_cases huv : u = HThree_b2 n hn
  · subst huv; simp [HThreePot]
  · have hpot_val : HThreePot n (HThree_b2 n hn) u =
        max 1 (max (1 - HThreeU n u).natAbs (1 - HThreeW n u).natAbs) := by
      simp [HThreePot, huv, hb2_U, hb2_W]
    rw [hpot_val]
    by_cases h0 : u.val = 0
    · rw [HThreeU_zero h0, HThreeW_zero h0]
      have hb1d := dist_HThree_b1 hn u
      have hne1 : u ≠ HThree_b1 n hn := fun h ↦ by
        have := congrArg Fin.val h; rw [hb1_val] at this; omega
      have hb1p : HThreePot n (HThree_b1 n hn) u = 1 := by
        simp [HThreePot, hne1, HThreeU_b1 hn, HThreeW_b1 hn, HThreeU_zero h0, HThreeW_zero h0]
      have := hvia_b1 u
      rw [hb1p] at hb1d; omega
    · by_cases ha_lt : u.val < HThreeK n
      · rw [HThreeU_a_val (by omega) ha_lt, HThreeW_a_val (by omega) ha_lt]
        by_cases hu1 : u.val = 1
        · have heq : u = ⟨1, by omega⟩ := Fin.ext hu1
          rw [hu1]
          have h1 : (HThree n hn).dist (HThree_b2 n hn) u ≤ 1 := by rw [heq]; exact ha1
          omega
        · have h := ha_ge2 u.val (by omega) ha_lt
          have heq : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
          rw [heq] at h
          omega
      · by_cases hx1 : u.val = HThreeK n
        · rw [HThreeU_x1_val hn hx1, HThreeW_x_val hn (by omega) (by omega)]
          have hstep : (HThree n hn).Adj ⟨HThreeK n - 1, by omega⟩ u :=
            (HThree_adj_lt_iff hn (by dsimp; omega)).mpr (Or.inl (by dsimp; omega))
          have := dist_HThree_adj_step hn (u := HThree_b2 n hn) hstep
          have := ha_ge2 (HThreeK n - 1) (by omega) (by omega)
          omega
        · by_cases hx_lt : u.val < HThreeK n + HThreeK' n
          · rw [HThreeU_x_gt_val hn (by omega) hx_lt, HThreeW_x_val hn (by omega) hx_lt]
            have hstep := HThree_adj_bk1_x hn (u := u) (by omega) hx_lt
            have hb_last := hb_ge2 (HThreeK n - 1) (by omega) (by omega)
            have heq : (⟨HThreeB0 n - (HThreeK n - 1), by omega⟩ : Fin n) =
                ⟨HThreeK n + HThreeK' n, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hb_last
            have := dist_HThree_adj_step hn (u := HThree_b2 n hn) hstep
            omega
          · by_cases hb_lt : u.val < HThreeB0 n
            · by_cases hu_b1 : u.val = HThreeB0 n - 1
              · have heq : u = HThree_b1 n hn := Fin.ext (hu_b1.trans hb1_val.symm)
                rw [heq, HThreeU_b1 hn, HThreeW_b1 hn]
                have h1 : (HThree n hn).dist (HThree_b2 n hn) (HThree_b1 n hn) = 1 :=
                  (HThree n hn).dist_eq_one_iff_adj.mpr hb2_b1
                omega
              · have hne2 : u.val ≠ HThreeB0 n - 2 := fun h ↦ huv (Fin.ext (h.trans hb2_val.symm))
                rw [HThreeU_b_val hn (by omega) hb_lt, HThreeW_b_val hn (by omega) hb_lt]
                have h := hb_ge2 (HThreeB0 n - u.val) (by omega) (by omega)
                have heq : (⟨HThreeB0 n - (HThreeB0 n - u.val), by omega⟩ : Fin n) = u :=
                  Fin.ext (by dsimp; omega)
                rw [heq] at h; omega
            · have hne1 : u ≠ HThree_b1 n hn := fun h ↦ by
                have := congrArg Fin.val h; rw [hb1_val] at this; omega
              have hb1d := dist_HThree_b1 hn u
              have := hvia_b1 u
              have hUW_neg : HThreeU n u ≤ -1 ∧ HThreeW n u ≤ -1 := by
                by_cases hc_lt : u.val < HThreeB0 n + HThreeK n - 1
                · rw [HThreeU_c_val hn (by omega) hc_lt, HThreeW_c_val hn (by omega) hc_lt]; omega
                · rw [HThreeU_d_val hn (by omega), HThreeW_d_val hn (by omega)]; omega
              dsimp [HThreePot] at hb1d
              simp only [hne1, ↓reduceIte, HThreeU_b1 hn, HThreeW_b1 hn] at hb1d
              omega

/-- Exact transmission of `b₁` in `H_{n,3}`. -/
theorem distWeight_HThree_b1 {n : ℕ} (hn : 10 ≤ n) :
    (HThree n hn).distWeight (HThree_b1 n hn) =
      2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n - HThreeK' n + 2 := by
  have hk := three_le_HThreeK hn
  have hkp := HThreeK'_bounds hn
  have hsum : (HThree n hn).distWeight (HThree_b1 n hn) =
      ∑ u : Fin n, HThreePot n (HThree_b1 n hn) u := by
    rw [SimpleGraph.distWeight_def]
    exact Finset.sum_congr rfl fun u _ ↦ dist_HThree_b1 hn u
  have hz := sum_HThreePot_eq hn (HThree_b1 n hn)
  rw [HThreeU_b1 hn, HThreeW_b1 hn] at hz
  have hlt : (0 : ℤ) < (HThreeK n : ℤ) - 1 := by omega
  simp only [hlt, ↓reduceIte] at hz
  rw [hsum]
  have h1 : 3 * HThreeK n ≤ 2 * HThreeK n ^ 2 := by nlinarith
  have h2 : HThreeK' n ≤ 2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n := by nlinarith
  zify [h1, h2]
  rw [Nat.cast_sum] at hz
  linarith

/-- Exact transmission of `b₂` in `H_{n,3}`. -/
theorem distWeight_HThree_b2 {n : ℕ} (hn : 10 ≤ n) :
    (HThree n hn).distWeight (HThree_b2 n hn) =
      2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n - 2 * HThreeK' n + 5 := by
  have hk := three_le_HThreeK hn
  have hkp := HThreeK'_bounds hn
  have hsum : (HThree n hn).distWeight (HThree_b2 n hn) =
      ∑ u : Fin n, HThreePot n (HThree_b2 n hn) u := by
    rw [SimpleGraph.distWeight_def]
    exact Finset.sum_congr rfl fun u _ ↦ dist_HThree_b2 hn u
  have hz := sum_HThreePot_eq hn (HThree_b2 n hn)
  rw [HThreeU_b2 hn, HThreeW_b2 hn] at hz
  have hlt : (1 : ℤ) < (HThreeK n : ℤ) - 1 := by omega
  simp only [hlt, ↓reduceIte] at hz
  rw [hsum]
  have h1 : 3 * HThreeK n ≤ 2 * HThreeK n ^ 2 := by nlinarith
  have h2 : 2 * HThreeK' n ≤ 2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n := by
    nlinarith
  zify [h1, h2]
  rw [Nat.cast_sum] at hz
  linarith

/-- Exact minimum transmission (`graphWeight`) of `H_{n,3}`. -/
theorem graphWeight_HThree {n : ℕ} (hn : 10 ≤ n) :
    (HThree n hn).graphWeight =
      if HThreeK' n = 2 then
        2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n - HThreeK' n + 2
      else
        2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n - 2 * HThreeK' n + 5 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · split_ifs with h2
    · exact ((HThree n hn).graphWeight_le_distWeight (HThree_b1 n hn)).trans_eq
        (distWeight_HThree_b1 hn)
    · exact ((HThree n hn).graphWeight_le_distWeight (HThree_b2 n hn)).trans_eq
        (distWeight_HThree_b2 hn)
  · obtain ⟨v, hv⟩ := (HThree n hn).exists_distWeight_eq_graphWeight
    exact hv ▸ distWeight_HThree_ge_min hn v

/-! ### Refutations and Exact Proximity of `H_{n,3}` -/

/-- For every `n ≥ 10`, `a₀` is not a median vertex of `H_{n,3}` (strictly beaten by `b₁`). -/
theorem not_isMedian_HThree_a0 (n : ℕ) (hn : 10 ≤ n) :
    ¬ IsMedian (HThree n hn) (HThree_a0 n hn) := by
  rw [isMedian_iff_forall_le]
  intro h
  have hle := h (HThree_b1 n hn)
  rw [distWeight_HThree_a0 hn, distWeight_HThree_b1 hn] at hle
  have hk := three_le_HThreeK hn
  have hkp := HThreeK'_bounds hn
  have h1 : 3 * HThreeK n ≤ 2 * HThreeK n ^ 2 := by nlinarith
  have h2 : HThreeK' n ≤ 2 * HThreeK n ^ 2 - 3 * HThreeK n + HThreeK' n * HThreeK n := by nlinarith
  omega

/-- Exact proximity of `H_{n,3}`: for every `n ≥ 10`,
`π(H_{n,3}) = (n² + 2n - c_r) / (8(n - 1))` with `c_0 = 24`, `c_1 = 43`, `c_2 = 0`, `c_3 = 7`. -/
theorem proximity_HThree_eq (n : ℕ) (hn : 10 ≤ n) :
    proximity (HThree n hn) =
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) -
        (match n % 4 with | 0 => 24 | 1 => 43 | 2 => 0 | _ => 7 : ℝ)) /
        (8 * ((n : ℝ) - 1)) := by
  rw [proximity_def, Fintype.card_fin, graphWeight_HThree hn]
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk_eq : HThreeK n = (n + 2) / 4 := rfl
  have hkp_eq : HThreeK' n = n + 4 - 4 * HThreeK n := rfl
  have hk3 := three_le_HThreeK hn
  have h1 : 3 * HThreeK n ≤ 2 * HThreeK n ^ 2 := by nlinarith
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · have hn_eq : n = 4 * HThreeK n := by omega
    have hkp : HThreeK' n = 4 := by omega
    rw [hr, hkp]
    simp only [show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have h2 : 2 * 4 ≤ 2 * HThreeK n ^ 2 - 3 * HThreeK n + 4 * HThreeK n := by nlinarith
    have hcast : ((2 * HThreeK n ^ 2 - 3 * HThreeK n + 4 * HThreeK n - 2 * 4 + 5 : ℕ) : ℝ) =
        2 * (HThreeK n : ℝ) ^ 2 + (HThreeK n : ℝ) - 3 := by
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
    rw [hcast]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) := by exact_mod_cast hn_eq
    field_simp [hden]; rw [hnR]; ring
  · have hn_eq : n = 4 * HThreeK n + 1 := by omega
    have hkp : HThreeK' n = 5 := by omega
    rw [hr, hkp]
    simp only [show (5 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have h2 : 2 * 5 ≤ 2 * HThreeK n ^ 2 - 3 * HThreeK n + 5 * HThreeK n := by nlinarith
    have hcast : ((2 * HThreeK n ^ 2 - 3 * HThreeK n + 5 * HThreeK n - 2 * 5 + 5 : ℕ) : ℝ) =
        2 * (HThreeK n : ℝ) ^ 2 + 2 * (HThreeK n : ℝ) - 5 := by
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
    rw [hcast]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) + 1 := by exact_mod_cast hn_eq
    field_simp [hden]; rw [hnR]; ring
  · have hn_eq : n + 2 = 4 * HThreeK n := by omega
    have hkp : HThreeK' n = 2 := by omega
    rw [hr, hkp]
    simp only [↓reduceIte]
    have h2 : 2 ≤ 2 * HThreeK n ^ 2 - 3 * HThreeK n + 2 * HThreeK n := by nlinarith
    have hcast : ((2 * HThreeK n ^ 2 - 3 * HThreeK n + 2 * HThreeK n - 2 + 2 : ℕ) : ℝ) =
        2 * (HThreeK n : ℝ) ^ 2 - (HThreeK n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
    rw [hcast]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) - 2 := by
      have hR : (n : ℝ) + 2 = 4 * (HThreeK n : ℝ) := by exact_mod_cast hn_eq
      linarith
    field_simp [hden]; rw [hnR]; ring
  · have hn_eq : n + 1 = 4 * HThreeK n := by omega
    have hkp : HThreeK' n = 3 := by omega
    rw [hr, hkp]
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have h2 : 2 * 3 ≤ 2 * HThreeK n ^ 2 - 3 * HThreeK n + 3 * HThreeK n := by nlinarith
    have hcast : ((2 * HThreeK n ^ 2 - 3 * HThreeK n + 3 * HThreeK n - 2 * 3 + 5 : ℕ) : ℝ) =
        2 * (HThreeK n : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
    rw [hcast]
    have hnR : (n : ℝ) = 4 * (HThreeK n : ℝ) - 1 := by
      have hR : (n : ℝ) + 1 = 4 * (HThreeK n : ℝ) := by exact_mod_cast hn_eq
      linarith
    field_simp [hden]; rw [hnR]; ring

/-- Formula claimed in the paper for `π(H_{n,3})`. -/
@[expose] noncomputable def claimedHThreeFormula (n : ℕ) : ℝ :=
  ((n : ℝ) + 5) / 8 +
    (match n % 4 with | 0 => 11 | 1 => 8 | 2 => 11 | _ => 12 : ℝ) /
      (8 * ((n : ℝ) - 1))

lemma claimedHThreeFormula_def (n : ℕ) :
    claimedHThreeFormula n =
      ((n : ℝ) + 5) / 8 +
        (match n % 4 with | 0 => 11 | 1 => 8 | 2 => 11 | _ => 12 : ℝ) /
          (8 * ((n : ℝ) - 1)) := rfl

/-- For every `n ≥ 10`, `π(H_{n,3})` strictly differs from `claimedHThreeFormula n`. -/
theorem proximity_HThree_ne_claimed (n : ℕ) (hn : 10 ≤ n) :
    proximity (HThree n hn) ≠ claimedHThreeFormula n := by
  have hle : proximity (HThree n hn) ≤ avgDist (HThree n hn) (HThree_a0 n hn) :=
    proximity_le_avgDist (HThree n hn) (by simp; omega) (HThree_a0 n hn)
  rw [avgDist_HThree_a0 hn] at hle
  rw [claimedHThreeFormula_def]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [h] at hle ⊢ <;> norm_num at hle ⊢ <;> linarith

/-- Upper bound `(n + 5)/8 + 3/(4(n - 1))` for maximal outerplanar graphs (Corollary 3.8). -/
@[expose] noncomputable def cor38Bound (n : ℕ) : ℝ :=
  ((n : ℝ) + 5) / 8 + 3 / (4 * ((n : ℝ) - 1))

lemma cor38Bound_def (n : ℕ) :
    cor38Bound n = ((n : ℝ) + 5) / 8 + 3 / (4 * ((n : ℝ) - 1)) := rfl

/-- For every `n ≥ 10`, `cor38Bound n - proximity (HThree n hn) > 1 / 4`, refuting the claim that
the proximity gap approaches `0` as `n → ∞`. -/
theorem cor38Bound_sub_proximity_HThree_gt_quarter (n : ℕ) (hn : 10 ≤ n) :
    cor38Bound n - proximity (HThree n hn) > 1 / 4 := by
  rw [cor38Bound_def, proximity_HThree_eq n hn]
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : (0 : ℝ) < 8 * ((n : ℝ) - 1) := by positivity
  have hmain : ∀ c : ℝ, 0 ≤ c →
      ((n : ℝ) + 5) / 8 + 3 / (4 * ((n : ℝ) - 1)) -
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) - c) / (8 * ((n : ℝ) - 1)) > 1 / 4 := by
    intro c hc
    have hdiff :
        ((n : ℝ) + 5) / 8 + 3 / (4 * ((n : ℝ) - 1)) -
          ((n : ℝ) ^ 2 + 2 * (n : ℝ) - c) / (8 * ((n : ℝ) - 1)) - 1 / 4 =
          (3 + c) / (8 * ((n : ℝ) - 1)) := by
      field_simp [hden.ne']
      ring
    have hterm : (0 : ℝ) < (3 + c) / (8 * ((n : ℝ) - 1)) := div_pos (by linarith) hpos
    linarith
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [h] <;> exact hmain _ (by norm_num)

end HThreeMetric

end Papers.arxiv_2508_10077
