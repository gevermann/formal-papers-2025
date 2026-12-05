/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batoul S. Mortazavi-Samarin, Mehdi Rostami,
   "Non-reflexivity of the Banach space $\Lambda\mathrm{BV}^{(p)}$", arXiv:2504.19781,
   https://arxiv.org/abs/2504.19781. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.WatermanShiba.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Witness Function `h ∈ ΛBV^{(q)}` and Disjoint Interval Sequence

This module formalizes the construction of the dual-exponent witness function
`h = ∑' n, h_n ∈ ΛBV^{(q)}` (`‖h‖_{Λ, q} ≤ 1`) and the strictly decreasing sequence `(r_i)_{i ≥ 0}`
producing pairwise non-overlapping intervals `J_i = [r_{i+1}, r_i] ⊆ [0, 3/8)` with
`|h(J_i)| > 0` for all `i ∈ ℕ`, following Section 2 of Mortazavi-Samarin and Rostami
(`arXiv:2504.19781`).

## Main declarations

* `Papers.arxiv_2504_19781.blockCard`, `Papers.arxiv_2504_19781.halfBlockCount`,
  `Papers.arxiv_2504_19781.stepLeft`, `Papers.arxiv_2504_19781.stepRight`,
  `Papers.arxiv_2504_19781.stepSet`: dyadic step-interval grid `M_n = 2^{3n-1}` and disjoint
  half-open intervals `[b_{n, j}, c_{n, j}) ⊆ (0, 3/8)`.
* `Papers.arxiv_2504_19781.witnessLayer`, `Papers.arxiv_2504_19781.witnessFun`: the layer
  step functions `h_n` with `V_{Λ, q}(h_n) ≤ 2^{-n}` and their disjointly supported sum `h`
  satisfying `eWatermanShibaVariation Λ q h ≤ 1`.
* `Papers.arxiv_2504_19781.seqPt`: the strictly decreasing sequence `(r_i)_{i ≥ 0}` alternating
  between `c_{k+2, (M_{k+2}-2)/2}` and `b_{k+2, (M_{k+2}-2)/2}` with `|h(r_i) - h(r_{i+1})| > 0`.

## Source correspondence

* `Main_Document-LaTeX.tex.tex` (Section 2, lines 127–173):
  `blockCard`, `halfBlockCount`, `stepLeft`, `stepRight`, `witnessLayer`, `witnessFun`,
  `eWatermanShibaVariation_witnessFun_le_one`, `seqPt`, `seqPt_strictAnti`,
  `abs_witnessFun_sub_seqPt_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology WatermanShiba
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19781

/-! ### Dyadic block parameters and disjoint step intervals -/

/-- Block cardinality `M_n = 2 ^ (3 * n - 1)`. -/
def blockCard (n : ℕ) : ℕ := 2 ^ (3 * n - 1)

/-- Number of active step intervals `(M_n - 2) / 2 = 2 ^ (3 * n - 2) - 1` at level `n`. -/
def halfBlockCount (n : ℕ) : ℕ := 2 ^ (3 * n - 2) - 1

/-- Left endpoint `b_{n, j+1} = 2^{-n} + 2j / 2^{4n}` of the `j`-th step interval at level `n`. -/
def stepLeft (n j : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n + (2 * (j : ℝ)) / (2 : ℝ) ^ (4 * n)

/-- Right endpoint `c_{n, j+1} = 2^{-n} + (2j + 1) / 2^{4n}` of the `j`-th step interval at
level `n`. -/
def stepRight (n j : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n + (2 * (j : ℝ) + 1) / (2 : ℝ) ^ (4 * n)

/-- Union `⋃ j < halfBlockCount n, [stepLeft n j, stepRight n j)` of active step intervals at
level `n`. -/
def stepSet (n : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.range (halfBlockCount n), Set.Ico (stepLeft n j) (stepRight n j)

/-- Partial sum `Λ(m) = ∑ i ∈ Finset.range m, (Λ i)⁻¹`. -/
def watermanPartialSum (Λ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, (Λ i)⁻¹

theorem halfBlockCount_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ halfBlockCount n := by
  have h1 : 4 ≤ 3 * n - 2 := by omega
  have h2 : 2 ^ 4 ≤ 2 ^ (3 * n - 2) := Nat.pow_le_pow_right (by norm_num) h1
  dsimp only [halfBlockCount]
  omega

theorem two_mul_halfBlockCount_le_blockCard {n : ℕ} (hn : 2 ≤ n) :
    2 * halfBlockCount n ≤ blockCard n := by
  dsimp only [halfBlockCount, blockCard]
  have h1 : 3 * n - 1 = (3 * n - 2) + 1 := by omega
  rw [h1, pow_succ']
  omega

theorem blockCard_pos (n : ℕ) : 1 ≤ blockCard n :=
  Nat.one_le_two_pow

theorem stepLeft_lt_stepRight (n j : ℕ) : stepLeft n j < stepRight n j := by
  dsimp only [stepLeft, stepRight]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (4 * n) := by positivity
  gcongr
  linarith

theorem stepRight_lt_stepLeft_succ (n j : ℕ) : stepRight n j < stepLeft n (j + 1) := by
  dsimp only [stepLeft, stepRight]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (4 * n) := by positivity
  push_cast
  gcongr
  linarith

theorem stepLeft_mono (n : ℕ) : Monotone (stepLeft n) := by
  intro i j hij
  dsimp only [stepLeft]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (4 * n) := by positivity
  gcongr

theorem stepRight_mono (n : ℕ) : Monotone (stepRight n) := by
  intro i j hij
  dsimp only [stepRight]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (4 * n) := by positivity
  gcongr

theorem two_pow_neg_le_stepLeft (n j : ℕ) : (2 : ℝ)⁻¹ ^ n ≤ stepLeft n j := by
  have h0 : stepLeft n 0 ≤ stepLeft n j := stepLeft_mono n (Nat.zero_le j)
  dsimp only [stepLeft] at h0
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at h0
  exact h0

theorem stepLeft_pos (n j : ℕ) : 0 < stepLeft n j :=
  lt_of_lt_of_le (by positivity) (two_pow_neg_le_stepLeft n j)

theorem stepRight_last_lt_two_pow_neg {n : ℕ} (hn : 2 ≤ n) :
    stepRight n (halfBlockCount n - 1) < (2 : ℝ)⁻¹ ^ (n - 1) := by
  dsimp only [stepRight, halfBlockCount]
  have hcast : ((2 ^ (3 * n - 2) - 1 - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (3 * n - 2) - 2 := by
    have hsub : 2 ≤ 2 ^ (3 * n - 2) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (3 * n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  have hpow_split : (2 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (3 * n - 2) * (2 : ℝ) ^ (n + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hn1 : (n - 1) + 1 = n := by omega
  have h_inv_split : (2 : ℝ)⁻¹ ^ (n - 1) = (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n := by
    have hpow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n - 1) * (2 : ℝ)⁻¹ := by
      conv_lhs => rw [← hn1, pow_succ]
    linarith
  rw [h_inv_split, hpow_split]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (3 * n - 2) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
  have hfrac : (2 * ((2 : ℝ) ^ (3 * n - 2) - 2) + 1) /
      ((2 : ℝ) ^ (3 * n - 2) * (2 : ℝ) ^ (n + 2)) < (2 : ℝ)⁻¹ ^ n := by
    have hnum : 2 * ((2 : ℝ) ^ (3 * n - 2) - 2) + 1 < 2 * (2 : ℝ) ^ (3 * n - 2) := by linarith
    calc
      (2 * ((2 : ℝ) ^ (3 * n - 2) - 2) + 1) / ((2 : ℝ) ^ (3 * n - 2) * (2 : ℝ) ^ (n + 2))
          < (2 * (2 : ℝ) ^ (3 * n - 2)) / ((2 : ℝ) ^ (3 * n - 2) * (2 : ℝ) ^ (n + 2)) := by
            gcongr
      _ = 2 / (2 : ℝ) ^ (n + 2) := by
            rw [mul_comm 2 _, mul_div_mul_left _ _ hpos1.ne']
      _ = (2 : ℝ)⁻¹ ^ (n + 1) := by
            rw [pow_succ, pow_succ', inv_pow, pow_succ']
            field_simp
      _ ≤ (2 : ℝ)⁻¹ ^ n :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)
  linarith

theorem stepRight_two_last_lt_three_eighths :
    stepRight 2 (halfBlockCount 2 - 1) < (3 : ℝ) / 8 := by
  dsimp only [stepRight, halfBlockCount]
  norm_num

theorem mem_stepSet_bounds {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ stepSet n) :
    (2 : ℝ)⁻¹ ^ n ≤ x ∧ x < (2 : ℝ)⁻¹ ^ (n - 1) := by
  simp only [stepSet, Finset.mem_range, Set.mem_iUnion, Set.mem_Ico] at hx
  obtain ⟨j, hj, hlo, hhi⟩ := hx
  refine ⟨le_trans (two_pow_neg_le_stepLeft n j) hlo, ?_⟩
  have hlast : stepRight n j ≤ stepRight n (halfBlockCount n - 1) :=
    stepRight_mono n (by omega)
  exact lt_of_lt_of_le hhi (hlast.trans (stepRight_last_lt_two_pow_neg hn).le)

theorem mem_stepSet_lt_three_eighths {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ stepSet n) :
    x < (3 : ℝ) / 8 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp only [stepSet, Finset.mem_range, Set.mem_iUnion, Set.mem_Ico] at hx
    obtain ⟨j, hj, _, hhi⟩ := hx
    have hlast : stepRight 2 j ≤ stepRight 2 (halfBlockCount 2 - 1) :=
      stepRight_mono 2 (by omega)
    exact lt_of_lt_of_le hhi (hlast.trans stepRight_two_last_lt_three_eighths.le)
  · obtain ⟨_, hhi⟩ := mem_stepSet_bounds hn hx
    have hpow : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [show ((2 : ℝ)⁻¹ ^ 2 : ℝ) = 1 / 4 by norm_num]

theorem disjoint_stepSet {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≠ n) :
    Disjoint (stepSet m) (stepSet n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  wlog hlt : m < n generalizing m n
  · exact this hn hm hmn.symm hxn hxm (lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm)
  obtain ⟨hlo_m, _⟩ := mem_stepSet_bounds hm hxm
  obtain ⟨_, hhi_n⟩ := mem_stepSet_bounds hn hxn
  have hpow : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ m :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

/-! ### Layer step functions `h_n` and witness function `h` -/

/-- Layer step function `h_n` supported on `stepSet n` for `n ≥ 2`. -/
def witnessLayer (Λ : ℕ → ℝ) (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  have := Classical.propDecidable (2 ≤ n ∧ x ∈ stepSet n)
  if 2 ≤ n ∧ x ∈ stepSet n then
    (2 : ℝ)⁻¹ ^ n * (watermanPartialSum Λ (blockCard n)) ^ (-(1 / q))
  else 0

/-- Total witness function `h(x) = ∑' n, h_n(x)`. -/
def witnessFun (Λ : ℕ → ℝ) (q : ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, witnessLayer Λ q n x

theorem witnessLayer_eq_of_mem {Λ : ℕ → ℝ} {q : ℝ} {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ stepSet n) :
    witnessLayer Λ q n x = (2 : ℝ)⁻¹ ^ n * (watermanPartialSum Λ (blockCard n)) ^ (-(1 / q)) := by
  dsimp only [witnessLayer]
  simp only [hn, hx, and_self, ↓reduceIte]

theorem witnessLayer_eq_zero_of_not_mem {Λ : ℕ → ℝ} {q : ℝ} {n : ℕ} {x : ℝ}
    (hx : ¬ (2 ≤ n ∧ x ∈ stepSet n)) :
    witnessLayer Λ q n x = 0 := by
  dsimp only [witnessLayer]
  simp only [hx, ↓reduceIte]

theorem witnessFun_eq_witnessLayer {Λ : ℕ → ℝ} {q : ℝ} {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ stepSet n) :
    witnessFun Λ q x = witnessLayer Λ q n x := by
  refine tsum_eq_single n fun m hm ↦ ?_
  rw [witnessLayer_eq_zero_of_not_mem]
  rintro ⟨hm2, hxm⟩
  exact Set.disjoint_left.mp (disjoint_stepSet hn hm2 hm.symm) hx hxm

theorem witnessFun_eq_zero_of_forall_not_mem {Λ : ℕ → ℝ} {q : ℝ} {x : ℝ}
    (hx : ∀ n, 2 ≤ n → x ∉ stepSet n) :
    witnessFun Λ q x = 0 := by
  have hzero : ∀ n, witnessLayer Λ q n x = 0 := by
    intro n
    rw [witnessLayer_eq_zero_of_not_mem]
    rintro ⟨hn, hxn⟩
    exact hx n hn hxn
  simp [witnessFun, hzero]

theorem witnessFun_eq_zero_of_not_mem_Icc {Λ : ℕ → ℝ} {q : ℝ} {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    witnessFun Λ q x = 0 := by
  refine witnessFun_eq_zero_of_forall_not_mem fun n hn hxn ↦ hx ?_
  obtain ⟨hlo, _⟩ := mem_stepSet_bounds hn hxn
  have hhi := mem_stepSet_lt_three_eighths hn hxn
  exact ⟨le_trans (by positivity) hlo, by linarith⟩

theorem witnessFun_zero (Λ : ℕ → ℝ) (q : ℝ) : witnessFun Λ q 0 = 0 := by
  refine witnessFun_eq_zero_of_forall_not_mem fun n hn hx0 ↦ ?_
  obtain ⟨hlo, _⟩ := mem_stepSet_bounds hn hx0
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  linarith

/-- Each layer `witnessLayer Λ q n` (`n ≥ 2`) has `p`-`Λ`-variation at most `2^{-n}`. -/
theorem eWatermanShibaVariation_witnessLayer_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 2 ≤ n) :
    eWatermanShibaVariation Λ q (witnessLayer Λ q n) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [eWatermanShibaVariation_le_ofReal_iff (by positivity)]
  intro m I
  let A : ℝ := (2 : ℝ)⁻¹ ^ n * (watermanPartialSum Λ (blockCard n)) ^ (-(1 / q))
  have hS_pos : 0 < watermanPartialSum Λ (blockCard n) :=
    hΛ.sum_inv_pos (blockCard_pos n)
  have hA_nonneg : 0 ≤ A := by positivity
  let active : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ witnessLayer Λ q n (I.hi i) ≠ witnessLayer Λ q n (I.lo i)
  have h_inact : ∀ i ∉ active,
      ‖witnessLayer Λ q n (I.hi i) - witnessLayer Λ q n (I.lo i)‖ ^ q / Λ i = 0 := by
    intro i hi
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, sub_self, norm_zero, Real.zero_rpow hq0.ne', zero_div]
  have h_act_val : ∀ i ∈ active,
      |witnessLayer Λ q n (I.hi i) - witnessLayer Λ q n (I.lo i)| = A := by
    intro i hi
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases h1 : I.hi i ∈ stepSet n <;> by_cases h2 : I.lo i ∈ stepSet n
    · have hh1 := witnessLayer_eq_of_mem (Λ := Λ) (q := q) hn h1
      have hh2 := witnessLayer_eq_of_mem (Λ := Λ) (q := q) hn h2
      exact (hi (hh1.trans hh2.symm)).elim
    · rw [witnessLayer_eq_of_mem hn h1,
        witnessLayer_eq_zero_of_not_mem (fun h ↦ h2 h.2), sub_zero, abs_of_nonneg hA_nonneg]
    · rw [witnessLayer_eq_zero_of_not_mem (fun h ↦ h1 h.2),
        witnessLayer_eq_of_mem hn h2, zero_sub, abs_neg, abs_of_nonneg hA_nonneg]
    · have hh1 := witnessLayer_eq_zero_of_not_mem (Λ := Λ) (q := q) (n := n) (fun h ↦ h1 h.2)
      have hh2 := witnessLayer_eq_zero_of_not_mem (Λ := Λ) (q := q) (n := n) (fun h ↦ h2 h.2)
      exact (hi (hh1.trans hh2.symm)).elim
  have h_act_mem : ∀ i ∈ active,
      ∃ j ∈ Finset.range (halfBlockCount n),
        (I.lo i ∈ Set.Ico (stepLeft n j) (stepRight n j) ∧
          I.hi i ∉ Set.Ico (stepLeft n j) (stepRight n j)) ∨
        (I.hi i ∈ Set.Ico (stepLeft n j) (stepRight n j) ∧
          I.lo i ∉ Set.Ico (stepLeft n j) (stepRight n j)) := by
    intro i hi
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases h1 : I.hi i ∈ stepSet n <;> by_cases h2 : I.lo i ∈ stepSet n
    · have hh1 := witnessLayer_eq_of_mem (Λ := Λ) (q := q) hn h1
      have hh2 := witnessLayer_eq_of_mem (Λ := Λ) (q := q) hn h2
      exact (hi (hh1.trans hh2.symm)).elim
    · simp only [stepSet, Finset.mem_range, Set.mem_iUnion] at h1 h2
      push Not at h2
      obtain ⟨j, hj, h1j⟩ := h1
      exact ⟨j, Finset.mem_range.mpr hj, Or.inr ⟨h1j, h2 j hj⟩⟩
    · simp only [stepSet, Finset.mem_range, Set.mem_iUnion] at h1 h2
      push Not at h1
      obtain ⟨j, hj, h2j⟩ := h2
      exact ⟨j, Finset.mem_range.mpr hj, Or.inl ⟨h2j, h1 j hj⟩⟩
    · have hh1 := witnessLayer_eq_zero_of_not_mem (Λ := Λ) (q := q) (n := n) (fun h ↦ h1 h.2)
      have hh2 := witnessLayer_eq_zero_of_not_mem (Λ := Λ) (q := q) (n := n) (fun h ↦ h2 h.2)
      exact (hi (hh1.trans hh2.symm)).elim
  choose idx hidx_mem hidx_prop using fun i (hi : i ∈ active) ↦ h_act_mem i hi
  have h_fiber_card : ∀ j ∈ Finset.range (halfBlockCount n),
      (active.attach.filter fun i ↦ idx i.1 i.2 = j).card ≤ 2 := by
    intro j _
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at ha hb hc
    have hpt_in : ∀ (x : active), idx x.1 x.2 = j →
        ∃ t ∈ Set.Ico (stepLeft n j) (stepRight n j), I.lo x.1 ≤ t ∧ t ≤ I.hi x.1 := by
      intro x hx
      have hp := hidx_prop x.1 x.2
      rw [hx] at hp
      rcases hp with ⟨hlo_in, _⟩ | ⟨hhi_in, _⟩
      · exact ⟨I.lo x.1, hlo_in, le_rfl, I.le_hi x.1⟩
      · exact ⟨I.hi x.1, hhi_in, I.le_hi x.1, le_rfl⟩
    obtain ⟨ta, hta_mem, hta_lo, hta_hi⟩ := hpt_in a ha
    obtain ⟨tb, htb_mem, htb_lo, htb_hi⟩ := hpt_in b hb
    obtain ⟨tc, htc_mem, htc_lo, htc_hi⟩ := hpt_in c hc
    have h_no_middle : ∀ (u v w : active), idx v.1 v.2 = j →
        I.hi u.1 ≤ I.lo v.1 → I.hi v.1 ≤ I.lo w.1 →
        ∀ {tu tw}, tu ∈ Set.Ico (stepLeft n j) (stepRight n j) →
          tw ∈ Set.Ico (stepLeft n j) (stepRight n j) →
          I.lo u.1 ≤ tu → tu ≤ I.hi u.1 → I.lo w.1 ≤ tw → tw ≤ I.hi w.1 → False := by
      intro u v w hv huv hvw tu tw htu htw _ htu_hi htw_lo _
      have hlo_v : stepLeft n j ≤ I.lo v.1 := le_trans htu.1 (le_trans htu_hi huv)
      have hhi_v : I.hi v.1 < stepRight n j := lt_of_le_of_lt (le_trans hvw htw_lo) htw.2
      have hv_in : I.lo v.1 ∈ Set.Ico (stepLeft n j) (stepRight n j) ∧
          I.hi v.1 ∈ Set.Ico (stepLeft n j) (stepRight n j) :=
        ⟨⟨hlo_v, lt_of_le_of_lt (I.le_hi v.1) hhi_v⟩,
          ⟨le_trans hlo_v (I.le_hi v.1), hhi_v⟩⟩
      have hp := hidx_prop v.1 v.2
      rw [hv] at hp
      rcases hp with ⟨_, hhi_out⟩ | ⟨_, hlo_out⟩
      · exact hhi_out hv_in.2
      · exact hlo_out hv_in.1
    have hab_ne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hac_ne : a.1 ≠ c.1 := fun h ↦ hac (Subtype.ext h)
    have hbc_ne : b.1 ≠ c.1 := fun h ↦ hbc (Subtype.ext h)
    rcases I.nonoverlapping hab_ne with h_ab | h_ba <;>
    rcases I.nonoverlapping hac_ne with h_ac | h_ca <;>
    rcases I.nonoverlapping hbc_ne with h_bc | h_cb
    · exact h_no_middle a b c hb h_ab h_bc hta_mem htc_mem hta_lo hta_hi htc_lo htc_hi
    · exact h_no_middle a c b hc h_ac h_cb hta_mem htb_mem hta_lo hta_hi htb_lo htb_hi
    · exact h_no_middle c a b ha h_ca h_ab htc_mem htb_mem htc_lo htc_hi htb_lo htb_hi
    · exact h_no_middle c a b ha h_ca h_ab htc_mem htb_mem htc_lo htc_hi htb_lo htb_hi
    · exact h_no_middle b a c ha h_ba h_ac htb_mem htc_mem htb_lo htb_hi htc_lo htc_hi
    · exact h_no_middle b a c ha h_ba h_ac htb_mem htc_mem htb_lo htb_hi htc_lo htc_hi
    · exact h_no_middle b c a hc h_bc h_ca htb_mem hta_mem htb_lo htb_hi hta_lo hta_hi
    · exact h_no_middle c b a hb h_cb h_ba htc_mem hta_mem htc_lo htc_hi hta_lo hta_hi
  have h_active_card : active.card ≤ blockCard n := by
    have hcard_eq : active.card = active.attach.card := (Finset.card_attach).symm
    rw [hcard_eq]
    have hmaps : ∀ x ∈ active.attach, idx x.1 x.2 ∈ Finset.range (halfBlockCount n) :=
      fun x _ ↦ hidx_mem x.1 x.2
    have hle := Finset.card_le_mul_card_image_of_maps_to hmaps 2
      (fun j hj ↦ h_fiber_card j hj)
    rw [Finset.card_range] at hle
    exact le_trans hle (two_mul_halfBlockCount_le_blockCard hn)
  let emb : Fin active.card ↪o Fin m := active.orderEmbOfFin rfl
  have h_emb_mono : ∀ k : Fin active.card, (k : ℕ) ≤ (emb k : ℕ) := by
    have haux : ∀ (r : ℕ) (hr : r < active.card), r ≤ (emb ⟨r, hr⟩ : ℕ) := by
      intro r
      induction r with
      | zero => intro _; exact Nat.zero_le _
      | succ r ih =>
        intro hr
        have hlt : (emb ⟨r, Nat.lt_of_succ_lt hr⟩ : ℕ) < (emb ⟨r + 1, hr⟩ : ℕ) :=
          emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
        have h1 := ih (Nat.lt_of_succ_lt hr)
        omega
    intro k
    exact haux k.1 k.2
  have h_sum_eq :
      (∑ i : Fin m, ‖witnessLayer Λ q n (I.hi i) - witnessLayer Λ q n (I.lo i)‖ ^ q / Λ i) =
        ∑ k : Fin active.card, A ^ q / Λ (emb k) := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun i _ hi ↦ h_inact i hi)]
    rw [← Finset.sum_coe_sort active]
    refine Finset.sum_bij (fun (i : active) _ ↦ (active.orderIsoOfFin rfl).symm i)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ (active.orderIsoOfFin rfl).symm.injective h)
      (fun k _ ↦ ⟨active.orderIsoOfFin rfl k, Finset.mem_univ _,
        (active.orderIsoOfFin rfl).symm_apply_apply k⟩)
      (fun i _ ↦ ?_)
    have hval := h_act_val i.1 i.2
    rw [Real.norm_eq_abs, hval]
    congr 2
    have heq : (emb ((active.orderIsoOfFin rfl).symm i) : Fin m) = i.1 := by
      let iso := active.orderIsoOfFin rfl
      change ((iso (iso.symm i) : active) : Fin m) = i.1
      rw [iso.apply_symm_apply]
    rw [heq]
  have h_sum_le :
      (∑ i : Fin m, ‖witnessLayer Λ q n (I.hi i) - witnessLayer Λ q n (I.lo i)‖ ^ q / Λ i) ≤
        ((2 : ℝ)⁻¹ ^ n) ^ q := by
    rw [h_sum_eq]
    calc
      (∑ k : Fin active.card, A ^ q / Λ (emb k))
          ≤ ∑ k : Fin active.card, A ^ q / Λ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact div_le_div_of_nonneg_left (Real.rpow_nonneg hA_nonneg q)
              (hΛ.pos k) (hΛ.monotone (h_emb_mono k))
      _ = ∑ k ∈ Finset.range active.card, A ^ q * (Λ k)⁻¹ := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ ↦ div_eq_mul_inv _ _
      _ ≤ ∑ k ∈ Finset.range (blockCard n), A ^ q * (Λ k)⁻¹ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h_active_card) ?_
            intro k _ _
            have := (hΛ.pos k).le
            positivity
      _ = A ^ q * watermanPartialSum Λ (blockCard n) := by
            rw [← Finset.mul_sum, watermanPartialSum]
      _ = ((2 : ℝ)⁻¹ ^ n) ^ q := by
            dsimp only [A]
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hS_pos.le _),
              ← Real.rpow_mul hS_pos.le, neg_mul, one_div, inv_mul_cancel₀ hq0.ne',
              Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one]
  calc
    (∑ i : Fin m, ‖witnessLayer Λ q n (I.hi i) - witnessLayer Λ q n (I.lo i)‖ ^ q / Λ i) ^ (1 / q)
        ≤ (((2 : ℝ)⁻¹ ^ n) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦ by
              have := (hΛ.pos i).le; positivity)
            h_sum_le (one_div_nonneg.mpr hq0.le)
    _ = (2 : ℝ)⁻¹ ^ n := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]

private theorem eWatermanShibaVariation_sum_witnessLayer_le {Λ : ℕ → ℝ}
    (hΛ : IsWatermanSequence Λ) {q : ℝ} (hq : 1 ≤ q) (N : ℕ) :
    eWatermanShibaVariation Λ q (fun x ↦ ∑ n ∈ Finset.range N, witnessLayer Λ q n x) ≤
      ENNReal.ofReal (∑ n ∈ Finset.range N, if 2 ≤ n then (2 : ℝ)⁻¹ ^ n else 0) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, ENNReal.ofReal_zero]
    exact le_of_eq (eWatermanShibaVariation_zero Λ hq0)
  | succ N ih =>
    have hsplit : (fun x ↦ ∑ n ∈ Finset.range (N + 1), witnessLayer Λ q n x) =
        (fun x ↦ ∑ n ∈ Finset.range N, witnessLayer Λ q n x) + witnessLayer Λ q N := by
      ext x
      simp [Finset.sum_range_succ]
    rw [hsplit, Finset.sum_range_succ, ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)
      (by split_ifs <;> positivity)]
    refine le_trans (eWatermanShibaVariation_add_le hΛ.pos hq _ _) (add_le_add ih ?_)
    by_cases hn2 : 2 ≤ N
    · simp only [hn2, ↓reduceIte]
      exact eWatermanShibaVariation_witnessLayer_le hΛ hq hn2
    · simp only [hn2, ↓reduceIte]
      have hzero : witnessLayer Λ q N = 0 := by
        ext x
        exact witnessLayer_eq_zero_of_not_mem (fun h ↦ hn2 h.1)
      rw [hzero, eWatermanShibaVariation_zero Λ hq0, ENNReal.ofReal_zero]

/-- The witness function `h = witnessFun Λ q` has `eWatermanShibaVariation Λ q h ≤ 1`. -/
theorem eWatermanShibaVariation_witnessFun_le_one {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {q : ℝ} (hq : 1 ≤ q) :
    eWatermanShibaVariation Λ q (witnessFun Λ q) ≤ 1 := by
  rw [← ENNReal.ofReal_one, eWatermanShibaVariation_le_ofReal_iff zero_le_one]
  intro m I
  let pts : Finset ℝ := Finset.univ.image I.lo ∪ Finset.univ.image I.hi
  have h_pt_bound : ∀ x ∈ pts, ∃ N : ℕ, ∀ n ≥ N, witnessLayer Λ q n x = 0 := by
    intro x _
    by_cases hex : ∃ n : ℕ, 2 ≤ n ∧ x ∈ stepSet n
    · obtain ⟨n₀, hn₀, hx₀⟩ := hex
      refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
      rw [witnessLayer_eq_zero_of_not_mem]
      rintro ⟨hn2, hxn⟩
      exact Set.disjoint_left.mp (disjoint_stepSet hn₀ hn2 (by omega)) hx₀ hxn
    · push Not at hex
      refine ⟨2, fun n _ ↦ ?_⟩
      rw [witnessLayer_eq_zero_of_not_mem]
      rintro ⟨_, hxn⟩
      exact hex n ‹_› hxn
  choose N_pt hN_pt using fun x (hx : x ∈ pts) ↦ h_pt_bound x hx
  let N : ℕ := pts.attach.sup (fun x ↦ N_pt x.1 x.2) + 2
  have h_trunc : ∀ x ∈ pts, witnessFun Λ q x = ∑ n ∈ Finset.range N, witnessLayer Λ q n x := by
    intro x hx
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hle : N_pt x hx ≤ N := by
      have h1 : N_pt x hx ≤ pts.attach.sup (fun y ↦ N_pt y.1 y.2) :=
        Finset.le_sup (f := fun y : pts ↦ N_pt y.1 y.2) (Finset.mem_attach pts ⟨x, hx⟩)
      dsimp only [N]
      omega
    exact hN_pt x hx n (hle.trans hn)
  have hlo_mem : ∀ i : Fin m, I.lo i ∈ pts := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hhi_mem : ∀ i : Fin m, I.hi i ∈ pts := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let g : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.range N, witnessLayer Λ q n x
  have h_eq_g :
      (∑ i : Fin m, ‖witnessFun Λ q (I.hi i) - witnessFun Λ q (I.lo i)‖ ^ q / Λ i) ^ (1 / q) =
        (∑ i : Fin m, ‖g (I.hi i) - g (I.lo i)‖ ^ q / Λ i) ^ (1 / q) := by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_trunc (I.hi i) (hhi_mem i), h_trunc (I.lo i) (hlo_mem i)]
  rw [h_eq_g]
  have hg_bound := eWatermanShibaVariation_sum_witnessLayer_le hΛ hq N
  have hg_sum :
      (∑ i : Fin m, ‖g (I.hi i) - g (I.lo i)‖ ^ q / Λ i) ^ (1 / q) ≤
        ∑ n ∈ Finset.range N, if 2 ≤ n then (2 : ℝ)⁻¹ ^ n else 0 := by
    have h1 := le_trans (interval_sum_le_eWatermanShibaVariation Λ q g I) hg_bound
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity)).mp h1
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hsplit : (∑ n ∈ Finset.range N, if 2 ≤ n then (2 : ℝ)⁻¹ ^ n else 0) =
      ∑ n ∈ Finset.Ico 2 N, (2 : ℝ)⁻¹ ^ n := by
    rw [← Finset.sum_range_add_sum_Ico (fun n ↦ if 2 ≤ n then (2 : ℝ)⁻¹ ^ n else 0) hN2,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show ¬ (2 ≤ 0) by decide, show ¬ (2 ≤ 1) by decide, ↓reduceIte, add_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    exact ite_eq_left hn.1
  have h_shift : ∑ n ∈ Finset.Ico 2 N, (2 : ℝ)⁻¹ ^ n =
      (2 : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range (N - 2), (2 : ℝ)⁻¹ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ ↦ n - 2)
      (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hn; omega))
      (fun a ha b hb h ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun k hk ↦ ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
        by omega⟩)
      (fun n hn ↦ ?_)
    rw [Finset.mem_Ico] at hn
    have hn_eq : n = 2 + (n - 2) := by omega
    conv_lhs => rw [hn_eq, pow_add]
  have h_tail : ∑ k ∈ Finset.range (N - 2), (2 : ℝ)⁻¹ ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N - 2) := by positivity
    have h_alg : ((2 : ℝ)⁻¹ ^ (N - 2) - 1) / ((2 : ℝ)⁻¹ - 1) =
        2 - 2 * (2 : ℝ)⁻¹ ^ (N - 2) := by ring
    linarith
  calc
    (∑ i : Fin m, ‖g (I.hi i) - g (I.lo i)‖ ^ q / Λ i) ^ (1 / q)
        ≤ ∑ n ∈ Finset.range N, if 2 ≤ n then (2 : ℝ)⁻¹ ^ n else 0 := hg_sum
    _ = (2 : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range (N - 2), (2 : ℝ)⁻¹ ^ k := by rw [hsplit, h_shift]
    _ ≤ (2 : ℝ)⁻¹ ^ 2 * 2 := by gcongr
    _ ≤ 1 := by norm_num

/-! ### Strictly decreasing sequence `(r_i)_{i ≥ 0}` and witness jumps -/

/-- The alternating endpoint sequence `(r_i)_{i ≥ 0}`:
`r_{2k} = c_{k+2, (M_{k+2}-2)/2}` and `r_{2k+1} = b_{k+2, (M_{k+2}-2)/2}`. -/
def seqPt (i : ℕ) : ℝ :=
  if Even i then
    stepRight (i / 2 + 2) (halfBlockCount (i / 2 + 2) - 1)
  else
    stepLeft (i / 2 + 2) (halfBlockCount (i / 2 + 2) - 1)

theorem seqPt_even (k : ℕ) :
    seqPt (2 * k) = stepRight (k + 2) (halfBlockCount (k + 2) - 1) := by
  dsimp only [seqPt]
  simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left k two_pos]

theorem seqPt_odd (k : ℕ) :
    seqPt (2 * k + 1) = stepLeft (k + 2) (halfBlockCount (k + 2) - 1) := by
  dsimp only [seqPt]
  have hnot : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  simp only [hnot, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]

theorem seqPt_strictAnti : StrictAnti seqPt := by
  refine strictAnti_nat_of_succ_lt fun i ↦ ?_
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, seqPt_even, seqPt_odd]
    exact stepLeft_lt_stepRight (k + 2) (halfBlockCount (k + 2) - 1)
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, seqPt_even, seqPt_odd]
    exact lt_of_lt_of_le (stepRight_last_lt_two_pow_neg (by omega))
      (by simpa [Nat.add_sub_cancel] using
        two_pow_neg_le_stepLeft (k + 2) (halfBlockCount (k + 2) - 1))

theorem seqPt_pos (i : ℕ) : 0 < seqPt i := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, seqPt_even]
    exact lt_trans (stepLeft_pos _ _) (stepLeft_lt_stepRight _ _)
  · rw [seqPt_odd]
    exact stepLeft_pos _ _

theorem seqPt_lt_three_eighths (i : ℕ) : seqPt i < (3 : ℝ) / 8 := by
  have hle : seqPt i ≤ seqPt 0 := seqPt_strictAnti.antitone (Nat.zero_le i)
  have h0 : seqPt 0 < (3 : ℝ) / 8 := by
    rw [show (0 : ℕ) = 2 * 0 by rfl, seqPt_even]
    exact stepRight_two_last_lt_three_eighths
  exact lt_of_le_of_lt hle h0

theorem witnessFun_seqPt_even (Λ : ℕ → ℝ) (q : ℝ) (k : ℕ) :
    witnessFun Λ q (seqPt (2 * k)) = 0 := by
  rw [seqPt_even]
  refine witnessFun_eq_zero_of_forall_not_mem fun n hn hx ↦ ?_
  rcases lt_trichotomy n (k + 2) with hlt | rfl | hgt
  · obtain ⟨hlo, _⟩ := mem_stepSet_bounds hn hx
    have hhi := stepRight_last_lt_two_pow_neg (n := k + 2) (by omega)
    rw [show k + 2 - 1 = k + 1 by omega] at hhi
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith
  · simp only [stepSet, Finset.mem_range, Set.mem_iUnion, Set.mem_Ico] at hx
    obtain ⟨j, hj, _, hhi⟩ := hx
    have hmono : stepRight (k + 2) j ≤ stepRight (k + 2) (halfBlockCount (k + 2) - 1) :=
      stepRight_mono (k + 2) (by omega)
    linarith
  · obtain ⟨_, hhi⟩ := mem_stepSet_bounds hn hx
    have hlo := two_pow_neg_le_stepLeft (k + 2) (halfBlockCount (k + 2) - 1)
    have hlt2 := stepLeft_lt_stepRight (k + 2) (halfBlockCount (k + 2) - 1)
    have hpow : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (2 : ℝ)⁻¹ ^ (k + 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith

theorem witnessFun_seqPt_odd_pos {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (q : ℝ) (k : ℕ) :
    0 < witnessFun Λ q (seqPt (2 * k + 1)) := by
  rw [seqPt_odd]
  have hmem : stepLeft (k + 2) (halfBlockCount (k + 2) - 1) ∈ stepSet (k + 2) := by
    simp only [stepSet, Finset.mem_range, Set.mem_iUnion, Set.mem_Ico]
    have hpos := halfBlockCount_pos (n := k + 2) (by omega)
    exact ⟨halfBlockCount (k + 2) - 1, by omega, le_rfl,
      stepLeft_lt_stepRight (k + 2) (halfBlockCount (k + 2) - 1)⟩
  rw [witnessFun_eq_witnessLayer (by omega) hmem, witnessLayer_eq_of_mem (by omega) hmem]
  have hS_pos : 0 < watermanPartialSum Λ (blockCard (k + 2)) :=
    hΛ.sum_inv_pos (blockCard_pos (k + 2))
  positivity

/-- On every interval `J_i = [r_{i+1}, r_i]`, the witness function has strictly positive
increment `|h(r_i) - h(r_{i+1})| > 0`. -/
theorem abs_witnessFun_sub_seqPt_pos {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) (q : ℝ) (i : ℕ) :
    0 < |witnessFun Λ q (seqPt i) - witnessFun Λ q (seqPt (i + 1))| := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, witnessFun_seqPt_even, zero_sub, abs_neg,
      abs_of_pos (witnessFun_seqPt_odd_pos hΛ q k)]
    exact witnessFun_seqPt_odd_pos hΛ q k
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, witnessFun_seqPt_even, sub_zero,
      abs_of_pos (witnessFun_seqPt_odd_pos hΛ q k)]
    exact witnessFun_seqPt_odd_pos hΛ q k

end Papers.arxiv_2504_19781
