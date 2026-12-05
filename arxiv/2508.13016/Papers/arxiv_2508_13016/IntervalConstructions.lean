module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.Defs
public import Papers.arxiv_2508_13016.AchievementTopology
public import Papers.arxiv_2508_13016.Dyadic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2508_13016.General
import Papers.arxiv_2508_13016.Lockers

/-!
# Interval-Filling Double-Prepend Bounds and Constructions

This module formalizes the first half of Section 7 (lines 1013–1125) of Jacek Marchwicki and
Błażej Żmija's *Bounded ranges of cardinal functions* (`arXiv:2508.13016`), inside
`namespace Papers.arxiv_2508_13016`, under standard Lean axioms:

1. **Triple-maximum bound under separated or half-sum double prepending**:
   `cardinalFun_consSeq_consSeq_le_three_mul`, `sSup_cardinalRange_consSeq_consSeq_le_three_mul`,
   and the `{1, 2}` specialization
   `cardinalFun_consSeq_consSeq_le_six_of_cardinalRange_eq_one_two`.
2. **Double-prepend interval structure on `dyadicSeq`**:
   `achievementSet_consSeq_consSeq_dyadicSeq`, `isSingleInterval_consSeq_consSeq_dyadicSeq`, and
   `cardinalFun_consSeq_consSeq_dyadicSeq`.
3. **Interval-filling ranges with maximum at most `6`**:
   `cardinalRange_consSeq_consSeq_dyadicSeq_123`,
   `cardinalRange_consSeq_consSeq_dyadicSeq_1234`,
   `cardinalRange_consSeq_dup_dyadicSeq_of_not_dyadic`,
   `cardinalRange_consSeq_half_half_dyadicSeq`,
   `cardinalRange_consSeq_dup_dyadicSeq_of_dyadic`, together with
   `one_two_three_four_five_mem_I1Class`, `one_two_three_four_six_mem_I1Class`,
   `one_two_three_four_five_six_mem_I1Class`, and `propSetsI1`.
4. **General distinct-term families on `(1 / 2, 1)`**:
   `cardinalRange_consSeq_consSeq_dyadicSeq_12345_of_sub_dyadic`,
   `cardinalRange_consSeq_consSeq_dyadicSeq_123456_of_dyadic`, and
   `cardinalRange_consSeq_consSeq_dyadicSeq_1234_of_all_not_dyadic`.

## Main declarations

- `Papers.arxiv_2508_13016.cardinalFun_consSeq_consSeq_le_three_mul`
- `Papers.arxiv_2508_13016.sSup_cardinalRange_consSeq_consSeq_le_three_mul`
- `Papers.arxiv_2508_13016.cardinalFun_consSeq_consSeq_le_six_of_cardinalRange_eq_one_two`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_consSeq_dyadicSeq_123`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_consSeq_dyadicSeq_1234`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_dup_dyadicSeq_of_not_dyadic`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_half_half_dyadicSeq`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_dup_dyadicSeq_of_dyadic`
- `Papers.arxiv_2508_13016.one_two_three_four_five_mem_I1Class`
- `Papers.arxiv_2508_13016.one_two_three_four_six_mem_I1Class`
- `Papers.arxiv_2508_13016.one_two_three_four_five_six_mem_I1Class`
- `Papers.arxiv_2508_13016.propSetsI1`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_consSeq_dyadicSeq_12345_of_sub_dyadic`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_consSeq_dyadicSeq_123456_of_dyadic`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_consSeq_dyadicSeq_1234_of_all_not_dyadic`

## Source correspondence

- `arXiv:2508.13016`, Section 7 (`mniejnizszesc`, `PropSetsI_1`,
  `RemarkIntFilSetsConstructions`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Triple-maximum bound for separated or half-sum double prepending -/

private lemma consSeq_nonneg {y : ℝ} (hy : 0 ≤ y) {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    ∀ n, 0 ≤ consSeq y x n
  | 0 => by simpa using hy
  | n + 1 => by simpa using hx n

/-- Prepending positive terms `z` and `w` satisfying either `∑' n, x n < z + w` or
`z = w = (∑' n, x n) / 2` multiplies any global upper bound `B` on `cardinalFun x` by at most
`3`. -/
theorem cardinalFun_consSeq_consSeq_le_three_mul {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hzw : ∑' n, x n < z + w ∨ (z = (∑' n, x n) / 2 ∧ w = (∑' n, x n) / 2))
    {B : Cardinal} (hB : ∀ u, cardinalFun x u ≤ B) (t : ℝ) :
    cardinalFun (consSeq z (consSeq w x)) t ≤ 3 * B := by
  rcases hzw with hgt | ⟨hz_eq, hw_eq⟩
  · exact cardinalFun_consSeq_consSeq_le_of_gt hx0 hxs hz.ne' hw.ne' hgt hB t
  · let S := ∑' n, x n
    have hS_pos : 0 < S := by linarith
    have h1B : 1 ≤ B := (cardinalFun_zero_eq_one hx0 hxs).symm.trans_le (hB 0)
    rw [cardinalFun_consSeq hz.ne' (summable_consSeq_iff.mpr hxs) t,
      cardinalFun_consSeq hw.ne' hxs t, cardinalFun_consSeq hw.ne' hxs (t - z)]
    by_cases htS : t = S
    · subst htS
      rw [show S - z - w = 0 by linarith, show S - w = S / 2 by linarith,
        show S - z = S / 2 by linarith, cardinalFun_tsum_eq_one hx0 hxs,
        cardinalFun_zero_eq_one hx0 hxs]
      rcases le_or_gt (2 : Cardinal) B with h2B | hB2
      · calc
          1 + cardinalFun x (S / 2) + (cardinalFun x (S / 2) + 1)
            = 2 + 2 * cardinalFun x (S / 2) := by ring
          _ ≤ B + 2 * B := add_le_add h2B (mul_le_mul_right (hB (S / 2)) 2)
          _ = 3 * B := by ring
      · obtain ⟨b, rfl⟩ := Cardinal.lt_aleph0.mp (hB2.trans (by norm_num))
        have hb1 : 1 ≤ b := by exact_mod_cast h1B
        have hb2 : b < 2 := by exact_mod_cast hB2
        obtain rfl : b = 1 := by omega
        have hnot_mem : S / 2 ∉ achievementSet x := fun hmid ↦ by
          have hle1 : cardinalFun x (S / 2) ≤ (1 : Cardinal) := by simpa using hB (S / 2)
          rcases even_or_infinite_cardinalFun_half_tsum hxs hS_pos hmid with
            ⟨k, hk1, hck⟩ | hinf | hcont
          · have hk_le : 2 * k ≤ 1 := by exact_mod_cast hck ▸ hle1
            omega
          · exact (hinf ▸ hle1).not_gt (by norm_num)
          · exact (Cardinal.aleph0_lt_continuum.trans_le (hcont ▸ hle1)).not_gt (by norm_num)
        rw [cardinalFun_eq_zero_of_notMem hnot_mem]
        norm_num
    · have h13 : cardinalFun x t + cardinalFun x (t - z - w) ≤ B := by
        by_cases ht : t ∈ achievementSet x
        · have hltS : t < S := lt_of_le_of_ne (achievementSet_subset_Icc hx0 hxs ht).2 htS
          have hnot : t - z - w ∉ achievementSet x := fun hmem ↦ by
            linarith [(achievementSet_subset_Icc hx0 hxs hmem).1]
          rw [cardinalFun_eq_zero_of_notMem hnot, add_zero]
          exact hB t
        · rw [cardinalFun_eq_zero_of_notMem ht, zero_add]
          exact hB (t - z - w)
      calc
        cardinalFun x t + cardinalFun x (t - w) +
            (cardinalFun x (t - z) + cardinalFun x (t - z - w))
          = (cardinalFun x t + cardinalFun x (t - z - w)) +
              (cardinalFun x (t - w) + cardinalFun x (t - z)) := by ring
        _ ≤ B + (B + B) := add_le_add h13 (add_le_add (hB _) (hB _))
        _ = 3 * B := by ring

/-- Supremum form of the double-prepend bound when `cardinalRange x` is bounded:
`sSup (cardinalRange (consSeq z (consSeq w x))) ≤ 3 * sSup (cardinalRange x)`. -/
theorem sSup_cardinalRange_consSeq_consSeq_le_three_mul {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hbdd : IsBoundedRange (cardinalRange x)) {z w : ℝ} (hz : 0 < z)
    (hw : 0 < w)
    (hzw : ∑' n, x n < z + w ∨ (z = (∑' n, x n) / 2 ∧ w = (∑' n, x n) / 2)) :
    sSup (cardinalRange (consSeq z (consSeq w x))) ≤ 3 * sSup (cardinalRange x) := by
  obtain ⟨N, hN⟩ := isBoundedRange_iff.mp hbdd
  have hle_sup : ∀ u, cardinalFun x u ≤ sSup (cardinalRange x) := fun u ↦ by
    by_cases hu : u ∈ achievementSet x
    · exact le_csSup ⟨N, hN⟩ (mem_cardinalRange_iff.mpr ⟨u, hu, rfl⟩)
    · rw [cardinalFun_eq_zero_of_notMem hu]
      exact zero_le
  have hne : (cardinalRange (consSeq z (consSeq w x))).Nonempty :=
    ⟨1, one_mem_cardinalRange (consSeq_nonneg hz.le (consSeq_nonneg hw.le hx0))
      (summable_consSeq_iff.mpr (summable_consSeq_iff.mpr hxs))⟩
  refine csSup_le hne fun c hc ↦ ?_
  obtain ⟨t, -, rfl⟩ := mem_cardinalRange_iff.mp hc
  exact cardinalFun_consSeq_consSeq_le_three_mul hx0 hxs hz hw hzw hle_sup t

/-- If `cardinalRange x = {1, 2}` and `z, w > 0` satisfy either `∑' n, x n < z + w` or
`z = w = (∑' n, x n) / 2`, then `cardinalFun (consSeq z (consSeq w x)) t ≤ 6` for every `t`. -/
theorem cardinalFun_consSeq_consSeq_le_six_of_cardinalRange_eq_one_two {x : ℕ → ℝ}
    (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x) (hrng : cardinalRange x = {1, 2}) {z w : ℝ}
    (hz : 0 < z) (hw : 0 < w)
    (hzw : ∑' n, x n < z + w ∨ (z = (∑' n, x n) / 2 ∧ w = (∑' n, x n) / 2)) (t : ℝ) :
    cardinalFun (consSeq z (consSeq w x)) t ≤ 6 := by
  have hB : ∀ u, cardinalFun x u ≤ 2 := fun u ↦ by
    by_cases hu : u ∈ achievementSet x
    · rcases (hrng ▸ mem_cardinalRange_iff.mpr ⟨u, hu, rfl⟩ :
          cardinalFun x u ∈ ({1, 2} : Set Cardinal)) with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]
    · rw [cardinalFun_eq_zero_of_notMem hu]
      exact zero_le
  exact (cardinalFun_consSeq_consSeq_le_three_mul hx0 hxs hz hw hzw hB t).trans_eq (by norm_num)

/-! ### Double-prepend interval structure and multiplicity helpers on `dyadicSeq` -/

/-- For `0 < w ≤ 1` and `0 < z ≤ 1 + w`, the achievement set of
`consSeq z (consSeq w dyadicSeq)` is `[0, 1 + w + z]`. -/
theorem achievementSet_consSeq_consSeq_dyadicSeq {w z : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1 + w) :
    achievementSet (consSeq z (consSeq w dyadicSeq)) = Set.Icc 0 (1 + w + z) := by
  rw [achievementSet_consSeq hz0.ne' (summable_consSeq_iff.mpr summable_dyadicSeq),
    achievementSet_consSeq_dyadicSeq hw0.le hw1]
  ext t
  simp only [Set.mem_union, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · exact ⟨h0, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, htop⟩
    rcases le_or_gt t (1 + w) with hle | hgt
    · exact Or.inl ⟨h0, hle⟩
    · exact Or.inr ⟨t - z, ⟨by linarith, by linarith⟩, by ring⟩

/-- For `0 < w ≤ 1` and `0 < z ≤ 1 + w`, the achievement set of
`consSeq z (consSeq w dyadicSeq)` is a single nontrivial closed interval. -/
theorem isSingleInterval_consSeq_consSeq_dyadicSeq {w z : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1 + w) :
    IsSingleInterval (achievementSet (consSeq z (consSeq w dyadicSeq))) := by
  rw [achievementSet_consSeq_consSeq_dyadicSeq hw0 hw1 hz0 hz1]
  exact isSingleInterval_Icc_zero (by linarith)

/-- Four-term expansion of `cardinalFun (consSeq z (consSeq w dyadicSeq))` for `w, z > 0`. -/
theorem cardinalFun_consSeq_consSeq_dyadicSeq {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (t : ℝ) :
    cardinalFun (consSeq z (consSeq w dyadicSeq)) t =
      cardinalFun dyadicSeq t + cardinalFun dyadicSeq (t - w) +
        cardinalFun dyadicSeq (t - z) + cardinalFun dyadicSeq (t - w - z) := by
  rw [cardinalFun_consSeq hz.ne' (summable_consSeq_iff.mpr summable_dyadicSeq) t,
    cardinalFun_consSeq hw.ne' summable_dyadicSeq t,
    cardinalFun_consSeq hw.ne' summable_dyadicSeq (t - z),
    show t - z - w = t - w - z by ring]
  ring

private lemma mem_I1Class_of_consSeq_consSeq_dyadicSeq {w z : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1 + w) :
    cardinalRange (consSeq z (consSeq w dyadicSeq)) ∈ I1Class :=
  mem_I1Class_iff.mpr ⟨consSeq z (consSeq w dyadicSeq),
    consSeq_nonneg hz0.le (consSeq_nonneg hw0.le dyadicSeq_nonneg),
    summable_consSeq_iff.mpr (summable_consSeq_iff.mpr summable_dyadicSeq),
    isSingleInterval_consSeq_consSeq_dyadicSeq hw0 hw1 hz0 hz1, rfl⟩

private lemma one_mem_consSeq_consSeq_dyadicSeq {w z : ℝ} (hw0 : 0 < w) (hz0 : 0 < z) :
    (1 : Cardinal) ∈ cardinalRange (consSeq z (consSeq w dyadicSeq)) :=
  one_mem_cardinalRange (consSeq_nonneg hz0.le (consSeq_nonneg hw0.le dyadicSeq_nonneg))
    (summable_consSeq_iff.mpr (summable_consSeq_iff.mpr summable_dyadicSeq))

private noncomputable def dyadicMult (u : ℝ) : ℕ :=
  (cardinalFun dyadicSeq u).toNat

private noncomputable def dyadicMultSum (w z t : ℝ) : ℕ :=
  dyadicMult t + dyadicMult (t - w) + dyadicMult (t - z) + dyadicMult (t - w - z)

private lemma cardinalFun_dyadicSeq_eq_dyadicMult (u : ℝ) :
    cardinalFun dyadicSeq u = (dyadicMult u : Cardinal) := by
  have hmem := cardinalFun_dyadicSeq_mem_zero_one_two u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [dyadicMult, h]

private lemma cardinalFun_eq_dyadicMultSum {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (t : ℝ) :
    cardinalFun (consSeq z (consSeq w dyadicSeq)) t = (dyadicMultSum w z t : Cardinal) := by
  rw [cardinalFun_consSeq_consSeq_dyadicSeq hw hz t, dyadicMultSum]
  simp [cardinalFun_dyadicSeq_eq_dyadicMult]

private lemma dyadicMultSum_pos_of_mem {w z t : ℝ} (hw : 0 < w) (hz : 0 < z)
    (ht : t ∈ achievementSet (consSeq z (consSeq w dyadicSeq))) :
    1 ≤ dyadicMultSum w z t := by
  have hne := cardinalFun_ne_zero_iff.mpr ht
  rw [cardinalFun_eq_dyadicMultSum hw hz t] at hne
  have h0 : dyadicMultSum w z t ≠ 0 := fun h ↦ hne (by simp [h])
  omega

private lemma dyadicMult_le_two (u : ℝ) : dyadicMult u ≤ 2 := by
  have hmem := cardinalFun_dyadicSeq_mem_zero_one_two u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [dyadicMult, h]

private lemma dyadicMult_eq_zero_of_lt_zero {u : ℝ} (hu : u < 0) : dyadicMult u = 0 := by
  have hnot : u ∉ achievementSet dyadicSeq := fun h ↦ by
    rw [achievementSet_dyadicSeq] at h
    linarith [h.1]
  simp [dyadicMult, cardinalFun_eq_zero_of_notMem hnot]

private lemma dyadicMult_eq_zero_of_gt_one {u : ℝ} (hu : 1 < u) : dyadicMult u = 0 := by
  have hnot : u ∉ achievementSet dyadicSeq := fun h ↦ by
    rw [achievementSet_dyadicSeq] at h
    linarith [h.2]
  simp [dyadicMult, cardinalFun_eq_zero_of_notMem hnot]

private lemma dyadicMult_zero : dyadicMult 0 = 1 := by
  simp [dyadicMult, cardinalFun_dyadicSeq_zero]

private lemma dyadicMult_one : dyadicMult 1 = 1 := by
  simp [dyadicMult, cardinalFun_dyadicSeq_one]

private lemma dyadicMult_of_dyadic {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (hd : isDyadicReal u) :
    dyadicMult u = 2 := by
  simp [dyadicMult, cardinalFun_dyadicSeq_of_dyadic hu hd]

private lemma dyadicMult_of_not_dyadic {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (hd : ¬ isDyadicReal u) :
    dyadicMult u = 1 := by
  simp [dyadicMult, cardinalFun_dyadicSeq_of_not_dyadic hu hd]

private lemma dyadicMult_eq_two_iff (u : ℝ) :
    dyadicMult u = 2 ↔ u ∈ Set.Ioo 0 1 ∧ isDyadicReal u := by
  rw [← cardinalFun_dyadicSeq_eq_two_iff, cardinalFun_dyadicSeq_eq_dyadicMult]
  exact_mod_cast Iff.rfl

private lemma dyadicMult_add_le_three_of_sub_not_dyadic {u v : ℝ}
    (hnd : ¬ isDyadicReal (u - v)) : dyadicMult u + dyadicMult v ≤ 3 := by
  have hu := dyadicMult_le_two u
  have hv := dyadicMult_le_two v
  by_contra hgt
  have hu2 : dyadicMult u = 2 := by omega
  have hv2 : dyadicMult v = 2 := by omega
  exact hnd (isDyadicReal_sub ((dyadicMult_eq_two_iff u).mp hu2).2
    ((dyadicMult_eq_two_iff v).mp hv2).2)

private lemma dyadicMult_add_three_le_four_of_sub_not_dyadic {u v q : ℝ}
    (huv : ¬ isDyadicReal (u - v)) (huq : ¬ isDyadicReal (u - q))
    (hvq : ¬ isDyadicReal (v - q)) :
    dyadicMult u + dyadicMult v + dyadicMult q ≤ 4 := by
  have h1 := dyadicMult_add_le_three_of_sub_not_dyadic huv
  have h2 := dyadicMult_add_le_three_of_sub_not_dyadic huq
  have h3 := dyadicMult_add_le_three_of_sub_not_dyadic hvq
  omega

private lemma exists_dyadic_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∃ d ∈ Set.Ioo a b, isDyadicReal d :=
  dense_iff_inter_open.mp dense_isDyadicReal (Set.Ioo a b) isOpen_Ioo
    ⟨(a + b) / 2, by linarith, by linarith⟩

private lemma exists_inv_two_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 / (2 : ℝ) ^ m < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k + 1, by omega, ?_⟩
  have hk' : 1 / (2 : ℝ) ^ k < ε := by simpa using hk
  have hle : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k := by
    gcongr
    · norm_num
    · omega
  exact hle.trans_lt hk'

private lemma isDyadicReal_two_pow_mul_iff (m : ℕ) {u : ℝ} :
    isDyadicReal ((2 : ℝ) ^ m * u) ↔ isDyadicReal u := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, isDyadicReal_mul_two_iff, ih]

private lemma exists_not_dyadic_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ¬ isDyadicReal t := by
  obtain ⟨d, hd, hdd⟩ := exists_dyadic_mem_Ioo (show a < (a + b) / 2 by linarith)
  obtain ⟨m, -, hm⟩ := exists_inv_two_pow_lt (show 0 < (b - a) / 2 by linarith)
  let δ : ℝ := 1 / (3 * (2 : ℝ) ^ m)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / (2 : ℝ) ^ m := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) h2pos]; linarith
  refine ⟨d + δ, ⟨by linarith [hd.1], by linarith [hd.2, hm, hδ_lt]⟩, ?_⟩
  rw [isDyadicReal_add_iff_left hdd, ← isDyadicReal_two_pow_mul_iff m,
    show (2 : ℝ) ^ m * δ = 1 / 3 by dsimp [δ]; field_simp]
  exact not_isDyadicReal_one_third

private lemma isDyadicReal_one_half : isDyadicReal (1 / 2) := by
  simpa using isDyadicReal_inv_two_pow 1

private lemma isDyadicReal_one_fourth : isDyadicReal (1 / 4) := by
  rw [show (1 / 4 : ℝ) = 1 / (2 : ℝ) ^ 2 by norm_num]
  exact isDyadicReal_inv_two_pow 2

private lemma not_isDyadicReal_two_thirds : ¬ isDyadicReal (2 / 3) := by
  rw [show (2 / 3 : ℝ) = 2 * (1 / 3) by ring, isDyadicReal_mul_two_iff]
  exact not_isDyadicReal_one_third

private lemma not_isDyadicReal_four_thirds : ¬ isDyadicReal (4 / 3) := by
  rw [show (4 / 3 : ℝ) = 2 * (2 / 3) by ring, isDyadicReal_mul_two_iff]
  exact not_isDyadicReal_two_thirds

private lemma not_isDyadicReal_seven_sixths : ¬ isDyadicReal (7 / 6) := by
  rw [show (7 / 6 : ℝ) = 1 / 2 + 2 / 3 by ring, isDyadicReal_add_iff_left isDyadicReal_one_half]
  exact not_isDyadicReal_two_thirds

private lemma two_mem_of_quarter_lt {w z : ℝ} (hw : 1 / 4 < w) (hw1 : w ≤ 1)
    (hz : 1 / 4 < z) (hz1 : z ≤ 1 + w) :
    (2 : Cardinal) ∈ cardinalRange (consSeq z (consSeq w dyadicSeq)) := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hw0 hw1 hz0 hz1
  refine mem_cardinalRange_iff.mpr ⟨1 / 4, hA ▸ ⟨by norm_num, by linarith⟩, ?_⟩
  rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
    dyadicMult_of_dyadic ⟨by norm_num, by norm_num⟩ isDyadicReal_one_fourth,
    dyadicMult_eq_zero_of_lt_zero (by linarith),
    dyadicMult_eq_zero_of_lt_zero (by linarith),
    dyadicMult_eq_zero_of_lt_zero (by linarith)]
  norm_num

private lemma two_three_mem_of_w_lt_one_lt_z {w z : ℝ} (hw : w ∈ Set.Ioo (1 / 2) 1)
    (hz : z ∈ Set.Ioo 1 (1 + w)) (hwnd : ¬ isDyadicReal w) (hznd : ¬ isDyadicReal z) :
    (2 : Cardinal) ∈ cardinalRange (consSeq z (consSeq w dyadicSeq)) ∧
      (3 : Cardinal) ∈ cardinalRange (consSeq z (consSeq w dyadicSeq)) := by
  have hw0 : 0 < w := by linarith [hw.1]
  have hz0 : 0 < z := by linarith [hz.1]
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hw0 hw.2.le hz0 hz.2.le
  constructor
  · obtain ⟨d, hd, hdd⟩ := exists_dyadic_mem_Ioo hz.2
    refine mem_cardinalRange_iff.mpr ⟨d, hA ▸ ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
    have hdw_nd : ¬ isDyadicReal (d - w) := fun h ↦ hwnd (by simpa using isDyadicReal_sub hdd h)
    have hdz_nd : ¬ isDyadicReal (d - z) := fun h ↦ hznd (by simpa using isDyadicReal_sub hdd h)
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
      dyadicMult_eq_zero_of_gt_one (by linarith [hd.1, hz.1]),
      dyadicMult_of_not_dyadic ⟨by linarith [hd.1, hz.1, hw.2], by linarith [hd.2]⟩ hdw_nd,
      dyadicMult_of_not_dyadic ⟨by linarith [hd.1], by linarith [hd.2, hz.1, hw.2]⟩ hdz_nd,
      dyadicMult_eq_zero_of_lt_zero (by linarith [hd.2, hz.1])]
    norm_num
  · obtain ⟨d, hd, hdd⟩ := exists_dyadic_mem_Ioo hw.2
    refine mem_cardinalRange_iff.mpr ⟨d, hA ▸ ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
    have hdw_nd : ¬ isDyadicReal (d - w) := fun h ↦ hwnd (by simpa using isDyadicReal_sub hdd h)
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
      dyadicMult_of_dyadic ⟨by linarith [hd.1], hd.2⟩ hdd,
      dyadicMult_of_not_dyadic ⟨by linarith [hd.1], by linarith [hd.2]⟩ hdw_nd,
      dyadicMult_eq_zero_of_lt_zero (by linarith [hd.2, hz.1]),
      dyadicMult_eq_zero_of_lt_zero (by linarith [hd.2, hz.1])]
    norm_num

private lemma two_three_four_mem_of_between_half_one_not_dyadic {w z : ℝ}
    (hw : 1 / 2 < w) (hwz : w < z) (hz : z < 1) (hwnd : ¬ isDyadicReal w)
    (hznd : ¬ isDyadicReal z) :
    (2 : Cardinal) ∈ cardinalRange (consSeq z (consSeq w dyadicSeq)) ∧
      (3 : Cardinal) ∈ cardinalRange (consSeq z (consSeq w dyadicSeq)) ∧
      (4 : Cardinal) ∈ cardinalRange (consSeq z (consSeq w dyadicSeq)) := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hw0 (by linarith) hz0 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine mem_cardinalRange_iff.mpr ⟨w, hA ▸ ⟨hw0.le, by linarith⟩, ?_⟩
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
      dyadicMult_of_not_dyadic ⟨hw0, by linarith⟩ hwnd, sub_self, dyadicMult_zero,
      dyadicMult_eq_zero_of_lt_zero (by linarith),
      dyadicMult_eq_zero_of_lt_zero (by linarith)]
    norm_num
  · refine mem_cardinalRange_iff.mpr ⟨1, hA ▸ ⟨by norm_num, by linarith⟩, ?_⟩
    have h1w_nd : ¬ isDyadicReal (1 - w) := fun h ↦
      hwnd (by simpa using isDyadicReal_sub isDyadicReal_one h)
    have h1z_nd : ¬ isDyadicReal (1 - z) := fun h ↦
      hznd (by simpa using isDyadicReal_sub isDyadicReal_one h)
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum, dyadicMult_one,
      dyadicMult_of_not_dyadic ⟨by linarith, by linarith⟩ h1w_nd,
      dyadicMult_of_not_dyadic ⟨by linarith, by linarith⟩ h1z_nd,
      dyadicMult_eq_zero_of_lt_zero (by linarith)]
    norm_num
  · obtain ⟨d, hd, hdd⟩ := exists_dyadic_mem_Ioo hz
    refine mem_cardinalRange_iff.mpr ⟨d, hA ▸ ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
    have hdw_nd : ¬ isDyadicReal (d - w) := fun h ↦ hwnd (by simpa using isDyadicReal_sub hdd h)
    have hdz_nd : ¬ isDyadicReal (d - z) := fun h ↦ hznd (by simpa using isDyadicReal_sub hdd h)
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
      dyadicMult_of_dyadic ⟨by linarith [hd.1], hd.2⟩ hdd,
      dyadicMult_of_not_dyadic ⟨by linarith [hd.1], by linarith [hd.2]⟩ hdw_nd,
      dyadicMult_of_not_dyadic ⟨by linarith [hd.1], by linarith [hd.2]⟩ hdz_nd,
      dyadicMult_eq_zero_of_lt_zero (by linarith [hd.2])]
    norm_num

/-! ### Interval-filling constructions for ranges `{1,2,3}` through `{1,2,3,4,5,6}` -/

/-- If `w ∈ (1 / 2, 1)` and `z ∈ (1, 1 + w)` with `w`, `z`, and `z - w` all non-dyadic, then
`cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3}`. -/
theorem cardinalRange_consSeq_consSeq_dyadicSeq_123 {w z : ℝ} (hw : w ∈ Set.Ioo (1 / 2) 1)
    (hz : z ∈ Set.Ioo 1 (1 + w)) (hwnd : ¬ isDyadicReal w) (hznd : ¬ isDyadicReal z)
    (hzwnd : ¬ isDyadicReal (z - w)) :
    cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3} := by
  have hw0 : 0 < w := by linarith [hw.1]
  have hz0 : 0 < z := by linarith [hz.1]
  have h23 := two_three_mem_of_w_lt_one_lt_z hw hz hwnd hznd
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hm_pos := dyadicMultSum_pos_of_mem hw0 hz0 ht
    have hm_le : dyadicMultSum w z t ≤ 3 := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have h3 := dyadicMult_eq_zero_of_lt_zero (show t - z < 0 by linarith [hz.1])
        have h4 := dyadicMult_eq_zero_of_lt_zero (show t - w - z < 0 by linarith [hz.1])
        have h12 := dyadicMult_add_le_three_of_sub_not_dyadic (u := t) (v := t - w)
          (by simpa using hwnd)
        dsimp [dyadicMultSum]; omega
      · rcases le_or_gt t (1 + w) with htw | htw
        · have h1 := dyadicMult_eq_zero_of_gt_one ht1
          have h4 := dyadicMult_eq_zero_of_lt_zero (show t - w - z < 0 by linarith [hz.1])
          have h23' := dyadicMult_add_le_three_of_sub_not_dyadic (u := t - w) (v := t - z)
            (by simpa using hzwnd)
          dsimp [dyadicMultSum]; omega
        · have h1 := dyadicMult_eq_zero_of_gt_one ht1
          have h2 := dyadicMult_eq_zero_of_gt_one (show 1 < t - w by linarith)
          have h34 := dyadicMult_add_le_three_of_sub_not_dyadic (u := t - z) (v := t - w - z)
            (by simpa using hwnd)
          dsimp [dyadicMultSum]; omega
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0 t]
    have hm_cases : dyadicMultSum w z t = 1 ∨ dyadicMultSum w z t = 2 ∨
        dyadicMultSum w z t = 3 := by omega
    rcases hm_cases with h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hw0 hz0
    · exact h23.1
    · exact h23.2

/-- If `w ∈ (1 / 2, 1)` and `z ∈ (1, 1 + w)` with `w` and `z` non-dyadic and `z - w` dyadic,
then `cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4}`. -/
theorem cardinalRange_consSeq_consSeq_dyadicSeq_1234 {w z : ℝ} (hw : w ∈ Set.Ioo (1 / 2) 1)
    (hz : z ∈ Set.Ioo 1 (1 + w)) (hwnd : ¬ isDyadicReal w) (hznd : ¬ isDyadicReal z)
    (hzwd : isDyadicReal (z - w)) :
    cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4} := by
  have hw0 : 0 < w := by linarith [hw.1]
  have hz0 : 0 < z := by linarith [hz.1]
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hw0 hw.2.le hz0 hz.2.le
  have h23 := two_three_mem_of_w_lt_one_lt_z hw hz hwnd hznd
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hm_pos := dyadicMultSum_pos_of_mem hw0 hz0 ht
    have hm_le : dyadicMultSum w z t ≤ 4 := by
      have b1 := dyadicMult_le_two t
      have b2 := dyadicMult_le_two (t - w)
      have b3 := dyadicMult_le_two (t - z)
      have b4 := dyadicMult_le_two (t - w - z)
      rcases le_or_gt t 1 with ht1 | ht1
      · have h3 := dyadicMult_eq_zero_of_lt_zero (show t - z < 0 by linarith [hz.1])
        have h4 := dyadicMult_eq_zero_of_lt_zero (show t - w - z < 0 by linarith [hz.1])
        dsimp [dyadicMultSum]; omega
      · rcases le_or_gt t (1 + w) with htw | htw
        · have h1 := dyadicMult_eq_zero_of_gt_one ht1
          have h4 := dyadicMult_eq_zero_of_lt_zero (show t - w - z < 0 by linarith [hz.1])
          dsimp [dyadicMultSum]; omega
        · have h1 := dyadicMult_eq_zero_of_gt_one ht1
          have h2 := dyadicMult_eq_zero_of_gt_one (show 1 < t - w by linarith)
          dsimp [dyadicMultSum]; omega
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0 t]
    have hm_cases : dyadicMultSum w z t = 1 ∨ dyadicMultSum w z t = 2 ∨
        dyadicMultSum w z t = 3 ∨ dyadicMultSum w z t = 4 := by omega
    rcases hm_cases with h | h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hw0 hz0
    · exact h23.1
    · exact h23.2
    · obtain ⟨m, -, hm_lt⟩ := exists_inv_two_pow_lt (show 0 < 1 + w - z by linarith [hz.2])
      let t := z + 1 / (2 : ℝ) ^ m
      have h2m_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      refine mem_cardinalRange_iff.mpr ⟨t, hA ▸ ⟨by linarith, by linarith⟩, ?_⟩
      have htw_d : isDyadicReal (t - w) := by
        rw [show t - w = (z - w) + 1 / (2 : ℝ) ^ m by dsimp [t]; ring]
        exact isDyadicReal_add hzwd (isDyadicReal_inv_two_pow m)
      have htz_d : isDyadicReal (t - z) := by
        rw [show t - z = 1 / (2 : ℝ) ^ m by dsimp [t]; ring]
        exact isDyadicReal_inv_two_pow m
      rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
        dyadicMult_eq_zero_of_gt_one (by dsimp [t]; linarith [hz.1]),
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith [hz.1, hw.2], by dsimp [t]; linarith⟩ htw_d,
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [hw.2, hz.1]⟩ htz_d,
        dyadicMult_eq_zero_of_lt_zero (by dsimp [t]; linarith [hz.1])]
      norm_num

/-- Prepending two copies of a non-dyadic `z ∈ (1 / 2, 1)` to `dyadicSeq` gives cardinal range
`{1, 2, 3, 4, 5}`. -/
theorem cardinalRange_consSeq_dup_dyadicSeq_of_not_dyadic {z : ℝ} (hz : z ∈ Set.Ioo (1 / 2) 1)
    (hznd : ¬ isDyadicReal z) :
    cardinalRange (consSeq z (consSeq z dyadicSeq)) = {1, 2, 3, 4, 5} := by
  have hz0 : 0 < z := by linarith [hz.1]
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hz0 hz.2.le hz0 (by linarith [hz.2])
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hm_pos := dyadicMultSum_pos_of_mem hz0 hz0 ht
    have hm_le : dyadicMultSum z z t ≤ 5 := by
      have b1 := dyadicMult_le_two t
      have b2 := dyadicMult_le_two (t - z)
      have b4 := dyadicMult_le_two (t - z - z)
      have h12 := dyadicMult_add_le_three_of_sub_not_dyadic (u := t) (v := t - z)
        (by simpa using hznd)
      have h24 := dyadicMult_add_le_three_of_sub_not_dyadic (u := t - z) (v := t - z - z)
        (by simpa using hznd)
      rcases le_or_gt t 1 with ht1 | ht1
      · have h4 := dyadicMult_eq_zero_of_lt_zero (show t - z - z < 0 by linarith [hz.1])
        dsimp [dyadicMultSum]; omega
      · have h1 := dyadicMult_eq_zero_of_gt_one ht1
        dsimp [dyadicMultSum]; omega
    rw [cardinalFun_eq_dyadicMultSum hz0 hz0 t]
    have hm_cases : dyadicMultSum z z t = 1 ∨ dyadicMultSum z z t = 2 ∨
        dyadicMultSum z z t = 3 ∨ dyadicMultSum z z t = 4 ∨ dyadicMultSum z z t = 5 := by omega
    rcases hm_cases with h | h | h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hz0 hz0
    · exact two_mem_of_quarter_lt (by linarith [hz.1]) hz.2.le (by linarith [hz.1])
        (by linarith [hz.2])
    · refine mem_cardinalRange_iff.mpr ⟨z, hA ▸ ⟨hz0.le, by linarith⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hz0 hz0, dyadicMultSum,
        dyadicMult_of_not_dyadic ⟨hz0, hz.2⟩ hznd, sub_self, dyadicMult_zero,
        dyadicMult_eq_zero_of_lt_zero (by linarith)]
      norm_num
    · obtain ⟨m, -, hm_lt⟩ := exists_inv_two_pow_lt (show 0 < 1 - z by linarith [hz.2])
      let t := 1 - 1 / (2 : ℝ) ^ m
      have h2m_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      refine mem_cardinalRange_iff.mpr
        ⟨t, hA ▸ ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
      have ht_d : isDyadicReal t :=
        isDyadicReal_sub isDyadicReal_one (isDyadicReal_inv_two_pow m)
      have htz_nd : ¬ isDyadicReal (t - z) := fun h ↦
        hznd (by simpa using isDyadicReal_sub ht_d h)
      rw [cardinalFun_eq_dyadicMultSum hz0 hz0, dyadicMultSum,
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩ ht_d,
        dyadicMult_of_not_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩ htz_nd,
        dyadicMult_eq_zero_of_lt_zero (by dsimp [t]; linarith [hz.1])]
      norm_num
    · obtain ⟨m, -, hm_lt⟩ := exists_inv_two_pow_lt (show 0 < 1 - z by linarith [hz.2])
      let t := z + 1 / (2 : ℝ) ^ m
      have h2m_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      refine mem_cardinalRange_iff.mpr
        ⟨t, hA ▸ ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
      have ht_nd : ¬ isDyadicReal t := fun h ↦
        hznd (by simpa [t] using isDyadicReal_sub h (isDyadicReal_inv_two_pow m))
      have htz_d : isDyadicReal (t - z) := by
        rw [show t - z = 1 / (2 : ℝ) ^ m by dsimp [t]; ring]
        exact isDyadicReal_inv_two_pow m
      rw [cardinalFun_eq_dyadicMultSum hz0 hz0, dyadicMultSum,
        dyadicMult_of_not_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩ ht_nd,
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [hz.1]⟩ htz_d,
        dyadicMult_eq_zero_of_lt_zero (by dsimp [t]; linarith [hz.1])]
      norm_num

/-- Prepending two copies of `1 / 2` to `dyadicSeq` gives cardinal range `{1, 2, 3, 4, 6}`. -/
theorem cardinalRange_consSeq_half_half_dyadicSeq :
    cardinalRange (consSeq (1 / 2) (consSeq (1 / 2) dyadicSeq)) = {1, 2, 3, 4, 6} := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_d : isDyadicReal (1 / 2) := isDyadicReal_one_half
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hhalf (by norm_num) hhalf (by norm_num)
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hle6 : cardinalFun (consSeq (1 / 2) (consSeq (1 / 2) dyadicSeq)) t ≤ 6 :=
      cardinalFun_consSeq_consSeq_le_six_of_cardinalRange_eq_one_two dyadicSeq_nonneg
        summable_dyadicSeq cardinalRange_dyadicSeq hhalf hhalf
        (Or.inr ⟨by rw [tsum_dyadicSeq], by rw [tsum_dyadicSeq]⟩) t
    have hm_pos := dyadicMultSum_pos_of_mem hhalf hhalf ht
    rw [cardinalFun_eq_dyadicMultSum hhalf hhalf t] at hle6 ⊢
    have hm_le : dyadicMultSum (1 / 2) (1 / 2) t ≤ 6 := by exact_mod_cast hle6
    have hm_ne5 : dyadicMultSum (1 / 2) (1 / 2) t ≠ 5 := by
      intro h5
      dsimp [dyadicMultSum] at h5
      rw [show t - 1 / 2 - 1 / 2 = t - 1 by ring] at h5
      have b1 := dyadicMult_le_two t
      have b2 := dyadicMult_le_two (t - 1 / 2)
      have b3 := dyadicMult_le_two (t - 1)
      have hmid2 : dyadicMult (t - 1 / 2) = 2 := by
        rcases lt_trichotomy t 1 with ht1 | rfl | ht1
        · have h0 := dyadicMult_eq_zero_of_lt_zero (show t - 1 < 0 by linarith)
          omega
        · rw [dyadicMult_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
            dyadicMult_of_dyadic ⟨by norm_num, by norm_num⟩ hhalf_d, sub_self,
            dyadicMult_zero] at h5
          omega
        · have h0 := dyadicMult_eq_zero_of_gt_one ht1
          omega
      obtain ⟨hmid_Ioo, hmid_d⟩ := (dyadicMult_eq_two_iff (t - 1 / 2)).mp hmid2
      have htd : isDyadicReal t := by simpa using isDyadicReal_add hmid_d hhalf_d
      rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · have h1 := dyadicMult_of_dyadic ⟨by linarith [hmid_Ioo.1], ht1⟩ htd
        have h3 := dyadicMult_eq_zero_of_lt_zero (show t - 1 < 0 by linarith)
        omega
      · rw [dyadicMult_one, sub_self, dyadicMult_zero] at h5
        omega
      · have h1 := dyadicMult_eq_zero_of_gt_one ht1
        have h3 := dyadicMult_of_dyadic ⟨by linarith, by linarith [hmid_Ioo.2]⟩
          (isDyadicReal_sub htd isDyadicReal_one)
        omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hm_cases : dyadicMultSum (1 / 2) (1 / 2) t = 1 ∨ dyadicMultSum (1 / 2) (1 / 2) t = 2 ∨
        dyadicMultSum (1 / 2) (1 / 2) t = 3 ∨ dyadicMultSum (1 / 2) (1 / 2) t = 4 ∨
        dyadicMultSum (1 / 2) (1 / 2) t = 6 := by omega
    rcases hm_cases with h | h | h | h | h <;> norm_num [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hhalf hhalf
    · exact two_mem_of_quarter_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine mem_cardinalRange_iff.mpr ⟨2 / 3, hA ▸ ⟨by norm_num, by norm_num⟩, ?_⟩
      have h16_nd : ¬ isDyadicReal ((2 / 3 : ℝ) - 1 / 2) := fun h ↦
        not_isDyadicReal_two_thirds (by simpa using isDyadicReal_add h hhalf_d)
      rw [cardinalFun_eq_dyadicMultSum hhalf hhalf, dyadicMultSum,
        dyadicMult_of_not_dyadic ⟨by norm_num, by norm_num⟩ not_isDyadicReal_two_thirds,
        dyadicMult_of_not_dyadic ⟨by norm_num, by norm_num⟩ h16_nd,
        dyadicMult_eq_zero_of_lt_zero (by norm_num)]
      norm_num
    · refine mem_cardinalRange_iff.mpr ⟨1 / 2, hA ▸ ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hhalf hhalf, dyadicMultSum,
        dyadicMult_of_dyadic ⟨by norm_num, by norm_num⟩ hhalf_d, sub_self, dyadicMult_zero,
        dyadicMult_eq_zero_of_lt_zero (by norm_num)]
      norm_num
    · refine mem_cardinalRange_iff.mpr ⟨1, hA ▸ ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hhalf hhalf, dyadicMultSum, dyadicMult_one,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
        dyadicMult_of_dyadic ⟨by norm_num, by norm_num⟩ hhalf_d,
        show (1 / 2 : ℝ) - 1 / 2 = 0 by ring, dyadicMult_zero]
      norm_num

/-- Prepending two copies of a dyadic `z ∈ (1 / 2, 1)` to `dyadicSeq` gives cardinal range
`{1, 2, 3, 4, 5, 6}`. -/
theorem cardinalRange_consSeq_dup_dyadicSeq_of_dyadic {z : ℝ} (hz : z ∈ Set.Ioo (1 / 2) 1)
    (hzd : isDyadicReal z) :
    cardinalRange (consSeq z (consSeq z dyadicSeq)) = {1, 2, 3, 4, 5, 6} := by
  have hz0 : 0 < z := by linarith [hz.1]
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hz0 hz.2.le hz0 (by linarith [hz.2])
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hle6 : cardinalFun (consSeq z (consSeq z dyadicSeq)) t ≤ 6 :=
      cardinalFun_consSeq_consSeq_le_six_of_cardinalRange_eq_one_two dyadicSeq_nonneg
        summable_dyadicSeq cardinalRange_dyadicSeq hz0 hz0
        (Or.inl (by rw [tsum_dyadicSeq]; linarith [hz.1])) t
    have hm_pos := dyadicMultSum_pos_of_mem hz0 hz0 ht
    rw [cardinalFun_eq_dyadicMultSum hz0 hz0 t] at hle6 ⊢
    have hm_le : dyadicMultSum z z t ≤ 6 := by exact_mod_cast hle6
    have hm_cases : dyadicMultSum z z t = 1 ∨ dyadicMultSum z z t = 2 ∨
        dyadicMultSum z z t = 3 ∨ dyadicMultSum z z t = 4 ∨
        dyadicMultSum z z t = 5 ∨ dyadicMultSum z z t = 6 := by omega
    rcases hm_cases with h | h | h | h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hz0 hz0
    · exact two_mem_of_quarter_lt (by linarith [hz.1]) hz.2.le (by linarith [hz.1])
        (by linarith [hz.2])
    · obtain ⟨t, ht, htnd⟩ := exists_not_dyadic_mem_Ioo hz.2
      refine mem_cardinalRange_iff.mpr ⟨t, hA ▸ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      have htz_nd : ¬ isDyadicReal (t - z) := by rwa [isDyadicReal_sub_iff_left hzd]
      rw [cardinalFun_eq_dyadicMultSum hz0 hz0, dyadicMultSum,
        dyadicMult_of_not_dyadic ⟨by linarith [ht.1], ht.2⟩ htnd,
        dyadicMult_of_not_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ htz_nd,
        dyadicMult_eq_zero_of_lt_zero (by linarith [ht.2, hz.1])]
      norm_num
    · refine mem_cardinalRange_iff.mpr ⟨z, hA ▸ ⟨hz0.le, by linarith⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hz0 hz0, dyadicMultSum,
        dyadicMult_of_dyadic ⟨hz0, hz.2⟩ hzd, sub_self, dyadicMult_zero,
        dyadicMult_eq_zero_of_lt_zero (by linarith)]
      norm_num
    · refine mem_cardinalRange_iff.mpr ⟨1, hA ▸ ⟨by norm_num, by linarith⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hz0 hz0, dyadicMultSum, dyadicMult_one,
        dyadicMult_of_dyadic ⟨by linarith [hz.2], by linarith⟩
          (isDyadicReal_sub isDyadicReal_one hzd),
        dyadicMult_eq_zero_of_lt_zero (by linarith [hz.1])]
      norm_num
    · obtain ⟨m, -, hm_lt⟩ := exists_inv_two_pow_lt (show 0 < 1 - z by linarith [hz.2])
      let t := z + 1 / (2 : ℝ) ^ m
      have h2m_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      refine mem_cardinalRange_iff.mpr
        ⟨t, hA ▸ ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
      have ht_d : isDyadicReal t := isDyadicReal_add hzd (isDyadicReal_inv_two_pow m)
      have htz_d : isDyadicReal (t - z) := by
        rw [show t - z = 1 / (2 : ℝ) ^ m by dsimp [t]; ring]
        exact isDyadicReal_inv_two_pow m
      rw [cardinalFun_eq_dyadicMultSum hz0 hz0, dyadicMultSum,
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩ ht_d,
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [hz.1]⟩ htz_d,
        dyadicMult_eq_zero_of_lt_zero (by dsimp [t]; linarith [hz.1])]
      norm_num

/-- `{1, 2, 3, 4, 5}` belongs to `I1Class`. -/
theorem one_two_three_four_five_mem_I1Class : ({1, 2, 3, 4, 5} : Set Cardinal) ∈ I1Class := by
  rw [← cardinalRange_consSeq_dup_dyadicSeq_of_not_dyadic (z := 2 / 3)
    ⟨by norm_num, by norm_num⟩ not_isDyadicReal_two_thirds]
  exact mem_I1Class_of_consSeq_consSeq_dyadicSeq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `{1, 2, 3, 4, 6}` belongs to `I1Class`. -/
theorem one_two_three_four_six_mem_I1Class : ({1, 2, 3, 4, 6} : Set Cardinal) ∈ I1Class := by
  rw [← cardinalRange_consSeq_half_half_dyadicSeq]
  exact mem_I1Class_of_consSeq_consSeq_dyadicSeq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `{1, 2, 3, 4, 5, 6}` belongs to `I1Class`. -/
theorem one_two_three_four_five_six_mem_I1Class :
    ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ I1Class := by
  have h34 : isDyadicReal (3 / 4) := (isDyadicReal_def (3 / 4)).mpr ⟨2, 3, by norm_num⟩
  rw [← cardinalRange_consSeq_dup_dyadicSeq_of_dyadic (z := 3 / 4)
    ⟨by norm_num, by norm_num⟩ h34]
  exact mem_I1Class_of_consSeq_consSeq_dyadicSeq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- All five sets `{1, 2, 3}`, `{1, 2, 3, 4}`, `{1, 2, 3, 4, 5}`, `{1, 2, 3, 4, 6}`, and
`{1, 2, 3, 4, 5, 6}` belong to `I1Class` via double-prepend extensions of `dyadicSeq`. -/
theorem propSetsI1 :
    ({1, 2, 3} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4, 5} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4, 6} : Set Cardinal) ∈ I1Class ∧
      ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ I1Class := by
  refine ⟨?_, ?_, one_two_three_four_five_mem_I1Class,
    one_two_three_four_six_mem_I1Class, one_two_three_four_five_six_mem_I1Class⟩
  · rw [← cardinalRange_consSeq_consSeq_dyadicSeq_123 (w := 2 / 3) (z := 4 / 3)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ not_isDyadicReal_two_thirds
      not_isDyadicReal_four_thirds (by
        rw [show (4 / 3 : ℝ) - 2 / 3 = 2 / 3 by ring]
        exact not_isDyadicReal_two_thirds)]
    exact mem_I1Class_of_consSeq_consSeq_dyadicSeq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [← cardinalRange_consSeq_consSeq_dyadicSeq_1234 (w := 2 / 3) (z := 7 / 6)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ not_isDyadicReal_two_thirds
      not_isDyadicReal_seven_sixths (by
        rw [show (7 / 6 : ℝ) - 2 / 3 = 1 / 2 by ring]
        exact isDyadicReal_one_half)]
    exact mem_I1Class_of_consSeq_consSeq_dyadicSeq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-! ### General distinct-term constructions on `(1 / 2, 1)` -/

/-- If `1 / 2 < w < z < 1` with `w` and `z` non-dyadic and `z - w` dyadic, then
`cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4, 5}`. -/
theorem cardinalRange_consSeq_consSeq_dyadicSeq_12345_of_sub_dyadic {w z : ℝ}
    (hw : 1 / 2 < w) (hwz : w < z) (hz : z < 1) (hwnd : ¬ isDyadicReal w)
    (hznd : ¬ isDyadicReal z) (hzwd : isDyadicReal (z - w)) :
    cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4, 5} := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hw0 (by linarith) hz0 (by linarith)
  have h234 := two_three_four_mem_of_between_half_one_not_dyadic hw hwz hz hwnd hznd
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hm_pos := dyadicMultSum_pos_of_mem hw0 hz0 ht
    have hm_le : dyadicMultSum w z t ≤ 5 := by
      have b1 := dyadicMult_le_two t
      have b2 := dyadicMult_le_two (t - w)
      have b3 := dyadicMult_le_two (t - z)
      have b4 := dyadicMult_le_two (t - w - z)
      have h12 := dyadicMult_add_le_three_of_sub_not_dyadic (u := t) (v := t - w)
        (by simpa using hwnd)
      have h34 := dyadicMult_add_le_three_of_sub_not_dyadic (u := t - z) (v := t - w - z)
        (by simpa using hwnd)
      rcases le_or_gt t 1 with ht1 | ht1
      · have h4 := dyadicMult_eq_zero_of_lt_zero (show t - w - z < 0 by linarith)
        dsimp [dyadicMultSum]; omega
      · have h1 := dyadicMult_eq_zero_of_gt_one ht1
        dsimp [dyadicMultSum]; omega
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0 t]
    have hm_cases : dyadicMultSum w z t = 1 ∨ dyadicMultSum w z t = 2 ∨
        dyadicMultSum w z t = 3 ∨ dyadicMultSum w z t = 4 ∨ dyadicMultSum w z t = 5 := by omega
    rcases hm_cases with h | h | h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hw0 hz0
    · exact h234.1
    · exact h234.2.1
    · exact h234.2.2
    · obtain ⟨m, -, hm_lt⟩ := exists_inv_two_pow_lt (show 0 < 1 - z by linarith)
      let t := z + 1 / (2 : ℝ) ^ m
      have h2m_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      refine mem_cardinalRange_iff.mpr
        ⟨t, hA ▸ ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
      have ht_nd : ¬ isDyadicReal t := fun h ↦
        hznd (by simpa [t] using isDyadicReal_sub h (isDyadicReal_inv_two_pow m))
      have htw_d : isDyadicReal (t - w) := by
        rw [show t - w = (z - w) + 1 / (2 : ℝ) ^ m by dsimp [t]; ring]
        exact isDyadicReal_add hzwd (isDyadicReal_inv_two_pow m)
      have htz_d : isDyadicReal (t - z) := by
        rw [show t - z = 1 / (2 : ℝ) ^ m by dsimp [t]; ring]
        exact isDyadicReal_inv_two_pow m
      rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
        dyadicMult_of_not_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩ ht_nd,
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩ htw_d,
        dyadicMult_of_dyadic ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩ htz_d,
        dyadicMult_eq_zero_of_lt_zero (by dsimp [t]; linarith)]
      norm_num

/-- If `1 / 2 < w < z < 1` with `w` and `z` both dyadic, then
`cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4, 5, 6}`. -/
theorem cardinalRange_consSeq_consSeq_dyadicSeq_123456_of_dyadic {w z : ℝ}
    (hw : 1 / 2 < w) (hwz : w < z) (hz : z < 1) (hwd : isDyadicReal w)
    (hzd : isDyadicReal z) :
    cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4, 5, 6} := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hA := achievementSet_consSeq_consSeq_dyadicSeq hw0 (by linarith) hz0 (by linarith)
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hle6 : cardinalFun (consSeq z (consSeq w dyadicSeq)) t ≤ 6 :=
      cardinalFun_consSeq_consSeq_le_six_of_cardinalRange_eq_one_two dyadicSeq_nonneg
        summable_dyadicSeq cardinalRange_dyadicSeq hz0 hw0
        (Or.inl (by rw [tsum_dyadicSeq]; linarith)) t
    have hm_pos := dyadicMultSum_pos_of_mem hw0 hz0 ht
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0 t] at hle6 ⊢
    have hm_le : dyadicMultSum w z t ≤ 6 := by exact_mod_cast hle6
    have hm_cases : dyadicMultSum w z t = 1 ∨ dyadicMultSum w z t = 2 ∨
        dyadicMultSum w z t = 3 ∨ dyadicMultSum w z t = 4 ∨
        dyadicMultSum w z t = 5 ∨ dyadicMultSum w z t = 6 := by omega
    rcases hm_cases with h | h | h | h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hw0 hz0
    · exact two_mem_of_quarter_lt (by linarith) (by linarith) (by linarith) (by linarith)
    · refine mem_cardinalRange_iff.mpr ⟨w, hA ▸ ⟨hw0.le, by linarith⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
        dyadicMult_of_dyadic ⟨hw0, by linarith⟩ hwd, sub_self, dyadicMult_zero,
        dyadicMult_eq_zero_of_lt_zero (by linarith),
        dyadicMult_eq_zero_of_lt_zero (by linarith)]
      norm_num
    · obtain ⟨d, hd, hdd⟩ := exists_dyadic_mem_Ioo hwz
      refine mem_cardinalRange_iff.mpr ⟨d, hA ▸ ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
        dyadicMult_of_dyadic ⟨by linarith [hd.1], by linarith [hd.2]⟩ hdd,
        dyadicMult_of_dyadic ⟨by linarith [hd.1], by linarith [hd.2]⟩ (isDyadicReal_sub hdd hwd),
        dyadicMult_eq_zero_of_lt_zero (by linarith [hd.2]),
        dyadicMult_eq_zero_of_lt_zero (by linarith [hd.2])]
      norm_num
    · refine mem_cardinalRange_iff.mpr ⟨z, hA ▸ ⟨hz0.le, by linarith⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
        dyadicMult_of_dyadic ⟨hz0, hz⟩ hzd,
        dyadicMult_of_dyadic ⟨by linarith, by linarith⟩ (isDyadicReal_sub hzd hwd),
        sub_self, dyadicMult_zero, dyadicMult_eq_zero_of_lt_zero (by linarith)]
      norm_num
    · obtain ⟨d, hd, hdd⟩ := exists_dyadic_mem_Ioo hz
      refine mem_cardinalRange_iff.mpr ⟨d, hA ▸ ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
      rw [cardinalFun_eq_dyadicMultSum hw0 hz0, dyadicMultSum,
        dyadicMult_of_dyadic ⟨by linarith [hd.1], hd.2⟩ hdd,
        dyadicMult_of_dyadic ⟨by linarith [hd.1], by linarith [hd.2]⟩ (isDyadicReal_sub hdd hwd),
        dyadicMult_of_dyadic ⟨by linarith [hd.1], by linarith [hd.2]⟩ (isDyadicReal_sub hdd hzd),
        dyadicMult_eq_zero_of_lt_zero (by linarith [hd.2])]
      norm_num

/-- If `1 / 2 < w ≤ z < 1` with `w`, `z`, and `z - w` all non-dyadic, then
`cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4}`. -/
theorem cardinalRange_consSeq_consSeq_dyadicSeq_1234_of_all_not_dyadic {w z : ℝ}
    (hw : 1 / 2 < w) (hwz : w ≤ z) (hz : z < 1) (hwnd : ¬ isDyadicReal w)
    (hznd : ¬ isDyadicReal z) (hzwnd : ¬ isDyadicReal (z - w)) :
    cardinalRange (consSeq z (consSeq w dyadicSeq)) = {1, 2, 3, 4} := by
  have hwz_lt : w < z := lt_of_le_of_ne hwz fun h ↦ hzwnd (by simp [h, isDyadicReal_zero])
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have h234 := two_three_four_mem_of_between_half_one_not_dyadic hw hwz_lt hz hwnd hznd
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := mem_cardinalRange_iff.mp hc
    have hm_pos := dyadicMultSum_pos_of_mem hw0 hz0 ht
    have hm_le : dyadicMultSum w z t ≤ 4 := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have h4 := dyadicMult_eq_zero_of_lt_zero (show t - w - z < 0 by linarith)
        have h123 := dyadicMult_add_three_le_four_of_sub_not_dyadic
          (u := t) (v := t - w) (q := t - z)
          (by simpa using hwnd) (by simpa using hznd) (by simpa using hzwnd)
        dsimp [dyadicMultSum]; omega
      · have h1 := dyadicMult_eq_zero_of_gt_one ht1
        have h234' := dyadicMult_add_three_le_four_of_sub_not_dyadic
          (u := t - w) (v := t - z) (q := t - w - z)
          (by simpa using hzwnd) (by simpa using hznd) (by simpa using hwnd)
        dsimp [dyadicMultSum]; omega
    rw [cardinalFun_eq_dyadicMultSum hw0 hz0 t]
    have hm_cases : dyadicMultSum w z t = 1 ∨ dyadicMultSum w z t = 2 ∨
        dyadicMultSum w z t = 3 ∨ dyadicMultSum w z t = 4 := by omega
    rcases hm_cases with h | h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · exact one_mem_consSeq_consSeq_dyadicSeq hw0 hz0
    · exact h234.1
    · exact h234.2.1
    · exact h234.2.2

end Papers.arxiv_2508_13016
