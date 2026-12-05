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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Papers.arxiv_2508_13016.Kakeya
import Papers.arxiv_2508_13016.Lockers

/-!
# Lower Bounds `≥ 7` for Bounded Interval-Filling Cardinal Ranges

This module formalizes the second half of Section 7 of Jacek Marchwicki and Błażej Żmija's
*Bounded ranges of cardinal functions* (`arXiv:2508.13016`, lines 1180–1328), inside
`namespace Papers.arxiv_2508_13016`, under standard Lean axioms:

1. **Lower bound `≥ 7` when `3 ∉ M` (`conajmniejsiedem`)**: if `M ∈ I1Class` is bounded,
   `M ≠ {1, 2}`, and `3 ∉ M`, then `∃ c ∈ M, 7 ≤ c`, excluding `{1, 2, 4, 6}` and
   `{1, 2, 4, 5, 6}` from `I1Class`.
2. **Upper bound `≤ 4` for quickly convergent prefixes (`codolozycdoniedwojkowowymiernej`)**:
   if `tailSeq (r + 1) x = dyadicSeq` and every earlier term with `n < r` satisfies
   `1 + ∑ i ∈ Finset.Ioo n r, x i ≤ x n`, then `cardinalFun x t ≤ 4` for all `t : ℝ` (holding
   even without assuming `¬ isDyadicReal (x r)`).
3. **Lower bound `≥ 7` when `4 ∉ M` and `max M ≥ 5` (`niemaczworkitosiedem`)**: if `M ∈ I1Class`
   is bounded, `4 ∉ M`, and `∃ c ∈ M, 5 ≤ c`, then `∃ c ∈ M, 7 ≤ c`, excluding `{1, 2, 3, 5}`,
   `{1, 2, 3, 5, 6}`, and `{1, 2, 3, 6}` from `I1Class`.

## Main declarations

- `Papers.arxiv_2508_13016.exists_ge_seven_of_mem_I1Class_of_three_notMem`
- `Papers.arxiv_2508_13016.set_1246_notMem_I1Class`
- `Papers.arxiv_2508_13016.set_12456_notMem_I1Class`
- `Papers.arxiv_2508_13016.cardinalFun_le_four_of_quickly_convergent_prefix`
- `Papers.arxiv_2508_13016.cardinalRange_le_four_of_quickly_convergent_prefix`
- `Papers.arxiv_2508_13016.exists_ge_seven_of_mem_I1Class_of_four_notMem`
- `Papers.arxiv_2508_13016.set_1235_notMem_I1Class`
- `Papers.arxiv_2508_13016.set_12356_notMem_I1Class`
- `Papers.arxiv_2508_13016.set_1236_notMem_I1Class`

## Source correspondence

- `arXiv:2508.13016`, Section 7 (`conajmniejsiedem`, excluded sets `{1, 2, 4, 6}` and
  `{1, 2, 4, 5, 6}`, `codolozycdoniedwojkowowymiernej`, `niemaczworkitosiedem`, and excluded sets
  `{1, 2, 3, 5}`, `{1, 2, 3, 5, 6}`, `{1, 2, 3, 6}`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Private tail-sequence, rescaling, and dyadic-density helpers -/

private lemma cardinalFun_mem_cardinalRange_of_ne_zero {x : ℕ → ℝ} {t : ℝ}
    (h : cardinalFun x t ≠ 0) :
    cardinalFun x t ∈ cardinalRange x :=
  mem_cardinalRange_iff.mpr ⟨t, cardinalFun_ne_zero_iff.mp h, rfl⟩

private lemma cardinalFun_dyadicSeq_eq_zero_of_lt_zero' {u : ℝ} (hu : u < 0) :
    cardinalFun dyadicSeq u = 0 :=
  cardinalFun_eq_zero_of_notMem fun h ↦ by
    rw [achievementSet_dyadicSeq] at h
    linarith [h.1]

private lemma cardinalFun_tailSeq_le_self {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (m : ℕ)
    (u : ℝ) :
    cardinalFun (tailSeq m x) u ≤ cardinalFun x u := by
  induction m with
  | zero => rw [tailSeq_zero]
  | succ m ih =>
    have hstep : cardinalFun (tailSeq m x) u =
        cardinalFun (tailSeq (m + 1) x) u + cardinalFun (tailSeq (m + 1) x) (u - x m) := by
      rw [tailSeq_succ m x]
      exact cardinalFun_consSeq (hx.ne_zero m) (summable_tailSeq hx.summable) u
    exact (le_self_add.trans_eq hstep.symm).trans ih

private lemma cardinalFun_eq_tailSeq_of_lt_all {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (m : ℕ)
    {u : ℝ} (hu : ∀ i < m, u < x i) :
    cardinalFun x u = cardinalFun (tailSeq m x) u := by
  induction m with
  | zero => rw [tailSeq_zero]
  | succ m ih =>
    rw [ih fun i hi ↦ hu i (Nat.lt_succ_of_lt hi), tailSeq_succ m x,
      cardinalFun_consSeq (hx.ne_zero m) (summable_tailSeq hx.summable) u]
    have h0 : cardinalFun (tailSeq (m + 1) x) (u - x m) = 0 :=
      cardinalFun_eq_zero_of_notMem fun hmem ↦ by
        have hnonneg := (achievementSet_subset_Icc (hx.tailSeq (m + 1)).nonneg
          (hx.tailSeq (m + 1)).summable hmem).1
        linarith [hu m (Nat.lt_succ_self m)]
    rw [h0, add_zero]

private lemma exists_not_isDyadicReal_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∃ e ∈ Set.Ioo a b, ¬ isDyadicReal e := by
  by_contra hall
  push Not at hall
  have hcnt : (Set.Ioo a b).Countable := countable_isDyadicReal.mono fun e he ↦ hall e he
  have hle : #(Set.Ioo a b) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Cardinal.mk_Ioo_real hab] at hle
  exact hle.not_gt Cardinal.aleph0_lt_continuum

private lemma exists_min_dyadic_tail_of_mem_I1Class {M : Set Cardinal}
    (hM : M ∈ I1Class) (hB : IsBoundedRange M) :
    ∃ (y : ℕ → ℝ) (k : ℕ), IsIntervalFilling y ∧ cardinalRange y = M ∧
      tailSeq k y = dyadicSeq ∧
      (∀ j < k, ∀ s > (0 : ℝ), tailSeq j y ≠ fun n ↦ s * dyadicSeq n) := by
  classical
  obtain ⟨x, hx_pos, hx_anti, hx_sum, hI, hxM⟩ := exists_antitone_pos_of_mem_I1Class hM
  have hxPA : IsPositiveAntitone x := isPositiveAntitone_iff.mpr ⟨hx_pos, hx_anti, hx_sum⟩
  have hxIF : IsIntervalFilling x := isIntervalFilling_iff.mpr ⟨hxPA, hI⟩
  obtain ⟨k₀, c, _, hgeom⟩ :=
    (isBoundedRange_iff_eventually_geometric hxIF).mp (hxM ▸ hB)
  have hc_pos : 0 < c := by
    have hxk := hgeom k₀ le_rfl
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (k₀ + 1) := by positivity
    exact (div_pos_iff_of_pos_right hpow).mp (hxk ▸ hx_pos k₀)
  have hex : ∃ j : ℕ, ∃ s > (0 : ℝ), tailSeq j x = fun n ↦ s * dyadicSeq n := by
    refine ⟨k₀, c / (2 : ℝ) ^ k₀, div_pos hc_pos (by positivity), ?_⟩
    ext n
    rw [tailSeq_apply, hgeom (n + k₀) (Nat.le_add_left k₀ n), dyadicSeq_apply,
      show n + k₀ + 1 = k₀ + (n + 1) by omega, pow_add]
    ring
  let k := Nat.find hex
  obtain ⟨s, hs_pos, htail_k⟩ := Nat.find_spec hex
  have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  let y : ℕ → ℝ := fun n ↦ s⁻¹ * x n
  have hyPA : IsPositiveAntitone y := isPositiveAntitone_iff.mpr
    ⟨fun n ↦ mul_pos hs_inv_pos (hx_pos n),
     fun a b hab ↦ mul_le_mul_of_nonneg_left (hx_anti hab) hs_inv_pos.le,
     hx_sum.mul_left s⁻¹⟩
  have hyIF : IsIntervalFilling y := by
    rw [isIntervalFilling_iff_le_tailSum]
    refine ⟨hyPA, fun n ↦ ?_⟩
    have hts : tailSum y n = s⁻¹ * tailSum x n := by
      rw [tailSum_def, tailSum_def, ← tsum_mul_left]
    rw [hts]
    exact mul_le_mul_of_nonneg_left ((isIntervalFilling_iff_le_tailSum.mp hxIF).2 n)
      hs_inv_pos.le
  have hy_tail : tailSeq k y = dyadicSeq := by
    ext n
    rw [tailSeq_apply]
    dsimp only [y]
    rw [← tailSeq_apply k x n, htail_k]
    simp [hs_pos.ne']
  refine ⟨y, k, hyIF, (cardinalRange_smul hs_inv_pos.ne').trans hxM, hy_tail,
    fun j hj s' hs' hEq ↦ Nat.find_min hex hj ⟨s * s', mul_pos hs_pos hs', ?_⟩⟩
  ext n
  have hn := congrFun hEq n
  rw [tailSeq_apply] at hn ⊢
  dsimp only [y] at hn
  have hmul : s * (s⁻¹ * x (n + j)) = s * (s' * dyadicSeq n) := congrArg (s * ·) hn
  rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, ← mul_assoc] at hmul

/-! ### Lower bound `≥ 7` when `3 ∉ M` (`conajmniejsiedem`) -/

private lemma prev_eq_of_forall_gt_exists_eq_three {y : ℕ → ℝ} (hy : IsPositiveAntitone y)
    (h3 : (3 : Cardinal) ∉ cardinalRange y) {m : ℕ} {a : ℝ} (hy_m : y m = a)
    (hex : ∀ B > a, ∃ u ∈ Set.Ico a B, cardinalFun (tailSeq m y) u = 3) :
    1 ≤ m ∧ y (m - 1) = a := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    obtain ⟨u, -, hu3⟩ := hex (a + 1) (lt_add_one a)
    rw [tailSeq_zero] at hu3
    exact h3 (hu3 ▸ cardinalFun_mem_cardinalRange_of_ne_zero (by rw [hu3]; norm_num))
  refine ⟨hm_pos, le_antisymm ?_ (hy_m ▸ hy.antitone (by omega : m - 1 ≤ m))⟩
  by_contra hlt
  obtain ⟨u, huIco, hu3⟩ := hex (y (m - 1)) (lt_of_not_ge hlt)
  have hu_all : ∀ i < m, u < y i := fun i hi ↦
    lt_of_lt_of_le huIco.2 (hy.antitone (by omega : i ≤ m - 1))
  have hyu : cardinalFun y u = 3 :=
    (cardinalFun_eq_tailSeq_of_lt_all hy m hu_all).trans hu3
  exact h3 (hyu ▸ cardinalFun_mem_cardinalRange_of_ne_zero (by rw [hyu]; norm_num))

/-- If `M ∈ I1Class` is bounded, `M ≠ {1, 2}`, and `3 ∉ M`, then `M` contains a cardinal `≥ 7`. -/
theorem exists_ge_seven_of_mem_I1Class_of_three_notMem {M : Set Cardinal} (hM : M ∈ I1Class)
    (hB : IsBoundedRange M) (hne : M ≠ {1, 2}) (h3 : (3 : Cardinal) ∉ M) :
    ∃ c ∈ M, (7 : Cardinal) ≤ c := by
  obtain ⟨y, k, hyIF, hyM, htail, hmin⟩ := exists_min_dyadic_tail_of_mem_I1Class hM hB
  have hy : IsPositiveAntitone y := (isIntervalFilling_iff.mp hyIF).1
  have h3y : (3 : Cardinal) ∉ cardinalRange y := hyM ▸ h3
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    rw [tailSeq_zero] at htail
    exact hne (hyM.symm.trans (htail ▸ cardinalRange_dyadicSeq))
  let a : ℝ := y (k - 1)
  have htail1 : tailSeq (k - 1) y = consSeq a dyadicSeq := by
    rw [tailSeq_succ (k - 1) y, show k - 1 + 1 = k by omega, htail]
  have ha_ne1 : a ≠ 1 := by
    intro ha1
    refine hmin (k - 1) (by omega) 2 zero_lt_two ?_
    rw [htail1, ha1]
    ext n
    cases n with
    | zero =>
      simp only [consSeq_zero, dyadicSeq_apply, zero_add, pow_one]
      norm_num
    | succ n =>
      simp only [consSeq_succ, dyadicSeq_apply, pow_succ]
      ring
  have ha_le1 : a ≤ 1 := by
    have hle := (isIntervalFilling_iff_le_tailSum.mp hyIF).2 (k - 1)
    rw [tailSum_eq_tsum_tailSeq, show k - 1 + 1 = k by omega, htail, tsum_dyadicSeq] at hle
    exact hle
  have ha_lt1 : a < 1 := lt_of_le_of_ne ha_le1 ha_ne1
  have ha_ge_half : 1 / 2 ≤ a := by
    have h0 : y k = 1 / 2 := by
      have := congrFun htail 0
      simpa [tailSeq_apply, dyadicSeq_apply] using this
    exact h0 ▸ hy.antitone (by omega : k - 1 ≤ k)
  have ha0 : 0 < a := by linarith
  have hsum1 : Summable (consSeq a dyadicSeq) := summable_consSeq_iff.mpr summable_dyadicSeq
  have hsum2 : Summable (consSeq a (consSeq a dyadicSeq)) := summable_consSeq_iff.mpr hsum1
  have hk3_and_eq : 3 ≤ k ∧ tailSeq (k - 3) y =
      consSeq a (consSeq a (consSeq a dyadicSeq)) := by
    by_cases had : isDyadicReal a
    · have hstep1 : 1 ≤ k - 1 ∧ y (k - 1 - 1) = a := by
        refine prev_eq_of_forall_gt_exists_eq_three hy h3y rfl fun B hB_gt ↦
          ⟨a, ⟨le_rfl, hB_gt⟩, ?_⟩
        rw [htail1]
        exact (cardinalFun_consSeq_dyadicSeq_of_dyadic_cases ha0 ha_lt1 had).2.2.2.1
      have hk2 : 2 ≤ k := by omega
      have hy_k2 : y (k - 2) = a := by simpa [show k - 1 - 1 = k - 2 by omega] using hstep1.2
      have htail2 : tailSeq (k - 2) y = consSeq a (consSeq a dyadicSeq) := by
        rw [tailSeq_succ (k - 2) y, show k - 2 + 1 = k - 1 by omega, hy_k2, htail1]
      have hstep2 : 1 ≤ k - 2 ∧ y (k - 2 - 1) = a := by
        refine prev_eq_of_forall_gt_exists_eq_three hy h3y hy_k2 fun B hB_gt ↦ ?_
        obtain ⟨e, heIoo, hend⟩ := exists_not_isDyadicReal_mem_Ioo (lt_min ha_lt1 hB_gt)
        have he1 : e < 1 := heIoo.2.trans_le (min_le_left _ _)
        have heB : e < B := heIoo.2.trans_le (min_le_right _ _)
        refine ⟨e, ⟨heIoo.1.le, heB⟩, ?_⟩
        have hend_sub : ¬ isDyadicReal (e - a) := by rwa [isDyadicReal_sub_iff_left had]
        rw [htail2, cardinalFun_consSeq ha0.ne' hsum1 e,
          cardinalFun_consSeq ha0.ne' summable_dyadicSeq e,
          cardinalFun_consSeq ha0.ne' summable_dyadicSeq (e - a),
          cardinalFun_dyadicSeq_of_not_dyadic ⟨ha0.trans heIoo.1, he1⟩ hend,
          cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith [heIoo.1], by linarith⟩ hend_sub,
          cardinalFun_dyadicSeq_eq_zero_of_lt_zero' (by linarith)]
        norm_num
      have hk3 : 3 ≤ k := by omega
      have hy_k3 : y (k - 3) = a := by simpa [show k - 2 - 1 = k - 3 by omega] using hstep2.2
      refine ⟨hk3, ?_⟩
      rw [tailSeq_succ (k - 3) y, show k - 3 + 1 = k - 2 by omega, hy_k3, htail2]
    · have hstep1 : 1 ≤ k - 1 ∧ y (k - 1 - 1) = a := by
        refine prev_eq_of_forall_gt_exists_eq_three hy h3y rfl fun B hB_gt ↦ ?_
        have hpos_min : 0 < min (1 - a) (B - a) := lt_min (sub_pos.mpr ha_lt1) (sub_pos.mpr hB_gt)
        obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hpos_min (by norm_num : (1 / 2 : ℝ) < 1)
        have hp' : 1 / (2 : ℝ) ^ p < min (1 - a) (B - a) := by simpa using hp
        have hp_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ p := by positivity
        let u := a + 1 / (2 : ℝ) ^ p
        refine ⟨u, ⟨by dsimp [u]; linarith,
          by dsimp [u]; linarith [min_le_right (1 - a) (B - a)]⟩, ?_⟩
        rw [htail1]
        exact (cardinalFun_consSeq_dyadicSeq_of_not_dyadic_cases ha0 ha_lt1 had).2.2.2.2.2.1 u
          ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [min_le_left (1 - a) (B - a)]⟩
          (by simpa [u] using isDyadicReal_inv_two_pow p)
      have hk2 : 2 ≤ k := by omega
      have hy_k2 : y (k - 2) = a := by simpa [show k - 1 - 1 = k - 2 by omega] using hstep1.2
      have htail2 : tailSeq (k - 2) y = consSeq a (consSeq a dyadicSeq) := by
        rw [tailSeq_succ (k - 2) y, show k - 2 + 1 = k - 1 by omega, hy_k2, htail1]
      have hstep2 : 1 ≤ k - 2 ∧ y (k - 2 - 1) = a := by
        refine prev_eq_of_forall_gt_exists_eq_three hy h3y hy_k2 fun B hB_gt ↦
          ⟨a, ⟨le_rfl, hB_gt⟩, ?_⟩
        rw [htail2, cardinalFun_consSeq ha0.ne' hsum1 a, sub_self,
          (cardinalFun_consSeq_dyadicSeq_of_not_dyadic_cases ha0 ha_lt1 had).2.2.2.1,
          (cardinalFun_consSeq_dyadicSeq_of_not_dyadic_cases ha0 ha_lt1 had).1]
        norm_num
      have hk3 : 3 ≤ k := by omega
      have hy_k3 : y (k - 3) = a := by simpa [show k - 2 - 1 = k - 3 by omega] using hstep2.2
      refine ⟨hk3, ?_⟩
      rw [tailSeq_succ (k - 3) y, show k - 3 + 1 = k - 2 by omega, hy_k3, htail2]
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ha_lt1) (by norm_num : (1 / 2 : ℝ) < 1)
  let p := q + 1
  let d : ℝ := 1 / (2 : ℝ) ^ p
  have hd_pos : 0 < d := by positivity
  have hd_lt_sub : d < 1 - a := by
    have hq' : 1 / (2 : ℝ) ^ q < 1 - a := by simpa using hq
    have hle : d ≤ 1 / (2 : ℝ) ^ q := by
      dsimp only [d, p]
      gcongr
      · norm_num
      · exact Nat.le_succ q
    exact hle.trans_lt hq'
  have hd_lt1 : d < 1 := by linarith
  have hd_two : cardinalFun dyadicSeq d = 2 :=
    cardinalFun_dyadicSeq_of_dyadic ⟨hd_pos, hd_lt1⟩ (isDyadicReal_inv_two_pow p)
  have had_ge1 : 1 ≤ cardinalFun dyadicSeq (a + d) := by
    refine one_le_cardinalFun_of_mem ?_
    rw [achievementSet_dyadicSeq]
    exact ⟨by linarith, by linarith⟩
  have hd_z1 : 2 ≤ cardinalFun (consSeq a dyadicSeq) d := by
    rw [cardinalFun_consSeq ha0.ne' summable_dyadicSeq d, hd_two]
    exact le_self_add
  have hd_z2 : 2 ≤ cardinalFun (consSeq a (consSeq a dyadicSeq)) d := by
    rw [cardinalFun_consSeq ha0.ne' hsum1 d]
    exact hd_z1.trans le_self_add
  have hge7 : (7 : Cardinal) ≤ cardinalFun y (a + d) := by
    refine le_trans ?_ (cardinalFun_tailSeq_le_self hy (k - 3) (a + d))
    rw [hk3_and_eq.2, cardinalFun_consSeq ha0.ne' hsum2 (a + d),
      cardinalFun_consSeq ha0.ne' hsum1 (a + d),
      cardinalFun_consSeq ha0.ne' summable_dyadicSeq (a + d),
      add_sub_cancel_left, hd_two]
    calc
      (7 : Cardinal) = 1 + 2 + 2 + 2 := by norm_num
      _ ≤ cardinalFun dyadicSeq (a + d) + 2 +
            cardinalFun (consSeq a dyadicSeq) d +
            cardinalFun (consSeq a (consSeq a dyadicSeq)) d :=
        add_le_add (add_le_add (add_le_add had_ge1 le_rfl) hd_z1) hd_z2
  rw [← hyM]
  exact ⟨cardinalFun y (a + d),
    cardinalFun_mem_cardinalRange_of_ne_zero (fun h0 ↦ by rw [h0] at hge7; norm_num at hge7),
    hge7⟩

private lemma finset_notMem_I1Class_of_three_notMem {s : Finset ℕ} (hub : ∀ n ∈ s, n ≤ 6)
    (h4 : 4 ∈ s) (h3 : 3 ∉ s) {M : Set Cardinal} (hM_eq : M = (s : Set ℕ).image Nat.cast) :
    M ∉ I1Class := by
  subst hM_eq
  intro hM
  have hB : IsBoundedRange ((s : Set ℕ).image Nat.cast) := by
    rw [isBoundedRange_iff]
    refine ⟨6, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact_mod_cast hub n hn
  have hne : ((s : Set ℕ).image Nat.cast : Set Cardinal) ≠ {1, 2} := by
    intro hEq
    have hmem : (4 : Cardinal) ∈ ({1, 2} : Set Cardinal) := hEq ▸ ⟨4, h4, by norm_num⟩
    rcases hmem with h | h
    · norm_num at h
    · norm_num at h
  have h3_not : (3 : Cardinal) ∉ ((s : Set ℕ).image Nat.cast : Set Cardinal) := by
    rintro ⟨n, hn, hn3⟩
    have hn_eq : n = 3 := Nat.cast_inj (R := Cardinal).mp hn3
    exact h3 (hn_eq ▸ hn)
  obtain ⟨_, ⟨n, hn, rfl⟩, h7⟩ :=
    exists_ge_seven_of_mem_I1Class_of_three_notMem hM hB hne h3_not
  have h7n : 7 ≤ n := by exact_mod_cast h7
  have hle6 := hub n hn
  omega

/-- `{1, 2, 4, 6}` does not belong to `I1Class`. -/
theorem set_1246_notMem_I1Class : ({1, 2, 4, 6} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_three_notMem (s := {1, 2, 4, 6}) (by decide) (by decide) (by decide)
    (by ext c; simp)

/-- `{1, 2, 4, 5, 6}` does not belong to `I1Class`. -/
theorem set_12456_notMem_I1Class : ({1, 2, 4, 5, 6} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_three_notMem (s := {1, 2, 4, 5, 6}) (by decide) (by decide) (by decide)
    (by ext c; simp)

/-! ### Upper bound `≤ 4` for quickly convergent prefixes (`codolozycdoniedwojkowowymiernej`) -/

private lemma one_le_abs_sub_of_quickly_convergent {r : ℕ} {x : ℕ → ℝ}
    (hx_pos : ∀ n, 0 < x n) (hqc : ∀ n < r, 1 + (∑ i ∈ Finset.Ioo n r, x i) ≤ x n)
    {η₁ η₂ : Fin r → Bool} (hne : η₁ ≠ η₂) :
    1 ≤ |(∑ i : Fin r, if η₁ i then x i.1 else 0) -
      (∑ i : Fin r, if η₂ i then x i.1 else 0)| := by
  classical
  let D : Finset (Fin r) := Finset.univ.filter fun i ↦ η₁ i ≠ η₂ i
  have hD_ne : D.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin r := D.min' hD_ne
  have hi₀_ne : η₁ i₀ ≠ η₂ i₀ := (Finset.mem_filter.mp (Finset.min'_mem D hD_ne)).2
  have hi₀_eq : ∀ i < i₀, η₁ i = η₂ i := fun i hi ↦ by
    by_contra hne_i
    exact not_le_of_gt hi (Finset.min'_le D i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩))
  have hdir : ∀ (α β : Fin r → Bool), (∀ i < i₀, α i = β i) →
      α i₀ = true → β i₀ = false →
      1 ≤ (∑ i : Fin r, if α i then x i.1 else 0) -
        (∑ i : Fin r, if β i then x i.1 else 0) := by
    intro α β hagree hα hβ
    have hpoint : ∀ i : Fin r,
        (if i = i₀ then x i₀.1 else 0) - (if i₀ < i then x i.1 else 0) ≤
          (if α i then x i.1 else 0) - (if β i then x i.1 else 0) := fun i ↦ by
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · have hne0 : i ≠ i₀ := hlt.ne
        have hnotgt : ¬ (i₀ < i) := hlt.not_gt
        simp [hne0, hnotgt, hagree i hlt]
      · simp [hα, hβ]
      · have hne0 : i ≠ i₀ := hgt.ne'
        have hpos_i := hx_pos i.1
        simp only [hne0, ↓reduceIte, hgt, zero_sub]
        cases α i with
        | false =>
          cases β i with
          | false => simp [hpos_i.le]
          | true => simp
        | true =>
          cases β i with
          | false =>
            simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
            linarith
          | true => simp [hpos_i.le]
    have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpoint i
    have hLHS : (∑ i : Fin r,
        ((if i = i₀ then x i₀.1 else 0) - (if i₀ < i then x i.1 else 0))) =
        x i₀.1 - ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i₀ < i), x i.1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i₀, ← Finset.sum_filter]
      simp
    have htail_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i₀ < i), x i.1) =
        ∑ n ∈ Finset.Ioo i₀.1 r, x n := by
      refine Finset.sum_nbij Fin.val (fun i hi ↦ ?_) (fun i _ j _ hij ↦ Fin.ext hij)
        (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
      · obtain ⟨hn1, hn2⟩ := Finset.mem_Ioo.mp hn
        exact ⟨⟨n, hn2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn1⟩, rfl⟩
    rw [hLHS, htail_sum, Finset.sum_sub_distrib] at hsum_ge
    linarith [hqc i₀.1 i₀.2]
  cases h1 : η₁ i₀ with
  | false =>
    cases h2 : η₂ i₀ with
    | false => exact False.elim (hi₀_ne (h1.trans h2.symm))
    | true =>
      have hle := hdir η₂ η₁ (fun i hi ↦ (hi₀_eq i hi).symm) h2 h1
      exact hle.trans ((neg_sub _ _).symm.trans_le (neg_le_abs _))
  | true =>
    cases h2 : η₂ i₀ with
    | false => exact (hdir η₁ η₂ hi₀_eq h1 h2).trans (le_abs_self _)
    | true => exact False.elim (hi₀_ne (h1.trans h2.symm))

private lemma cardinalFun_prependFin_dyadicSeq_le_two {r : ℕ} {x : ℕ → ℝ}
    (hx_pos : ∀ n, 0 < x n) (hqc : ∀ n < r, 1 + (∑ i ∈ Finset.Ioo n r, x i) ≤ x n) (u : ℝ) :
    cardinalFun (prependFin (fun i : Fin r ↦ x i.1) dyadicSeq) u ≤ 2 := by
  classical
  let v : Fin r → ℝ := fun i ↦ x i.1
  let s : (Fin r → Bool) → ℝ := fun η ↦ ∑ i : Fin r, if η i then v i else 0
  have hv_ne : ∀ i : Fin r, v i ≠ 0 := fun i ↦ (hx_pos i.1).ne'
  have hsep : ∀ η₁ η₂ : Fin r → Bool, η₁ ≠ η₂ → 1 ≤ |s η₁ - s η₂| :=
    fun _ _ hne ↦ one_le_abs_sub_of_quickly_convergent hx_pos hqc hne
  rw [cardinalFun_prependFin hv_ne summable_dyadicSeq u]
  by_cases hex : ∃ η₀ : Fin r → Bool, u - s η₀ ∈ Set.Ioo 0 1
  · obtain ⟨η₀, hη₀⟩ := hex
    rw [Finset.sum_eq_single η₀]
    · rcases cardinalFun_dyadicSeq_mem_zero_one_two (u - s η₀) with h | h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h]
    · intro η _ hne
      refine cardinalFun_eq_zero_of_notMem fun hmem ↦ ?_
      rw [achievementSet_dyadicSeq] at hmem
      have h1 := hsep η η₀ hne
      have hlt : |s η - s η₀| < 1 := abs_lt.mpr ⟨by linarith [hη₀.1, hη₀.2, hmem.1, hmem.2],
        by linarith [hη₀.1, hη₀.2, hmem.1, hmem.2]⟩
      linarith
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ η₀))
  · push Not at hex
    have hterm : ∀ η : Fin r → Bool,
        cardinalFun dyadicSeq (u - s η) ≤
          (if s η = u then (1 : Cardinal) else 0) +
            (if s η = u - 1 then (1 : Cardinal) else 0) := fun η ↦ by
      by_cases hmem : u - s η ∈ achievementSet dyadicSeq
      · rw [achievementSet_dyadicSeq] at hmem
        rcases eq_or_lt_of_le hmem.1 with h0 | hgt0
        · have hsu : s η = u := by linarith
          rw [← h0, cardinalFun_dyadicSeq_zero]
          simp only [hsu, ↓reduceIte]
          exact le_self_add
        · rcases eq_or_lt_of_le hmem.2 with h1 | hlt1
          · have hsu1 : s η = u - 1 := by linarith
            rw [h1, cardinalFun_dyadicSeq_one]
            simp only [hsu1, ↓reduceIte]
            exact le_add_self
          · exact False.elim (hex η ⟨hgt0, hlt1⟩)
      · rw [cardinalFun_eq_zero_of_notMem hmem]
        exact zero_le
    have hcard_le_one : ∀ w : ℝ,
        (∑ η : Fin r → Bool, if s η = w then (1 : Cardinal) else 0) ≤ 1 := fun w ↦ by
      rw [Finset.sum_boole]
      have hle1 : (Finset.univ.filter (fun η : Fin r → Bool ↦ s η = w)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        by_contra hab
        have h1 := hsep a b hab
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, sub_self, abs_zero] at h1
        linarith
      exact_mod_cast hle1
    calc
      (∑ η : Fin r → Bool, cardinalFun dyadicSeq (u - s η))
        ≤ ∑ η : Fin r → Bool,
            ((if s η = u then (1 : Cardinal) else 0) +
              (if s η = u - 1 then (1 : Cardinal) else 0)) :=
          Finset.sum_le_sum fun η _ ↦ hterm η
      _ = (∑ η : Fin r → Bool, if s η = u then (1 : Cardinal) else 0) +
            (∑ η : Fin r → Bool, if s η = u - 1 then (1 : Cardinal) else 0) :=
          Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (hcard_le_one u) (hcard_le_one (u - 1))
      _ = 2 := by norm_num

/-- If `x` is positive, nonincreasing, and summable, `tailSeq (r + 1) x = dyadicSeq`, and every
prefix term with `n < r` satisfies `1 + ∑ i ∈ Finset.Ioo n r, x i ≤ x n`, then
`cardinalFun x t ≤ 4` for all `t : ℝ`. -/
theorem cardinalFun_le_four_of_quickly_convergent_prefix {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    (r : ℕ) (hgeom : tailSeq (r + 1) x = dyadicSeq)
    (hqc : ∀ n < r, 1 + (∑ i ∈ Finset.Ioo n r, x i) ≤ x n) (t : ℝ) :
    cardinalFun x t ≤ 4 := by
  let v : Fin r → ℝ := fun i ↦ x i.1
  let z : ℕ → ℝ := consSeq (x r) (prependFin v dyadicSeq)
  have hz_ne : ∀ n, z n ≠ 0 := by
    intro n
    cases n with
    | zero =>
      dsimp only [z]
      rw [consSeq_zero]
      exact hx.ne_zero r
    | succ m =>
      by_cases hm : m < r
      · simp only [z, consSeq_succ, prependFin_lt v dyadicSeq hm]
        exact hx.ne_zero m
      · simp only [z, consSeq_succ, prependFin_ge v dyadicSeq (not_lt.mp hm)]
        exact dyadicSeq_ne_zero (m - r)
  let toIdx : ℕ → ℕ
    | 0 => r
    | m + 1 => if m < r then m else m + 1
  let fromIdx : ℕ → ℕ := fun n ↦ if n < r then n + 1 else if n = r then 0 else n
  have hleft : ∀ k, fromIdx (toIdx k) = k := by
    intro k
    cases k with
    | zero => simp [toIdx, fromIdx]
    | succ m =>
      by_cases hm : m < r
      · simp [toIdx, fromIdx, hm]
      · have hnotlt : ¬ (m + 1 < r) := by omega
        have hner : m + 1 ≠ r := by omega
        simp [toIdx, fromIdx, hm, hnotlt, hner]
  have hright : ∀ n, toIdx (fromIdx n) = n := by
    intro n
    by_cases hlt : n < r
    · simp [fromIdx, toIdx, hlt]
    · by_cases heq : n = r
      · simp [fromIdx, toIdx, heq]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hmlt : ¬ (m < r) := by omega
        simp [fromIdx, toIdx, hlt, heq, hmlt]
  let e : {n : ℕ // z n ≠ 0} ≃ {n : ℕ // x n ≠ 0} :=
    { toFun := fun ⟨k, _⟩ ↦ ⟨toIdx k, hx.ne_zero (toIdx k)⟩
      invFun := fun ⟨n, _⟩ ↦ ⟨fromIdx n, hz_ne (fromIdx n)⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (hleft k)
      right_inv := fun ⟨n, _⟩ ↦ Subtype.ext (hright n) }
  have he_val : ∀ i : {n : ℕ // z n ≠ 0}, z i.1 = x (e i).1 := by
    rintro ⟨k, _⟩
    change z k = x (toIdx k)
    cases k with
    | zero =>
      dsimp only [z, toIdx]
      exact consSeq_zero (x r) _
    | succ m =>
      by_cases hm : m < r
      · simp [z, toIdx, hm, v]
      · have hm_ge : r ≤ m := not_lt.mp hm
        dsimp only [z, toIdx]
        rw [consSeq_succ, prependFin_ge v dyadicSeq hm_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        have htail_m := congrFun hgeom (m - r)
        rw [tailSeq_apply, show m - r + (r + 1) = m + 1 by omega] at htail_m
        exact htail_m.symm
  rw [← cardinalFun_rearrange e he_val t,
    cardinalFun_consSeq (hx.ne_zero r) (summable_prependFin v summable_dyadicSeq) t]
  calc
    cardinalFun (prependFin v dyadicSeq) t + cardinalFun (prependFin v dyadicSeq) (t - x r)
      ≤ 2 + 2 := add_le_add (cardinalFun_prependFin_dyadicSeq_le_two hx.pos hqc t)
        (cardinalFun_prependFin_dyadicSeq_le_two hx.pos hqc (t - x r))
    _ = 4 := by norm_num

/-- Every element of `cardinalRange x` is at most `4` when `x` is interval-filling and satisfies
`tailSeq (r + 1) x = dyadicSeq` and `∀ n < r, 1 + ∑ i ∈ Finset.Ioo n r, x i ≤ x n`. -/
theorem cardinalRange_le_four_of_quickly_convergent_prefix {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    (r : ℕ) (hgeom : tailSeq (r + 1) x = dyadicSeq)
    (hqc : ∀ n < r, 1 + (∑ i ∈ Finset.Ioo n r, x i) ≤ x n) :
    ∀ c ∈ cardinalRange x, c ≤ 4 := by
  intro c hc
  obtain ⟨t, -, rfl⟩ := mem_cardinalRange_iff.mp hc
  exact cardinalFun_le_four_of_quickly_convergent_prefix (isIntervalFilling_iff.mp hx).1 r
    hgeom hqc t

/-! ### Sweep-line machinery for `niemaczworkitosiedem` -/

private noncomputable def prefixSubsum {k : ℕ} (v : Fin k → ℝ) (η : Fin k → Bool) : ℝ :=
  ∑ i : Fin k, if η i then v i else 0

private noncomputable def critFinset {k : ℕ} (v : Fin k → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (prefixSubsum v) ∪
    Finset.univ.image (fun η ↦ prefixSubsum v η + 1)

private lemma two_le_card_critFinset {k : ℕ} (v : Fin k → ℝ) :
    2 ≤ (critFinset v).card := by
  classical
  dsimp only [critFinset]
  have h0 : (0 : ℝ) ∈ Finset.univ.image (prefixSubsum v) ∪
      Finset.univ.image (fun η ↦ prefixSubsum v η + 1) := by
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩)
    simp [prefixSubsum]
  have h1 : (1 : ℝ) ∈ Finset.univ.image (prefixSubsum v) ∪
      Finset.univ.image (fun η ↦ prefixSubsum v η + 1) := by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩)
    simp [prefixSubsum]
  exact Finset.one_lt_card.mpr ⟨0, h0, 1, h1, zero_ne_one⟩

private noncomputable def activeFinset {k : ℕ} (v : Fin k → ℝ) (a b : ℝ) :
    Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter fun η ↦ prefixSubsum v η ≤ a ∧ b ≤ prefixSubsum v η + 1

private noncomputable def dyadicMult {k : ℕ} (v : Fin k → ℝ) (a b r : ℝ) : ℕ := by
  classical
  exact ((activeFinset v a b).filter fun η ↦ isDyadicReal (prefixSubsum v η - r)).card

private noncomputable def stayFinset {k : ℕ} (v : Fin k → ℝ) (p : ℝ) : Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter fun η ↦ prefixSubsum v η < p ∧ p < prefixSubsum v η + 1

private noncomputable def leaveFinset {k : ℕ} (v : Fin k → ℝ) (p : ℝ) :
    Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter fun η ↦ prefixSubsum v η + 1 = p

private noncomputable def enterFinset {k : ℕ} (v : Fin k → ℝ) (p : ℝ) :
    Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter fun η ↦ prefixSubsum v η = p

private noncomputable def stayDFinset {k : ℕ} (v : Fin k → ℝ) (p : ℝ) :
    Finset (Fin k → Bool) := by
  classical
  exact (stayFinset v p).filter fun η ↦ isDyadicReal (prefixSubsum v η - p)

private lemma dyadicMult_le_card_active {k : ℕ} (v : Fin k → ℝ) (a b r : ℝ) :
    dyadicMult v a b r ≤ (activeFinset v a b).card := by
  classical
  dsimp only [dyadicMult]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma stayDFinset_subset {k : ℕ} (v : Fin k → ℝ) (p : ℝ) :
    stayDFinset v p ⊆ stayFinset v p := by
  classical
  dsimp only [stayDFinset]
  exact Finset.filter_subset _ _

private lemma cardinalFun_prependFin_on_crit_Ioo {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, 0 < v i)
    {a b : ℝ} (hno_crit : ∀ x ∈ critFinset v, ¬ (a < x ∧ x < b))
    {u : ℝ} (hu : u ∈ Set.Ioo a b) :
    cardinalFun (prependFin v dyadicSeq) u =
      (((activeFinset v a b).card + dyadicMult v a b u : ℕ) : Cardinal) := by
  classical
  have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ (hv i).ne'
  have hS_crit : ∀ η : Fin k → Bool, prefixSubsum v η ∈ critFinset v := fun η ↦ by
    dsimp only [critFinset]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ η))
  have hS1_crit : ∀ η : Fin k → Bool, prefixSubsum v η + 1 ∈ critFinset v := fun η ↦ by
    dsimp only [critFinset]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ η))
  have hmem_iff : ∀ η : Fin k → Bool,
      η ∈ activeFinset v a b ↔ u - prefixSubsum v η ∈ Set.Ioo 0 1 := by
    intro η
    simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo]
    constructor
    · rintro ⟨hle1, hle2⟩
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rintro ⟨hgt0, hlt1⟩
      refine ⟨?_, ?_⟩
      · by_contra hgt
        exact hno_crit _ (hS_crit η) ⟨lt_of_not_ge hgt, by linarith [hu.2]⟩
      · by_contra hlt
        exact hno_crit _ (hS1_crit η) ⟨by linarith [hu.1], lt_of_not_ge hlt⟩
  have hout : ∀ η : Fin k → Bool, η ∉ activeFinset v a b →
      cardinalFun dyadicSeq (u - prefixSubsum v η) = 0 := by
    intro η hnot
    refine cardinalFun_eq_zero_of_notMem fun hmem ↦ hnot ((hmem_iff η).mpr ?_)
    rw [achievementSet_dyadicSeq] at hmem
    have hne0 : u - prefixSubsum v η ≠ 0 := fun h0 ↦
      hno_crit _ (hS_crit η) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hne1 : u - prefixSubsum v η ≠ 1 := fun h1 ↦
      hno_crit _ (hS1_crit η) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨lt_of_le_of_ne hmem.1 hne0.symm, lt_of_le_of_ne hmem.2 hne1⟩
  rw [cardinalFun_prependFin hv_ne summable_dyadicSeq u]
  change (∑ η : Fin k → Bool, cardinalFun dyadicSeq (u - prefixSubsum v η)) = _
  rw [← Finset.sum_subset (Finset.subset_univ (activeFinset v a b)) (fun η _ hnot ↦ hout η hnot)]
  have hin : ∀ η ∈ activeFinset v a b,
      cardinalFun dyadicSeq (u - prefixSubsum v η) =
        (1 : Cardinal) + if isDyadicReal (prefixSubsum v η - u) then 1 else 0 := by
    intro η hη
    have hIoo := (hmem_iff η).mp hη
    by_cases hd : isDyadicReal (prefixSubsum v η - u)
    · have hd' : isDyadicReal (u - prefixSubsum v η) := by simpa using isDyadicReal_neg hd
      rw [cardinalFun_dyadicSeq_of_dyadic hIoo hd']
      simp only [hd, ↓reduceIte]
      norm_num
    · have hd' : ¬ isDyadicReal (u - prefixSubsum v η) := fun h ↦
        hd (by simpa using isDyadicReal_neg h)
      rw [cardinalFun_dyadicSeq_of_not_dyadic hIoo hd']
      simp only [hd, ↓reduceIte, add_zero]
  dsimp only [dyadicMult]
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_const, nsmul_one,
    Finset.sum_boole, Nat.cast_add]

private lemma card_active_mem_range {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, 0 < v i)
    {a b : ℝ} (hab : a < b) (hno_crit : ∀ x ∈ critFinset v, ¬ (a < x ∧ x < b))
    (hpos : 1 ≤ (activeFinset v a b).card) :
    ((activeFinset v a b).card : Cardinal) ∈ cardinalRange (prependFin v dyadicSeq) := by
  classical
  let bad : Set ℝ := ⋃ η : Fin k → Bool, {u : ℝ | isDyadicReal (prefixSubsum v η - u)}
  have hbad_cnt : bad.Countable := by
    refine Set.countable_iUnion fun η ↦ ?_
    refine (countable_isDyadicReal.image (fun t ↦ prefixSubsum v η - t)).mono ?_
    intro u hu
    exact ⟨prefixSubsum v η - u, hu, sub_sub_cancel _ u⟩
  have hex_u : ∃ u₀ ∈ Set.Ioo a b, u₀ ∉ bad := by
    by_contra hall
    push Not at hall
    have hcnt : (Set.Ioo a b).Countable := hbad_cnt.mono hall
    have hle : #(Set.Ioo a b) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hcnt
    rw [Cardinal.mk_Ioo_real hab] at hle
    exact hle.not_gt Cardinal.aleph0_lt_continuum
  obtain ⟨u₀, hu₀, hnot_bad⟩ := hex_u
  have hmult0 : dyadicMult v a b u₀ = 0 := by
    dsimp only [dyadicMult]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun η _ hd ↦ hnot_bad ?_)
    exact Set.mem_iUnion.mpr ⟨η, hd⟩
  have hval :
      cardinalFun (prependFin v dyadicSeq) u₀ = ((activeFinset v a b).card : Cardinal) := by
    rw [cardinalFun_prependFin_on_crit_Ioo hv hno_crit hu₀, hmult0, add_zero]
  exact hval ▸ cardinalFun_mem_cardinalRange_of_ne_zero (by
    rw [hval]
    exact_mod_cast (by omega : (activeFinset v a b).card ≠ 0))

private lemma card_active_add_mult_mem_range {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, 0 < v i)
    {a b : ℝ} (hab : a < b) (hno_crit : ∀ x ∈ critFinset v, ¬ (a < x ∧ x < b))
    (hpos : 1 ≤ (activeFinset v a b).card) (r : ℝ) :
    (((activeFinset v a b).card + dyadicMult v a b r : ℕ) : Cardinal) ∈
      cardinalRange (prependFin v dyadicSeq) := by
  classical
  obtain ⟨d, hdIoo, hdd⟩ := dense_iff_inter_open.mp dense_isDyadicReal
    (Set.Ioo (a - r) (b - r)) isOpen_Ioo ⟨(a + b) / 2 - r, by linarith, by linarith⟩
  let u := d + r
  have hu : u ∈ Set.Ioo a b :=
    ⟨by dsimp [u]; linarith [hdIoo.1], by dsimp [u]; linarith [hdIoo.2]⟩
  have hmult_eq : dyadicMult v a b u = dyadicMult v a b r := by
    dsimp only [dyadicMult]
    congr 1
    refine Finset.filter_congr fun η _ ↦ ?_
    have heq : prefixSubsum v η - u = (prefixSubsum v η - r) - d := by dsimp [u]; ring
    rw [heq]
    exact isDyadicReal_sub_iff_left hdd
  have hval : cardinalFun (prependFin v dyadicSeq) u =
      (((activeFinset v a b).card + dyadicMult v a b r : ℕ) : Cardinal) := by
    rw [cardinalFun_prependFin_on_crit_Ioo hv hno_crit hu, hmult_eq]
  exact hval ▸ cardinalFun_mem_cardinalRange_of_ne_zero (by
    rw [hval]
    exact_mod_cast (by omega : (activeFinset v a b).card + dyadicMult v a b r ≠ 0))

private lemma interior_crit_decomposition {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, 0 < v i)
    {a p b : ℝ} (hap : a < p) (hpb : p < b)
    (hno_left : ∀ x ∈ critFinset v, ¬ (a < x ∧ x < p))
    (hno_right : ∀ x ∈ critFinset v, ¬ (p < x ∧ x < b)) :
    (activeFinset v a p).card = (stayFinset v p).card + (leaveFinset v p).card ∧
      activeFinset v p b = stayFinset v p ∪ enterFinset v p ∧
      (activeFinset v p b).card = (stayFinset v p).card + (enterFinset v p).card ∧
      dyadicMult v a p p = (stayDFinset v p).card + (leaveFinset v p).card ∧
      dyadicMult v p b p = (stayDFinset v p).card + (enterFinset v p).card ∧
      cardinalFun (prependFin v dyadicSeq) p =
        (((leaveFinset v p).card + (enterFinset v p).card +
          (stayFinset v p).card + (stayDFinset v p).card : ℕ) : Cardinal) := by
  classical
  have hdisj_sl : Disjoint (stayFinset v p) (leaveFinset v p) :=
    Finset.disjoint_left.mpr fun η h1 h2 ↦ by
      dsimp only [stayFinset, leaveFinset] at h1 h2
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2]
  have hdisj_se : Disjoint (stayFinset v p) (enterFinset v p) :=
    Finset.disjoint_left.mpr fun η h1 h2 ↦ by
      dsimp only [stayFinset, enterFinset] at h1 h2
      linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2]
  have hact_left : activeFinset v a p = stayFinset v p ∪ leaveFinset v p := by
    ext η
    simp only [activeFinset, stayFinset, leaveFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hS_in : prefixSubsum v η ∈ critFinset v := by
      dsimp only [critFinset]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ η))
    constructor
    · rintro ⟨hle1, hle2⟩
      rcases eq_or_lt_of_le hle2 with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl ⟨lt_of_le_of_lt hle1 hap, hlt⟩
    · rintro (⟨hlt1, hlt2⟩ | heq)
      · refine ⟨by_contra fun hgt ↦ hno_left _ hS_in ⟨lt_of_not_ge hgt, hlt1⟩, hlt2.le⟩
      · refine ⟨by_contra fun hgt ↦ hno_left _ hS_in ⟨lt_of_not_ge hgt, by linarith⟩, by linarith⟩
  have hact_right : activeFinset v p b = stayFinset v p ∪ enterFinset v p := by
    ext η
    simp only [activeFinset, stayFinset, enterFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hS1_in : prefixSubsum v η + 1 ∈ critFinset v := by
      dsimp only [critFinset]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ η))
    constructor
    · rintro ⟨hle1, hle2⟩
      rcases eq_or_lt_of_le hle1 with heq | hlt
      · exact Or.inr heq
      · exact Or.inl ⟨hlt, lt_of_lt_of_le hpb hle2⟩
    · rintro (⟨hlt1, hlt2⟩ | heq)
      · refine ⟨hlt1.le, by_contra fun hlt ↦ hno_right _ hS1_in ⟨hlt2, lt_of_not_ge hlt⟩⟩
      · refine ⟨heq.le, by_contra fun hlt ↦ hno_right _ hS1_in ⟨by linarith, lt_of_not_ge hlt⟩⟩
  have hmult_left : dyadicMult v a p p = (stayDFinset v p).card + (leaveFinset v p).card := by
    dsimp only [dyadicMult, stayDFinset]
    rw [hact_left, Finset.filter_union]
    have hleaveD : (leaveFinset v p).filter (fun η ↦ isDyadicReal (prefixSubsum v η - p)) =
        leaveFinset v p := by
      refine Finset.filter_eq_self.mpr fun η hη ↦ ?_
      dsimp only [leaveFinset] at hη
      have heq := (Finset.mem_filter.mp hη).2
      rw [show prefixSubsum v η - p = -1 by linarith]
      exact isDyadicReal_neg isDyadicReal_one
    rw [hleaveD]
    exact Finset.card_union_of_disjoint
      (Disjoint.mono_left (Finset.filter_subset _ _) hdisj_sl)
  have hmult_right : dyadicMult v p b p = (stayDFinset v p).card + (enterFinset v p).card := by
    dsimp only [dyadicMult, stayDFinset]
    rw [hact_right, Finset.filter_union]
    have henterD : (enterFinset v p).filter (fun η ↦ isDyadicReal (prefixSubsum v η - p)) =
        enterFinset v p := by
      refine Finset.filter_eq_self.mpr fun η hη ↦ ?_
      dsimp only [enterFinset] at hη
      have heq := (Finset.mem_filter.mp hη).2
      rw [show prefixSubsum v η - p = 0 by linarith]
      exact isDyadicReal_zero
    rw [henterD]
    exact Finset.card_union_of_disjoint
      (Disjoint.mono_left (Finset.filter_subset _ _) hdisj_se)
  have hcf_p : cardinalFun (prependFin v dyadicSeq) p =
      (((leaveFinset v p).card + (enterFinset v p).card +
        (stayFinset v p).card + (stayDFinset v p).card : ℕ) : Cardinal) := by
    rw [cardinalFun_prependFin (fun i ↦ (hv i).ne') summable_dyadicSeq p]
    change (∑ η : Fin k → Bool, cardinalFun dyadicSeq (p - prefixSubsum v η)) = _
    have hterm : ∀ η : Fin k → Bool,
        cardinalFun dyadicSeq (p - prefixSubsum v η) =
          (if η ∈ leaveFinset v p then (1 : Cardinal) else 0) +
          (if η ∈ enterFinset v p then (1 : Cardinal) else 0) +
          (if η ∈ stayFinset v p then (1 : Cardinal) else 0) +
          (if η ∈ stayDFinset v p then (1 : Cardinal) else 0) := by
      intro η
      by_cases hl : η ∈ leaveFinset v p
      · have heq : prefixSubsum v η + 1 = p := by
          dsimp only [leaveFinset] at hl
          exact (Finset.mem_filter.mp hl).2
        have hne_e : η ∉ enterFinset v p := fun he ↦ by
          dsimp only [enterFinset] at he
          linarith [(Finset.mem_filter.mp he).2]
        have hne_s : η ∉ stayFinset v p := Finset.disjoint_right.mp hdisj_sl hl
        have hne_sd : η ∉ stayDFinset v p := fun hsd ↦ hne_s (stayDFinset_subset v p hsd)
        rw [show p - prefixSubsum v η = 1 by linarith, cardinalFun_dyadicSeq_one]
        simp only [hl, hne_e, hne_s, hne_sd, ↓reduceIte]
        norm_num
      · by_cases he : η ∈ enterFinset v p
        · have heq : prefixSubsum v η = p := by
            dsimp only [enterFinset] at he
            exact (Finset.mem_filter.mp he).2
          have hne_s : η ∉ stayFinset v p := Finset.disjoint_right.mp hdisj_se he
          have hne_sd : η ∉ stayDFinset v p := fun hsd ↦ hne_s (stayDFinset_subset v p hsd)
          rw [show p - prefixSubsum v η = 0 by linarith, cardinalFun_dyadicSeq_zero]
          simp only [hl, he, hne_s, hne_sd, ↓reduceIte]
          norm_num
        · by_cases hs : η ∈ stayFinset v p
          · have hs_pair : prefixSubsum v η < p ∧ p < prefixSubsum v η + 1 := by
              dsimp only [stayFinset] at hs
              exact (Finset.mem_filter.mp hs).2
            have hIoo : p - prefixSubsum v η ∈ Set.Ioo 0 1 :=
              ⟨by linarith [hs_pair.1], by linarith [hs_pair.2]⟩
            by_cases hsd : η ∈ stayDFinset v p
            · have hd_sub : isDyadicReal (p - prefixSubsum v η) := by
                dsimp only [stayDFinset] at hsd
                simpa using isDyadicReal_neg (Finset.mem_filter.mp hsd).2
              rw [cardinalFun_dyadicSeq_of_dyadic hIoo hd_sub]
              simp only [hl, he, hs, hsd, ↓reduceIte]
              norm_num
            · have hnd_sub : ¬ isDyadicReal (p - prefixSubsum v η) := fun hd ↦ hsd <| by
                dsimp only [stayDFinset]
                exact Finset.mem_filter.mpr ⟨hs, by simpa using isDyadicReal_neg hd⟩
              rw [cardinalFun_dyadicSeq_of_not_dyadic hIoo hnd_sub]
              simp only [hl, he, hs, hsd, ↓reduceIte]
              norm_num
          · have hne_sd : η ∉ stayDFinset v p := fun hsd ↦ hs (stayDFinset_subset v p hsd)
            have hnot_mem : p - prefixSubsum v η ∉ achievementSet dyadicSeq := by
              rw [achievementSet_dyadicSeq]
              rintro ⟨h0, h1⟩
              have hne1 : prefixSubsum v η + 1 ≠ p := fun h ↦ hl <| by
                dsimp only [leaveFinset]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ η, h⟩
              have hne0 : prefixSubsum v η ≠ p := fun h ↦ he <| by
                dsimp only [enterFinset]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ η, h⟩
              have hp1 : prefixSubsum v η < p := lt_of_le_of_ne (by linarith) hne0
              have hp2 : p < prefixSubsum v η + 1 := lt_of_le_of_ne (by linarith) hne1.symm
              exact hs <| by
                dsimp only [stayFinset]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ η, hp1, hp2⟩
            rw [cardinalFun_eq_zero_of_notMem hnot_mem]
            simp only [hl, he, hs, hne_sd, ↓reduceIte]
            norm_num
    rw [Finset.sum_congr rfl fun η _ ↦ hterm η]
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Nat.cast_add]
  exact ⟨hact_left ▸ Finset.card_union_of_disjoint hdisj_sl, hact_right,
    hact_right ▸ Finset.card_union_of_disjoint hdisj_se, hmult_left, hmult_right, hcf_p⟩

/-- If `M ∈ I1Class` is bounded, `4 ∉ M`, and `M` contains a cardinal `≥ 5`, then `M` contains a
cardinal `≥ 7`. -/
theorem exists_ge_seven_of_mem_I1Class_of_four_notMem {M : Set Cardinal} (hM : M ∈ I1Class)
    (hB : IsBoundedRange M) (h4 : (4 : Cardinal) ∉ M) (h5 : ∃ c ∈ M, (5 : Cardinal) ≤ c) :
    ∃ c ∈ M, (7 : Cardinal) ≤ c := by
  classical
  obtain ⟨y, k, hyIF, hyM, htail, -⟩ := exists_min_dyadic_tail_of_mem_I1Class hM hB
  have hy : IsPositiveAntitone y := (isIntervalFilling_iff.mp hyIF).1
  let v : Fin k → ℝ := fun i ↦ y i.1
  have hv_pos : ∀ i : Fin k, 0 < v i := fun i ↦ hy.pos i.1
  have hy_eq : y = prependFin v dyadicSeq := by
    ext n
    by_cases hn : n < k
    · simp [prependFin_lt, hn, v]
    · rw [prependFin_ge v dyadicSeq (not_lt.mp hn), ← htail, tailSeq_apply,
        Nat.sub_add_cancel (not_lt.mp hn)]
  let T : ℝ := (∑ i : Fin k, v i) + 1
  have htsum : ∑' n, y n = T := by
    rw [hy_eq, tsum_prependFin v summable_dyadicSeq, tsum_dyadicSeq]
  have hAy : achievementSet y = Set.Icc 0 T := by
    rw [hyIF.achievementSet_eq, htsum]
  let C : Finset ℝ := critFinset v
  have hcard2 : 2 ≤ C.card := two_le_card_critFinset v
  let m : ℕ := C.card - 1
  have hm_pos : 0 < m := by omega
  have hC_card : C.card = m + 1 := by omega
  let c : Fin (m + 1) ↪o ℝ := C.orderEmbOfFin hC_card
  have hc_mem : ∀ j : Fin (m + 1), c j ∈ C := Finset.orderEmbOfFin_mem C hC_card
  have hc_surj : ∀ {x : ℝ}, x ∈ C → ∃ j : Fin (m + 1), c j = x := by
    intro x hx
    have hmem : x ∈ (C : Set ℝ) := Finset.mem_coe.mpr hx
    rw [← Finset.range_orderEmbOfFin C hC_card] at hmem
    exact hmem
  have hC_bounds : ∀ x ∈ C, 0 ≤ x ∧ x ≤ T := by
    intro x hx
    dsimp only [C, critFinset] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨η, -, rfl⟩ := Finset.mem_image.mp h1
      have h0 : 0 ≤ prefixSubsum v η :=
        Finset.sum_nonneg fun i _ ↦ by cases η i <;> simp [(hv_pos i).le]
      have hle : prefixSubsum v η ≤ ∑ i : Fin k, v i :=
        Finset.sum_le_sum fun i _ ↦ by cases η i <;> simp [(hv_pos i).le]
      exact ⟨h0, by dsimp [T]; linarith⟩
    · obtain ⟨η, -, rfl⟩ := Finset.mem_image.mp h2
      have h0 : 0 ≤ prefixSubsum v η :=
        Finset.sum_nonneg fun i _ ↦ by cases η i <;> simp [(hv_pos i).le]
      have hle : prefixSubsum v η ≤ ∑ i : Fin k, v i :=
        Finset.sum_le_sum fun i _ ↦ by cases η i <;> simp [(hv_pos i).le]
      exact ⟨by linarith, by dsimp [T]; linarith⟩
  have h0_mem : (0 : ℝ) ∈ C := by
    dsimp only [C, critFinset]
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩)
    simp [prefixSubsum]
  have h1_mem : (1 : ℝ) ∈ C := by
    dsimp only [C, critFinset]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩)
    simp [prefixSubsum]
  have hT_mem : T ∈ C := by
    dsimp only [C, critFinset]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨fun _ ↦ true, Finset.mem_univ _, ?_⟩)
    simp [prefixSubsum, T]
  have hc_zero : c 0 = 0 := by
    have hz := Finset.orderEmbOfFin_zero hC_card (Nat.succ_pos m)
    have h0_eq : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0_eq] at hz
    rw [hz]
    exact le_antisymm (Finset.min'_le C 0 h0_mem)
      (Finset.le_min' C _ _ fun x hx ↦ (hC_bounds x hx).1)
  have hc_last : c (Fin.last m) = T := by
    have hl := Finset.orderEmbOfFin_last hC_card (Nat.succ_pos m)
    have hl_eq : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) (Nat.succ_pos 0)⟩ : Fin (m + 1)) =
        Fin.last m := by ext; simp
    rw [hl_eq] at hl
    rw [hl]
    exact le_antisymm (Finset.max'_le C _ _ fun x hx ↦ (hC_bounds x hx).2)
      (Finset.le_max' C T hT_mem)
  have hc_lt : ∀ j : Fin m, c j.castSucc < c j.succ := fun _ ↦ c.strictMono Fin.castSucc_lt_succ
  have hc_no_crit : ∀ (j : Fin m), ∀ x ∈ C, ¬ (c j.castSucc < x ∧ x < c j.succ) := by
    intro j x hx ⟨h1, h2⟩
    obtain ⟨l, rfl⟩ := hc_surj hx
    have hl1 : j.castSucc < l := c.lt_iff_lt.mp h1
    have hl2 : l < j.succ := c.lt_iff_lt.mp h2
    change j.1 < l.1 at hl1
    change l.1 < j.1 + 1 at hl2
    omega
  let N : Fin m → ℕ := fun j ↦ (activeFinset v (c j.castSucc) (c j.succ)).card
  have hN_pos : ∀ j : Fin m, 1 ≤ N j := by
    intro j
    by_contra h0
    have hN0 : N j = 0 := by omega
    let mid := (c j.castSucc + c j.succ) / 2
    have hmid_Ioo : mid ∈ Set.Ioo (c j.castSucc) (c j.succ) :=
      ⟨by dsimp [mid]; linarith [hc_lt j], by dsimp [mid]; linarith [hc_lt j]⟩
    have hmid_A : mid ∈ achievementSet y := by
      rw [hAy]
      have h0_le : 0 ≤ c j.castSucc := (hC_bounds _ (hc_mem j.castSucc)).1
      have hle_T : c j.succ ≤ T := (hC_bounds _ (hc_mem j.succ)).2
      exact ⟨by linarith [hmid_Ioo.1], by linarith [hmid_Ioo.2]⟩
    have hne0 : cardinalFun y mid ≠ 0 := cardinalFun_ne_zero_iff.mpr hmid_A
    rw [hy_eq, cardinalFun_prependFin_on_crit_Ioo hv_pos (hc_no_crit j) hmid_Ioo] at hne0
    have hm0 : dyadicMult v (c j.castSucc) (c j.succ) mid ≤ N j :=
      dyadicMult_le_card_active v _ _ mid
    have hsum0 : (activeFinset v (c j.castSucc) (c j.succ)).card +
        dyadicMult v (c j.castSucc) (c j.succ) mid = 0 := by
      change N j + _ = 0
      omega
    rw [hsum0] at hne0
    norm_num at hne0
  have hN_mem : ∀ j : Fin m, (N j : Cardinal) ∈ M := fun j ↦ by
    rw [← hyM, hy_eq]
    exact card_active_mem_range hv_pos (hc_lt j) (hc_no_crit j) (hN_pos j)
  have hN_mult_mem : ∀ (j : Fin m) (r : ℝ),
      ((N j + dyadicMult v (c j.castSucc) (c j.succ) r : ℕ) : Cardinal) ∈ M := fun j r ↦ by
    rw [← hyM, hy_eq]
    exact card_active_add_mult_mem_range hv_pos (hc_lt j) (hc_no_crit j) (hN_pos j) r
  have hN_zero : N ⟨0, hm_pos⟩ = 1 := by
    have hc1_le1 : c ⟨1, Nat.succ_lt_succ hm_pos⟩ ≤ 1 := by
      obtain ⟨l, hl⟩ := hc_surj h1_mem
      have hl_ne0 : l ≠ 0 := fun h ↦ by rw [h, hc_zero] at hl; norm_num at hl
      have h1_le_l : (⟨1, Nat.succ_lt_succ hm_pos⟩ : Fin (m + 1)) ≤ l := by
        change 1 ≤ l.1
        have : l.1 ≠ 0 := fun h ↦ hl_ne0 (Fin.ext h)
        omega
      exact (c.monotone h1_le_l).trans_eq hl
    have hact0 : activeFinset v (c (⟨0, hm_pos⟩ : Fin m).castSucc)
        (c (⟨0, hm_pos⟩ : Fin m).succ) = {fun _ ↦ false} := by
      ext η
      simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      have hcs0 : (⟨0, hm_pos⟩ : Fin m).castSucc = 0 := rfl
      have hs0 : (⟨0, hm_pos⟩ : Fin m).succ = ⟨1, Nat.succ_lt_succ hm_pos⟩ := rfl
      rw [hcs0, hc_zero, hs0]
      constructor
      · rintro ⟨hle0, -⟩
        ext i
        by_contra htrue
        have hbi : η i = true := Bool.eq_true_of_not_eq_false htrue
        have hvi_le : v i ≤ prefixSubsum v η := by
          rw [prefixSubsum]
          have hle := Finset.single_le_sum (f := fun j : Fin k ↦ if η j then v j else 0)
            (fun j _ ↦ by cases η j <;> simp [(hv_pos j).le]) (Finset.mem_univ i)
          simpa [hbi] using hle
        linarith [hv_pos i]
      · rintro rfl
        simp [prefixSubsum, hc1_le1]
    change (activeFinset v _ _).card = 1
    rw [hact0, Finset.card_singleton]
  have hex3 : ∃ i : ℕ, ∃ hi : i < m, 3 ≤ N ⟨i, hi⟩ := by
    by_contra hall
    push Not at hall
    have hall_le2 : ∀ j : Fin m, N j ≤ 2 := fun j ↦ by
      have hj := hall j.1 j.2
      rw [Fin.eta] at hj
      omega
    have hcf_le4 : ∀ u : ℝ, cardinalFun y u ≤ 4 := by
      intro u
      by_cases huA : u ∈ achievementSet y
      · rw [hAy] at huA
        rcases eq_or_lt_of_le huA.1 with rfl | hu_pos
        · rw [cardinalFun_zero_eq_one hy.nonneg hy.summable]; norm_num
        rcases eq_or_lt_of_le huA.2 with rfl | hu_ltT
        · rw [← htsum, cardinalFun_tsum_eq_one hy.nonneg hy.summable]; norm_num
        by_cases huC : u ∈ C
        · obtain ⟨l, rfl⟩ := hc_surj huC
          have hl_gt0 : 1 ≤ l.1 := by
            by_contra h0
            have hl0 : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
            rw [hl0, hc_zero] at hu_pos
            linarith
          have hl_ltm : l.1 < m := by
            by_contra hge
            have hllast : l = Fin.last m := Fin.ext (by have := l.2; simp [Fin.last]; omega)
            rw [hllast, hc_last] at hu_ltT
            linarith
          let jp : Fin m := ⟨l.1 - 1, by omega⟩
          let jc : Fin m := ⟨l.1, hl_ltm⟩
          have hjp_succ : jp.succ = l := Fin.ext (by dsimp [jp]; omega)
          have hjc_cast : jc.castSucc = l := Fin.ext rfl
          have hno_l : ∀ x ∈ C, ¬ (c jp.castSucc < x ∧ x < c l) := by
            rw [← hjp_succ]; exact hc_no_crit jp
          have hno_r : ∀ x ∈ C, ¬ (c l < x ∧ x < c jc.succ) := by
            rw [← hjc_cast]; exact hc_no_crit jc
          have hdec := interior_crit_decomposition hv_pos
            (hjp_succ ▸ hc_lt jp) (hjc_cast ▸ hc_lt jc) hno_l hno_r
          have hNp : N jp = (stayFinset v (c l)).card + (leaveFinset v (c l)).card := by
            change (activeFinset v (c jp.castSucc) (c jp.succ)).card = _
            rw [hjp_succ]; exact hdec.1
          have hNc : N jc = (stayFinset v (c l)).card + (enterFinset v (c l)).card := by
            change (activeFinset v (c jc.castSucc) (c jc.succ)).card = _
            rw [hjc_cast]; exact hdec.2.2.1
          have hsd_le := Finset.card_le_card (stayDFinset_subset v (c l))
          rw [hy_eq, hdec.2.2.2.2.2]
          have hle4_nat : (leaveFinset v (c l)).card + (enterFinset v (c l)).card +
              (stayFinset v (c l)).card + (stayDFinset v (c l)).card ≤ 4 := by
            have := hall_le2 jp
            have := hall_le2 jc
            omega
          exact_mod_cast hle4_nat
        · let L : Finset (Fin (m + 1)) := Finset.univ.filter fun l ↦ c l < u
          have hL_ne : L.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hc_zero.trans_lt hu_pos⟩⟩
          let l₀ := L.max' hL_ne
          have hl₀_lt_u : c l₀ < u := (Finset.mem_filter.mp (Finset.max'_mem L hL_ne)).2
          have hl₀_lt_m : l₀.1 < m := by
            by_contra hge
            have hlast : l₀ = Fin.last m := Fin.ext (by have := l₀.2; simp [Fin.last]; omega)
            rw [hlast, hc_last] at hl₀_lt_u
            linarith
          let j : Fin m := ⟨l₀.1, hl₀_lt_m⟩
          have hj_cast : j.castSucc = l₀ := Fin.ext rfl
          have hu_lt_succ : u < c j.succ := by
            by_contra hle
            rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
            · have hmem : j.succ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              have hle_max : j.succ ≤ l₀ := Finset.le_max' L j.succ hmem
              change l₀.1 + 1 ≤ l₀.1 at hle_max
              omega
            · exact huC (heq ▸ hc_mem j.succ)
          have huIoo : u ∈ Set.Ioo (c j.castSucc) (c j.succ) :=
            ⟨hj_cast.symm ▸ hl₀_lt_u, hu_lt_succ⟩
          rw [hy_eq, cardinalFun_prependFin_on_crit_Ioo hv_pos (hc_no_crit j) huIoo]
          have hfilt_le : dyadicMult v (c j.castSucc) (c j.succ) u ≤ N j :=
            dyadicMult_le_card_active v _ _ u
          have hle4_nat : N j + dyadicMult v (c j.castSucc) (c j.succ) u ≤ 4 := by
            have := hall_le2 j
            omega
          exact_mod_cast hle4_nat
      · rw [cardinalFun_eq_zero_of_notMem huA]
        exact zero_le
    obtain ⟨c_val, hc_mem_M, h5_le⟩ := h5
    rw [← hyM] at hc_mem_M
    obtain ⟨u, -, rfl⟩ := mem_cardinalRange_iff.mp hc_mem_M
    have h54 : (5 : Cardinal) ≤ 4 := h5_le.trans (hcf_le4 u)
    norm_num at h54
  let i := Nat.find hex3
  obtain ⟨him, hi3⟩ := Nat.find_spec hex3
  have hi_ge1 : 1 ≤ i := by
    by_contra hi0
    have hiz : i = 0 := by omega
    have hi_fin : (⟨i, him⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext hiz
    have hi3' : 3 ≤ N ⟨0, hm_pos⟩ := hi_fin ▸ hi3
    omega
  let jp : Fin m := ⟨i - 1, by omega⟩
  let jc : Fin m := ⟨i, him⟩
  let l_idx : Fin (m + 1) := ⟨i, Nat.lt_succ_of_lt him⟩
  let p : ℝ := c l_idx
  have hjp_succ : jp.succ = l_idx := Fin.ext (by dsimp [jp, l_idx]; omega)
  have hjc_cast : jc.castSucc = l_idx := Fin.ext rfl
  have hN_prev_le2 : N jp ≤ 2 := by
    have hnot := Nat.find_min hex3 (by omega : i - 1 < i)
    push Not at hnot
    have hlt3 : N jp < 3 := hnot (by omega)
    omega
  have hN_prev_ge1 : 1 ≤ N jp := hN_pos jp
  have hno_l : ∀ x ∈ C, ¬ (c jp.castSucc < x ∧ x < p) := by
    dsimp [p]; rw [← hjp_succ]; exact hc_no_crit jp
  have hno_r : ∀ x ∈ C, ¬ (p < x ∧ x < c jc.succ) := by
    dsimp [p]; rw [← hjc_cast]; exact hc_no_crit jc
  let stay := stayFinset v p
  let leave := leaveFinset v p
  let enter := enterFinset v p
  let stayD := stayDFinset v p
  have hdec := interior_crit_decomposition hv_pos
    (by dsimp [p]; rw [← hjp_succ]; exact hc_lt jp)
    (by dsimp [p]; rw [← hjc_cast]; exact hc_lt jc) hno_l hno_r
  have hNp_eq : N jp = stay.card + leave.card := by
    change (activeFinset v (c jp.castSucc) (c jp.succ)).card = _
    rw [hjp_succ]; exact hdec.1
  have hAct_c : activeFinset v (c jc.castSucc) (c jc.succ) = stay ∪ enter := by
    rw [hjc_cast]; exact hdec.2.1
  have hNc_eq : N jc = stay.card + enter.card := by
    change (activeFinset v (c jc.castSucc) (c jc.succ)).card = _
    rw [hjc_cast]; exact hdec.2.2.1
  have hmp_eq : dyadicMult v (c jp.castSucc) (c jp.succ) p = stayD.card + leave.card := by
    rw [hjp_succ]; exact hdec.2.2.2.1
  have hmc_eq : dyadicMult v (c jc.castSucc) (c jc.succ) p = stayD.card + enter.card := by
    rw [hjc_cast]; exact hdec.2.2.2.2.1
  have hcf_p_eq : cardinalFun y p =
      ((leave.card + enter.card + stay.card + stayD.card : ℕ) : Cardinal) := by
    rw [hy_eq]; exact hdec.2.2.2.2.2
  have hsd_le : stayD.card ≤ stay.card := Finset.card_le_card (stayDFinset_subset v p)
  have hne4_of_mem : ∀ n : ℕ, (n : Cardinal) ∈ M → n ≠ 4 := by
    intro n hn rfl
    exact h4 hn
  have hNc_ne4 : stay.card + enter.card ≠ 4 :=
    hNc_eq ▸ hne4_of_mem (N jc) (hN_mem jc)
  have hprev_mult_ne4 : (stay.card + leave.card) + (stayD.card + leave.card) ≠ 4 := by
    rw [← hNp_eq, ← hmp_eq]
    exact hne4_of_mem _ (hN_mult_mem jp p)
  have hp_ne4 : leave.card + enter.card + stay.card + stayD.card ≠ 4 := by
    refine hne4_of_mem _ ?_
    rw [← hyM, ← hcf_p_eq]
    refine cardinalFun_mem_cardinalRange_of_ne_zero ?_
    rw [hcf_p_eq]
    exact_mod_cast (by omega : leave.card + enter.card + stay.card + stayD.card ≠ 0)
  have hNc_ne3 : stay.card + enter.card ≠ 3 := by
    intro hse3
    have he_ge1 : 1 ≤ enter.card := by omega
    have hsd_eq : stayD.card = stay.card := by
      refine le_antisymm hsd_le ?_
      by_contra hlt_sd
      have hex_nd : ∃ η₁ ∈ stay, ¬ isDyadicReal (prefixSubsum v η₁ - p) := by
        by_contra hall_d
        push Not at hall_d
        have hsub : stay ⊆ stayD := fun η hη ↦ by
          dsimp only [stayD, stayDFinset]
          exact Finset.mem_filter.mpr ⟨hη, hall_d η hη⟩
        exact hlt_sd (Finset.card_le_card hsub)
      obtain ⟨η₁, hη₁_stay, hnd₁⟩ := hex_nd
      let A₁ := (activeFinset v (c jc.castSucc) (c jc.succ)).filter
        (fun η ↦ isDyadicReal (prefixSubsum v η - p))
      let A₂ := (activeFinset v (c jc.castSucc) (c jc.succ)).filter
        (fun η ↦ isDyadicReal (prefixSubsum v η - prefixSubsum v η₁))
      have hA₁_card : A₁.card = dyadicMult v (c jc.castSucc) (c jc.succ) p := rfl
      have hA₂_card : A₂.card =
          dyadicMult v (c jc.castSucc) (c jc.succ) (prefixSubsum v η₁) := rfl
      have hA₁_ge1 : 1 ≤ A₁.card := by omega
      have hA₂_ge1 : 1 ≤ A₂.card := by
        refine Finset.card_pos.mpr ⟨η₁, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · rw [hAct_c]; exact Finset.mem_union_left _ hη₁_stay
        · rw [sub_self]; exact isDyadicReal_zero
      have hdisj_A : Disjoint A₁ A₂ := by
        refine Finset.disjoint_left.mpr fun η h1 h2 ↦ hnd₁ ?_
        have hd1 := (Finset.mem_filter.mp h1).2
        have hd2 := (Finset.mem_filter.mp h2).2
        have hdiff := isDyadicReal_sub hd1 hd2
        rwa [show (prefixSubsum v η - p) - (prefixSubsum v η - prefixSubsum v η₁) =
          prefixSubsum v η₁ - p by ring] at hdiff
      have hunion_le : A₁.card + A₂.card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hdisj_A]
        exact (Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans
          (by change N jc ≤ 3; omega)
      have h1_or_1 : A₁.card = 1 ∨ A₂.card = 1 := by omega
      rcases h1_or_1 with h1 | h2
      · exact hne4_of_mem _ (hN_mult_mem jc p) (by omega)
      · exact hne4_of_mem _ (hN_mult_mem jc (prefixSubsum v η₁)) (by omega)
    omega
  have h5_le_se : 5 ≤ stay.card + enter.card := by
    have : 3 ≤ stay.card + enter.card := hNc_eq ▸ hi3
    omega
  have hge7_nat : 7 ≤ N jc + dyadicMult v (c jc.castSucc) (c jc.succ) p := by omega
  exact ⟨((N jc + dyadicMult v (c jc.castSucc) (c jc.succ) p : ℕ) : Cardinal),
    hN_mult_mem jc p, by exact_mod_cast hge7_nat⟩

private lemma finset_notMem_I1Class_of_four_notMem {s : Finset ℕ} (hub : ∀ n ∈ s, n ≤ 6)
    (h4 : 4 ∉ s) {w : ℕ} (hw : w ∈ s) (hw5 : 5 ≤ w)
    {M : Set Cardinal} (hM_eq : M = (s : Set ℕ).image Nat.cast) :
    M ∉ I1Class := by
  subst hM_eq
  intro hM
  have hB : IsBoundedRange ((s : Set ℕ).image Nat.cast) := by
    rw [isBoundedRange_iff]
    refine ⟨6, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact_mod_cast hub n hn
  have h4_not : (4 : Cardinal) ∉ ((s : Set ℕ).image Nat.cast : Set Cardinal) := by
    rintro ⟨n, hn, hn4⟩
    have hn_eq : n = 4 := Nat.cast_inj (R := Cardinal).mp hn4
    exact h4 (hn_eq ▸ hn)
  have h5_ex : ∃ c ∈ ((s : Set ℕ).image Nat.cast : Set Cardinal), (5 : Cardinal) ≤ c :=
    ⟨(w : Cardinal), ⟨w, hw, rfl⟩, by exact_mod_cast hw5⟩
  obtain ⟨_, ⟨n, hn, rfl⟩, h7⟩ :=
    exists_ge_seven_of_mem_I1Class_of_four_notMem hM hB h4_not h5_ex
  have h7n : 7 ≤ n := by exact_mod_cast h7
  have hle6 := hub n hn
  omega

/-- `{1, 2, 3, 5}` does not belong to `I1Class`. -/
theorem set_1235_notMem_I1Class : ({1, 2, 3, 5} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_four_notMem (s := {1, 2, 3, 5}) (by decide) (by decide)
    (w := 5) (by decide) (by decide) (by ext c; simp)

/-- `{1, 2, 3, 5, 6}` does not belong to `I1Class`. -/
theorem set_12356_notMem_I1Class : ({1, 2, 3, 5, 6} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_four_notMem (s := {1, 2, 3, 5, 6}) (by decide) (by decide)
    (w := 5) (by decide) (by decide) (by ext c; simp)

/-- `{1, 2, 3, 6}` does not belong to `I1Class`. -/
theorem set_1236_notMem_I1Class : ({1, 2, 3, 6} : Set Cardinal) ∉ I1Class :=
  finset_notMem_I1Class_of_four_notMem (s := {1, 2, 3, 6}) (by decide) (by decide)
    (w := 6) (by decide) (by decide) (by ext c; simp)

end Papers.arxiv_2508_13016
