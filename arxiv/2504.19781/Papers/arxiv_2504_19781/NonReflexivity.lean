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

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2504_19781.BiorthogonalSystem

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Non-Reflexivity of the Waterman–Shiba Space `ΛBV^{(p)}` (Theorem 2.1)

This module proves the main theorem of Mortazavi-Samarin and Rostami (`arXiv:2504.19781`,
Theorem 2.1): for every Waterman sequence `Λ` and every `1 < p`, the Banach space
`WatermanShibaSpace Λ p ℝ` is not reflexive, i.e., the canonical evaluation map
`NormedSpace.inclusionInDoubleDual ℝ (WatermanShibaSpace Λ p ℝ)` is not surjective.

Following the Eberlein–Šmulian strategy of Section 2 (Megginson, Corollary 2.8.9), if
`WatermanShibaSpace Λ p ℝ` were reflexive, every norm-bounded sequence would admit a weakly
convergent subsequence. Using divergence of `∑' i, (Λ i)⁻¹`, every `f ∈ WatermanShibaSpace Λ p ℝ`
possesses a right-hand limit at `0`, defining a bounded linear functional
`rightLimitFunctional : StrongDual ℝ (WatermanShibaSpace Λ p ℝ)`. On the bounded sequence of
shrinking step functions `w_l = 1_{(0, 1/(l+1)]}`, any weakly convergent subsequence must converge
pointwise (hence to `0` by testing against point evaluations), contradicting
`rightLimitFunctional w_l = 1`.

## Main declarations

* `Papers.arxiv_2504_19781.rightLimitFunctional`: bounded linear functional
  `f ↦ lim_{t → 0⁺} f(t)`.
* `Papers.arxiv_2504_19781.rightStepElement`: uniformly bounded shrinking step sequence
  `w_l = 1_{(0, 1/(l+1)]}` in `WatermanShibaSpace Λ p ℝ`.
* `Papers.arxiv_2504_19781.watermanShibaSpace_not_reflexive`: Theorem 2.1,
  `¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WatermanShibaSpace Λ p ℝ))`.
-/

noncomputable section

open Filter Set Topology WatermanShiba
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19781

public section

/-! ### Existence and continuity of the right-hand limit functional at `0` -/

private theorem exists_tendsto_nhdsGT {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) {p : ℝ}
    [hp : Fact (1 ≤ p)] (f : WatermanShibaSpace Λ p ℝ) :
    ∃ c : ℝ, Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine cauchy_iff_exists_le_nhds.mp ?_
  rw [Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hstep : ∀ δ : ℝ, 0 < δ → ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < δ ∧ ε ≤ |f b - f a| := by
    intro δ hδ
    have hδ' : 0 < min δ 1 := lt_min hδ zero_lt_one
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ :=
      hno (f '' Set.Ioo 0 (min δ 1)) (Filter.image_mem_map (Ioo_mem_nhdsGT hδ'))
    rw [Real.dist_eq] at huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · rw [abs_sub_comm] at huv
      exact ⟨u, v, hu.1, hlt, lt_of_lt_of_le hv.2 (min_le_left _ _), huv⟩
    · simp at huv; linarith
    · exact ⟨v, u, hv.1, hgt, lt_of_lt_of_le hu.2 (min_le_left _ _), huv⟩
  choose nxt_a nxt_b hnxt_pos hnxt_lt hnxt_hi hnxt_osc using hstep
  let Q := { q : ℝ × ℝ // 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 1 ∧ ε ≤ |f q.2 - f q.1| }
  let seqPair : ℕ → Q := Nat.rec
    ⟨(nxt_a 1 zero_lt_one, nxt_b 1 zero_lt_one), hnxt_pos 1 zero_lt_one,
      hnxt_lt 1 zero_lt_one, hnxt_hi 1 zero_lt_one, hnxt_osc 1 zero_lt_one⟩
    (fun _ prev ↦
      ⟨(nxt_a prev.1.1 prev.2.1, nxt_b prev.1.1 prev.2.1),
        hnxt_pos prev.1.1 prev.2.1, hnxt_lt prev.1.1 prev.2.1,
        lt_trans (hnxt_hi prev.1.1 prev.2.1) (lt_trans prev.2.2.1 prev.2.2.2.1),
        hnxt_osc prev.1.1 prev.2.1⟩)
  have h_succ_lt : ∀ n : ℕ, (seqPair (n + 1)).1.2 < (seqPair n).1.1 := fun n ↦
    hnxt_hi (seqPair n).1.1 (seqPair n).2.1
  have h_strictAnti : ∀ {m n : ℕ}, m < n → (seqPair n).1.2 < (seqPair m).1.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact h_succ_lt m
    | @step k hmk ih =>
      exact lt_trans (lt_trans (h_succ_lt k) (seqPair k).2.2.1) ih
  have h_bound : ∀ m : ℕ, ε * (∑ i ∈ Finset.range m, (Λ i)⁻¹) ^ (1 / p) ≤ f.variation := by
    intro m
    let I : NonOverlappingIntervals m :=
      { lo := fun i ↦ (seqPair (m - 1 - i.1)).1.1
        hi := fun i ↦ (seqPair (m - 1 - i.1)).1.2
        lo_nonneg := fun i ↦ (seqPair (m - 1 - i.1)).2.1.le
        le_hi := fun i ↦ (seqPair (m - 1 - i.1)).2.2.1.le
        hi_le_one := fun i ↦ (seqPair (m - 1 - i.1)).2.2.2.1.le
        nonoverlapping := by
          intro i j hij
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · left
            exact (h_strictAnti (by omega)).le
          · right
            exact (h_strictAnti (by omega)).le }
    have hvar := interval_sum_le_eWatermanShibaVariation Λ p f I
    rw [← WatermanShibaSpace.ofReal_variation] at hvar
    have hreal : (∑ i : Fin m, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p) ≤ f.variation :=
      (ENNReal.ofReal_le_ofReal_iff f.variation_nonneg).mp hvar
    have hterm : ∀ i : Fin m, ε ^ p * (Λ i.1)⁻¹ ≤ ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i := by
      intro i
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (hΛ.pos i).le)
      rw [Real.norm_eq_abs]
      exact Real.rpow_le_rpow hε.le (seqPair (m - 1 - i.1)).2.2.2.2 hp0.le
    have hsum_ge :
        ε ^ p * ∑ i ∈ Finset.range m, (Λ i)⁻¹ ≤
          ∑ i : Fin m, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    have hinv_nn : 0 ≤ ∑ i ∈ Finset.range m, (Λ i)⁻¹ :=
      Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hΛ.pos i).le
    calc
      ε * (∑ i ∈ Finset.range m, (Λ i)⁻¹) ^ (1 / p)
          = (ε ^ p) ^ (1 / p) * (∑ i ∈ Finset.range m, (Λ i)⁻¹) ^ (1 / p) := by
            rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = (ε ^ p * ∑ i ∈ Finset.range m, (Λ i)⁻¹) ^ (1 / p) := by
            rw [← Real.mul_rpow (Real.rpow_nonneg hε.le _) hinv_nn]
      _ ≤ (∑ i : Fin m, ‖f (I.hi i) - f (I.lo i)‖ ^ p / Λ i) ^ (1 / p) :=
            Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hε.le _) hinv_nn) hsum_ge
              (one_div_nonneg.mpr hp0.le)
      _ ≤ f.variation := hreal
  have htend_rpow :
      Tendsto (fun m ↦ (∑ i ∈ Finset.range m, (Λ i)⁻¹) ^ (1 / p)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hp0)).comp hΛ.tendsto_sum_inv_atTop
  have htend_mul :
      Tendsto (fun m ↦ ε * (∑ i ∈ Finset.range m, (Λ i)⁻¹) ^ (1 / p)) atTop atTop :=
    Tendsto.const_mul_atTop hε htend_rpow
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend_mul.eventually_gt_atTop f.variation)
  linarith [hm m le_rfl, h_bound m]

private def rightLimitVal {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) {p : ℝ}
    [Fact (1 ≤ p)] (f : WatermanShibaSpace Λ p ℝ) : ℝ :=
  Classical.choose (exists_tendsto_nhdsGT hΛ f)

private theorem tendsto_rightLimitVal {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) {p : ℝ}
    [Fact (1 ≤ p)] (f : WatermanShibaSpace Λ p ℝ) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (rightLimitVal hΛ f)) :=
  Classical.choose_spec (exists_tendsto_nhdsGT hΛ f)

/-- Bounded linear functional `L₀(f) = lim_{t → 0⁺} f(t)` on `WatermanShibaSpace Λ p ℝ`. -/
def rightLimitFunctional {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) {p : ℝ}
    [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)] :
    StrongDual ℝ (WatermanShibaSpace Λ p ℝ) :=
  LinearMap.mkContinuous
    { toFun := rightLimitVal hΛ
      map_add' := fun f g ↦ by
        have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact tendsto_nhds_unique (tendsto_rightLimitVal hΛ (f + g))
          ((tendsto_rightLimitVal hΛ f).add (tendsto_rightLimitVal hΛ g))
      map_smul' := fun c f ↦ by
        have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        exact tendsto_nhds_unique (tendsto_rightLimitVal hΛ (c • f))
          ((tendsto_rightLimitVal hΛ f).const_mul c) }
    (max 1 ((Λ 0) ^ (1 / p)))
    (fun f ↦ by
      have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hnorm : Tendsto (fun t ↦ ‖f t‖) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ‖rightLimitVal hΛ f‖) :=
        (tendsto_rightLimitVal hΛ f).norm
      rw [Real.norm_eq_abs] at hnorm ⊢
      exact le_of_tendsto' hnorm fun t ↦ by
        simpa [Real.norm_eq_abs] using WatermanShibaSpace.norm_apply_le_norm f t)

/-- Point-evaluation bounded linear functional `f ↦ f t` on `WatermanShibaSpace Λ p ℝ`. -/
def evalFunctional {Λ : ℕ → ℝ} {p : ℝ} [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)] (t : ℝ) :
    StrongDual ℝ (WatermanShibaSpace Λ p ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (max 1 ((Λ 0) ^ (1 / p)))
    (fun f ↦ WatermanShibaSpace.norm_apply_le_norm f t)

/-! ### Shrinking step sequence `w_l = 1_{(0, 1/(l+1)]}` -/

/-- Step indicator `w_l = 1_{(0, 1/(l+1)]}` on `ℝ`. -/
def rightStepFun (l : ℕ) (x : ℝ) : ℝ :=
  have := Classical.propDecidable (0 < x ∧ x ≤ 1 / ((l : ℝ) + 1))
  if 0 < x ∧ x ≤ 1 / ((l : ℝ) + 1) then 1 else 0

private theorem rightStepFun_eq_one {l : ℕ} {x : ℝ} (h1 : 0 < x)
    (h2 : x ≤ 1 / ((l : ℝ) + 1)) : rightStepFun l x = 1 := by
  dsimp only [rightStepFun]
  split_ifs with h
  · rfl
  · exact (h ⟨h1, h2⟩).elim

private theorem rightStepFun_eq_zero {l : ℕ} {x : ℝ}
    (h : ¬ (0 < x ∧ x ≤ 1 / ((l : ℝ) + 1))) : rightStepFun l x = 0 := by
  dsimp only [rightStepFun]
  split_ifs
  rfl

private theorem eWatermanShibaVariation_rightStepFun_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {p : ℝ} (hp : 1 < p) (l : ℕ) :
    eWatermanShibaVariation Λ p (rightStepFun l) ≤
      ENNReal.ofReal ((2 / Λ 0) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΛ0 : 0 < Λ 0 := hΛ.pos 0
  rw [eWatermanShibaVariation_le_ofReal_iff (by positivity)]
  intro m I
  let a : ℝ := 0
  let b : ℝ := 1 / ((l : ℝ) + 1)
  let S₁ := Finset.univ.filter fun i : Fin m ↦ I.lo i ≤ a ∧ a < I.hi i
  let S₂ := Finset.univ.filter fun i : Fin m ↦ I.lo i ≤ b ∧ b < I.hi i
  have hS₁_card : S₁.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    rcases I.nonoverlapping hij with h1 | h2 <;> linarith
  have hS₂_card : S₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    rcases I.nonoverlapping hij with h1 | h2 <;> linarith
  have hzero_out : ∀ i : Fin m, i ∉ S₁ ∪ S₂ →
      ‖rightStepFun l (I.hi i) - rightStepFun l (I.lo i)‖ ^ p / Λ i = 0 := by
    intro i hi
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_and_or, not_le, not_lt] at hi
    obtain ⟨h1, h2⟩ := hi
    have heq : rightStepFun l (I.hi i) = rightStepFun l (I.lo i) := by
      by_cases hlo_in : a < I.lo i ∧ I.lo i ≤ b
      · have hhi_in : a < I.hi i ∧ I.hi i ≤ b := by
          refine ⟨lt_of_lt_of_le hlo_in.1 (I.le_hi i), ?_⟩
          rcases h2 with h2' | h2'
          · linarith [hlo_in.2]
          · exact h2'
        rw [rightStepFun_eq_one hhi_in.1 hhi_in.2, rightStepFun_eq_one hlo_in.1 hlo_in.2]
      · have hhi_out : ¬ (a < I.hi i ∧ I.hi i ≤ b) := by
          rintro ⟨hhi1, hhi2⟩
          rcases h1 with h1' | h1'
          · rcases h2 with h2' | h2'
            · linarith [I.le_hi i]
            · exact hlo_in ⟨h1', le_trans (I.le_hi i) h2'⟩
          · linarith
        rw [rightStepFun_eq_zero hhi_out, rightStepFun_eq_zero hlo_in]
    rw [heq, sub_self, norm_zero, Real.zero_rpow hp0.ne', zero_div]
  have hterm_le : ∀ i : Fin m,
      ‖rightStepFun l (I.hi i) - rightStepFun l (I.lo i)‖ ^ p / Λ i ≤ 1 / Λ 0 := by
    intro i
    have habs : |rightStepFun l (I.hi i) - rightStepFun l (I.lo i)| ≤ 1 := by
      dsimp only [rightStepFun]
      split_ifs <;> norm_num
    rw [Real.norm_eq_abs]
    calc
      |rightStepFun l (I.hi i) - rightStepFun l (I.lo i)| ^ p / Λ i
          ≤ 1 ^ p / Λ i :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) habs hp0.le)
              (hΛ.pos i).le
      _ = 1 / Λ i := by rw [Real.one_rpow]
      _ ≤ 1 / Λ 0 := one_div_le_one_div_of_le hΛ0 (hΛ.monotone (Nat.zero_le i))
  have htot :
      (∑ i : Fin m, ‖rightStepFun l (I.hi i) - rightStepFun l (I.lo i)‖ ^ p / Λ i) ≤ 2 / Λ 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)) (fun i _ hi ↦ hzero_out i hi)]
    calc
      ∑ i ∈ S₁ ∪ S₂, ‖rightStepFun l (I.hi i) - rightStepFun l (I.lo i)‖ ^ p / Λ i
          ≤ ∑ _ ∈ S₁ ∪ S₂, (1 / Λ 0) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ((S₁ ∪ S₂).card : ℝ) * (1 / Λ 0) := by simp
      _ ≤ ((S₁.card : ℝ) + (S₂.card : ℝ)) * (1 / Λ 0) := by
            have hcard : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
              exact_mod_cast Finset.card_union_le S₁ S₂
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (1 + 1) * (1 / Λ 0) := by
            have h1 : (S₁.card : ℝ) ≤ 1 := by exact_mod_cast hS₁_card
            have h2 : (S₂.card : ℝ) ≤ 1 := by exact_mod_cast hS₂_card
            have hnonneg : (0 : ℝ) ≤ 1 / Λ 0 := by positivity
            nlinarith
      _ = 2 / Λ 0 := by ring
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ by have := (hΛ.pos i).le; positivity)
    htot (one_div_nonneg.mpr hp0.le)

/-- The step sequence element `w_l = 1_{(0, 1/(l+1)]}` in `WatermanShibaSpace Λ p ℝ`. -/
def rightStepElement {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) {p : ℝ} (hp : 1 < p) (l : ℕ) :
    WatermanShibaSpace Λ p ℝ where
  toFun := rightStepFun l
  eq_zero_of_not_mem x hx := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · exact rightStepFun_eq_zero fun h ↦ not_lt.mpr hlt.le h.1
    · have hle1 : 1 / ((l : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by positivity)
      exact rightStepFun_eq_zero fun h ↦ by linarith
  eVariation_lt_top' := lt_of_le_of_lt
    (eWatermanShibaVariation_rightStepFun_le hΛ hp l) ENNReal.ofReal_lt_top

theorem norm_rightStepElement_le {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ) {p : ℝ} (hp : 1 < p)
    (l : ℕ) :
    ‖rightStepElement hΛ hp l‖ ≤ (2 / Λ 0) ^ (1 / p) := by
  have hzero : rightStepElement hΛ hp l 0 = 0 :=
    rightStepFun_eq_zero fun h ↦ lt_irrefl _ h.1
  rw [WatermanShibaSpace.norm_def, hzero, norm_zero, zero_add]
  have hvar := eWatermanShibaVariation_rightStepFun_le hΛ hp l
  change eWatermanShibaVariation Λ p (rightStepElement hΛ hp l) ≤ _ at hvar
  rw [← WatermanShibaSpace.ofReal_variation] at hvar
  have hΛ0 : 0 < Λ 0 := hΛ.pos 0
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvar

theorem rightLimitFunctional_rightStepElement {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)] (l : ℕ) :
    rightLimitFunctional hΛ (rightStepElement hΛ hp l) = 1 := by
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hb : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), rightStepElement hΛ hp l t = 1 := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact rightStepFun_eq_one ht.1 ht.2.le
  exact tendsto_nhds_unique (tendsto_rightLimitVal hΛ (rightStepElement hΛ hp l))
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

theorem tendsto_rightStepElement_apply {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {p : ℝ} (hp : 1 < p) {σ : ℕ → ℕ} (hσ : StrictMono σ) (t : ℝ) :
    Tendsto (fun k ↦ rightStepElement hΛ hp (σ k) t) atTop (nhds 0) := by
  rcases le_or_gt t 0 with ht | ht
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    exact (rightStepFun_eq_zero fun h ↦ not_lt.mpr ht h.1).symm
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hσk : (N : ℝ) ≤ (σ k : ℝ) := Nat.cast_le.mpr (le_trans hk (hσ.id_le k))
    have hlt : 1 / ((σ k : ℝ) + 1) < t := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 = (1 / t) * t := (one_div_mul_cancel ht.ne').symm
      nlinarith
    exact rightStepFun_eq_zero fun h ↦ not_lt.mpr h.2 hlt

/-! ### Main Theorem (Theorem 2.1): non-reflexivity of `ΛBV^{(p)}` -/

/-- **Theorem 2.1 (`arXiv:2504.19781`, Section 2)**: For every Waterman sequence `Λ` and every
`1 < p`, the Banach space `WatermanShibaSpace Λ p ℝ` is not reflexive (`inclusionInDoubleDual`
is not surjective). -/
theorem watermanShibaSpace_not_reflexive {Λ : ℕ → ℝ} (hΛ : IsWatermanSequence Λ)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] [Fact (∀ i, 0 < Λ i)] :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WatermanShibaSpace Λ p ℝ)) := by
  intro hrefl
  let u : ℕ → WatermanShibaSpace Λ p ℝ := rightStepElement hΛ hp
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(2 / Λ 0) ^ (1 / p), ?_⟩
    rintro _ ⟨l, rfl⟩
    exact norm_rightStepElement_le hΛ hp l
  have hcomp : IsCompact (closure (toWeakSpace ℝ (WatermanShibaSpace Λ p ℝ) ''
      Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu_bdd
  obtain ⟨x, σ, hσ, hweak⟩ :=
    TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp u (fun n ↦ Set.mem_range_self n)
  have hx_zero : x = 0 := by
    ext t
    have hev_lim :
        Tendsto (fun k ↦ evalFunctional t (u (σ k))) atTop (nhds (evalFunctional t x)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (evalFunctional t)
    exact tendsto_nhds_unique hev_lim (tendsto_rightStepElement_apply hΛ hp hσ t)
  have hL_lim :
      Tendsto (fun k ↦ rightLimitFunctional hΛ (u (σ k))) atTop
        (nhds (rightLimitFunctional hΛ x)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (rightLimitFunctional hΛ)
  have hL_one : (fun k ↦ rightLimitFunctional hΛ (u (σ k))) = fun _ ↦ (1 : ℝ) := by
    ext k
    exact rightLimitFunctional_rightStepElement hΛ hp (σ k)
  rw [hx_zero, map_zero, hL_one] at hL_lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hL_lim)

end

end Papers.arxiv_2504_19781
