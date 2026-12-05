module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.MarkovChainTheory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solan's Continuity Theorem for Finite Markov Chains

This module formalizes Solan's Theorem 6 (`[Sol03]`, cited in `arXiv:2508.15356`,
`main.tex:786–794`) unconditionally under standard Lean axioms, via single-row first-passage
perturbation and a hybrid telescoping argument, together with its layer-cake extension to
arbitrary `[0, 1]`-valued terminal reward functions.

## Main definitions

- `relDist`: relative distance `rel(x, y) = max(x / y, y / x) - 1` (`main.tex:705`).
- `RelClose`: multiplicative closeness `x ≤ (1 + ε) * y ∧ y ≤ (1 + ε) * x`.
- `reachSetProb`: reachability probability `expectedReward P T (fun _ => 1) v`.

## Main results

- `solan_continuity_reachability`: `|reachSetProb P T v - reachSetProb Q T v| ≤ 4 * n * ε`
  (proved with the sharper bound `(n / 2) * ε`).
- `solan_continuity_expectedReward`: `|expectedReward P T μ v - expectedReward Q T μ v| ≤ 4 * n * ε`
  for every `[0, 1]`-valued terminal reward function `μ`.
-/

public section

namespace Papers.arxiv_2508_15356

open scoped BigOperators
open Finset

section SolanContinuity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Relative distance `rel(x, y) = max(x / y, y / x) - 1` for positive reals (`main.tex:705`),
extended by `0` when `x = y = 0`. -/
@[expose] noncomputable def relDist (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else max (x / y) (y / x) - 1

theorem relDist_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    relDist x y = max (x / y) (y / x) - 1 := by
  simp [relDist, hx.ne', hy.ne']

/-- Multiplicative closeness predicate `x ≤ (1 + ε) * y ∧ y ≤ (1 + ε) * x`. -/
@[expose] def RelClose (ε x y : ℝ) : Prop :=
  x ≤ (1 + ε) * y ∧ y ≤ (1 + ε) * x

theorem relClose_refl {ε x : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) : RelClose ε x x :=
  ⟨by nlinarith, by nlinarith⟩

theorem relClose_symm {ε x y : ℝ} (h : RelClose ε x y) : RelClose ε y x :=
  ⟨h.2, h.1⟩

theorem relClose_mono {ε₁ ε₂ x y : ℝ} (h12 : ε₁ ≤ ε₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : RelClose ε₁ x y) : RelClose ε₂ x y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith) hy),
   h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hx)⟩

theorem relClose_iff_relDist {ε x y : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    RelClose ε x y ↔ (x = 0 ↔ y = 0) ∧ relDist x y ≤ ε := by
  constructor
  · rintro ⟨hxy, hyx⟩
    have hzero : x = 0 ↔ y = 0 := by
      constructor <;> intro h
      · rw [h, mul_zero] at hyx; exact le_antisymm hyx hy
      · rw [h, mul_zero] at hxy; exact le_antisymm hxy hx
    refine ⟨hzero, ?_⟩
    unfold relDist
    split_ifs with h0
    · exact hε
    · have hxpos : 0 < x := lt_of_le_of_ne hx (fun h => h0 ⟨h.symm, hzero.mp h.symm⟩)
      have hypos : 0 < y := lt_of_le_of_ne hy (fun h => h0 ⟨hzero.mpr h.symm, h.symm⟩)
      have h1 : x / y ≤ 1 + ε := (div_le_iff₀ hypos).mpr (by linarith)
      have h2 : y / x ≤ 1 + ε := (div_le_iff₀ hxpos).mpr (by linarith)
      linarith [max_le h1 h2]
  · rintro ⟨hzero, hrel⟩
    by_cases hx0 : x = 0
    · have hy0 : y = 0 := hzero.mp hx0
      simp [RelClose, hx0, hy0]
    · have hy0 : y ≠ 0 := fun h => hx0 (hzero.mpr h)
      have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hnot : ¬(x = 0 ∧ y = 0) := fun h => hx0 h.1
      unfold relDist at hrel
      simp only [hnot, ↓reduceIte] at hrel
      have h1 : x / y ≤ 1 + ε := by linarith [le_max_left (x / y) (y / x)]
      have h2 : y / x ≤ 1 + ε := by linarith [le_max_right (x / y) (y / x)]
      exact ⟨(div_le_iff₀ hypos).mp h1, (div_le_iff₀ hxpos).mp h2⟩

/-- Core algebraic inequality for Solan's continuity proof: perturbing both `A` and `C` by a
multiplicative factor `1 + ε` shifts `A / (A + C)` by at most `ε / (2 + ε) ≤ ε / 2`. -/
private theorem ratio_perturb_bound {ε A C A' C' : ℝ} (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hA' : 0 ≤ A') (hC' : 0 ≤ C')
    (hAC : 0 < A + C) (hA'C' : 0 < A' + C')
    (hA_rel : RelClose ε A A') (hC_rel : RelClose ε C C') :
    |A / (A + C) - A' / (A' + C')| ≤ ε / 2 := by
  have h1ε : 0 < 1 + ε := by linarith
  have h2ε : 0 < 2 + ε := by linarith
  have hbound : ∀ {a c a' c' : ℝ}, 0 ≤ a → 0 ≤ c → 0 ≤ a' → 0 ≤ c' →
      0 < a + c → 0 < a' + c' → a ≤ (1 + ε) * a' → c' ≤ (1 + ε) * c →
      a / (a + c) - a' / (a' + c') ≤ ε / (2 + ε) := by
    intro a c a' c' ha hc ha' hc' hac ha'c' h1 h2
    have hmul : a * c' ≤ (1 + ε) ^ 2 * (a' * c) := by
      calc a * c' ≤ ((1 + ε) * a') * ((1 + ε) * c) :=
            mul_le_mul h1 h2 hc' (mul_nonneg h1ε.le ha')
        _ = (1 + ε) ^ 2 * (a' * c) := by ring
    let u := 1 + ε
    let t := a' / (a' + c')
    have ht0 : 0 ≤ t := div_nonneg ha' ha'c'.le
    have ht1 : t ≤ 1 := (div_le_one ha'c').mpr (by linarith)
    have h1t : 1 - t = c' / (a' + c') := by
      have hne : a' + c' ≠ 0 := ha'c'.ne'
      dsimp only [t]
      field_simp [hne]
      ring
    have hden_pos : 0 < u ^ 2 * t + (1 - t) := by
      have hu1 : 1 ≤ u ^ 2 := by nlinarith
      nlinarith
    have hstep1 : a / (a + c) ≤ u ^ 2 * t / (u ^ 2 * t + (1 - t)) := by
      rw [div_le_div_iff₀ hac hden_pos, h1t]
      have hkey : a * (c' / (a' + c')) ≤ u ^ 2 * t * c := by
        have h1' : a * (c' / (a' + c')) = (a * c') / (a' + c') := by ring
        have h2' : u ^ 2 * t * c = (u ^ 2 * (a' * c)) / (a' + c') := by dsimp only [t]; ring
        rw [h1', h2']
        exact div_le_div_of_nonneg_right hmul ha'c'.le
      nlinarith
    have hstep2 : u ^ 2 * t / (u ^ 2 * t + (1 - t)) - t ≤ (u - 1) / (u + 1) := by
      rw [sub_le_iff_le_add]
      have hu1pos : 0 < u + 1 := by linarith
      rw [div_le_iff₀ hden_pos]
      have hsq : 0 ≤ (u - 1) * (u * t - (1 - t)) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hdiff : ((u - 1) / (u + 1) + t) * (u ^ 2 * t + (1 - t)) - u ^ 2 * t =
          (u - 1) * (u * t - (1 - t)) ^ 2 / (u + 1) := by
        field_simp [hu1pos.ne']
        ring
      have hnonneg : 0 ≤ (u - 1) * (u * t - (1 - t)) ^ 2 / (u + 1) :=
        div_nonneg hsq hu1pos.le
      linarith
    have hu_eq : (u - 1) / (u + 1) = ε / (2 + ε) := by
      dsimp only [u]; ring_nf
    linarith
  have hpos_le : ε / (2 + ε) ≤ ε / 2 := by
    rw [div_le_div_iff₀ h2ε (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  rw [abs_le]
  constructor
  · have h2 := hbound hA' hC' hA hC hA'C' hAC hA_rel.2 hC_rel.1
    linarith
  · have h1 := hbound hA hC hA' hC' hAC hA'C' hA_rel.1 hC_rel.2
    linarith

/-- Reachability probability of a target set `T` of absorbing states (`μ = 1_T`). -/
@[expose] noncomputable def reachSetProb (P : V → V → ℝ) (T : Finset V) (v : V) : ℝ :=
  expectedReward P T (fun _ => 1) v

theorem reachSetProb_eq_expectedReward (P : V → V → ℝ) (T : Finset V) (v : V) :
    reachSetProb P T v = expectedReward P T (fun _ => 1) v := rfl

theorem reachSetProb_eq_sum (P : V → V → ℝ) (T : Finset V) (v : V) :
    reachSetProb P T v = ∑ t ∈ T, reachAbsorbingProb P v t := by
  simp [reachSetProb, expectedReward_eq_sum_terminals]

/-- Single-row perturbation bound for Solan's continuity theorem. -/
private theorem solan_single_row {P Q : V → V → ℝ} (hP : IsStochastic P) (hQ : IsStochastic Q)
    {T : Finset V} (hTP : ∀ t ∈ T, P t t = 1) (hTQ : ∀ t ∈ T, Q t t = 1)
    {u : V} (hagree : ∀ v, v ≠ u → ∀ w, P v w = Q v w)
    {ε : ℝ} (hε : 0 ≤ ε) (hrel : ∀ w, RelClose ε (P u w) (Q u w)) (v : V) :
    |reachSetProb P T v - reachSetProb Q T v| ≤ ε / 2 := by
  by_cases huT : u ∈ T
  · have hPQ : P = Q := by
      funext x y
      by_cases hxu : x = u
      · rw [hxu]
        by_cases hyu : y = u
        · rw [hyu, hTP u huT, hTQ u huT]
        · rw [hP.eq_zero_of_absorbing (hTP u huT) hyu, hQ.eq_zero_of_absorbing (hTQ u huT) hyu]
      · exact hagree x hxu y
    rw [hPQ, sub_self, abs_zero]; positivity
  · have hstop_eq : stopAt P u = stopAt Q u := by
      funext x y
      rw [stopAt_apply, stopAt_apply]
      by_cases hxu : x = u
      · simp [hxu]
      · simp [hxu, hagree x hxu y]
    let S := stopAt P u
    have hS : IsStochastic S := stopAt_isStochastic hP u
    have hST : ∀ t ∈ T, S t t = 1 := fun t ht => stopAt_absorbing (hTP t ht)
    have hSu : S u u = 1 := stopAt_self P u
    let a : V → ℝ := fun w => reachSetProb S T w
    let b : V → ℝ := fun w => reachAbsorbingProb S w u
    have hP_fp : ∀ w, reachSetProb P T w = a w + b w * reachSetProb P T u := fun w =>
      firstPassage_decomposition hP hTP (fun _ => 1) huT w
    have hQ_fp : ∀ w, reachSetProb Q T w = a w + b w * reachSetProb Q T u := fun w => by
      have h := firstPassage_decomposition hQ hTQ (fun _ => 1) huT w
      rwa [← hstop_eq] at h
    have hdiff_v : |reachSetProb P T v - reachSetProb Q T v| ≤
        |reachSetProb P T u - reachSetProb Q T u| := by
      rw [hP_fp v, hQ_fp v]
      have heq : (a v + b v * reachSetProb P T u) - (a v + b v * reachSetProb Q T u) =
          b v * (reachSetProb P T u - reachSetProb Q T u) := by ring
      rw [heq, abs_mul, abs_of_nonneg (reachAbsorbingProb_nonneg hS v u)]
      exact mul_le_of_le_one_left (abs_nonneg _) (reachAbsorbingProb_le_one hS v u)
    refine hdiff_v.trans ?_
    let c : V → ℝ := fun w => 1 - a w - b w
    have hab_le_one : ∀ w, a w + b w ≤ 1 := by
      intro w
      have hsum := sum_reachAbsorbingProb_le_one hS
        (T := insert u T) (fun t ht => by
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hSu
          · exact hST t ht') w
      rw [Finset.sum_insert huT] at hsum
      rw [show a w = ∑ t ∈ T, reachAbsorbingProb S w t from reachSetProb_eq_sum S T w]
      linarith
    have hc_nonneg : ∀ w, 0 ≤ c w := fun w => by dsimp only [c]; linarith [hab_le_one w]
    have ha_nonneg : ∀ w, 0 ≤ a w := fun w =>
      expectedReward_nonneg hS T (fun _ _ => zero_le_one) w
    let AP := ∑ w : V, P u w * a w
    let CP := ∑ w : V, P u w * c w
    let AQ := ∑ w : V, Q u w * a w
    let CQ := ∑ w : V, Q u w * c w
    have hAP_nonneg : 0 ≤ AP :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hP.nonneg u w) (ha_nonneg w)
    have hCP_nonneg : 0 ≤ CP :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hP.nonneg u w) (hc_nonneg w)
    have hAQ_nonneg : 0 ≤ AQ :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hQ.nonneg u w) (ha_nonneg w)
    have hCQ_nonneg : 0 ≤ CQ :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hQ.nonneg u w) (hc_nonneg w)
    have hA_rel : RelClose ε AP AQ := by
      constructor
      · calc AP ≤ ∑ w : V, ((1 + ε) * Q u w) * a w :=
              Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_right (hrel w).1 (ha_nonneg w)
          _ = (1 + ε) * AQ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      · calc AQ ≤ ∑ w : V, ((1 + ε) * P u w) * a w :=
              Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_right (hrel w).2 (ha_nonneg w)
          _ = (1 + ε) * AP := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    have hC_rel : RelClose ε CP CQ := by
      constructor
      · calc CP ≤ ∑ w : V, ((1 + ε) * Q u w) * c w :=
              Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_right (hrel w).1 (hc_nonneg w)
          _ = (1 + ε) * CQ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      · calc CQ ≤ ∑ w : V, ((1 + ε) * P u w) * c w :=
              Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_right (hrel w).2 (hc_nonneg w)
          _ = (1 + ε) * CP := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    have hP_eq : reachSetProb P T u * (AP + CP) = AP := by
      have hstep := expectedReward_eq_sum hP hTP (fun _ => 1) u
      change reachSetProb P T u = ∑ w : V, P u w * reachSetProb P T w at hstep
      have hrhs : ∑ w : V, P u w * reachSetProb P T w =
          AP + (∑ w : V, P u w * b w) * reachSetProb P T u := by
        have h1 : ∑ w : V, P u w * reachSetProb P T w =
            ∑ w : V, (P u w * a w + P u w * (b w * reachSetProb P T u)) :=
          Finset.sum_congr rfl fun w _ => by rw [hP_fp w, mul_add]
        rw [h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => by ring
      have hsum1 : AP + CP + ∑ w : V, P u w * b w = 1 := by
        dsimp only [AP, CP, c]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc ∑ w : V, (P u w * a w + P u w * (1 - a w - b w) + P u w * b w)
            = ∑ w : V, P u w := Finset.sum_congr rfl fun w _ => by ring
          _ = 1 := hP.row_sum u
      have hb1 : ∑ w : V, P u w * b w = 1 - (AP + CP) := by linarith
      rw [hb1] at hrhs
      linarith
    have hQ_eq : reachSetProb Q T u * (AQ + CQ) = AQ := by
      have hstep := expectedReward_eq_sum hQ hTQ (fun _ => 1) u
      change reachSetProb Q T u = ∑ w : V, Q u w * reachSetProb Q T w at hstep
      have hrhs : ∑ w : V, Q u w * reachSetProb Q T w =
          AQ + (∑ w : V, Q u w * b w) * reachSetProb Q T u := by
        have h1 : ∑ w : V, Q u w * reachSetProb Q T w =
            ∑ w : V, (Q u w * a w + Q u w * (b w * reachSetProb Q T u)) :=
          Finset.sum_congr rfl fun w _ => by rw [hQ_fp w, mul_add]
        rw [h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => by ring
      have hsum1 : AQ + CQ + ∑ w : V, Q u w * b w = 1 := by
        dsimp only [AQ, CQ, c]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc ∑ w : V, (Q u w * a w + Q u w * (1 - a w - b w) + Q u w * b w)
            = ∑ w : V, Q u w := Finset.sum_congr rfl fun w _ => by ring
          _ = 1 := hQ.row_sum u
      have hb1 : ∑ w : V, Q u w * b w = 1 - (AQ + CQ) := by linarith
      rw [hb1] at hrhs
      linarith
    by_cases hAP0 : AP = 0
    · have hAQ0 : AQ = 0 := by
        have h1 : AQ ≤ (1 + ε) * AP := hA_rel.2
        rw [hAP0, mul_zero] at h1
        exact le_antisymm h1 hAQ_nonneg
      have hnotP : ¬ CanReach P u T := by
        intro hcan
        obtain ⟨k, _, hk⟩ := stepProb_pos_of_canReach_min hP hcan
        classical
        have hex : ∃ r, 0 < ∑ t ∈ T, stepProb P r u t := ⟨k, hk⟩
        have hrpos : 0 < ∑ t ∈ T, stepProb P (Nat.find hex) u t := Nat.find_spec hex
        have hrmin : ∀ j < Nat.find hex, ∑ t ∈ T, stepProb P j u t ≤ 0 := fun j hj =>
          not_lt.mp (Nat.find_min hex hj)
        generalize hreq : Nat.find hex = r at hrpos hrmin
        cases r with
        | zero =>
          obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hrpos)
          have : u = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
          exact huT (this ▸ ht)
        | succ r' =>
          obtain ⟨w, hPuw, hwr⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hrpos
          have hreach_S : ∀ j x, j ≤ r' → 0 < ∑ t ∈ T, stepProb P j x t →
              0 < ∑ t ∈ T, stepProb S j x t := by
            intro j
            induction j with
            | zero => intro x _ hx; simpa [stepProb_zero] using hx
            | succ j ihj =>
              intro x hj hx
              have hxu : x ≠ u := by
                rintro rfl
                linarith [hrmin (j + 1) (by omega)]
              obtain ⟨z, hPxz, hzj⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hx
              have hzS := ihj z (by omega) hzj
              have hsumS : ∑ t ∈ T, stepProb S (j + 1) x t =
                  ∑ y : V, S x y * ∑ t ∈ T, stepProb S j y t := by
                simp_rw [stepProb_succ]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
              rw [hsumS]
              have hle : S x z * ∑ t ∈ T, stepProb S j z t ≤
                  ∑ y : V, S x y * ∑ t ∈ T, stepProb S j y t :=
                Finset.single_le_sum
                  (f := fun y => S x y * ∑ t ∈ T, stepProb S j y t)
                  (fun y _ => mul_nonneg (hS.nonneg x y)
                    (Finset.sum_nonneg fun t _ => stepProb_nonneg hS j y t))
                  (Finset.mem_univ z)
              have hSxz : S x z = P x z := stopAt_of_ne P hxu z
              rw [hSxz] at hle
              linarith [mul_pos hPxz hzS]
          have hwS := hreach_S r' w le_rfl hwr
          have haw_pos : 0 < a w := by
            have hle : ∑ t ∈ T, stepProb S r' w t ≤ a w := by
              rw [show a w = ∑ t ∈ T, reachAbsorbingProb S w t from reachSetProb_eq_sum S T w]
              exact Finset.sum_le_sum fun t _ => stepProb_le_reachAbsorbingProb hS r' w t
            linarith
          have hle := Finset.single_le_sum
            (fun y _ => mul_nonneg (hP.nonneg u y) (ha_nonneg y)) (Finset.mem_univ w)
          have hpos : 0 < AP := lt_of_lt_of_le (mul_pos hPuw haw_pos) hle
          linarith
      have hzero_P : reachSetProb P T u = 0 :=
        expectedReward_eq_zero_of_not_canReach hP hnotP (fun _ => 1)
      have hsupp : ∀ x y, P x y = 0 ↔ Q x y = 0 := by
        intro x y
        by_cases hxu : x = u
        · subst hxu
          exact ((relClose_iff_relDist hε (hP.nonneg x y) (hQ.nonneg x y)).mp (hrel y)).1
        · rw [hagree x hxu y]
      have hnotQ : ¬ CanReach Q u T :=
        (canReach_iff_of_same_support hP hQ hsupp u T).not.mp hnotP
      have hzero_Q : reachSetProb Q T u = 0 :=
        expectedReward_eq_zero_of_not_canReach hQ hnotQ (fun _ => 1)
      rw [hzero_P, hzero_Q, sub_self, abs_zero]; positivity
    · have hAP_pos : 0 < AP := lt_of_le_of_ne hAP_nonneg (Ne.symm hAP0)
      have hAQ_pos : 0 < AQ := by
        by_contra hle
        have h0 : AQ = 0 := le_antisymm (not_lt.mp hle) hAQ_nonneg
        have h1 : AP ≤ (1 + ε) * AQ := hA_rel.1
        rw [h0, mul_zero] at h1
        linarith
      have hACP : 0 < AP + CP := by linarith
      have hACQ : 0 < AQ + CQ := by linarith
      have hx_eq : reachSetProb P T u = AP / (AP + CP) :=
        eq_div_of_mul_eq hACP.ne' hP_eq
      have hy_eq : reachSetProb Q T u = AQ / (AQ + CQ) :=
        eq_div_of_mul_eq hACQ.ne' hQ_eq
      rw [hx_eq, hy_eq]
      exact ratio_perturb_bound hε hAP_nonneg hCP_nonneg hAQ_nonneg hCQ_nonneg
        hACP hACQ hA_rel hC_rel

/-- Tight form of Solan's continuity theorem for reachability probabilities:
`|reachSetProb P T v - reachSetProb Q T v| ≤ (|V| / 2) * ε`. -/
theorem solan_continuity_reachability_tight {P Q : V → V → ℝ}
    (hP : IsStochastic P) (hQ : IsStochastic Q)
    {T : Finset V} (hTP : ∀ t ∈ T, P t t = 1) (hTQ : ∀ t ∈ T, Q t t = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hrel : ∀ v w, RelClose ε (P v w) (Q v w)) (v : V) :
    |reachSetProb P T v - reachSetProb Q T v| ≤ (Fintype.card V : ℝ) * (ε / 2) := by
  let e := Fintype.equivFin V
  let H : ℕ → V → V → ℝ := fun k x y => if (e x).val < k then Q x y else P x y
  have hH_stoch : ∀ k, IsStochastic (H k) := fun k =>
    { nonneg := fun x y => by unfold H; split_ifs <;> [exact hQ.nonneg x y; exact hP.nonneg x y]
      row_sum := fun x => by
        unfold H
        by_cases hk : (e x).val < k
        · simp [hk, hQ.row_sum x]
        · simp [hk, hP.row_sum x] }
  have hH_T : ∀ k t, t ∈ T → H k t t = 1 := fun k t ht => by
    unfold H; split_ifs <;> [exact hTQ t ht; exact hTP t ht]
  have hstep : ∀ k (hk : k < Fintype.card V),
      |reachSetProb (H k) T v - reachSetProb (H (k + 1)) T v| ≤ ε / 2 := by
    intro k hk
    let u := e.symm ⟨k, hk⟩
    refine solan_single_row (hH_stoch k) (hH_stoch (k + 1)) (hH_T k) (hH_T (k + 1))
      (u := u) ?_ hε ?_ v
    · intro x hxu w
      have hne : (e x).val ≠ k := by
        intro heq
        apply hxu
        have : e x = ⟨k, hk⟩ := Fin.ext heq
        simpa [u] using congrArg e.symm this
      unfold H
      by_cases hlt : (e x).val < k
      · have hlt2 : (e x).val < k + 1 := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬((e x).val < k + 1) := by omega
        simp [hlt, hlt2]
    · intro w
      have heu : (e u).val = k := by simp [u]
      have h1 : H k u w = P u w := by simp [H, heu]
      have h2 : H (k + 1) u w = Q u w := by simp [H, heu]
      rw [h1, h2]
      exact hrel u w
  have hH0 : H 0 = P := by funext x y; simp [H]
  have hHn : H (Fintype.card V) = Q := by funext x y; simp [H, (e x).isLt]
  have htele : ∀ m ≤ Fintype.card V,
      |reachSetProb (H 0) T v - reachSetProb (H m) T v| ≤ (m : ℝ) * (ε / 2) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      calc |reachSetProb (H 0) T v - reachSetProb (H (m + 1)) T v|
          = |(reachSetProb (H 0) T v - reachSetProb (H m) T v) +
              (reachSetProb (H m) T v - reachSetProb (H (m + 1)) T v)| := by ring_nf
        _ ≤ |reachSetProb (H 0) T v - reachSetProb (H m) T v| +
              |reachSetProb (H m) T v - reachSetProb (H (m + 1)) T v| := abs_add_le _ _
        _ ≤ (m : ℝ) * (ε / 2) + ε / 2 := add_le_add h1 h2
        _ = ((m + 1 : ℕ) : ℝ) * (ε / 2) := by push_cast; ring
  simpa [hH0, hHn] using htele (Fintype.card V) le_rfl

/-- **Solan's Theorem 6 (Continuity of reachability values in Markov chains, `main.tex:786–794`)**:
If two finite Markov chains `P` and `Q` on `V` have the same absorbing target set `T` and
relative transition distance at most `ε ≥ 0`, then for every vertex `v`,
`|reachSetProb P T v - reachSetProb Q T v| ≤ 4 * Fintype.card V * ε`. -/
theorem solan_continuity_reachability {P Q : V → V → ℝ}
    (hP : IsStochastic P) (hQ : IsStochastic Q)
    {T : Finset V} (hTP : ∀ t ∈ T, P t t = 1) (hTQ : ∀ t ∈ T, Q t t = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hrel : ∀ v w, RelClose ε (P v w) (Q v w)) (v : V) :
    |reachSetProb P T v - reachSetProb Q T v| ≤ 4 * (Fintype.card V : ℝ) * ε := by
  have htight := solan_continuity_reachability_tight hP hQ hTP hTQ hε hrel v
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Tight extension of Solan's continuity theorem to arbitrary `[0, 1]`-valued terminal reward
functions `μ` via layer-cake decomposition: `|E(P)[μ] - E(Q)[μ]| ≤ (|V| / 2) * ε`. -/
theorem solan_continuity_expectedReward_tight {P Q : V → V → ℝ}
    (hP : IsStochastic P) (hQ : IsStochastic Q)
    {T : Finset V} (hTP : ∀ t ∈ T, P t t = 1) (hTQ : ∀ t ∈ T, Q t t = 1)
    (μ : V → ℝ) (hμ0 : ∀ t ∈ T, 0 ≤ μ t) (hμ1 : ∀ t ∈ T, μ t ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hrel : ∀ v w, RelClose ε (P v w) (Q v w)) (v : V) :
    |expectedReward P T μ v - expectedReward Q T μ v| ≤ (Fintype.card V : ℝ) * (ε / 2) := by
  classical
  have hgen : ∀ (S : Finset V) (f : V → ℝ) (B : ℝ),
      S ⊆ T → (∀ t ∈ S, 0 ≤ f t ∧ f t ≤ B) → 0 ≤ B →
      |expectedReward P S f v - expectedReward Q S f v| ≤ B * ((Fintype.card V : ℝ) * (ε / 2)) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro f B hST hf hB
      by_cases hSne : S.Nonempty
      · obtain ⟨t₀, ht₀S, ht₀min⟩ := S.exists_min_image f hSne
        let c := f t₀
        have hc0 : 0 ≤ c := (hf t₀ ht₀S).1
        have hcB : c ≤ B := (hf t₀ ht₀S).2
        let S' := S.filter fun t => c < f t
        have hS'sub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩
          intro heq
          have : t₀ ∈ S' := heq ▸ ht₀S
          exact lt_irrefl c (Finset.mem_filter.mp this).2
        have hsplit : ∀ (R : V → V → ℝ),
            expectedReward R S f v =
              c * reachSetProb R S v + expectedReward R S' (fun t => f t - c) v := by
          intro R
          rw [expectedReward_eq_sum_terminals, reachSetProb_eq_sum,
            expectedReward_eq_sum_terminals, Finset.mul_sum]
          have hS'eq : ∑ t ∈ S', reachAbsorbingProb R v t * (f t - c) =
              ∑ t ∈ S, reachAbsorbingProb R v t * (f t - c) := by
            rw [Finset.sum_subset (Finset.filter_subset _ S)]
            intro t htS htS'
            have hle : f t ≤ c := not_lt.mp (fun h => htS' (Finset.mem_filter.mpr ⟨htS, h⟩))
            have hge : c ≤ f t := ht₀min t htS
            have heq : f t = c := le_antisymm hle hge
            simp [heq]
          rw [hS'eq, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hsplit P, hsplit Q]
        have hrearr :
            (c * reachSetProb P S v + expectedReward P S' (fun t => f t - c) v) -
            (c * reachSetProb Q S v + expectedReward Q S' (fun t => f t - c) v) =
            c * (reachSetProb P S v - reachSetProb Q S v) +
            (expectedReward P S' (fun t => f t - c) v -
              expectedReward Q S' (fun t => f t - c) v) := by ring
        rw [hrearr]
        have h1 : |c * (reachSetProb P S v - reachSetProb Q S v)| ≤
            c * ((Fintype.card V : ℝ) * (ε / 2)) := by
          rw [abs_mul, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left
            (solan_continuity_reachability_tight hP hQ (fun t ht => hTP t (hST ht))
              (fun t ht => hTQ t (hST ht)) hε hrel v) hc0
        have h2 : |expectedReward P S' (fun t => f t - c) v -
            expectedReward Q S' (fun t => f t - c) v| ≤
            (B - c) * ((Fintype.card V : ℝ) * (ε / 2)) :=
          ih S' hS'sub (fun t => f t - c) (B - c) ((Finset.filter_subset _ S).trans hST)
            (fun t ht => ⟨by linarith [(Finset.mem_filter.mp ht).2],
              by linarith [(hf t (Finset.mem_of_mem_filter t ht)).2]⟩)
            (by linarith)
        calc |c * (reachSetProb P S v - reachSetProb Q S v) +
                (expectedReward P S' (fun t => f t - c) v -
                  expectedReward Q S' (fun t => f t - c) v)|
            ≤ |c * (reachSetProb P S v - reachSetProb Q S v)| +
                |expectedReward P S' (fun t => f t - c) v -
                  expectedReward Q S' (fun t => f t - c) v| := abs_add_le _ _
          _ ≤ c * ((Fintype.card V : ℝ) * (ε / 2)) +
                (B - c) * ((Fintype.card V : ℝ) * (ε / 2)) := add_le_add h1 h2
          _ = B * ((Fintype.card V : ℝ) * (ε / 2)) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        rw [expectedReward_empty, expectedReward_empty, sub_self, abs_zero]
        have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
        positivity
  simpa using hgen T μ 1 Finset.Subset.rfl (fun t ht => ⟨hμ0 t ht, hμ1 t ht⟩) zero_le_one

/-- Extension of Solan's Theorem 6 to arbitrary `[0, 1]`-valued terminal reward functions `μ`
via layer-cake decomposition into threshold target subsets `S ⊆ T`. -/
theorem solan_continuity_expectedReward {P Q : V → V → ℝ}
    (hP : IsStochastic P) (hQ : IsStochastic Q)
    {T : Finset V} (hTP : ∀ t ∈ T, P t t = 1) (hTQ : ∀ t ∈ T, Q t t = 1)
    (μ : V → ℝ) (hμ0 : ∀ t ∈ T, 0 ≤ μ t) (hμ1 : ∀ t ∈ T, μ t ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hrel : ∀ v w, RelClose ε (P v w) (Q v w)) (v : V) :
    |expectedReward P T μ v - expectedReward Q T μ v| ≤ 4 * (Fintype.card V : ℝ) * ε := by
  have htight := solan_continuity_expectedReward_tight hP hQ hTP hTQ μ hμ0 hμ1 hε hrel v
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

end SolanContinuity

end Papers.arxiv_2508_15356
