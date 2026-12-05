module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.BravermanMosselPrep
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Braverman–Mossel Maximum Displacement Bound (`theo:log`)

This module proves Theorem 2 (`theo:log`, originally Braverman–Mossel 2008, Theorem 2.3) of
`arXiv:2502.00841` unconditionally under standard Lean axioms: under the noisy pairwise prediction
model (`IsNoisyPredictionModel`) with hidden permutation `σStar`, bias `ε ∈ (0, 1/2)`, and any
`α > 0`, every `s`-optimal permutation `π` satisfies
`posDisplacement σStar π ≤ 640 * (α + 1) * ε⁻¹ ^ 4 * Real.log n`
except with probability at most `n ^ (-α)`.

## Main definitions

- `Papers.arxiv_2502_00841.nswrDisplacementBound`: explicit displacement constant
  `640 * (α + 1) * ε⁻¹ ^ 4 * Real.log n`.

## Main results

- `Papers.arxiv_2502_00841.nswr_max_displacement_bound`: explicit-constant unconditional proof
  of `theo:log` with failure probability at most `n ^ (-α)`.
- `Papers.arxiv_2502_00841.theorem_log`: existential-constant statement matching Theorem 2
  (`theo:log`) of `arXiv:2502.00841`.
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-! ### High-Probability Events `E₁` (Interval Queries) and `E₂` (Window Inversions) -/

/-- Interval length threshold `L₁ = ⌈2 (α + 5) ln n / ε²⌉`. -/
private noncomputable def intervalThreshold (n : ℕ) (α ε : ℝ) : ℕ :=
  Nat.ceil (2 * (α + 5) * Real.log n / ε ^ 2)

/-- Right-side interval pairs `{(x, y) : a ≤ y < b}` for `x < a < b ≤ n`. -/
private def rightIntervalPairs (n x a b : ℕ) : Finset (UpperPair n) :=
  (Finset.univ : Finset (UpperPair n)).filter fun p ↦
    p.1.1.val = x ∧ a ≤ p.1.2.val ∧ p.1.2.val < b

/-- Left-side interval pairs `{(y, x) : a ≤ y < b}` for `a < b ≤ x < n`. -/
private def leftIntervalPairs (n x a b : ℕ) : Finset (UpperPair n) :=
  (Finset.univ : Finset (UpperPair n)).filter fun p ↦
    p.1.2.val = x ∧ a ≤ p.1.1.val ∧ p.1.1.val < b

private theorem card_rightIntervalPairs {n x a b : ℕ} (hxa : x < a) (hab : a ≤ b) (hbn : b ≤ n) :
    (rightIntervalPairs n x a b).card = b - a := by
  have hxlt : x < n := by omega
  rw [← Finset.card_range (b - a)]
  refine Finset.card_bij (fun (p : UpperPair n) _ ↦ p.1.2.val - a) ?_ ?_ ?_
  · intro p hp
    simp only [rightIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_range.mpr (by omega)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [rightIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro t ht
    rw [Finset.mem_range] at ht
    let p : UpperPair n := ⟨(⟨x, hxlt⟩, ⟨a + t, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩
    refine ⟨p, ?_, by dsimp only [p]; omega⟩
    simp only [rightIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and, p]
    omega

private theorem card_leftIntervalPairs {n x a b : ℕ} (hab : a ≤ b) (hbx : b ≤ x) (hxn : x < n) :
    (leftIntervalPairs n x a b).card = b - a := by
  rw [← Finset.card_range (b - a)]
  refine Finset.card_bij (fun (p : UpperPair n) _ ↦ p.1.1.val - a) ?_ ?_ ?_
  · intro p hp
    simp only [leftIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_range.mpr (by omega)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [leftIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro t ht
    rw [Finset.mem_range] at ht
    let p : UpperPair n := ⟨(⟨a + t, by omega⟩, ⟨x, hxn⟩), Fin.mk_lt_mk.mpr (by omega)⟩
    refine ⟨p, ?_, by dsimp only [p]; omega⟩
    simp only [leftIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and, p]
    omega

/-- Bad event `¬E₁`: some element `x` and interval `[a, b)` of length `≥ L₁` strictly to one side
of `x` fails to have query sum `> ε (b - a)`. -/
private def badIntervalEvent {Ω : Type*} {n : ℕ} (q : Ω → QueryMatrix n) (α ε : ℝ) : Set Ω :=
  (⋃ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      (fun t ↦ t.1.val < t.2.1.val ∧ t.2.1.val ≤ t.2.2.val ∧
        intervalThreshold n α ε ≤ t.2.2.val + 1 - t.2.1.val),
    {ω | ∑ p ∈ rightIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1),
      ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * ((t.2.2.val + 1 - t.2.1.val : ℕ) : ℝ)}) ∪
  (⋃ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      (fun t ↦ t.2.1.val ≤ t.2.2.val ∧ t.2.2.val < t.1.val ∧
        intervalThreshold n α ε ≤ t.2.2.val + 1 - t.2.1.val),
    {ω | ∑ p ∈ leftIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1),
      ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * ((t.2.2.val + 1 - t.2.1.val : ℕ) : ℝ)})

/-- `Pr[¬E₁] ≤ (1 / 2) * n ^ (-α)` for `n ≥ 2` and `α > 0`. -/
private theorem measureReal_badIntervalEvent_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ 1 ε q) {α : ℝ} (hn : 2 ≤ n) :
    μ.real (badIntervalEvent q α ε) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure μ := h.isProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let TR := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t ↦
    t.1.val < t.2.1.val ∧ t.2.1.val ≤ t.2.2.val ∧
      intervalThreshold n α ε ≤ t.2.2.val + 1 - t.2.1.val
  let TL := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t ↦
    t.2.1.val ≤ t.2.2.val ∧ t.2.2.val < t.1.val ∧
      intervalThreshold n α ε ≤ t.2.2.val + 1 - t.2.1.val
  have hsingle : ∀ (S : Finset (UpperPair n)),
      intervalThreshold n α ε ≤ S.card →
      μ.real {ω | ∑ p ∈ S, ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * (S.card : ℝ)} ≤
        (n : ℝ) ^ (-(α + 5)) := by
    intro S hS
    refine (hoeffding_query_sum_le_eps h S).trans ?_
    rw [Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    have hL : 2 * (α + 5) * Real.log (n : ℝ) / ε ^ 2 ≤ (S.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hS)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos h.eps_pos
    have hmul : 2 * (α + 5) * Real.log (n : ℝ) ≤ ε ^ 2 * (S.card : ℝ) := by
      have := (div_le_iff₀ hε2).mp hL
      linarith
    linarith
  have hR : μ.real (⋃ t ∈ TR,
      {ω | ∑ p ∈ rightIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1),
        ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * ((t.2.2.val + 1 - t.2.1.val : ℕ) : ℝ)}) ≤
      (n : ℝ) ^ 3 * (n : ℝ) ^ (-(α + 5)) := by
    refine (measureReal_biUnion_finset_le TR _).trans ?_
    calc ∑ t ∈ TR, μ.real {ω | ∑ p ∈ rightIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1),
            ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * ((t.2.2.val + 1 - t.2.1.val : ℕ) : ℝ)}
        ≤ ∑ _t ∈ TR, (n : ℝ) ^ (-(α + 5)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          simp only [TR, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hc : (rightIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1)).card =
              t.2.2.val + 1 - t.2.1.val :=
            card_rightIntervalPairs ht.1 (by omega) (by have := t.2.2.isLt; omega)
          rw [← hc]
          exact hsingle _ (by omega)
      _ = (TR.card : ℝ) * (n : ℝ) ^ (-(α + 5)) := by simp
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ (-(α + 5)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
          have hcard : TR.card ≤ n ^ 3 := by
            calc TR.card ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card :=
                  Finset.card_filter_le _ _
              _ = n ^ 3 := by simp [pow_succ, mul_assoc]
          exact_mod_cast hcard
  have hL : μ.real (⋃ t ∈ TL,
      {ω | ∑ p ∈ leftIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1),
        ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * ((t.2.2.val + 1 - t.2.1.val : ℕ) : ℝ)}) ≤
      (n : ℝ) ^ 3 * (n : ℝ) ^ (-(α + 5)) := by
    refine (measureReal_biUnion_finset_le TL _).trans ?_
    calc ∑ t ∈ TL, μ.real {ω | ∑ p ∈ leftIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1),
            ((q ω).val p.1.1 p.1.2 : ℝ) ≤ ε * ((t.2.2.val + 1 - t.2.1.val : ℕ) : ℝ)}
        ≤ ∑ _t ∈ TL, (n : ℝ) ^ (-(α + 5)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          simp only [TL, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hc : (leftIntervalPairs n t.1.val t.2.1.val (t.2.2.val + 1)).card =
              t.2.2.val + 1 - t.2.1.val :=
            card_leftIntervalPairs (by omega) (by omega) t.1.isLt
          rw [← hc]
          exact hsingle _ (by omega)
      _ = (TL.card : ℝ) * (n : ℝ) ^ (-(α + 5)) := by simp
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ (-(α + 5)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
          have hcard : TL.card ≤ n ^ 3 := by
            calc TL.card ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card :=
                  Finset.card_filter_le _ _
              _ = n ^ 3 := by simp [pow_succ, mul_assoc]
          exact_mod_cast hcard
  calc μ.real (badIntervalEvent q α ε)
      ≤ μ.real (⋃ t ∈ TR, _) + μ.real (⋃ t ∈ TL, _) := measureReal_union_le _ _
    _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ (-(α + 5)) + (n : ℝ) ^ 3 * (n : ℝ) ^ (-(α + 5)) :=
        add_le_add hR hL
    _ = 2 * ((n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(α + 5))) := by
        rw [Real.rpow_ofNat]; ring
    _ = 2 * (n : ℝ) ^ ((-2 : ℝ) + (-α)) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring
    _ = 2 * (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-α) := by
        rw [Real.rpow_add hn_pos]; ring
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hrp : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_ofNat]
        rw [hrp]
        have hinv : ((n : ℝ) ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
        linarith

/-- Window-inversion threshold `K₀(M)` for `E₂`. -/
private noncomputable def invThreshold (n M : ℕ) (α ε : ℝ) : ℝ :=
  ((4 * Real.log 2 + 2 * Real.log (2 / ε ^ 2)) * (M : ℝ) + (α + 3) * Real.log (n : ℝ)) / ε ^ 2

/-- Candidate value window `V(k, M)` for elements appearing in positions
`[k + 1 - M, min (n - 1) (k + M)]` of a permutation with displacement at most `M`. -/
private def valueWindow (n k M : ℕ) : Finset (Fin n) :=
  let u := k + 1 - M
  let v := min (n - 1) (k + M)
  Finset.univ.filter fun y : Fin n ↦ u - M ≤ y.val ∧ y.val ≤ v + M

private theorem card_valueWindow_le (n k M : ℕ) : (valueWindow n k M).card ≤ 4 * M := by
  let u := k + 1 - M
  let v := min (n - 1) (k + M)
  by_cases hM : M = 0
  · subst hM
    have hempty : valueWindow n k 0 = ∅ := by
      ext y
      simp only [valueWindow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      omega
    simp [hempty]
  · have hle : (valueWindow n k M).card ≤ (Finset.range (4 * M)).card := by
      refine Finset.card_le_card_of_injOn (fun y : Fin n ↦ y.val - (u - M)) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, valueWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_coe, valueWindow, Finset.mem_filter, Finset.mem_univ,
          true_and] at hy₁ hy₂
        dsimp only at heq
        exact Fin.ext (by omega)
    simpa only [Finset.card_range] using hle

/-- All length-`L` duplicate-free lists inside `valueWindow n k M` with at least `K₀(M)`
inversions. -/
private noncomputable def highInvLists (n k M : ℕ) (α ε : ℝ) : Finset (List (Fin n)) :=
  let L := min (n - 1) (k + M) + 1 - (k + 1 - M)
  ((valueWindow n k M).powersetCard L).biUnion fun W ↦
    (orderings W).filter fun w ↦ invThreshold n M α ε ≤ ((listInvPairs w).card : ℝ)

/-- Bad event `¬E₂`: for some cut `k < n` and displacement `1 ≤ M ≤ n`, some length-`L` list `w`
in `valueWindow n k M` with `≥ K₀(M)` inversions has non-positive inversion query sum. -/
private def badWindowInvEvent {Ω : Type*} {n : ℕ} (q : Ω → QueryMatrix n) (α ε : ℝ) : Set Ω :=
  ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
    ⋃ w ∈ highInvLists n p.1.val (p.2.val + 1) α ε,
      {ω | ∑ r ∈ listInvPairs w, ((q ω).val r.1.1 r.1.2 : ℝ) ≤ 0}

/-- `Pr[¬E₂] ≤ (1 / 2) * n ^ (-α)` for `n ≥ 2` and `α > 0`. -/
private theorem measureReal_badWindowInvEvent_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ 1 ε q) {α : ℝ} (hn : 2 ≤ n) :
    μ.real (badWindowInvEvent q α ε) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure μ := h.isProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := h.eps_pos
  have hε_lt : ε < 1 / 2 := h.eps_lt_half
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  let r : ℝ := Real.exp (-ε ^ 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr : ε ^ 2 / 2 ≤ 1 - r := by
    have := exp_neg_le_one_sub_half hε2_pos.le hε2_le
    linarith
  have hinv_r : 1 / (1 - r) ≤ 2 / ε ^ 2 := by
    rw [div_le_div_iff₀ (sub_pos.mpr hr1) hε2_pos]
    linarith
  have hpair : ∀ (k M : ℕ), 1 ≤ M →
      μ.real (⋃ w ∈ highInvLists n k M α ε,
          {ω | ∑ s ∈ listInvPairs w, ((q ω).val s.1.1 s.1.2 : ℝ) ≤ 0}) ≤
        (n : ℝ) ^ (-(α + 3)) := by
    intro k M hM
    let L := min (n - 1) (k + M) + 1 - (k + 1 - M)
    have hL_le : L ≤ 2 * M := by omega
    have hV_le : (valueWindow n k M).card ≤ 4 * M := card_valueWindow_le n k M
    let K0 := invThreshold n M α ε
    have hdisj : Set.PairwiseDisjoint (↑((valueWindow n k M).powersetCard L) : Set (Finset (Fin n)))
        (fun W ↦ (orderings W).filter fun w ↦ K0 ≤ ((listInvPairs w).card : ℝ)) := by
      intro W₁ _ W₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1 := (mem_orderings_iff.mp (Finset.mem_filter.mp hw₁).1).2
      have h2 := (mem_orderings_iff.mp (Finset.mem_filter.mp hw₂).1).2
      exact hne (h1.symm.trans h2)
    refine (measureReal_biUnion_finset_le (highInvLists n k M α ε) _).trans ?_
    calc ∑ w ∈ highInvLists n k M α ε,
            μ.real {ω | ∑ s ∈ listInvPairs w, ((q ω).val s.1.1 s.1.2 : ℝ) ≤ 0}
        ≤ ∑ w ∈ highInvLists n k M α ε, Real.exp (-2 * ε ^ 2 * ((listInvPairs w).card : ℝ)) :=
          Finset.sum_le_sum fun w _ ↦ hoeffding_query_sum_le_zero h (listInvPairs w)
      _ = ∑ W ∈ (valueWindow n k M).powersetCard L,
            ∑ w ∈ (orderings W).filter (fun w ↦ K0 ≤ ((listInvPairs w).card : ℝ)),
              Real.exp (-2 * ε ^ 2 * ((listInvPairs w).card : ℝ)) := by
          unfold highInvLists
          exact Finset.sum_biUnion hdisj
      _ ≤ ∑ W ∈ (valueWindow n k M).powersetCard L,
            Real.exp (-ε ^ 2 * K0) * (1 / (1 - r)) ^ L := by
          refine Finset.sum_le_sum fun W hW ↦ ?_
          have hWcard : W.card = L := (Finset.mem_powersetCard.mp hW).2
          calc ∑ w ∈ (orderings W).filter (fun w ↦ K0 ≤ ((listInvPairs w).card : ℝ)),
                  Real.exp (-2 * ε ^ 2 * ((listInvPairs w).card : ℝ))
              ≤ ∑ w ∈ (orderings W).filter (fun w ↦ K0 ≤ ((listInvPairs w).card : ℝ)),
                  Real.exp (-ε ^ 2 * K0) * r ^ (listInvPairs w).card := by
                refine Finset.sum_le_sum fun w hw ↦ ?_
                have hK : K0 ≤ ((listInvPairs w).card : ℝ) := (Finset.mem_filter.mp hw).2
                have hpow : r ^ (listInvPairs w).card =
                    Real.exp (-ε ^ 2 * ((listInvPairs w).card : ℝ)) := by
                  simp only [r, ← Real.exp_nat_mul]
                  congr 1; ring
                rw [hpow, ← Real.exp_add]
                exact Real.exp_le_exp.mpr (by nlinarith)
            _ = Real.exp (-ε ^ 2 * K0) *
                  ∑ w ∈ (orderings W).filter (fun w ↦ K0 ≤ ((listInvPairs w).card : ℝ)),
                    r ^ (listInvPairs w).card := by rw [Finset.mul_sum]
            _ ≤ Real.exp (-ε ^ 2 * K0) * ∑ w ∈ orderings W, r ^ (listInvPairs w).card := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ pow_nonneg hr0 _)
            _ ≤ Real.exp (-ε ^ 2 * K0) * (1 / (1 - r)) ^ L := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                rw [← hWcard]
                exact sum_rpow_card_listInvPairs_le W hr0 hr1
      _ = (((valueWindow n k M).powersetCard L).card : ℝ) *
            (Real.exp (-ε ^ 2 * K0) * (1 / (1 - r)) ^ L) := by simp
      _ ≤ (2 : ℝ) ^ (4 * M) * (Real.exp (-ε ^ 2 * K0) * (2 / ε ^ 2) ^ (2 * M)) := by
          have hsub_pow : (valueWindow n k M).powersetCard L ⊆ (valueWindow n k M).powerset :=
            fun W hW ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hW).1
          have hsub_card : ((valueWindow n k M).powersetCard L).card ≤ 2 ^ (4 * M) := by
            calc ((valueWindow n k M).powersetCard L).card
                ≤ (valueWindow n k M).powerset.card := Finset.card_le_card hsub_pow
              _ = 2 ^ (valueWindow n k M).card := Finset.card_powerset _
              _ ≤ 2 ^ (4 * M) := Nat.pow_le_pow_right (by omega) hV_le
          have h1 : (((valueWindow n k M).powersetCard L).card : ℝ) ≤ (2 : ℝ) ^ (4 * M) := by
            exact_mod_cast hsub_card
          have hge1 : (1 : ℝ) ≤ 2 / ε ^ 2 := by
            rw [one_le_div hε2_pos]; linarith
          have hpow : (1 / (1 - r)) ^ L ≤ (2 / ε ^ 2) ^ (2 * M) := by
            calc (1 / (1 - r)) ^ L
                ≤ (2 / ε ^ 2) ^ L := pow_le_pow_left₀ (by positivity) hinv_r L
              _ ≤ (2 / ε ^ 2) ^ (2 * M) := pow_le_pow_right₀ hge1 hL_le
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ (-(α + 3)) := by
          have h2pos : (0 : ℝ) < 2 / ε ^ 2 := by positivity
          have hpow1 : (2 : ℝ) ^ (4 * M) = Real.exp ((4 * (M : ℝ)) * Real.log 2) := by
            conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
          have hpow2 : (2 / ε ^ 2) ^ (2 * M) =
              Real.exp ((2 * (M : ℝ)) * Real.log (2 / ε ^ 2)) := by
            conv_lhs => rw [← Real.exp_log h2pos]
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
          rw [hpow1, hpow2, ← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hn_pos]
          congr 1
          dsimp only [K0, invThreshold]
          field_simp
          ring
  refine (measureReal_biUnion_finset_le (Finset.univ : Finset (Fin n × Fin n)) _).trans ?_
  calc ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          μ.real (⋃ w ∈ highInvLists n p.1.val (p.2.val + 1) α ε,
            {ω | ∑ s ∈ listInvPairs w, ((q ω).val s.1.1 s.1.2 : ℝ) ≤ 0})
      ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)), (n : ℝ) ^ (-(α + 3)) :=
        Finset.sum_le_sum fun p _ ↦ hpair p.1.val (p.2.val + 1) (Nat.succ_pos _)
    _ = ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(α + 3)) := by simp [sq]
    _ = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-α) := by
        rw [← Real.rpow_ofNat (n : ℝ) 2, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num; ring
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [Real.rpow_neg_one]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hn2
        linarith

/-! ### Deterministic Contradiction under `E₁ ∧ E₂` and Main Theorem (`theo:log`) -/

/-- Explicit Braverman–Mossel displacement bound `640 * (α + 1) * ε⁻¹ ^ 4 * Real.log n`. -/
noncomputable def nswrDisplacementBound (n : ℕ) (α ε : ℝ) : ℝ :=
  640 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ)

/-- Closed-form formula for `nswrDisplacementBound`. -/
theorem nswrDisplacementBound_eq (n : ℕ) (α ε : ℝ) :
    nswrDisplacementBound n α ε = 640 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
  rfl

/-- Under `E₁`, a large displacement `M ≥ L₁ + 2` forces some cut `k < n` to have
`r(k) > (ε / 4) * (M - 1)`. -/
private theorem exists_large_cut_of_E1 {n : ℕ} {q : QueryMatrix n} {π : Equiv.Perm (Fin n)}
    {α ε : ℝ} (hopt : IsSOptimal q π) (hn : 2 ≤ n)
    (hsmall : intervalThreshold n α ε + 1 < posDisplacement 1 π)
    (hE₁ : ∀ (x a b : ℕ),
      (x < a ∧ a < b ∧ b ≤ n ∧ intervalThreshold n α ε ≤ b - a →
        ε * ((b - a : ℕ) : ℝ) < ∑ p ∈ rightIntervalPairs n x a b, (q.val p.1.1 p.1.2 : ℝ)) ∧
      (a < b ∧ b ≤ x ∧ x < n ∧ intervalThreshold n α ε ≤ b - a →
        ε * ((b - a : ℕ) : ℝ) < ∑ p ∈ leftIntervalPairs n x a b, (q.val p.1.1 p.1.2 : ℝ))) :
    ∃ k : ℕ, k < n ∧
      (ε / 4) * ((posDisplacement 1 π - 1 : ℕ) : ℝ) < ((crossLeft π k).card : ℝ) := by
  set M := posDisplacement 1 π
  obtain ⟨x, hxM⟩ := exists_eq_posDisplacement (by omega : 0 < n) 1 π
  change Int.natAbs ((x.val : ℤ) - ((π.symm x).val : ℤ)) = M at hxM
  by_cases hlt : x.val < (π.symm x).val
  · set a := x.val + 1
    set b := (π.symm x).val
    have hba : b - a = M - 1 := by omega
    have hL1 : intervalThreshold n α ε ≤ b - a := by omega
    have hsum_F_gt : ε * ((b - a : ℕ) : ℝ) <
        ∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ y.val ∧ y.val < b), (q.val x y : ℝ) := by
      have h1 := (hE₁ x.val a b).1 ⟨by omega, by omega, le_of_lt (π.symm x).isLt, hL1⟩
      refine h1.trans_eq ?_
      refine Finset.sum_bij (fun (p : UpperPair n) _ ↦ p.1.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [rightIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, hp.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [rightIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Subtype.ext (Prod.ext (Fin.ext (by omega)) heq)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let p : UpperPair n := ⟨(x, y), show x.val < y.val by omega⟩
        refine ⟨p, ?_, rfl⟩
        simp only [rightIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and, p]
        exact ⟨hy.1, hy.2⟩
      · intro p hp
        simp only [rightIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hx_eq : p.1.1 = x := Fin.ext hp.1
        rw [hx_eq]
    have hsum_B_le : ∑ y ∈ Finset.univ.filter
          (fun y : Fin n ↦ a ≤ (π.symm y).val ∧ (π.symm y).val < b), q.val x y ≤ 0 :=
      sum_query_le_zero_of_isSOptimal_right hopt (by omega)
    have hdiff := sum_diff_interval_le_cross π (fun y ↦ q.val x y)
      (fun y ↦ q.abs_val_le_one x y) (a := a) (b := b) (by omega)
    have hsum_F_le : (∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ y.val ∧ y.val < b),
        (q.val x y : ℝ)) ≤
        2 * (((crossLeft π (a - 1)).card : ℝ) + ((crossLeft π (b - 1)).card : ℝ)) := by
      have hZ : ∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ y.val ∧ y.val < b), q.val x y ≤
          2 * ((crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card : ℤ) := by omega
      exact_mod_cast hZ
    have hsum_cross : ε * ((M - 1 : ℕ) : ℝ) <
        2 * (((crossLeft π (a - 1)).card : ℝ) + ((crossLeft π (b - 1)).card : ℝ)) := by
      rw [← hba]; linarith
    by_cases hcmp : (crossLeft π (a - 1)).card ≤ (crossLeft π (b - 1)).card
    · refine ⟨b - 1, by have := (π.symm x).isLt; omega, ?_⟩
      have hcmpR : ((crossLeft π (a - 1)).card : ℝ) ≤ ((crossLeft π (b - 1)).card : ℝ) := by
        exact_mod_cast hcmp
      linarith
    · refine ⟨a - 1, by have := x.isLt; omega, ?_⟩
      have hcmpR : ((crossLeft π (b - 1)).card : ℝ) ≤ ((crossLeft π (a - 1)).card : ℝ) := by
        exact_mod_cast le_of_not_ge hcmp
      linarith
  · have hgt : (π.symm x).val < x.val := by omega
    set a := (π.symm x).val + 1
    set b := x.val
    have hba : b - a = M - 1 := by omega
    have hL1 : intervalThreshold n α ε ≤ b - a := by omega
    have hsum_F_gt : ε * ((b - a : ℕ) : ℝ) <
        ∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ y.val ∧ y.val < b), (q.val y x : ℝ) := by
      have h1 := (hE₁ x.val a b).2 ⟨by omega, le_rfl, x.isLt, hL1⟩
      refine h1.trans_eq ?_
      refine Finset.sum_bij (fun (p : UpperPair n) _ ↦ p.1.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [leftIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, hp.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [leftIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Subtype.ext (Prod.ext heq (Fin.ext (by omega)))
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let p : UpperPair n := ⟨(y, x), show y.val < x.val by omega⟩
        refine ⟨p, ?_, rfl⟩
        simp only [leftIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and, p]
        exact ⟨hy.1, hy.2⟩
      · intro p hp
        simp only [leftIntervalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hx_eq : p.1.2 = x := Fin.ext hp.1
        rw [hx_eq]
    have hsum_B_le : ∑ y ∈ Finset.univ.filter
          (fun y : Fin n ↦ a ≤ (π.symm y).val ∧ (π.symm y).val < b), q.val y x ≤ 0 := by
      have h1 := sum_query_le_zero_of_isSOptimal_left hopt (b := b) (by omega) (le_of_lt x.isLt)
      convert h1 using 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
      omega
    have hdiff := sum_diff_interval_le_cross π (fun y ↦ q.val y x)
      (fun y ↦ q.abs_val_le_one y x) (a := a) (b := b) (by omega)
    have hsum_F_le : (∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ y.val ∧ y.val < b),
        (q.val y x : ℝ)) ≤
        2 * (((crossLeft π (a - 1)).card : ℝ) + ((crossLeft π (b - 1)).card : ℝ)) := by
      have hZ : ∑ y ∈ Finset.univ.filter (fun y : Fin n ↦ a ≤ y.val ∧ y.val < b), q.val y x ≤
          2 * ((crossLeft π (a - 1)).card + (crossLeft π (b - 1)).card : ℤ) := by omega
      exact_mod_cast hZ
    have hsum_cross : ε * ((M - 1 : ℕ) : ℝ) <
        2 * (((crossLeft π (a - 1)).card : ℝ) + ((crossLeft π (b - 1)).card : ℝ)) := by
      rw [← hba]; linarith
    by_cases hcmp : (crossLeft π (a - 1)).card ≤ (crossLeft π (b - 1)).card
    · refine ⟨b - 1, by have := x.isLt; omega, ?_⟩
      have hcmpR : ((crossLeft π (a - 1)).card : ℝ) ≤ ((crossLeft π (b - 1)).card : ℝ) := by
        exact_mod_cast hcmp
      linarith
    · refine ⟨a - 1, by have := (π.symm x).isLt; omega, ?_⟩
      have hcmpR : ((crossLeft π (b - 1)).card : ℝ) ≤ ((crossLeft π (a - 1)).card : ℝ) := by
        exact_mod_cast le_of_not_ge hcmp
      linarith

/-- Every cut-crossing pair `(z, y) ∈ crossRight π k × crossLeft π k` creates an inversion inside
the window `[k + 1 - M, min (n - 1) (k + M)]`, yielding `r(k)² ≤ (listInvPairs w).card`. -/
private theorem sq_crossLeft_le_window_inversions {n : ℕ} (π : Equiv.Perm (Fin n))
    {k : ℕ} (hn : 2 ≤ n) (hkn : k < n) (hM1 : 1 ≤ posDisplacement 1 π) :
    let M := posDisplacement 1 π
    let u := k + 1 - M
    let v := min (n - 1) (k + M)
    (crossLeft π k).card * (crossLeft π k).card ≤ (listInvPairs (subperm π u v)).card := by
  intro M u v
  have huv : u ≤ v := by omega
  have hvn : v < n := by omega
  let w := subperm π u v
  have hw_len : w.length = v + 1 - u := subperm_length π huv hvn
  have hdisp : ∀ y : Fin n, Int.natAbs ((y.val : ℤ) - ((π.symm y).val : ℤ)) ≤ M :=
    fun y ↦ abs_sub_le_posDisplacement 1 π y
  have hprod : (crossLeft π k).card * (crossLeft π k).card =
      ((crossRight π k) ×ˢ (crossLeft π k)).card := by
    rw [Finset.card_product, card_crossLeft_eq_card_crossRight]
  rw [hprod]
  refine Finset.card_le_card_of_injOn
    (fun p : Fin n × Fin n ↦
      if hlt : p.1 < p.2 then (⟨(p.1, p.2), hlt⟩ : UpperPair n)
      else (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩ : UpperPair n)) ?_ ?_
  · intro ⟨z, y⟩ hzy
    simp only [Finset.mem_coe, Finset.mem_product, mem_crossRight, mem_crossLeft] at hzy
    have hlt : z < y := show z.val < y.val by omega
    simp only [hlt, ↓reduceDIte, Finset.mem_coe]
    rw [mem_listInvPairs]
    have hdy := hdisp y
    have hdz := hdisp z
    have hypos : u ≤ (π.symm y).val ∧ (π.symm y).val ≤ v := by omega
    have hzpos : u ≤ (π.symm z).val ∧ (π.symm z).val ≤ v := by omega
    let t₁ : Fin w.length := ⟨(π.symm y).val - u, by omega⟩
    let t₂ : Fin w.length := ⟨(π.symm z).val - u, by omega⟩
    have hw₁ : w[t₁.val] = y := by
      rw [subperm_getElem π huv hvn]
      have heq : (⟨u + t₁.val, by omega⟩ : Fin n) = π.symm y :=
        Fin.ext (by dsimp only [t₁]; omega)
      rw [heq, Equiv.apply_symm_apply]
    have hw₂ : w[t₂.val] = z := by
      rw [subperm_getElem π huv hvn]
      have heq : (⟨u + t₂.val, by omega⟩ : Fin n) = π.symm z :=
        Fin.ext (by dsimp only [t₂]; omega)
      rw [heq, Equiv.apply_symm_apply]
    refine ⟨t₁, t₂, ?_, ?_, Prod.ext hw₂.symm hw₁.symm⟩
    · change t₁.val < t₂.val; dsimp only [t₁, t₂]; omega
    · rw [hw₁, hw₂]; exact hlt
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, mem_crossRight, mem_crossLeft] at hp₁ hp₂
    have hlt₁ : p₁.1 < p₁.2 := show p₁.1.val < p₁.2.val by omega
    have hlt₂ : p₂.1 < p₂.2 := show p₂.1.val < p₂.2.val by omega
    simp only [hlt₁, hlt₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val heq

private theorem displacement_le_of_good {n : ℕ} {q : QueryMatrix n} {π : Equiv.Perm (Fin n)}
    {α ε : ℝ} (hopt : IsSOptimal q π) (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn : 2 ≤ n)
    (hE₁ : ∀ (x a b : ℕ),
      (x < a ∧ a < b ∧ b ≤ n ∧ intervalThreshold n α ε ≤ b - a →
        ε * ((b - a : ℕ) : ℝ) < ∑ p ∈ rightIntervalPairs n x a b, (q.val p.1.1 p.1.2 : ℝ)) ∧
      (a < b ∧ b ≤ x ∧ x < n ∧ intervalThreshold n α ε ≤ b - a →
        ε * ((b - a : ℕ) : ℝ) < ∑ p ∈ leftIntervalPairs n x a b, (q.val p.1.1 p.1.2 : ℝ)))
    (hE₂ : ∀ (k M : ℕ), k < n → 1 ≤ M → M ≤ n →
      ∀ w ∈ highInvLists n k M α ε, 0 < ∑ r ∈ listInvPairs w, (q.val r.1.1 r.1.2 : ℝ)) :
    (posDisplacement 1 π : ℝ) ≤ nswrDisplacementBound n α ε := by
  set M := posDisplacement 1 π
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : (1 / 2 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  have hεinv : (2 : ℝ) < ε⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hε0]; linarith
  have hεinv2 : (4 : ℝ) < ε⁻¹ ^ 2 := by nlinarith
  have hεinv4 : (16 : ℝ) < ε⁻¹ ^ 4 := by
    have : ε⁻¹ ^ 4 = (ε⁻¹ ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  -- Case 1: `M ≤ L₁ + 1`
  by_cases hsmall : M ≤ intervalThreshold n α ε + 1
  · have hM_le : (M : ℝ) ≤ 2 * (α + 5) * Real.log (n : ℝ) / ε ^ 2 + 2 := by
      have h1 : (M : ℝ) ≤ (intervalThreshold n α ε : ℝ) + 1 := by exact_mod_cast hsmall
      have hceil : (intervalThreshold n α ε : ℝ) < 2 * (α + 5) * Real.log (n : ℝ) / ε ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hdiv : 2 * (α + 5) * Real.log (n : ℝ) / ε ^ 2 =
        2 * (α + 5) * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
      rw [div_eq_mul_inv, inv_pow]; ring
    rw [hdiv] at hM_le
    unfold nswrDisplacementBound
    have h1 : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 4 := by nlinarith
    have h2 : (α + 5) ≤ 5 * (α + 1) := by linarith
    have h3 : (2 : ℝ) ≤ ε⁻¹ ^ 4 * Real.log (n : ℝ) := by nlinarith
    nlinarith
  -- Case 2: `n ≤ ε⁻¹ ^ 4`
  by_cases hn_small : (n : ℝ) ≤ ε⁻¹ ^ 4
  · have hMnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast posDisplacement_le_self_len 1 π
    unfold nswrDisplacementBound
    have hprod : ε⁻¹ ^ 4 ≤ 2 * (α + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
      have h2 : (1 : ℝ) ≤ (α + 1) * (2 * Real.log (n : ℝ)) := by nlinarith
      nlinarith
    linarith
  -- Case 3: `M ≥ L₁ + 2` and `ε⁻¹ ^ 4 < n`
  push Not at hsmall hn_small
  have hM2 : 2 ≤ M := by omega
  have hM_le_n : M ≤ n := posDisplacement_le_self_len 1 π
  obtain ⟨k, hkn, hrk⟩ := exists_large_cut_of_E1 hopt hn hsmall hE₁
  let u := k + 1 - M
  let v := min (n - 1) (k + M)
  have huv : u ≤ v := by omega
  have hvn : v < n := by omega
  let w := subperm π u v
  have hw_nd : w.Nodup := subperm_nodup π u v
  have hw_len : w.length = v + 1 - u := subperm_length π huv hvn
  have hinv_ge : (crossLeft π k).card * (crossLeft π k).card ≤ (listInvPairs w).card :=
    sq_crossLeft_le_window_inversions π hn hkn (by omega)
  have hw_sub : w.toFinset ⊆ valueWindow n k M := by
    intro y hy
    have hmem : y ∈ midSet π u v := by rwa [← subperm_toFinset π u v]
    rw [mem_midSet] at hmem
    have hdy : Int.natAbs ((y.val : ℤ) - ((π.symm y).val : ℤ)) ≤ M :=
      abs_sub_le_posDisplacement 1 π y
    simp only [valueWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hinv_lt : ((listInvPairs w).card : ℝ) < invThreshold n M α ε := by
    by_contra hge
    push Not at hge
    have hw_mem : w ∈ highInvLists n k M α ε := by
      unfold highInvLists
      rw [Finset.mem_biUnion]
      refine ⟨w.toFinset, Finset.mem_powersetCard.mpr
        ⟨hw_sub, by rw [List.toFinset_card_of_nodup hw_nd, hw_len]⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨mem_orderings_iff.mpr ⟨hw_nd, rfl⟩, hge⟩
    have hpos := hE₂ k M hkn (by omega) hM_le_n w hw_mem
    have hle0 : (∑ r ∈ listInvPairs w, (q.val r.1.1 r.1.2 : ℝ)) ≤ 0 := by
      have hZ := sum_listInvPairs_le_zero_of_isSOptimal hopt huv hvn
      exact_mod_cast hZ
    linarith
  have hM_sub : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
    have : M ≤ 2 * (M - 1) := by omega
    have hR : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hrk' : (ε / 8) * (M : ℝ) < ((crossLeft π k).card : ℝ) := by
    have : (ε / 8) * (M : ℝ) ≤ (ε / 4) * ((M - 1 : ℕ) : ℝ) := by nlinarith
    linarith
  have hsq : ((ε / 8) * (M : ℝ)) ^ 2 < invThreshold n M α ε := by
    have hpos_lhs : 0 ≤ (ε / 8) * (M : ℝ) := by positivity
    have h1 : ((ε / 8) * (M : ℝ)) ^ 2 < (((crossLeft π k).card : ℝ)) ^ 2 := by nlinarith
    have h2 : (((crossLeft π k).card : ℝ)) ^ 2 ≤ ((listInvPairs w).card : ℝ) := by
      have hR : (((crossLeft π k).card * (crossLeft π k).card : ℕ) : ℝ) ≤
          ((listInvPairs w).card : ℝ) := by exact_mod_cast hinv_ge
      push_cast at hR
      linarith
    linarith
  have hlog_eps : Real.log (2 / ε ^ 2) ≤ Real.log 2 + (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have hrew : 2 / ε ^ 2 = 2 * ε⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
    rw [hrew, Real.log_mul (by norm_num) (by positivity)]
    have hlog_lt : Real.log (ε⁻¹ ^ 4) < Real.log (n : ℝ) :=
      Real.log_lt_log (by positivity) hn_small
    have hlog4 : Real.log (ε⁻¹ ^ 4) = 2 * Real.log (ε⁻¹ ^ 2) := by
      rw [show ε⁻¹ ^ 4 = (ε⁻¹ ^ 2) ^ 2 by ring, Real.log_pow]; norm_num
    linarith
  have hcoeff : 4 * Real.log 2 + 2 * Real.log (2 / ε ^ 2) ≤ 7 * Real.log (n : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hK0_le : invThreshold n M α ε ≤
      ((α + 10) * Real.log (n : ℝ) * (M : ℝ)) * ε⁻¹ ^ 2 := by
    unfold invThreshold
    rw [div_eq_mul_inv, inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (4 * Real.log 2 + 2 * Real.log (2 / ε ^ 2)) * (M : ℝ) ≤
        7 * Real.log (n : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hcoeff hM_pos.le
    have h2 : (α + 3) * Real.log (n : ℝ) ≤ (α + 3) * Real.log (n : ℝ) * (M : ℝ) :=
      le_mul_of_one_le_right (by positivity) hM_ge1
    linarith
  have hquad : (M : ℝ) ^ 2 < 64 * (α + 10) * ε⁻¹ ^ 4 * Real.log (n : ℝ) * (M : ℝ) := by
    have hstep : ε ^ 2 / 64 * (M : ℝ) ^ 2 <
        ((α + 10) * Real.log (n : ℝ) * (M : ℝ)) * ε⁻¹ ^ 2 := by
      have : ((ε / 8) * (M : ℝ)) ^ 2 = ε ^ 2 / 64 * (M : ℝ) ^ 2 := by ring
      linarith
    have hmul := mul_lt_mul_of_pos_right hstep (show (0 : ℝ) < 64 * ε⁻¹ ^ 2 by positivity)
    have hlhs : ε ^ 2 / 64 * (M : ℝ) ^ 2 * (64 * ε⁻¹ ^ 2) = (M : ℝ) ^ 2 := by field_simp
    have hrhs : ((α + 10) * Real.log (n : ℝ) * (M : ℝ)) * ε⁻¹ ^ 2 * (64 * ε⁻¹ ^ 2) =
        64 * (α + 10) * ε⁻¹ ^ 4 * Real.log (n : ℝ) * (M : ℝ) := by ring
    linarith
  have hM_lt : (M : ℝ) < 64 * (α + 10) * ε⁻¹ ^ 4 * Real.log (n : ℝ) := by nlinarith
  unfold nswrDisplacementBound
  have h10 : 64 * (α + 10) ≤ 640 * (α + 1) := by linarith
  have hfac : 0 ≤ ε⁻¹ ^ 4 * Real.log (n : ℝ) := by positivity
  nlinarith

/-- **Theorem 2 (`theo:log`, Braverman–Mossel 2008 Theorem 2.3)**: under the noisy pairwise
prediction model with hidden permutation `σStar` and bias `ε ∈ (0, 1/2)`, for every `α > 0` and
`n ≥ 2`, except with probability at most `n ^ (-α)` every `s`-optimal permutation `π` has maximum
position displacement at most `640 * (α + 1) * ε⁻¹ ^ 4 * Real.log n`. -/
theorem nswr_max_displacement_bound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ σStar ε q) {α : ℝ} (hα : 0 < α) (hn : 2 ≤ n) :
    μ.real {ω | ∃ π : Equiv.Perm (Fin n), IsSOptimal (q ω) π ∧
        nswrDisplacementBound n α ε < (posDisplacement σStar π : ℝ)} ≤
      (n : ℝ) ^ (-α) := by
  have : IsProbabilityMeasure μ := h.isProb
  let q' : Ω → QueryMatrix n := fun ω ↦ (q ω).relabel σStar
  have h' : IsNoisyPredictionModel μ 1 ε q' := h.relabel
  have hsub : {ω | ∃ π : Equiv.Perm (Fin n), IsSOptimal (q ω) π ∧
        nswrDisplacementBound n α ε < (posDisplacement σStar π : ℝ)} ⊆
      badIntervalEvent q' α ε ∪ badWindowInvEvent q' α ε := by
    intro ω hω
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    obtain ⟨hgood1, hgood2⟩ := hgood
    obtain ⟨π, hopt, hbig⟩ := hω
    let π' : Equiv.Perm (Fin n) := σStar.symm * π
    have hopt' : IsSOptimal (q' ω) π' := by
      rw [isSOptimal_relabel_iff]
      have heq : σStar * π' = π := by ext i; simp [π']
      rwa [heq]
    have hdisp_eq : posDisplacement σStar π = posDisplacement 1 π' := by
      have h1 := posDisplacement_mul_left σStar.symm σStar π
      have h2 : σStar.symm * σStar = 1 := by ext i; simp
      rw [h2] at h1
      exact h1.symm
    have hE₁ : ∀ (x a b : ℕ),
        (x < a ∧ a < b ∧ b ≤ n ∧ intervalThreshold n α ε ≤ b - a →
          ε * ((b - a : ℕ) : ℝ) <
            ∑ p ∈ rightIntervalPairs n x a b, ((q' ω).val p.1.1 p.1.2 : ℝ)) ∧
        (a < b ∧ b ≤ x ∧ x < n ∧ intervalThreshold n α ε ≤ b - a →
          ε * ((b - a : ℕ) : ℝ) <
            ∑ p ∈ leftIntervalPairs n x a b, ((q' ω).val p.1.1 p.1.2 : ℝ)) := by
      intro x a b
      constructor
      · rintro ⟨hxa, hab, hbn, hL⟩
        by_contra hle
        push Not at hle
        apply hgood1
        left
        refine Set.mem_iUnion₂.mpr ⟨(⟨x, by omega⟩, ⟨a, by omega⟩, ⟨b - 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hxa, by omega, by omega⟩
        · have hb1 : b - 1 + 1 = b := by omega
          change ∑ p ∈ rightIntervalPairs n x a (b - 1 + 1), ((q' ω).val p.1.1 p.1.2 : ℝ) ≤
            ε * ((b - 1 + 1 - a : ℕ) : ℝ)
          simpa only [hb1] using hle
      · rintro ⟨hab, hbx, hxn, hL⟩
        by_contra hle
        push Not at hle
        apply hgood1
        right
        refine Set.mem_iUnion₂.mpr ⟨(⟨x, hxn⟩, ⟨a, by omega⟩, ⟨b - 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, by omega, by omega⟩
        · have hb1 : b - 1 + 1 = b := by omega
          change ∑ p ∈ leftIntervalPairs n x a (b - 1 + 1), ((q' ω).val p.1.1 p.1.2 : ℝ) ≤
            ε * ((b - 1 + 1 - a : ℕ) : ℝ)
          simpa only [hb1] using hle
    have hE₂ : ∀ (k M : ℕ), k < n → 1 ≤ M → M ≤ n →
        ∀ w ∈ highInvLists n k M α ε,
          0 < ∑ r ∈ listInvPairs w, ((q' ω).val r.1.1 r.1.2 : ℝ) := by
      intro k M hkn hM1 hMn w hw
      by_contra hle
      push Not at hle
      apply hgood2
      refine Set.mem_iUnion₂.mpr ⟨(⟨k, hkn⟩, ⟨M - 1, by omega⟩), Finset.mem_univ _, ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨w, ?_, hle⟩
      have hM : M - 1 + 1 = M := by omega
      simpa only [hM] using hw
    have hle := displacement_le_of_good hopt' hα h.eps_pos h.eps_lt_half hn hE₁ hE₂
    rw [hdisp_eq] at hbig
    linarith
  calc μ.real {ω | ∃ π : Equiv.Perm (Fin n), IsSOptimal (q ω) π ∧
          nswrDisplacementBound n α ε < (posDisplacement σStar π : ℝ)}
      ≤ μ.real (badIntervalEvent q' α ε ∪ badWindowInvEvent q' α ε) := measureReal_mono hsub
    _ ≤ μ.real (badIntervalEvent q' α ε) + μ.real (badWindowInvEvent q' α ε) :=
        measureReal_union_le _ _
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) + (1 / 2 : ℝ) * (n : ℝ) ^ (-α) :=
        add_le_add (measureReal_badIntervalEvent_le h' hn)
          (measureReal_badWindowInvEvent_le h' hn)
    _ = (n : ℝ) ^ (-α) := by ring

/-- **Theorem 2 (`theo:log`, existential constant form)**: for every `α > 0` and `ε ∈ (0, 1/2)`,
there exists `c > 0` (namely `c = 640 * (α + 1) * ε⁻¹ ^ 4`, independent of `n` and `σStar`) such
that for every `n ≥ 2` and noisy prediction model with bias `ε`, except with probability at most
`n ^ (-α)` every `s`-optimal permutation `π` satisfies
`posDisplacement σStar π ≤ c * Real.log n`. -/
theorem theorem_log {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}, 2 ≤ n →
        ∀ {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {q : Ω → QueryMatrix n},
          IsNoisyPredictionModel μ σStar ε q →
          μ.real {ω | ∃ π : Equiv.Perm (Fin n), IsSOptimal (q ω) π ∧
              c * Real.log (n : ℝ) < (posDisplacement σStar π : ℝ)} ≤
            (n : ℝ) ^ (-α) := by
  refine ⟨640 * (α + 1) * ε⁻¹ ^ 4, by positivity, ?_⟩
  intro Ω _ n hn μ σStar q hmodel
  exact nswr_max_displacement_bound hmodel hα hn

/-- **Subset displacement bound calibrated to ambient size `n`**: on a noisy prediction model of
size `2 ≤ m ≤ n`, every `s`-optimal permutation has displacement at most
`nswrDisplacementBound n (β + 1) ε` except with probability at most `n ^ (-β)`. -/
theorem nswr_max_displacement_bound_of_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin m)} {ε : ℝ} {q : Ω → QueryMatrix m}
    (h : IsNoisyPredictionModel μ σStar ε q) {β : ℝ} (hβ : 0 < β) (hm : 2 ≤ m) (hmn : m ≤ n) :
    μ.real {ω | ∃ π : Equiv.Perm (Fin m), IsSOptimal (q ω) π ∧
        nswrDisplacementBound n (β + 1) ε < (posDisplacement σStar π : ℝ)} ≤
      (n : ℝ) ^ (-β) := by
  have : IsProbabilityMeasure μ := h.isProb
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast hmn)
  let γ : ℝ := β * Real.log (n : ℝ) / Real.log (m : ℝ)
  have hγ : 0 < γ := by positivity
  have hbound := nswr_max_displacement_bound h hγ hm
  have hdisp_le : nswrDisplacementBound m γ ε ≤ nswrDisplacementBound n (β + 1) ε := by
    unfold nswrDisplacementBound
    have hmul : (γ + 1) * Real.log (m : ℝ) = β * Real.log (n : ℝ) + Real.log (m : ℝ) := by
      dsimp only [γ]
      field_simp
    have hε4 : 0 ≤ (640 : ℝ) * ε⁻¹ ^ 4 := by have := h.eps_pos; positivity
    have h1 : 640 * (γ + 1) * ε⁻¹ ^ 4 * Real.log (m : ℝ) =
        640 * ε⁻¹ ^ 4 * ((γ + 1) * Real.log (m : ℝ)) := by ring
    have h2 : 640 * (β + 1 + 1) * ε⁻¹ ^ 4 * Real.log (n : ℝ) =
        640 * ε⁻¹ ^ 4 * ((β + 2) * Real.log (n : ℝ)) := by ring
    rw [h1, h2, hmul]
    refine mul_le_mul_of_nonneg_left ?_ hε4
    linarith
  have hrpow : (m : ℝ) ^ (-γ) = (n : ℝ) ^ (-β) := by
    rw [Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hn_pos]
    congr 1
    dsimp only [γ]
    field_simp
  have hsub : {ω | ∃ π : Equiv.Perm (Fin m), IsSOptimal (q ω) π ∧
        nswrDisplacementBound n (β + 1) ε < (posDisplacement σStar π : ℝ)} ⊆
      {ω | ∃ π : Equiv.Perm (Fin m), IsSOptimal (q ω) π ∧
        nswrDisplacementBound m γ ε < (posDisplacement σStar π : ℝ)} := by
    rintro ω ⟨π, hopt, hlt⟩
    exact ⟨π, hopt, lt_of_le_of_lt hdisp_le hlt⟩
  exact (measureReal_mono hsub).trans (hbound.trans_eq hrpow)

end Papers.arxiv_2502_00841
