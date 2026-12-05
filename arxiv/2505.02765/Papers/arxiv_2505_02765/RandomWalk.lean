module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine El-Hayek, Robert Elsässer, Stefan
   Schmid, "An Almost Tight Lower Bound for Plurality Consensus with Undecided State Dynamics in
   the Population Protocol Model", arXiv:2505.02765, https://arxiv.org/abs/2505.02765. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Azuma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Take
import CslibFrontier.Probability.BennettStep
import CslibFrontier.Probability.Freedman
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Random Walk Tail Bound (Lemma 3.2)

Formalization of Lemma 3.2 of `arXiv:2505.02765`, Section 3.

An integer-valued process `Y(t)` starting at `Y(0) = 0` whose one-step increments lie in
`{-1, 0, 1}` with conditional move probability `p(t) = P(+1) + P(-1) ≤ p` and conditional drift
`q(t) = P(+1) - P(-1) ≤ q` (allowing arbitrary history-dependent `p(t), q(t)`, including
`p(t) < q` and halted steps `p(t) = q(t) = 0`) is bounded directly via one-step moment-generating
function monotonicity, the scalar Bennett inequality (`CslibFrontier.Probability.BennettStep`),
and Ville's maximal supermartingale inequality (`CslibFrontier.Probability.Freedman`).

This yields both the sharp maximal tail bound `≤ n⁻⁴` (`adaptive_random_walk_upper_bound`) and
the verbatim Lemma 3.2 statement (`lemma_randomwalk`).
-/

public section

namespace Papers.arxiv_2505_02765

open Cslib.Probability Cslib.Probability.PMF InformationTheory
open scoped BigOperators ENNReal

/-! ### One-step MGF domination for `{-1, 0, 1}` increments -/

private theorem toOuterMeasure_three_way_sum {α : Type*} (μ : PMF α) (d : α → ℤ)
    (hmem : ∀ x ∈ μ.support, d x ∈ ({-1, 0, 1} : Set ℤ)) :
    ((μ.toOuterMeasure {x | d x = 1}).toReal) +
      ((μ.toOuterMeasure {x | d x = 0}).toReal) +
      ((μ.toOuterMeasure {x | d x = -1}).toReal) = 1 := by
  classical
  have hpart : ∀ x ∈ μ.support,
      x ∈ ({x | d x = 1} ∪ ({x | d x = 0} ∪ {x | d x = -1}) : Set α) := by
    intro x hx
    have hxm := hmem x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm
    rcases hxm with h | h | h <;> simp [h]
  have hd1 : Disjoint ({x | d x = 1} : Set α) ({x | d x = 0} ∪ {x | d x = -1}) := by
    rw [Set.disjoint_left]; intro x h1 h2
    simp only [Set.mem_ofPred_eq, Set.mem_union] at h1 h2
    omega
  have hd2 : Disjoint ({x | d x = 0} : Set α) ({x | d x = -1}) := by
    rw [Set.disjoint_left]; intro x h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  have hunion : μ.toOuterMeasure ({x | d x = 1} ∪ ({x | d x = 0} ∪ {x | d x = -1})) = 1 := by
    apply le_antisymm (toOuterMeasure_le_one μ _)
    rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · rw [Set.indicator_of_mem (hpart x hx)]
    · rw [(μ.apply_eq_zero_iff x).mpr hx]; simp
  have hadd : μ.toOuterMeasure ({x | d x = 1} ∪ ({x | d x = 0} ∪ {x | d x = -1})) =
      μ.toOuterMeasure {x | d x = 1} + μ.toOuterMeasure {x | d x = 0} +
        μ.toOuterMeasure {x | d x = -1} := by
    rw [toOuterMeasure_union_of_disjoint μ hd1, toOuterMeasure_union_of_disjoint μ hd2, add_assoc]
  rw [hadd] at hunion
  have htoReal := congrArg ENNReal.toReal hunion
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
      toOuterMeasure_ne_top _ _⟩) (toOuterMeasure_ne_top _ _),
    ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),
    ENNReal.toReal_one] at htoReal
  exact htoReal

private theorem tsum_mul_exp_three_way {α : Type*} (μ : PMF α) (d : α → ℤ)
    (hmem : ∀ x ∈ μ.support, d x ∈ ({-1, 0, 1} : Set ℤ)) (s : ℝ) :
    ∑' x : α, (μ x).toReal * Real.exp (s * (d x : ℝ)) =
      ((μ.toOuterMeasure {x | d x = 1}).toReal) * Real.exp s +
        ((μ.toOuterMeasure {x | d x = 0}).toReal) * 1 +
        ((μ.toOuterMeasure {x | d x = -1}).toReal) * Real.exp (-s) := by
  classical
  have hmeas_eq (v : ℤ) :
      ((μ.toOuterMeasure {x | d x = v}).toReal) =
        ∑' x : α, if d x = v then (μ x).toReal else 0 := by
    have hsumm : Summable fun x : α => if d x = v then (μ x).toReal else 0 :=
      Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
        (fun x => by split_ifs <;> simp [ENNReal.toReal_nonneg]) (summable_toReal μ)
    have henn : μ.toOuterMeasure {x | d x = v} =
        ENNReal.ofReal (∑' x : α, if d x = v then (μ x).toReal else 0) := by
      rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_tsum_of_nonneg
        (fun x => by split_ifs <;> positivity) hsumm]
      refine tsum_congr fun x => ?_
      by_cases hx : d x = v
      · simp [Set.indicator_of_mem, hx, ENNReal.ofReal_toReal (PMF.apply_ne_top μ x)]
      · simp [Set.indicator_of_notMem, hx]
    rw [henn, ENNReal.toReal_ofReal (tsum_nonneg fun x => by split_ifs <;> positivity)]
  have hsumm_v (v : ℤ) (c : ℝ) :
      Summable fun x : α => (if d x = v then (μ x).toReal else 0) * c :=
    (Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
      (fun x => by split_ifs <;> simp [ENNReal.toReal_nonneg]) (summable_toReal μ)).mul_right c
  rw [hmeas_eq 1, hmeas_eq 0, hmeas_eq (-1), ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right,
    ← (hsumm_v 1 _).tsum_add (hsumm_v 0 _),
    ← ((hsumm_v 1 _).add (hsumm_v 0 _)).tsum_add (hsumm_v (-1) _)]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ μ.support
  · have hxm := hmem x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm
    rcases hxm with h | h | h <;> simp [h]
  · rw [(μ.apply_eq_zero_iff x).mpr hx]; simp

private theorem one_step_mgf_domination {α : Type*} (μ : PMF α) (d : α → ℤ)
    {p_bar q_bar s : ℝ} (hp_bar0 : 0 ≤ p_bar) (hp_bar1 : p_bar ≤ 1)
    (hq_bar0 : 0 ≤ q_bar) (hq_le_p : q_bar ≤ p_bar) (hs : 0 ≤ s)
    (hmem : ∀ x ∈ μ.support, d x ∈ ({-1, 0, 1} : Set ℤ))
    (hp_le : ((μ.toOuterMeasure {x | d x = 1}).toReal) +
      ((μ.toOuterMeasure {x | d x = -1}).toReal) ≤ p_bar)
    (hq_le : ((μ.toOuterMeasure {x | d x = 1}).toReal) -
      ((μ.toOuterMeasure {x | d x = -1}).toReal) ≤ q_bar) :
    ∑' x : α, μ x * ENNReal.ofReal (Real.exp (s * ((d x : ℝ) - q_bar))) ≤
      ENNReal.ofReal (Real.exp ((p_bar - q_bar ^ 2) * (Real.exp s - 1 - s))) := by
  set a_pos := (μ.toOuterMeasure {x | d x = 1}).toReal
  set a_zero := (μ.toOuterMeasure {x | d x = 0}).toReal
  set a_neg := (μ.toOuterMeasure {x | d x = -1}).toReal
  have hsum1 : a_pos + a_zero + a_neg = 1 := toOuterMeasure_three_way_sum μ d hmem
  set pt := a_pos + a_neg
  set qt := a_pos - a_neg
  have hcosh : 0 ≤ (Real.exp s + Real.exp (-s)) / 2 - 1 := by
    have hmul : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have hsq : 0 ≤ (Real.exp s - 1) ^ 2 := sq_nonneg _
    have hpos : 0 < Real.exp s := Real.exp_pos s
    have hge : 2 ≤ Real.exp s + Real.exp (-s) := by
      have h1 : 2 * Real.exp s ≤ Real.exp s * Real.exp s + 1 := by nlinarith
      have h2 : Real.exp s * (Real.exp s + Real.exp (-s)) = Real.exp s * Real.exp s + 1 := by
        linarith
      nlinarith
    linarith
  have hsinh : 0 ≤ (Real.exp s - Real.exp (-s)) / 2 := by
    have hle : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hraw : ∑' x : α, (μ x).toReal * Real.exp (s * (d x : ℝ)) ≤
      (1 - p_bar) * 1 + ((p_bar + q_bar) / 2) * Real.exp s +
        ((p_bar - q_bar) / 2) * Real.exp (-s) := by
    rw [tsum_mul_exp_three_way μ d hmem s]
    have hlhs : a_pos * Real.exp s + a_zero * 1 + a_neg * Real.exp (-s) =
        1 + pt * ((Real.exp s + Real.exp (-s)) / 2 - 1) +
          qt * ((Real.exp s - Real.exp (-s)) / 2) := by
      have ha0 : a_zero = 1 - pt := by dsimp only [pt]; linarith
      rw [ha0]
      dsimp only [pt, qt]; ring
    have hrhs : (1 - p_bar) * 1 + ((p_bar + q_bar) / 2) * Real.exp s +
          ((p_bar - q_bar) / 2) * Real.exp (-s) =
        1 + p_bar * ((Real.exp s + Real.exp (-s)) / 2 - 1) +
          q_bar * ((Real.exp s - Real.exp (-s)) / 2) := by ring
    rw [hlhs, hrhs]
    nlinarith
  -- Multiply by exp (-s * q_bar) and apply scalar Bennett at b = 1
  have hshift_eq :
      ∑' x : α, (μ x).toReal * Real.exp (s * ((d x : ℝ) - q_bar)) =
        Real.exp (-(s * q_bar)) * ∑' x : α, (μ x).toReal * Real.exp (s * (d x : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [show s * ((d x : ℝ) - q_bar) = -(s * q_bar) + s * (d x : ℝ) by ring, Real.exp_add]
    ring
  have hben (u : ℝ) (hu : u ≤ 1) :
      Real.exp (s * u) ≤ 1 + s * u + u ^ 2 * (Real.exp s - 1 - s) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · have h1 := Real.exp_sub_one_sub_le_mul_sq hs_pos
        ((mul_le_mul_of_nonneg_left hu hs).trans_eq (mul_one s))
      have h2 : (s * u) ^ 2 / s ^ 2 * (Real.exp s - 1 - s) = u ^ 2 * (Real.exp s - 1 - s) := by
        field_simp [hs_pos.ne']
      linarith
  have hreal_le :
      ∑' x : α, (μ x).toReal * Real.exp (s * ((d x : ℝ) - q_bar)) ≤
        Real.exp ((p_bar - q_bar ^ 2) * (Real.exp s - 1 - s)) := by
    rw [hshift_eq]
    have hmul := mul_le_mul_of_nonneg_left hraw (Real.exp_pos (-(s * q_bar))).le
    have hcomb :
        Real.exp (-(s * q_bar)) *
          ((1 - p_bar) * 1 + ((p_bar + q_bar) / 2) * Real.exp s +
            ((p_bar - q_bar) / 2) * Real.exp (-s)) =
        (1 - p_bar) * Real.exp (s * (0 - q_bar)) +
          ((p_bar + q_bar) / 2) * Real.exp (s * (1 - q_bar)) +
          ((p_bar - q_bar) / 2) * Real.exp (s * (-1 - q_bar)) := by
      have e0 : Real.exp (s * (0 - q_bar)) = Real.exp (-(s * q_bar)) := by congr 1; ring
      have e1 : Real.exp (s * (1 - q_bar)) = Real.exp (-(s * q_bar)) * Real.exp s := by
        rw [← Real.exp_add]; congr 1; ring
      have em1 : Real.exp (s * (-1 - q_bar)) = Real.exp (-(s * q_bar)) * Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e0, e1, em1]; ring
    rw [hcomb] at hmul
    have hw0 : 0 ≤ 1 - p_bar := by linarith
    have hw1 : 0 ≤ (p_bar + q_bar) / 2 := by linarith
    have hw2 : 0 ≤ (p_bar - q_bar) / 2 := by linarith
    have hb0 := mul_le_mul_of_nonneg_left (hben (0 - q_bar) (by linarith)) hw0
    have hb1 := mul_le_mul_of_nonneg_left (hben (1 - q_bar) (by linarith)) hw1
    have hb2 := mul_le_mul_of_nonneg_left (hben (-1 - q_bar) (by linarith)) hw2
    have hsum_alg :
        (1 - p_bar) * (1 + s * (0 - q_bar) + (0 - q_bar) ^ 2 * (Real.exp s - 1 - s)) +
          ((p_bar + q_bar) / 2) *
            (1 + s * (1 - q_bar) + (1 - q_bar) ^ 2 * (Real.exp s - 1 - s)) +
          ((p_bar - q_bar) / 2) *
            (1 + s * (-1 - q_bar) + (-1 - q_bar) ^ 2 * (Real.exp s - 1 - s)) =
        1 + (p_bar - q_bar ^ 2) * (Real.exp s - 1 - s) := by ring
    have hexp := Real.add_one_le_exp ((p_bar - q_bar ^ 2) * (Real.exp s - 1 - s))
    linarith
  have hsumm : Summable fun x : α => (μ x).toReal * Real.exp (s * ((d x : ℝ) - q_bar)) := by
    refine summable_toReal_mul_of_abs_le μ (fun x => Real.exp (s * ((d x : ℝ) - q_bar)))
      (C := Real.exp (s * (1 - q_bar))) fun x hx => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs)
    have hxm := hmem x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm
    rcases hxm with h | h | h <;> rw [h] <;> norm_num
  have henn : ∑' x : α, μ x * ENNReal.ofReal (Real.exp (s * ((d x : ℝ) - q_bar))) =
      ENNReal.ofReal (∑' x : α, (μ x).toReal * Real.exp (s * ((d x : ℝ) - q_bar))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hsumm]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top μ x)]
  rw [henn]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ### Sharp maximal adaptive random walk bound (`≤ n⁻⁴`) -/

/-- **Sharp maximal adaptive random walk bound**: along any discrete sequential process
`seqProcess step`, if `Y(0) = 0`, increments lie in `{-1, 0, 1}`, conditional move probability
is at most `p > 0`, conditional drift is at most `q ∈ (0, 1/2)`, `n ≥ 2`,
`T ≥ 32 ((p - q²) / (2q) + 2/3) log n`, and `N ≤ T / (2q)`, then the probability that `Y(t)`
ever reaches `T` for any `t ≤ N` is at most `n⁻⁴`. -/
theorem adaptive_random_walk_upper_bound {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (Y : ∀ t : ℕ, (Fin t → α) → ℤ)
    (hY0 : Y 0 Fin.elim0 = 0)
    {p q T : ℝ} {n N : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hq_half : q < 1 / 2) (hn : 2 ≤ n)
    (hT : 32 * ((p - q ^ 2) / (2 * q) + 2 / 3) * Real.log n ≤ T)
    (hN : (N : ℝ) ≤ T / (2 * q))
    (hstep_mem : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      ∀ x ∈ (step t h).support, Y (t + 1) (Fin.snoc h x) - Y t h ∈ ({-1, 0, 1} : Set ℤ))
    (hp_le : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h + 1}).toReal +
        ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h - 1}).toReal ≤ p)
    (hq_le : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h + 1}).toReal -
        ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h - 1}).toReal ≤ q) :
    ((seqProcess step N).toOuterMeasure
        {h : Fin N → α | ∃ (t : ℕ) (ht : t ≤ N), T ≤ (Y t (Fin.take t ht h) : ℝ)}).toReal ≤
      (n : ℝ) ^ (-4 : ℤ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcoef_pos : 0 < (p - q ^ 2) / (2 * q) + 2 / 3 := by
    have h1 : (p - q ^ 2) / (2 * q) = p / (2 * q) - q / 2 := by field_simp
    rw [h1]
    have h2 : 0 < p / (2 * q) := by positivity
    linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hempty :
        {h : Fin 0 → α | ∃ (t : ℕ) (ht : t ≤ 0), T ≤ (Y t (Fin.take t ht h) : ℝ)} = ∅ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro t ht hle
      obtain rfl := Nat.eq_zero_of_le_zero ht
      rw [Subsingleton.elim (Fin.take 0 le_rfl h) Fin.elim0, hY0, Int.cast_zero] at hle
      linarith
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  set p_bar := min (1 : ℝ) p
  set q_bar := min p_bar q
  have hp_bar_pos : 0 < p_bar := lt_min zero_lt_one hp
  have hp_bar_le1 : p_bar ≤ 1 := min_le_left _ _
  have hp_bar_lep : p_bar ≤ p := min_le_right _ _
  have hq_bar_pos : 0 < q_bar := lt_min hp_bar_pos hq
  have hq_bar_lep : q_bar ≤ p_bar := min_le_left _ _
  have hq_bar_leq : q_bar ≤ q := min_le_right _ _
  have hq_bar_lt1 : q_bar < 1 := lt_of_le_of_lt hq_bar_leq (by linarith)
  set vStep := p_bar - q_bar ^ 2
  have hvStep_pos : 0 < vStep := by
    have hq2 : q_bar ^ 2 < q_bar := by nlinarith
    dsimp only [vStep]; linarith
  set v := (N : ℝ) * vStep
  have hv_pos : 0 < v := mul_pos (Nat.cast_pos.mpr hN_pos) hvStep_pos
  obtain ⟨hs_nn, hexp_eq⟩ := bennett_laplace_exponent_eq zero_lt_one hv_pos
    (show 0 ≤ T / 2 by positivity)
  set s := (1 / (1 : ℝ)) * Real.log (1 + 1 * (T / 2) / v)
  set ψ := Real.exp s - 1 - s
  have hψ_nn : 0 ≤ ψ := by linarith [Real.add_one_le_exp s]
  let Z : ∀ k : ℕ, (Fin k → α) → ℝ≥0∞ := fun k h =>
    ENNReal.ofReal (Real.exp (s * ((Y k h : ℝ) - q_bar * k) - (k : ℝ) * vStep * ψ))
  have hsuper : ∀ k, k < N → ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, step k h x * Z (k + 1) (Fin.snoc h x) ≤ Z k h := by
    intro k hk h hh
    let d : α → ℤ := fun x => Y (k + 1) (Fin.snoc h x) - Y k h
    have hfac (x : α) :
        step k h x * Z (k + 1) (Fin.snoc h x) =
          (Z k h * ENNReal.ofReal (Real.exp (-(vStep * ψ)))) *
            (step k h x * ENNReal.ofReal (Real.exp (s * ((d x : ℝ) - q_bar)))) := by
      dsimp only [Z, d]
      have harg :
          s * ((Y (k + 1) (Fin.snoc h x) : ℝ) - q_bar * ((k + 1 : ℕ) : ℝ)) -
              ((k + 1 : ℕ) : ℝ) * vStep * ψ =
            ((s * ((Y k h : ℝ) - q_bar * (k : ℝ)) - (k : ℝ) * vStep * ψ) + -(vStep * ψ)) +
              s * ((((Y (k + 1) (Fin.snoc h x) - Y k h : ℤ) : ℝ)) - q_bar) := by
        push_cast; ring
      rw [harg, Real.exp_add, Real.exp_add,
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    simp_rw [hfac]
    rw [ENNReal.tsum_mul_left]
    have hEq_pos : {x | d x = 1} = {x | Y (k + 1) (Fin.snoc h x) = Y k h + 1} := by
      ext x; simp only [Set.mem_ofPred_eq, d]; omega
    have hEq_neg : {x | d x = -1} = {x | Y (k + 1) (Fin.snoc h x) = Y k h - 1} := by
      ext x; simp only [Set.mem_ofPred_eq, d]; omega
    have hp_bar_step : ((step k h).toOuterMeasure {x | d x = 1}).toReal +
        ((step k h).toOuterMeasure {x | d x = -1}).toReal ≤ p_bar := by
      refine le_min ?_ (hEq_pos ▸ hEq_neg ▸ hp_le k hk h hh)
      have hsum := toOuterMeasure_three_way_sum (step k h) d (hstep_mem k hk h hh)
      linarith [ENNReal.toReal_nonneg (a := (step k h).toOuterMeasure {x | d x = 0})]
    have hq_bar_step : ((step k h).toOuterMeasure {x | d x = 1}).toReal -
        ((step k h).toOuterMeasure {x | d x = -1}).toReal ≤ q_bar := by
      refine le_min ?_ (hEq_pos ▸ hEq_neg ▸ hq_le k hk h hh)
      linarith [hp_bar_step, ENNReal.toReal_nonneg (a := (step k h).toOuterMeasure {x | d x = -1})]
    have hmgf := one_step_mgf_domination (step k h) d hp_bar_pos.le hp_bar_le1 hq_bar_pos.le
      hq_bar_lep hs_nn (hstep_mem k hk h hh) hp_bar_step hq_bar_step
    refine (mul_le_mul_right hmgf _).trans_eq ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hzero : -(vStep * ψ) + vStep * ψ = 0 := by ring
    dsimp only [vStep, ψ] at hzero ⊢
    rw [hzero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  set c := ENNReal.ofReal (Real.exp (s * (T / 2) - v * ψ))
  have hville := (seqProcess_ville_le step Z N hsuper c).trans_eq
    (by simp [Z, hY0] : Z 0 Fin.elim0 = 1)
  set E : Set (Fin N → α) :=
    {h | ∃ (t : ℕ) (ht : t ≤ N), T ≤ (Y t (Fin.take t ht h) : ℝ)}
  have hsub : E ⊆ {h | ∃ (t : ℕ) (ht : t ≤ N), c ≤ Z t (Fin.take t ht h)} := by
    rintro h ⟨t, ht, hYt⟩
    refine ⟨t, ht, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
    have hqt : q_bar * (t : ℝ) ≤ T / 2 := by
      calc q_bar * (t : ℝ) ≤ q * (N : ℝ) :=
            mul_le_mul hq_bar_leq (Nat.cast_le.mpr ht) (Nat.cast_nonneg t) hq.le
        _ ≤ q * (T / (2 * q)) := mul_le_mul_of_nonneg_left hN hq.le
        _ = T / 2 := by field_simp [hq.ne']
    have hv_le : (t : ℝ) * vStep ≤ v :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hvStep_pos.le
    linarith [mul_le_mul_of_nonneg_left (show T / 2 ≤ (Y t (Fin.take t ht h) : ℝ) - q_bar * t by
        linarith) hs_nn,
      mul_le_mul_of_nonneg_right hv_le hψ_nn]
  have hm := ENNReal.toReal_mono ENNReal.one_ne_top
    ((mul_le_mul_left (MeasureTheory.measure_mono hsub) c).trans hville)
  rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hm
  have hben_tail : ((seqProcess step N).toOuterMeasure E).toReal ≤
      Real.exp (-(v / (1 : ℝ) ^ 2) * klFun (1 + 1 * (T / 2) / v)) := by
    refine ((le_div_iff₀ (Real.exp_pos _)).mpr hm).trans_eq ?_
    rw [one_div, ← Real.exp_neg, ← hexp_eq]
    congr 1
    dsimp only [ψ]
    simp only [mul_one, one_pow, div_one]
    ring
  have hbern_tail : ((seqProcess step N).toOuterMeasure E).toReal ≤
      Real.exp (-(T / 2) ^ 2 / (2 * (v + 1 * (T / 2) / 3))) :=
    hben_tail.trans (exp_neg_klFun_le_exp_bernstein zero_lt_one hv_pos (by positivity))
  refine hbern_tail.trans ?_
  have hden_le : v + 1 * (T / 2) / 3 ≤ T * ((p - q ^ 2) / (2 * q) + 2 / 3) := by
    by_cases hcmp : q ≤ p_bar
    · have hqb_eq : q_bar = q := min_eq_right hcmp
      have hv_step_le : vStep ≤ p - q ^ 2 := by
        dsimp only [vStep]; rw [hqb_eq]; linarith
      have hv_le : v ≤ T * ((p - q ^ 2) / (2 * q)) := by
        calc v = (N : ℝ) * vStep := rfl
          _ ≤ (T / (2 * q)) * (p - q ^ 2) :=
              mul_le_mul hN hv_step_le hvStep_pos.le (by positivity)
          _ = T * ((p - q ^ 2) / (2 * q)) := by ring
      linarith
    · push Not at hcmp
      have hpb_eq : p_bar = p := by
        have hp_lt1 : p < 1 := by
          by_contra h1
          push Not at h1
          have : p_bar = 1 := min_eq_left h1
          linarith
        exact min_eq_right hp_lt1.le
      have hqb_eq : q_bar = p := by
        dsimp only [q_bar]
        rw [min_eq_left hcmp.le, hpb_eq]
      have hv_step_le : vStep ≤ p := by
        dsimp only [vStep]; rw [hpb_eq, hqb_eq]; nlinarith
      have hv_le : v ≤ T * (p / (2 * q)) := by
        calc v = (N : ℝ) * vStep := rfl
          _ ≤ (T / (2 * q)) * p := mul_le_mul hN hv_step_le hvStep_pos.le (by positivity)
          _ = T * (p / (2 * q)) := by ring
      have hshift : p / (2 * q) + 1 / 6 ≤ (p - q ^ 2) / (2 * q) + 2 / 3 := by
        have h1 : (p - q ^ 2) / (2 * q) = p / (2 * q) - q / 2 := by field_simp
        rw [h1]; linarith
      have hmul := mul_le_mul_of_nonneg_left hshift hT_pos.le
      linarith
  have hden_pos1 : 0 < 2 * (v + 1 * (T / 2) / 3) := by positivity
  have hden_pos2 : 0 < 2 * (T * ((p - q ^ 2) / (2 * q) + 2 / 3)) := by positivity
  have hexp_le : -(T / 2) ^ 2 / (2 * (v + 1 * (T / 2) / 3)) ≤ -4 * Real.log (n : ℝ) := by
    have h1 : (T / 2) ^ 2 / (2 * (T * ((p - q ^ 2) / (2 * q) + 2 / 3))) ≤
        (T / 2) ^ 2 / (2 * (v + 1 * (T / 2) / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos1 (by linarith)
    have h2 : 4 * Real.log (n : ℝ) ≤ (T / 2) ^ 2 / (2 * (T * ((p - q ^ 2) / (2 * q) + 2 / 3))) := by
      rw [le_div_iff₀ hden_pos2]
      nlinarith
    have hneg : -(T / 2) ^ 2 / (2 * (v + 1 * (T / 2) / 3)) =
        -((T / 2) ^ 2 / (2 * (v + 1 * (T / 2) / 3))) := by ring
    linarith
  calc Real.exp (-(T / 2) ^ 2 / (2 * (v + 1 * (T / 2) / 3)))
      ≤ Real.exp (-4 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
    _ = (n : ℝ) ^ (-4 : ℤ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [show (-4 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (-4 : ℤ)) by
          rw [Real.log_zpow]; norm_num]
        exact Real.exp_log (zpow_pos hn_pos (-4 : ℤ))

private theorem random_walk_le_time {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (Y : ∀ t : ℕ, (Fin t → α) → ℤ)
    (hY0 : Y 0 Fin.elim0 = 0) :
    ∀ {N : ℕ} {h : Fin N → α}, h ∈ (seqProcess step N).support →
      (∀ t, t < N → ∀ p ∈ (seqProcess step t).support,
        ∀ x ∈ (step t p).support, Y (t + 1) (Fin.snoc p x) - Y t p ∈ ({-1, 0, 1} : Set ℤ)) →
      Y N h ≤ (N : ℤ)
  | 0, h, _, _ => by rw [Subsingleton.elim h Fin.elim0, hY0]; simp
  | m + 1, h, hh, hmem => by
    simp only [seqProcess, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hh
    obtain ⟨p, hp, x, hx, rfl⟩ := hh
    have hstep := hmem m (Nat.lt_succ_self m) p hp x hx
    have hih := random_walk_le_time step Y hY0 hp fun t ht => hmem t (Nat.lt_succ_of_lt ht)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
    rcases hstep with h1 | h1 | h1 <;> omega

private theorem mem_support_seqProcess_take' {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) :
    ∀ {n k : ℕ} (hk : k ≤ n) {h : Fin n → α},
      h ∈ (seqProcess step n).support → Fin.take k hk h ∈ (seqProcess step k).support
  | 0, k, hk, h, hh => by
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa [show Fin.take 0 le_rfl h = h from funext fun _ => rfl] using hh
  | m + 1, k, hk, h, hh => by
    rcases Nat.of_le_succ hk with hkm | rfl
    · simp only [seqProcess, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hh
      obtain ⟨p, hp, x, _, rfl⟩ := hh
      have htake : Fin.take k hk (Fin.snoc (α := fun _ => α) p x) = Fin.take k hkm p := by
        ext i; exact Fin.snoc_castSucc (α := fun _ => α) _ _ (Fin.castLE hkm i)
      rw [htake]
      exact mem_support_seqProcess_take' step hkm hp
    · simpa [show Fin.take (m + 1) le_rfl h = h from funext fun _ => rfl] using hh

private theorem seqProcess_map_take' {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α) :
    ∀ {n k : ℕ} (hk : k ≤ n), (seqProcess step n).map (Fin.take k hk) = seqProcess step k
  | 0, k, hk => by
    obtain rfl := Nat.eq_zero_of_le_zero hk
    have hfun : Fin.take 0 le_rfl = (id : (Fin 0 → α) → Fin 0 → α) :=
      funext fun h => Subsingleton.elim _ _
    rw [hfun, PMF.map_id]
  | n + 1, k, hk => by
    rcases Nat.of_le_succ hk with hkn | rfl
    · rw [seqProcess, PMF.map_bind]
      have hinner : (fun h : Fin n → α =>
          ((step n h).map fun a => Fin.snoc (α := fun _ => α) h a).map (Fin.take k hk)) =
          fun h => PMF.pure (Fin.take k hkn h) := by
        funext h
        rw [PMF.map_comp]
        have hconst : (Fin.take k hk ∘ fun a => Fin.snoc (α := fun _ => α) h a) =
            fun _ => Fin.take k hkn h := funext fun a => by
          ext i
          exact Fin.snoc_castSucc (α := fun _ => α) _ _ (Fin.castLE hkn i)
        rw [hconst]
        ext y
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hy : y = Fin.take k hkn h
        · subst hy; simp [(step n h).tsum_coe]
        · simp [hy]
      rw [hinner]
      change (seqProcess step n).map (Fin.take k hkn) = seqProcess step k
      exact seqProcess_map_take' step hkn
    · have hfun : Fin.take (n + 1) le_rfl = (id : (Fin (n + 1) → α) → Fin (n + 1) → α) :=
        funext fun _ => rfl
      rw [hfun, PMF.map_id]

/-- **Lemma 3.2** (`arXiv:2505.02765`):
for any `p > 0`, `q > 0`, `n ≥ 1`, and `T ≥ 32 ((p - q²) / (2q) + 2/3) log n`, with probability
at least `1 - n⁻²`, `Y(t) < T` holds for every `t < min (T / (2q)) n²` within horizon `N`. -/
theorem lemma_randomwalk {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (Y : ∀ t : ℕ, (Fin t → α) → ℤ)
    (hY0 : Y 0 Fin.elim0 = 0)
    {p q T : ℝ} {n N : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hn : 1 ≤ n)
    (hT : 32 * ((p - q ^ 2) / (2 * q) + 2 / 3) * Real.log n ≤ T)
    (hstep_mem : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      ∀ x ∈ (step t h).support, Y (t + 1) (Fin.snoc h x) - Y t h ∈ ({-1, 0, 1} : Set ℤ))
    (hp_le : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h + 1}).toReal +
        ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h - 1}).toReal ≤ p)
    (hq_le : ∀ t, t < N → ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h + 1}).toReal -
        ((step t h).toOuterMeasure {x | Y (t + 1) (Fin.snoc h x) = Y t h - 1}).toReal ≤ q) :
    1 - (n : ℝ) ^ (-2 : ℤ) ≤
      ((seqProcess step N).toOuterMeasure
        {h : Fin N → α | ∀ (t : ℕ) (ht : t ≤ N),
          (t : ℝ) < min (T / (2 * q)) ((n : ℝ) ^ 2) → (Y t (Fin.take t ht h) : ℝ) < T}).toReal := by
  set Good : Set (Fin N → α) :=
    {h | ∀ (t : ℕ) (ht : t ≤ N),
      (t : ℝ) < min (T / (2 * q)) ((n : ℝ) ^ 2) → (Y t (Fin.take t ht h) : ℝ) < T}
  have hcompl := toOuterMeasure_toReal_add_compl (seqProcess step N) Good
  suffices hbad : ((seqProcess step N).toOuterMeasure Goodᶜ).toReal ≤ (n : ℝ) ^ (-2 : ℤ) by
    linarith
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, one_zpow]
    exact toOuterMeasure_toReal_le_one _ _
  have hn_ge2 : 2 ≤ n := hn2
  by_cases hq_half : q < 1 / 2
  · set M : ℕ := min N (Nat.floor (min (T / (2 * q)) ((n : ℝ) ^ 2)))
    have hMN : M ≤ N := min_le_left _ _
    have hcoef_pos : 0 < (p - q ^ 2) / (2 * q) + 2 / 3 := by
      have h1 : (p - q ^ 2) / (2 * q) = p / (2 * q) - q / 2 := by field_simp
      rw [h1]; linarith [show 0 < p / (2 * q) by positivity]
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
    have hmin_nn : 0 ≤ min (T / (2 * q)) ((n : ℝ) ^ 2) := le_min (by positivity) (by positivity)
    have hM_le : (M : ℝ) ≤ T / (2 * q) := by
      calc (M : ℝ) ≤ (Nat.floor (min (T / (2 * q)) ((n : ℝ) ^ 2)) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
        _ ≤ min (T / (2 * q)) ((n : ℝ) ^ 2) := Nat.floor_le hmin_nn
        _ ≤ T / (2 * q) := min_le_left _ _
    let BadM : Set (Fin M → α) :=
      {h | ∃ (t : ℕ) (ht : t ≤ M), T ≤ (Y t (Fin.take t ht h) : ℝ)}
    have hsub : Goodᶜ ⊆ Fin.take M hMN ⁻¹' BadM := by
      intro h hh
      simp only [Set.mem_compl_iff, Good, Set.mem_ofPred_eq, not_forall, not_lt] at hh
      obtain ⟨t, htN, ht_lt, hYt⟩ := hh
      have ht_floor : t ≤ Nat.floor (min (T / (2 * q)) ((n : ℝ) ^ 2)) :=
        Nat.le_floor ht_lt.le
      have htM : t ≤ M := le_min htN ht_floor
      refine ⟨t, htM, ?_⟩
      have htake : Fin.take t htM (Fin.take M hMN h) = Fin.take t htN h := funext fun _ => rfl
      rwa [htake]
    have hbound := adaptive_random_walk_upper_bound step Y hY0 hp hq hq_half hn_ge2 hT hM_le
      (fun t ht => hstep_mem t (lt_of_lt_of_le ht hMN))
      (fun t ht => hp_le t (lt_of_lt_of_le ht hMN))
      (fun t ht => hq_le t (lt_of_lt_of_le ht hMN))
    have hpush : ((seqProcess step N).toOuterMeasure Goodᶜ).toReal ≤
        ((seqProcess step M).toOuterMeasure BadM).toReal := by
      rw [← seqProcess_map_take' step hMN, PMF.toOuterMeasure_map_apply]
      exact toOuterMeasure_toReal_mono _ hsub
    have hpow : (n : ℝ) ^ (-4 : ℤ) ≤ (n : ℝ) ^ (-2 : ℤ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact zpow_le_zpow_right₀ hn1 (by omega)
    exact (hpush.trans hbound).trans hpow
  · push Not at hq_half
    -- For q ≥ 1/2, Y(t) ≤ t < T / (2q) ≤ T deterministically on the support!
    have hdisj : Disjoint Goodᶜ (seqProcess step N).support := by
      rw [Set.disjoint_left]
      intro h hbad hsupp
      simp only [Set.mem_compl_iff, Good, Set.mem_ofPred_eq, not_forall, not_lt] at hbad
      obtain ⟨t, htN, ht_lt, hYt⟩ := hbad
      have ht_lt1 : (t : ℝ) < T / (2 * q) := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have hsupp_t := mem_support_seqProcess_take' step htN hsupp
      have hY_le_t : Y t (Fin.take t htN h) ≤ (t : ℤ) :=
        random_walk_le_time step Y hY0 hsupp_t fun k hk =>
          hstep_mem k (lt_of_lt_of_le hk htN)
      have hY_le_tR : (Y t (Fin.take t htN h) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hY_le_t
      have hT_pos : 0 < T := by
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have h1 : 0 < T / (2 * q) := lt_of_le_of_lt ht0 ht_lt1
        exact (div_pos_iff_of_pos_right (by positivity)).mp h1
      have hdiv_le : T / (2 * q) ≤ T := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr hdisj.symm, ENNReal.toReal_zero]
    positivity

end Papers.arxiv_2505_02765

