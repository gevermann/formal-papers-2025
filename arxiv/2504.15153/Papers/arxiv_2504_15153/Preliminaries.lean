module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2504_15153.Defs

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries: Birgé Oblivious Partitioning and Hoeffding's Inequality

Formalization of Section 2 (`Notation and Preliminaries`, `main.tex:158-178`) of
`arXiv:2504.15153`, proving all three preliminary results unconditionally under standard Lean
axioms:

- **Theorem 1** (`thm: berge_1`, `main.tex:160-166`): Birgé's oblivious interval partitioning
  for non-increasing distributions over `Fin n`, with explicit interval count
  `ℓ ≤ (4 / ε) * log (n * ε + 1) + 1` (and `≤ (10 / ε) * log (n * ε)` for `2 ≤ n * ε`) and
  total variation bound `dist D (flattenedPMF P D) ≤ ε`.
- **Theorem 2** (`thm: berge_2`, `main.tex:168-174`): Birgé's reversed oblivious interval
  partitioning for non-decreasing distributions over `Fin n`.
- **Lemma 3** (`lem: hoeffding`, `main.tex:176-178`): Hoeffding's inequality for averages of
  independent bounded random variables `X_i ∈ [a_i, b_i]`.

## Main definitions

- `Papers.arxiv_2504_15153.birgePartition`: oblivious geometric-size interval partition of
  `Fin n` with growth parameter `η > 0`.

## Main results

- `Papers.arxiv_2504_15153.birgePartition_oscillation_le`: weighted Riemann oscillation bound
  for any antitone nonnegative weight vector.
- `Papers.arxiv_2504_15153.birge_oblivious_partitioning_nonincreasing`: Theorem 1
  (`thm: berge_1`).
- `Papers.arxiv_2504_15153.birge_oblivious_partitioning_nondecreasing`: Theorem 2
  (`thm: berge_2`).
- `Papers.arxiv_2504_15153.hoeffding_inequality`: Lemma 3 (`lem: hoeffding`).
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability Cslib.Probability.PMF

/-! ### Elementary Exponential and Logarithm Bounds -/

private lemma half_le_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have hlt : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by ring
      rw [h1]
      have he := Real.exp_one_lt_d9
      linarith
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at hlog

private lemma half_mul_le_log_one_add {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    η / 2 ≤ Real.log (1 + η) := by
  have hexp : Real.exp (η / 2) ≤ 1 + η := by
    have h1 : 1 - η / 2 ≤ Real.exp (-(η / 2)) := by
      have h := Real.add_one_le_exp (-(η / 2))
      linarith
    have hpos : 0 < 1 - η / 2 := by linarith
    have hmul : (1 - η / 2) * Real.exp (η / 2) ≤ 1 := by
      calc
        (1 - η / 2) * Real.exp (η / 2) ≤ Real.exp (-(η / 2)) * Real.exp (η / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hprod : 1 ≤ (1 - η / 2) * (1 + η) := by nlinarith
    nlinarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private lemma half_le_natFloor_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases h2 : x < 2
  · have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
    linarith
  · push Not at h2
    have hlt := Nat.lt_floor_add_one x
    linarith

/-! ### Construction of Birgé's Oblivious Partition -/

/-- Nominal size `⌊(1 + η)^j⌋₊` of the `j`-th Birgé interval (at least `1` for `η ≥ 0`). -/
private noncomputable def birgeStepSize (η : ℝ) (j : ℕ) : ℕ :=
  max 1 ⌊(1 + η) ^ j⌋₊

private lemma birgeStepSize_pos (η : ℝ) (j : ℕ) : 1 ≤ birgeStepSize η j :=
  le_max_left 1 _

private lemma birgeStepSize_eq_floor {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    birgeStepSize η j = ⌊(1 + η) ^ j⌋₊ := by
  have h1 : (1 : ℝ) ≤ (1 + η) ^ j := one_le_pow₀ (by linarith)
  exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne')

/-- Cumulative prefix sums of Birgé interval sizes. -/
private noncomputable def birgePrefix (η : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => birgePrefix η k + birgeStepSize η k

private lemma birgePrefix_eq_sum (η : ℝ) (k : ℕ) :
    birgePrefix η k = ∑ j ∈ Finset.range k, birgeStepSize η j := by
  induction k with
  | zero => simp [birgePrefix]
  | succ k ih => rw [birgePrefix, Finset.sum_range_succ, ih]

private lemma le_birgePrefix (η : ℝ) (k : ℕ) : k ≤ birgePrefix η k := by
  induction k with
  | zero => simp [birgePrefix]
  | succ k ih =>
    have h1 := birgeStepSize_pos η k
    simp only [birgePrefix]
    omega

private lemma birgePrefix_strictMono (η : ℝ) : StrictMono (birgePrefix η) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := birgeStepSize_pos η k
  simp only [birgePrefix]
  omega

private lemma exists_birgePrefix_ge (n : ℕ) (η : ℝ) : ∃ k, n ≤ birgePrefix η k :=
  ⟨n, le_birgePrefix η n⟩

/-- Number of intervals in Birgé's partition of `Fin n` with growth parameter `η`. -/
private noncomputable def birgeNumIntervals (n : ℕ) (η : ℝ) : ℕ :=
  Nat.find (exists_birgePrefix_ge n η)

/-- Birgé's oblivious geometric-size interval partition of `Fin n` with growth parameter `η > 0`
(interval `j` has size `⌊(1 + η)^j⌋₊`, truncated at `n` on the final interval). -/
public noncomputable def birgePartition (n : ℕ) (η : ℝ) : IntervalPartition n where
  numIntervals := birgeNumIntervals n η
  bounds k := min n (birgePrefix η k)
  bounds_zero := by simp [birgePrefix]
  bounds_ge k hk := by
    have hge : n ≤ birgePrefix η (birgeNumIntervals n η) :=
      Nat.find_spec (exists_birgePrefix_ge n η)
    have hmono : birgePrefix η (birgeNumIntervals n η) ≤ birgePrefix η k :=
      (birgePrefix_strictMono η).monotone hk
    exact min_eq_left (le_trans hge hmono)
  bounds_step k hk := by
    have hlt : birgePrefix η k < n :=
      Nat.lt_of_not_ge (Nat.find_min (exists_birgePrefix_ge n η) hk)
    have hstep : birgePrefix η k < birgePrefix η (k + 1) :=
      birgePrefix_strictMono η (Nat.lt_succ_self k)
    rw [min_eq_right hlt.le]
    exact lt_min hlt hstep

/-- Interval count bound for `birgePartition`:
`ℓ ≤ (2 / η) * log (2 * n * η + 1) + 1` for `0 < η ≤ 1`. -/
public theorem birgePartition_numIntervals_le (n : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ((birgePartition n η).numIntervals : ℝ) ≤
      (2 / η) * Real.log (2 * (n : ℝ) * η + 1) + 1 := by
  change (birgeNumIntervals n η : ℝ) ≤ _
  set ℓ := birgeNumIntervals n η
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) * η + 1) :=
    Real.log_nonneg (by
      have hnn : 0 ≤ 2 * (n : ℝ) * η := by positivity
      linarith)
  by_cases hℓ : ℓ = 0
  · rw [hℓ, Nat.cast_zero]
    positivity
  · set m := ℓ - 1
    have hmlt : m < ℓ := Nat.sub_lt (Nat.pos_of_ne_zero hℓ) Nat.one_pos
    have hpref_lt : (birgePrefix η m : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.lt_of_not_ge (Nat.find_min (exists_birgePrefix_ge n η) hmlt)
    have hgeom :
        (((1 + η) ^ m - 1) / (2 * η)) ≤ (birgePrefix η m : ℝ) := by
      rw [birgePrefix_eq_sum, Nat.cast_sum]
      have hterm : ∀ j ∈ Finset.range m, ((1 + η) ^ j) / 2 ≤ (birgeStepSize η j : ℝ) := by
        intro j _
        rw [birgeStepSize_eq_floor hη0.le j]
        exact half_le_natFloor_of_one_le (one_le_pow₀ (by linarith))
      calc
        (((1 + η) ^ m - 1) / (2 * η))
          = (∑ j ∈ Finset.range m, (1 + η) ^ j) / 2 := by
              rw [geom_sum_eq (by linarith : (1 + η) ≠ 1)]
              have hsub : 1 + η - 1 = η := by ring
              rw [hsub]
              ring
        _ = ∑ j ∈ Finset.range m, ((1 + η) ^ j) / 2 := by rw [Finset.sum_div]
        _ ≤ ∑ j ∈ Finset.range m, (birgeStepSize η j : ℝ) := Finset.sum_le_sum hterm
    have hpow : (1 + η) ^ m < 2 * (n : ℝ) * η + 1 := by
      have h1 : ((1 + η) ^ m - 1) / (2 * η) < (n : ℝ) := lt_of_le_of_lt hgeom hpref_lt
      have h2η : 0 < 2 * η := by positivity
      have h2 := (div_lt_iff₀ h2η).mp h1
      linarith
    have hlog_pow : (m : ℝ) * Real.log (1 + η) ≤ Real.log (2 * (n : ℝ) * η + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by linarith) m) hpow.le
    have hlog1 : η / 2 ≤ Real.log (1 + η) := half_mul_le_log_one_add hη0.le hη1
    have hm_le : (m : ℝ) ≤ (2 / η) * Real.log (2 * (n : ℝ) * η + 1) := by
      have h1 : (m : ℝ) * (η / 2) ≤ Real.log (2 * (n : ℝ) * η + 1) :=
        le_trans (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg m)) hlog_pow
      rw [div_mul_eq_mul_div, le_div_iff₀ hη0]
      linarith
    have hℓ_eq : (ℓ : ℝ) = (m : ℝ) + 1 := by
      have : ℓ = m + 1 := by omega
      exact_mod_cast this
    linarith

/-! ### Oscillation and Flattening Bounds for Monotone Weights -/

/-- Weighted Riemann oscillation bound on Birgé's partition: for any antitone nonnegative weight
vector `w` and `0 < η ≤ 1/2`,
`∑ j, |I_j| * (w(leftElem j) - w(rightElem j)) ≤ 6 * η * totalWeight w`. -/
public theorem birgePartition_oscillation_le {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hanti : Antitone w) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∑ j : Fin (birgePartition n η).numIntervals,
        (((birgePartition n η).interval j).card : ℝ) *
          (w ((birgePartition n η).leftElem j) - w ((birgePartition n η).rightElem j)) ≤
      6 * η * totalWeight w := by
  set P := birgePartition n η
  set ℓ := P.numIntervals
  have hW_nn : 0 ≤ totalWeight w := totalWeight_nonneg hw
  -- Index `j₀` is the first index where `(1 + η) ^ j₀ ≥ 2`.
  have hex2 : ∃ k : ℕ, (2 : ℝ) ≤ (1 + η) ^ k := by
    have h := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 + η)⁻¹ < 1 by exact inv_lt_one_of_one_lt₀ (by linarith))
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [inv_pow] at hk
    have hp : 0 < (1 + η) ^ k := pow_pos (by linarith) k
    have hmul : (1 : ℝ) < (1 / 2) * (1 + η) ^ k := by
      have := (inv_lt_iff_one_lt_mul₀ hp).mp hk
      linarith
    linarith
  classical
  set j₀ := Nat.find hex2
  have hj₀_ge : (2 : ℝ) ≤ (1 + η) ^ j₀ := Nat.find_spec hex2
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have heq : j₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [heq, pow_zero] at hj₀_ge
    linarith
  have hj₀_prev : (1 + η) ^ (j₀ - 1) < 2 :=
    lt_of_not_ge (Nat.find_min hex2 (Nat.sub_lt hj₀_pos Nat.one_pos))
  -- For `k < j₀`, interval `k` has cardinality `1` so its oscillation vanishes.
  have hsmall_step : ∀ k < j₀, birgeStepSize η k = 1 := by
    intro k hk
    rw [birgeStepSize_eq_floor hη0.le k]
    have h1 : (1 : ℝ) ≤ (1 + η) ^ k := one_le_pow₀ (by linarith)
    have h2 : (1 + η) ^ k < 2 := lt_of_not_ge (Nat.find_min hex2 hk)
    have hfl1 : 1 ≤ ⌊(1 + η) ^ k⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'
    have hfl2 : ⌊(1 + η) ^ k⌋₊ < 2 := (Nat.floor_lt (by linarith)).mpr h2
    omega
  have hcard_le_step : ∀ j : Fin ℓ, (P.interval j).card ≤ birgeStepSize η j.1 := by
    intro j
    rw [P.interval_card]
    have hlt : birgePrefix η j.1 < n :=
      Nat.lt_of_not_ge (Nat.find_min (exists_birgePrefix_ge n η) j.2)
    have hb1 : P.bounds j.1 = birgePrefix η j.1 := min_eq_right hlt.le
    have hb2 : P.bounds (j.1 + 1) ≤ birgePrefix η (j.1 + 1) := min_le_right _ _
    rw [hb1]
    simp only [birgePrefix] at hb2
    omega
  have hcard_eq_step : ∀ j : Fin ℓ, j.1 + 1 < ℓ → (P.interval j).card = birgeStepSize η j.1 := by
    intro j hj
    rw [P.interval_card]
    have hlt1 : birgePrefix η j.1 < n :=
      Nat.lt_of_not_ge (Nat.find_min (exists_birgePrefix_ge n η) j.2)
    have hlt2 : birgePrefix η (j.1 + 1) < n :=
      Nat.lt_of_not_ge (Nat.find_min (exists_birgePrefix_ge n η) hj)
    have hb1 : P.bounds j.1 = birgePrefix η j.1 := min_eq_right hlt1.le
    have hb2 : P.bounds (j.1 + 1) = birgePrefix η (j.1 + 1) := min_eq_right hlt2.le
    rw [hb1, hb2, birgePrefix]
    omega
  have hzero_small : ∀ j : Fin ℓ, j.1 < j₀ →
      (((P.interval j).card : ℝ) * (w (P.leftElem j) - w (P.rightElem j))) = 0 := by
    intro j hj
    have hle1 : (P.interval j).card ≤ 1 := by
      calc
        (P.interval j).card ≤ birgeStepSize η j.1 := hcard_le_step j
        _ = 1 := hsmall_step j.1 hj
    have hge1 : 1 ≤ (P.interval j).card := P.interval_card_pos j
    have heq1 : (P.interval j).card = 1 := le_antisymm hle1 hge1
    rw [P.interval_card] at heq1
    have hlr : P.leftElem j = P.rightElem j := by
      ext
      rw [P.leftElem_val, P.rightElem_val]
      have hst := P.bounds_step j.1 j.2
      omega
    rw [hlr, sub_self, mul_zero]
  -- Case 1: `ℓ ≤ j₀`, every interval has size 1 so the entire sum is 0.
  by_cases hℓj₀ : ℓ ≤ j₀
  · have hsum0 :
        (∑ j : Fin ℓ,
          ((P.interval j).card : ℝ) * (w (P.leftElem j) - w (P.rightElem j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => hzero_small j (lt_of_lt_of_le j.2 hℓj₀)
    rw [hsum0]
    positivity
  -- Case 2: `j₀ < ℓ`.
  push Not at hℓj₀
  -- Define `L k = w (P.leftElem k)` and `R k = w (P.rightElem k)` for `k < ℓ`.
  let c : ℕ → ℝ := fun k => (1 + η) ^ k
  have hcard_le_c : ∀ j : Fin ℓ, ((P.interval j).card : ℝ) ≤ c j.1 := by
    intro j
    have h1 : ((P.interval j).card : ℝ) ≤ (birgeStepSize η j.1 : ℝ) :=
      Nat.cast_le.mpr (hcard_le_step j)
    rw [birgeStepSize_eq_floor hη0.le j.1] at h1
    exact le_trans h1 (Nat.floor_le (pow_nonneg (by linarith) _))
  -- Rewrite the sum over `Fin ℓ` as a sum over `Finset.Ico j₀ ℓ` bounded by `c k * (L k - R k)`.
  let osc : ℕ → ℝ := fun k =>
    if hk : k < ℓ then
      c k * (w (P.leftElem ⟨k, hk⟩) - w (P.rightElem ⟨k, hk⟩))
    else 0
  have hsum_le_osc :
      (∑ j : Fin ℓ, ((P.interval j).card : ℝ) * (w (P.leftElem j) - w (P.rightElem j))) ≤
      ∑ k ∈ Finset.Ico j₀ ℓ, osc k := by
    have hrange :
        (∑ j : Fin ℓ, ((P.interval j).card : ℝ) * (w (P.leftElem j) - w (P.rightElem j))) =
        ∑ k ∈ Finset.range ℓ,
          if hk : k < ℓ then
            ((P.interval ⟨k, hk⟩).card : ℝ) *
              (w (P.leftElem ⟨k, hk⟩) - w (P.rightElem ⟨k, hk⟩))
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hrange]
    have hsplit :
        (∑ k ∈ Finset.range ℓ,
          if hk : k < ℓ then
            ((P.interval ⟨k, hk⟩).card : ℝ) *
              (w (P.leftElem ⟨k, hk⟩) - w (P.rightElem ⟨k, hk⟩))
          else 0) =
        ∑ k ∈ Finset.Ico j₀ ℓ,
          if hk : k < ℓ then
            ((P.interval ⟨k, hk⟩).card : ℝ) *
              (w (P.leftElem ⟨k, hk⟩) - w (P.rightElem ⟨k, hk⟩))
          else 0 := by
      have hdecomp : Finset.range ℓ = Finset.range j₀ ∪ Finset.Ico j₀ ℓ := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      rw [hdecomp, Finset.sum_union]
      · have hzero :
            (∑ k ∈ Finset.range j₀,
              if hk : k < ℓ then
                ((P.interval ⟨k, hk⟩).card : ℝ) *
                  (w (P.leftElem ⟨k, hk⟩) - w (P.rightElem ⟨k, hk⟩))
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hkℓ : k < ℓ := lt_trans hk hℓj₀
          simp only [hkℓ, ↓reduceDIte]
          exact hzero_small ⟨k, hkℓ⟩ hk
        rw [hzero, zero_add]
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Ico] at hk2
        omega
    rw [hsplit]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    simp only [osc, hk.2, ↓reduceDIte]
    have hdiff_nn : 0 ≤ w (P.leftElem ⟨k, hk.2⟩) - w (P.rightElem ⟨k, hk.2⟩) := by
      have hlr : P.leftElem ⟨k, hk.2⟩ ≤ P.rightElem ⟨k, hk.2⟩ :=
        P.leftElem_le_of_mem (P.rightElem_mem_interval ⟨k, hk.2⟩)
      linarith [hanti hlr]
    exact mul_le_mul_of_nonneg_right (hcard_le_c ⟨k, hk.2⟩) hdiff_nn
  -- Telescope `∑ k ∈ Ico j₀ ℓ, osc k`.
  let WInt : ℕ → ℝ := fun k =>
    if hk : k < ℓ then subsetWeight w (P.interval ⟨k, hk⟩) else 0
  have htelescope :
      ∀ (m : ℕ) (hm1 : j₀ < m) (hm2 : m ≤ ℓ),
        ∑ k ∈ Finset.Ico j₀ m, osc k ≤
          c j₀ * w (P.leftElem ⟨j₀, hℓj₀⟩) +
            (∑ k ∈ Finset.Ico j₀ (m - 1), (3 / 2) * η * WInt k) -
            c (m - 1) * w (P.rightElem ⟨m - 1, by omega⟩) := by
    intro m hm1 hm2
    obtain ⟨d, rfl⟩ : ∃ d, m = j₀ + 1 + d := ⟨m - (j₀ + 1), by omega⟩
    induction d with
    | zero =>
      have heq1 : Finset.Ico j₀ (j₀ + 1 + 0) = {j₀} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      have heq2 : Finset.Ico j₀ (j₀ + 1 + 0 - 1) = ∅ := by
        ext k; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [heq1, heq2, Finset.sum_singleton, Finset.sum_empty]
      simp only [osc, hℓj₀, ↓reduceDIte, add_zero, Nat.add_sub_cancel]
      linarith
    | succ d ih =>
      have hprev_lt : j₀ < j₀ + 1 + d := by omega
      have hprev_le : j₀ + 1 + d ≤ ℓ := by omega
      have hih := ih hprev_lt hprev_le
      have hstep_ico :
          Finset.Ico j₀ (j₀ + 1 + (d + 1)) =
            insert (j₀ + 1 + d) (Finset.Ico j₀ (j₀ + 1 + d)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hstep_ico2 :
          Finset.Ico j₀ (j₀ + 1 + (d + 1) - 1) =
            insert (j₀ + d) (Finset.Ico j₀ (j₀ + 1 + d - 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot1 : j₀ + 1 + d ∉ Finset.Ico j₀ (j₀ + 1 + d) := by simp
      have hnot2 : j₀ + d ∉ Finset.Ico j₀ (j₀ + 1 + d - 1) := by
        simp only [Finset.mem_Ico]; omega
      rw [hstep_ico, Finset.sum_insert hnot1, hstep_ico2, Finset.sum_insert hnot2]
      have hk_lt : j₀ + 1 + d < ℓ := by omega
      have hkprev_lt : j₀ + d < ℓ := by omega
      have hkprev_succ : (j₀ + d) + 1 < ℓ := by omega
      have hosc_last :
          osc (j₀ + 1 + d) =
            c (j₀ + 1 + d) * w (P.leftElem ⟨j₀ + 1 + d, hk_lt⟩) -
            c (j₀ + 1 + d) * w (P.rightElem ⟨j₀ + 1 + d, hk_lt⟩) := by
        simp only [osc, hk_lt, ↓reduceDIte]
        ring
      have hadj :
          c (j₀ + 1 + d) * w (P.leftElem ⟨j₀ + 1 + d, hk_lt⟩) -
            c (j₀ + d) * w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) ≤
            (3 / 2) * η * WInt (j₀ + d) := by
        have hord : P.rightElem ⟨j₀ + d, hkprev_lt⟩ < P.leftElem ⟨j₀ + 1 + d, hk_lt⟩ := by
          simpa [Nat.add_assoc, Nat.add_comm 1 d] using
            P.rightElem_lt_leftElem_succ (j := j₀ + d) hkprev_succ
        have hw_le : w (P.leftElem ⟨j₀ + 1 + d, hk_lt⟩) ≤ w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) :=
          hanti hord.le
        have hc_succ : c (j₀ + 1 + d) = (1 + η) * c (j₀ + d) := by
          have heq : j₀ + 1 + d = (j₀ + d) + 1 := by omega
          rw [heq]
          simp only [c, pow_succ]
          ring
        have hc_pos : 0 ≤ c (j₀ + 1 + d) := pow_nonneg (by linarith) _
        have hstep1 :
            c (j₀ + 1 + d) * w (P.leftElem ⟨j₀ + 1 + d, hk_lt⟩) -
              c (j₀ + d) * w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) ≤
            η * c (j₀ + d) * w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) := by
          have hmul := mul_le_mul_of_nonneg_left hw_le hc_pos
          rw [hc_succ] at hmul ⊢
          linarith
        have hc_ge2 : (2 : ℝ) ≤ c (j₀ + d) := by
          calc
            (2 : ℝ) ≤ (1 + η) ^ j₀ := hj₀_ge
            _ ≤ (1 + η) ^ (j₀ + d) := pow_le_pow_right₀ (by linarith) (Nat.le_add_right j₀ d)
        have hcard_eq : (P.interval ⟨j₀ + d, hkprev_lt⟩).card = ⌊c (j₀ + d)⌋₊ := by
          rw [hcard_eq_step ⟨j₀ + d, hkprev_lt⟩ hkprev_succ, birgeStepSize_eq_floor hη0.le]
        have hfl_ge2 : (2 : ℝ) ≤ (⌊c (j₀ + d)⌋₊ : ℝ) := by
          exact_mod_cast (Nat.le_floor hc_ge2)
        have hc_le_32 : c (j₀ + d) ≤ (3 / 2) * ((P.interval ⟨j₀ + d, hkprev_lt⟩).card : ℝ) := by
          rw [hcard_eq]
          have hlt := Nat.lt_floor_add_one (c (j₀ + d))
          linarith
        have hR_le_W :
            ((P.interval ⟨j₀ + d, hkprev_lt⟩).card : ℝ) * w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) ≤
              WInt (j₀ + d) := by
          simp only [WInt, hkprev_lt, ↓reduceDIte]
          calc
            ((P.interval ⟨j₀ + d, hkprev_lt⟩).card : ℝ) * w (P.rightElem ⟨j₀ + d, hkprev_lt⟩)
              = ∑ _i ∈ P.interval ⟨j₀ + d, hkprev_lt⟩, w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ P.interval ⟨j₀ + d, hkprev_lt⟩, w i :=
                  Finset.sum_le_sum fun i hi => hanti (P.le_rightElem_of_mem hi)
        have hw_nn : 0 ≤ w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) := hw _
        calc
          c (j₀ + 1 + d) * w (P.leftElem ⟨j₀ + 1 + d, hk_lt⟩) -
              c (j₀ + d) * w (P.rightElem ⟨j₀ + d, hkprev_lt⟩)
            ≤ η * c (j₀ + d) * w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) := hstep1
          _ ≤ η * ((3 / 2) * ((P.interval ⟨j₀ + d, hkprev_lt⟩).card : ℝ)) *
                w (P.rightElem ⟨j₀ + d, hkprev_lt⟩) := by
              have := mul_le_mul_of_nonneg_left hc_le_32 hη0.le
              exact mul_le_mul_of_nonneg_right this hw_nn
          _ = (3 / 2) * η * (((P.interval ⟨j₀ + d, hkprev_lt⟩).card : ℝ) *
                w (P.rightElem ⟨j₀ + d, hkprev_lt⟩)) := by ring
          _ ≤ (3 / 2) * η * WInt (j₀ + d) :=
              mul_le_mul_of_nonneg_left hR_le_W (by positivity)
      have hsub1 : j₀ + 1 + d - 1 = j₀ + d := by omega
      have hsub2 : j₀ + 1 + (d + 1) - 1 = j₀ + 1 + d := by omega
      simp only [hsub1] at hih ⊢
      simp only [hsub2]
      rw [hosc_last]
      linarith
  -- Apply `htelescope` at `m = ℓ` and bound both pieces in terms of `totalWeight w`.
  have htel := htelescope ℓ hℓj₀ le_rfl
  -- Boundary term: `c j₀ * w (leftElem j₀) ≤ 6 * η * ∑ k < j₀, WInt k`.
  have hc_j₀_lt : c j₀ < 3 := by
    have heq : c j₀ = (1 + η) * (1 + η) ^ (j₀ - 1) := by
      have hsucc : j₀ = (j₀ - 1) + 1 := by omega
      conv_lhs => rw [hsucc]
      simp only [c, pow_succ]
      ring
    rw [heq]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + η) (j₀ - 1)]
  have hj₀_lb : (1 : ℝ) / 2 < η * (j₀ : ℝ) := by
    have hexp : (2 : ℝ) ≤ Real.exp (η * (j₀ : ℝ)) := by
      calc
        (2 : ℝ) ≤ (1 + η) ^ j₀ := hj₀_ge
        _ ≤ (Real.exp η) ^ j₀ :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp η]) j₀
        _ = Real.exp ((j₀ : ℝ) * η) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (η * (j₀ : ℝ)) := by ring_nf
    have hlog := Real.log_le_log (by norm_num) hexp
    rw [Real.log_exp] at hlog
    exact lt_of_lt_of_le half_le_log_two hlog
  have hprefix_lb :
      (j₀ : ℝ) * w (P.leftElem ⟨j₀, hℓj₀⟩) ≤ ∑ k ∈ Finset.range j₀, WInt k := by
    calc
      (j₀ : ℝ) * w (P.leftElem ⟨j₀, hℓj₀⟩)
        = ∑ _k ∈ Finset.range j₀, w (P.leftElem ⟨j₀, hℓj₀⟩) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range j₀, WInt k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hkℓ : k < ℓ := lt_trans hk hℓj₀
          simp only [WInt, hkℓ, ↓reduceDIte]
          have hmem : P.leftElem ⟨k, hkℓ⟩ ∈ P.interval ⟨k, hkℓ⟩ :=
            P.leftElem_mem_interval ⟨k, hkℓ⟩
          have hord : P.leftElem ⟨k, hkℓ⟩ ≤ P.leftElem ⟨j₀, hℓj₀⟩ :=
            P.leftElem_le_leftElem (show (⟨k, hkℓ⟩ : Fin ℓ) ≤ ⟨j₀, hℓj₀⟩ from hk.le)
          calc
            w (P.leftElem ⟨j₀, hℓj₀⟩) ≤ w (P.leftElem ⟨k, hkℓ⟩) := hanti hord
            _ ≤ ∑ i ∈ P.interval ⟨k, hkℓ⟩, w i :=
                Finset.single_le_sum (fun i _ => hw i) hmem
  have hbdry :
      c j₀ * w (P.leftElem ⟨j₀, hℓj₀⟩) ≤ 6 * η * ∑ k ∈ Finset.range j₀, WInt k := by
    have hcoeff : c j₀ ≤ 6 * η * (j₀ : ℝ) := by linarith
    have hw_nn : 0 ≤ w (P.leftElem ⟨j₀, hℓj₀⟩) := hw _
    calc
      c j₀ * w (P.leftElem ⟨j₀, hℓj₀⟩)
        ≤ (6 * η * (j₀ : ℝ)) * w (P.leftElem ⟨j₀, hℓj₀⟩) :=
            mul_le_mul_of_nonneg_right hcoeff hw_nn
      _ = 6 * η * ((j₀ : ℝ) * w (P.leftElem ⟨j₀, hℓj₀⟩)) := by ring
      _ ≤ 6 * η * ∑ k ∈ Finset.range j₀, WInt k :=
            mul_le_mul_of_nonneg_left hprefix_lb (by positivity)
  have hinterior :
      (∑ k ∈ Finset.Ico j₀ (ℓ - 1), (3 / 2) * η * WInt k) ≤
        6 * η * ∑ k ∈ Finset.Ico j₀ ℓ, WInt k := by
    calc
      (∑ k ∈ Finset.Ico j₀ (ℓ - 1), (3 / 2) * η * WInt k)
        ≤ ∑ k ∈ Finset.Ico j₀ ℓ, (3 / 2) * η * WInt k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro k hk
            rw [Finset.mem_Ico] at hk ⊢
            omega
          · intro k _ _
            by_cases hk : k < ℓ
            · simp only [WInt, hk, ↓reduceDIte]
              exact mul_nonneg (by positivity) (subsetWeight_nonneg fun i _ => hw i)
            · simp [WInt, hk]
      _ = (3 / 2) * η * ∑ k ∈ Finset.Ico j₀ ℓ, WInt k := by rw [← Finset.mul_sum]
      _ ≤ 6 * η * ∑ k ∈ Finset.Ico j₀ ℓ, WInt k := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          refine Finset.sum_nonneg fun k _ => ?_
          by_cases hk : k < ℓ
          · simp only [WInt, hk, ↓reduceDIte]; exact subsetWeight_nonneg fun i _ => hw i
          · simp [WInt, hk]
  have htotal_decomp :
      (∑ k ∈ Finset.range j₀, WInt k) + (∑ k ∈ Finset.Ico j₀ ℓ, WInt k) = totalWeight w := by
    rw [← Finset.sum_union]
    · have hunion : Finset.range j₀ ∪ Finset.Ico j₀ ℓ = Finset.range ℓ := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hunion, ← Fin.sum_univ_eq_sum_range WInt]
      have hsimp : (∑ j : Fin ℓ, WInt j.1) = ∑ j : Fin ℓ, ∑ i ∈ P.interval j, w i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [WInt, j.2]
      rw [hsimp, ← P.sum_eq_sum_intervals]
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ico] at hk2
      omega
  have hlast_nn : 0 ≤ c (ℓ - 1) * w (P.rightElem ⟨ℓ - 1, by omega⟩) :=
    mul_nonneg (pow_nonneg (by linarith) _) (hw _)
  calc
    (∑ j : Fin ℓ, ((P.interval j).card : ℝ) * (w (P.leftElem j) - w (P.rightElem j)))
      ≤ ∑ k ∈ Finset.Ico j₀ ℓ, osc k := hsum_le_osc
    _ ≤ c j₀ * w (P.leftElem ⟨j₀, hℓj₀⟩) +
          (∑ k ∈ Finset.Ico j₀ (ℓ - 1), (3 / 2) * η * WInt k) -
          c (ℓ - 1) * w (P.rightElem ⟨ℓ - 1, by omega⟩) := htel
    _ ≤ 6 * η * ((∑ k ∈ Finset.range j₀, WInt k) + (∑ k ∈ Finset.Ico j₀ ℓ, WInt k)) := by
        linarith
    _ = 6 * η * totalWeight w := by rw [htotal_decomp]

/-- For any `η > 0` and target minimum size `S₀`, there exists a universe size `n > 0` such that
`birgePartition n η` contains an interval `j₀` of size at least `S₀` followed by at least
`100 * |I_{j₀}|` remaining indices. -/
public theorem birgePartition_exists_large_interval {η : ℝ} (hη0 : 0 < η) (S₀ : ℕ) :
    ∃ (n : ℕ) (j₀ : Fin (birgePartition n η).numIntervals),
      0 < n ∧
      S₀ ≤ ((birgePartition n η).interval j₀).card ∧
      100 * ((birgePartition n η).interval j₀).card ≤
        n - (birgePartition n η).bounds (j₀.1 + 1) := by
  have hex : ∃ k : ℕ, ((max 1 S₀ : ℕ) : ℝ) ≤ (1 + η) ^ k := by
    have hm_pos : (0 : ℝ) < ((max 1 S₀ : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 S₀)
    have h := exists_pow_lt_of_lt_one (inv_pos.mpr hm_pos)
      (show (1 + η)⁻¹ < 1 by exact inv_lt_one_of_one_lt₀ (by linarith))
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [inv_pow] at hk
    have hp : 0 < (1 + η) ^ k := pow_pos (by linarith) k
    have h1 := (inv_lt_inv₀ hp hm_pos).mp hk
    exact h1.le
  rcases hex with ⟨k, hk⟩
  have hsk : S₀ ≤ birgeStepSize η k := by
    rw [birgeStepSize_eq_floor hη0.le k]
    exact le_trans (le_max_right 1 S₀) (Nat.le_floor hk)
  set n := birgePrefix η (k + 1) + 100 * birgeStepSize η k
  have hn : 0 < n := by
    have := birgeStepSize_pos η k
    omega
  have hk1_lt : birgePrefix η (k + 1) < n := by
    have := birgeStepSize_pos η k
    omega
  have hk_lt_num : k + 1 < (birgePartition n η).numIntervals := by
    change k + 1 < birgeNumIntervals n η
    by_contra hle
    push Not at hle
    have hge : n ≤ birgePrefix η (birgeNumIntervals n η) :=
      Nat.find_spec (exists_birgePrefix_ge n η)
    have hmono : birgePrefix η (birgeNumIntervals n η) ≤ birgePrefix η (k + 1) :=
      (birgePrefix_strictMono η).monotone hle
    omega
  refine ⟨n, ⟨k, Nat.lt_of_succ_lt hk_lt_num⟩, hn, ?_, ?_⟩
  · rw [(birgePartition n η).interval_card]
    have hlt0 : birgePrefix η k < n :=
      lt_trans (birgePrefix_strictMono η (Nat.lt_succ_self k)) hk1_lt
    have hb0 : (birgePartition n η).bounds k = birgePrefix η k := min_eq_right hlt0.le
    have hb1 : (birgePartition n η).bounds (k + 1) = birgePrefix η (k + 1) := min_eq_right hk1_lt.le
    rw [hb0, hb1, birgePrefix]
    omega
  · rw [(birgePartition n η).interval_card]
    have hlt0 : birgePrefix η k < n :=
      lt_trans (birgePrefix_strictMono η (Nat.lt_succ_self k)) hk1_lt
    have hb0 : (birgePartition n η).bounds k = birgePrefix η k := min_eq_right hlt0.le
    have hb1 : (birgePartition n η).bounds (k + 1) = birgePrefix η (k + 1) := min_eq_right hk1_lt.le
    rw [hb0, hb1]
    simp only [birgePrefix, n]
    omega

/-- Half-`ℓ₁` deviation from the mean on a finite set is at most `(s / 4) * (M - m)` when all
values lie in `[m, M]`. -/
private lemma half_l1_mean_le_quarter_osc {α : Type*} (I : Finset α)
    (hI : I.Nonempty) (f : α → ℝ) {m M : ℝ} (hm : ∀ x ∈ I, m ≤ f x) (hM : ∀ x ∈ I, f x ≤ M) :
    (∑ x ∈ I, |f x - (∑ t ∈ I, f t) / I.card|) / 2 ≤ ((I.card : ℝ) / 4) * (M - m) := by
  classical
  set avg := (∑ t ∈ I, f t) / (I.card : ℝ)
  set A := I.filter fun x => avg ≤ f x
  set B := I.filter fun x => ¬ avg ≤ f x
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  have hsum_zero : ∑ x ∈ I, (f x - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul : (I.card : ℝ) * avg = ∑ t ∈ I, f t := mul_div_cancel₀ _ hcard_pos.ne'
    linarith
  have hsplit_signed :
      (∑ x ∈ A, (f x - avg)) + ∑ x ∈ B, (f x - avg) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not I (fun x => avg ≤ f x) (fun x => f x - avg)]
    exact hsum_zero
  have hAB_eq : ∑ x ∈ A, (f x - avg) = ∑ x ∈ B, (avg - f x) := by
    have hneg : ∑ x ∈ B, (avg - f x) = - ∑ x ∈ B, (f x - avg) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hhalf_eq : (∑ x ∈ I, |f x - avg|) / 2 = ∑ x ∈ A, (f x - avg) := by
    have hsplit_abs :
        ∑ x ∈ I, |f x - avg| = (∑ x ∈ A, |f x - avg|) + ∑ x ∈ B, |f x - avg| :=
      (Finset.sum_filter_add_sum_filter_not I (fun x => avg ≤ f x) (fun x => |f x - avg|)).symm
    have hA_abs : ∑ x ∈ A, |f x - avg| = ∑ x ∈ A, (f x - avg) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_filter] at hx
      exact abs_of_nonneg (by linarith [hx.2])
    have hB_abs : ∑ x ∈ B, |f x - avg| = ∑ x ∈ B, (avg - f x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_filter] at hx
      have hlt : f x < avg := lt_of_not_ge hx.2
      rw [abs_of_neg (by linarith)]
      ring
    rw [hsplit_abs, hA_abs, hB_abs, ← hAB_eq]
    ring
  set V := ∑ x ∈ A, (f x - avg)
  have hVA : V ≤ (A.card : ℝ) * (M - avg) := by
    calc
      V ≤ ∑ _x ∈ A, (M - avg) := Finset.sum_le_sum fun x hx => by
            linarith [hM x (Finset.mem_filter.mp hx).1]
      _ = (A.card : ℝ) * (M - avg) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hVB : V ≤ (B.card : ℝ) * (avg - m) := by
    rw [hAB_eq]
    calc
      ∑ x ∈ B, (avg - f x) ≤ ∑ _x ∈ B, (avg - m) := Finset.sum_le_sum fun x hx => by
            linarith [hm x (Finset.mem_filter.mp hx).1]
      _ = (B.card : ℝ) * (avg - m) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sum : (A.card : ℝ) + (B.card : ℝ) = (I.card : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not I (fun x => avg ≤ f x) (fun _ => (1 : ℝ))
    simpa [A, B] using h
  have hmul : (I.card : ℝ) * V ≤ (A.card : ℝ) * (B.card : ℝ) * (M - m) := by
    have h1 := mul_le_mul_of_nonneg_left hVA (Nat.cast_nonneg B.card)
    have h2 := mul_le_mul_of_nonneg_left hVB (Nat.cast_nonneg A.card)
    have hL : (I.card : ℝ) * V = (A.card : ℝ) * V + (B.card : ℝ) * V := by
      rw [← hcard_sum]; ring
    have hR : (B.card : ℝ) * ((A.card : ℝ) * (M - avg)) +
        (A.card : ℝ) * ((B.card : ℝ) * (avg - m)) =
        (A.card : ℝ) * (B.card : ℝ) * (M - m) := by ring
    linarith
  have hquad : 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤ (I.card : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]
  have hMm_nn : 0 ≤ M - m := by
    rcases hI with ⟨x, hx⟩
    linarith [hm x hx, hM x hx]
  have h4sV : 4 * (I.card : ℝ) * V ≤ (I.card : ℝ) ^ 2 * (M - m) := by
    calc
      4 * (I.card : ℝ) * V = 4 * ((I.card : ℝ) * V) := by ring
      _ ≤ 4 * ((A.card : ℝ) * (B.card : ℝ) * (M - m)) := by linarith
      _ = (4 * ((A.card : ℝ) * (B.card : ℝ))) * (M - m) := by ring
      _ ≤ (I.card : ℝ) ^ 2 * (M - m) := mul_le_mul_of_nonneg_right hquad hMm_nn
  rw [hhalf_eq]
  nlinarith

/-- **Theorem 1** (`thm: berge_1`, `main.tex:160-166`, Birgé oblivious partitioning for
non-increasing distributions): for any `n : ℕ` and `0 < ε < 1`, the oblivious partition
`P = birgePartition n (ε / 2)` satisfies
1. `(P.numIntervals : ℝ) ≤ (4 / ε) * Real.log (n * ε + 1) + 1` (so `ℓ = O((1/ε) log(nε))`), and
2. `dist D (flattenedPMF P D) ≤ ε` for every non-increasing distribution `D : PMF (Fin n)`. -/
public theorem birge_oblivious_partitioning_nonincreasing (n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := birgePartition n (ε / 2)
    ((P.numIntervals : ℝ) ≤ (4 / ε) * Real.log ((n : ℝ) * ε + 1) + 1) ∧
    ∀ D : PMF (Fin n), Antitone (fun i => (D i).toReal) →
      dist D (flattenedPMF P D) ≤ ε := by
  intro P
  have hη0 : 0 < ε / 2 := by linarith
  have hη1 : ε / 2 ≤ 1 / 2 := by linarith
  constructor
  · have h := birgePartition_numIntervals_le n hη0 (by linarith)
    have h1 : 2 / (ε / 2) = 4 / ε := by field_simp; ring
    have h2 : 2 * (n : ℝ) * (ε / 2) + 1 = (n : ℝ) * ε + 1 := by ring
    rwa [h1, h2] at h
  · intro D hanti
    rw [dist_flattenedPMF_eq, Finset.sum_div]
    have hterm :
        ∀ j : Fin P.numIntervals,
          (∑ i ∈ P.interval j,
            |(D i).toReal - (∑ t ∈ P.interval j, (D t).toReal) / (P.interval j).card|) / 2 ≤
          (((P.interval j).card : ℝ) / 4) *
            ((D (P.leftElem j)).toReal - (D (P.rightElem j)).toReal) := by
      intro j
      exact half_l1_mean_le_quarter_osc (P.interval j) (P.interval_nonempty j)
        (fun i => (D i).toReal)
        (fun i hi => hanti (P.le_rightElem_of_mem hi))
        (fun i hi => hanti (P.leftElem_le_of_mem hi))
    have hosc := birgePartition_oscillation_le
      (w := fun i => (D i).toReal) (fun _ => ENNReal.toReal_nonneg) hanti hη0 hη1
    have hW1 : totalWeight (fun i => (D i).toReal) = 1 := sum_toReal D
    calc
      ∑ j : Fin P.numIntervals,
          (∑ i ∈ P.interval j,
            |(D i).toReal - (∑ t ∈ P.interval j, (D t).toReal) / (P.interval j).card|) / 2
        ≤ ∑ j : Fin P.numIntervals,
            (((P.interval j).card : ℝ) / 4) *
              ((D (P.leftElem j)).toReal - (D (P.rightElem j)).toReal) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin P.numIntervals,
            ((P.interval j).card : ℝ) *
              ((D (P.leftElem j)).toReal - (D (P.rightElem j)).toReal)) / 4 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (6 * (ε / 2) * totalWeight (fun i => (D i).toReal)) / 4 :=
          div_le_div_of_nonneg_right hosc (by norm_num)
      _ = (3 / 4) * ε := by rw [hW1]; ring
      _ ≤ ε := by linarith

/-- Explicit `O((1/ε) log(nε))` simplification when `2 ≤ n * ε`:
`((birgePartition n (ε / 2)).numIntervals : ℝ) ≤ (10 / ε) * Real.log (n * ε)`. -/
public theorem birgePartition_numIntervals_le_log {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hne : 2 ≤ (n : ℝ) * ε) :
    ((birgePartition n (ε / 2)).numIntervals : ℝ) ≤
      (10 / ε) * Real.log ((n : ℝ) * ε) := by
  have h := (birge_oblivious_partitioning_nonincreasing n hε0 hε1).1
  have hlog2 : (1 : ℝ) / 2 < Real.log ((n : ℝ) * ε) :=
    lt_of_lt_of_le half_le_log_two (Real.log_le_log (by norm_num) hne)
  have hlog_add : Real.log ((n : ℝ) * ε + 1) ≤ 2 * Real.log ((n : ℝ) * ε) := by
    have hsq : (n : ℝ) * ε + 1 ≤ ((n : ℝ) * ε) ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have h1 : (4 / ε) * Real.log ((n : ℝ) * ε + 1) ≤ (8 / ε) * Real.log ((n : ℝ) * ε) := by
    have hpos : 0 ≤ 4 / ε := by positivity
    calc
      (4 / ε) * Real.log ((n : ℝ) * ε + 1) ≤ (4 / ε) * (2 * Real.log ((n : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_left hlog_add hpos
      _ = (8 / ε) * Real.log ((n : ℝ) * ε) := by ring
  have h2 : (1 : ℝ) ≤ (2 / ε) * Real.log ((n : ℝ) * ε) := by
    have : 1 / ε > 1 := one_lt_one_div hε0 hε1
    have h3 : (1 : ℝ) / 2 < (1 / ε) * Real.log ((n : ℝ) * ε) := by nlinarith
    have h4 : (2 / ε) * Real.log ((n : ℝ) * ε) = 2 * ((1 / ε) * Real.log ((n : ℝ) * ε)) := by ring
    linarith
  have h3 : (8 / ε) * Real.log ((n : ℝ) * ε) + (2 / ε) * Real.log ((n : ℝ) * ε) =
      (10 / ε) * Real.log ((n : ℝ) * ε) := by ring
  linarith

/-- Reversing `D` by `Fin.revPerm` preserves distance to the flattened distribution under
`P.reverse`. -/
private lemma dist_flattenedPMF_reverse {n : ℕ} (P : IntervalPartition n) (D : PMF (Fin n)) :
    dist D (flattenedPMF P.reverse D) =
      dist (D.map Fin.revPerm) (flattenedPMF P (D.map Fin.revPerm)) := by
  rw [dist_flattenedPMF_eq, dist_flattenedPMF_eq]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.reverse_interval_rev j, Finset.sum_map, Finset.card_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  have hsum :
      ∑ t ∈ P.interval j, (D (Fin.revPerm.toEmbedding t)).toReal =
      ∑ t ∈ P.interval j, ((D.map Fin.revPerm) t).toReal := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmap : (D.map Fin.revPerm) t = D (Fin.revPerm.symm t) :=
      PMF.map_apply_of_injective D Fin.revPerm.injective (Fin.revPerm.symm t) ▸ by simp
    simp [hmap]
  have hpt : (D (Fin.revPerm.toEmbedding i)).toReal = ((D.map Fin.revPerm) i).toReal := by
    have hmap : (D.map Fin.revPerm) i = D (Fin.revPerm.symm i) :=
      PMF.map_apply_of_injective D Fin.revPerm.injective (Fin.revPerm.symm i) ▸ by simp
    simp [hmap]
  rw [hpt, hsum]

/-- **Theorem 2** (`thm: berge_2`, `main.tex:168-174`, Birgé oblivious partitioning for
non-decreasing distributions): for any `n : ℕ` and `0 < ε < 1`, the reversed oblivious partition
`P = (birgePartition n (ε / 2)).reverse` satisfies
1. `(P.numIntervals : ℝ) ≤ (4 / ε) * Real.log (n * ε + 1) + 1`, and
2. `dist D (flattenedPMF P D) ≤ ε` for every non-decreasing distribution `D : PMF (Fin n)`. -/
public theorem birge_oblivious_partitioning_nondecreasing (n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := (birgePartition n (ε / 2)).reverse
    ((P.numIntervals : ℝ) ≤ (4 / ε) * Real.log ((n : ℝ) * ε + 1) + 1) ∧
    ∀ D : PMF (Fin n), Monotone (fun i => (D i).toReal) →
      dist D (flattenedPMF P D) ≤ ε := by
  intro P
  have hbase := birge_oblivious_partitioning_nonincreasing n hε0 hε1
  constructor
  · exact hbase.1
  · intro D hmono
    rw [dist_flattenedPMF_reverse]
    refine hbase.2 (D.map Fin.revPerm) ?_
    intro i j hij
    dsimp only
    have hmap_i : (D.map Fin.revPerm) i = D i.rev := by
      simpa using PMF.map_apply_of_injective D Fin.revPerm.injective i.rev
    have hmap_j : (D.map Fin.revPerm) j = D j.rev := by
      simpa using PMF.map_apply_of_injective D Fin.revPerm.injective j.rev
    rw [hmap_i, hmap_j]
    exact hmono (Fin.rev_le_rev.mpr hij)

/-! ### Hoeffding's Inequality (`lem: hoeffding`, `main.tex:176-178`) -/

/-- **Lemma 3** (`lem: hoeffding`, `main.tex:176-178`, Hoeffding's inequality): let
`X_0, ..., X_{m-1}` be independent random variables on a finite product PMF `pi p` taking values
in `[a_i, b_i]`, and let `X̄(ω) = (∑ i, X i (ω i)) / m`. Then for every `t ≥ 0`,
`Pr[|X̄ - E[X̄]| ≥ t] ≤ 2 * exp (-2 * (m * t)^2 / ∑ i, (b i - a i)^2)`. -/
public theorem hoeffding_inequality {m : ℕ} (hm : 0 < m) {α : Fin m → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ) (a b : Fin m → ℝ)
    (hX : ∀ i x, X i x ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t) :
    ((pi p).toOuterMeasure
        {ω | t ≤ |(∑ i, X i (ω i)) / (m : ℝ) -
          ∑ y, (pi p y).toReal * ((∑ i, X i (y i)) / (m : ℝ))|}).toReal ≤
      2 * Real.exp (-2 * ((m : ℝ) * t) ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbd : HasBoundedDifferences (fun ω : ∀ i, α i => (∑ i, X i (ω i)) / (m : ℝ))
      (fun i => (b i - a i) / (m : ℝ)) := by
    have hsum_bd :
        HasBoundedDifferences (fun ω : ∀ i, α i => ∑ i, X i (ω i)) (fun i => b i - a i) := by
      refine hasBoundedDifferences_sum fun i x y => ?_
      have hx := hX i x
      have hy := hX i y
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    intro i ω y
    have h := hsum_bd i ω y
    rw [← sub_div, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right h hm_pos.le
  have hconc := hbd.pi_abs_sub_mean_ge p ht
  have hdenom :
      ∑ i : Fin m, ((b i - a i) / (m : ℝ)) ^ 2 = (∑ i, (b i - a i) ^ 2) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdenom] at hconc
  by_cases hsum0 : ∑ i : Fin m, (b i - a i) ^ 2 = 0
  · rw [hsum0, zero_div, div_zero] at hconc
    rw [hsum0, div_zero]
    exact hconc
  · have hexp_eq :
        -2 * t ^ 2 / ((∑ i, (b i - a i) ^ 2) / (m : ℝ) ^ 2) =
        -2 * ((m : ℝ) * t) ^ 2 / ∑ i, (b i - a i) ^ 2 := by
      field_simp
    rwa [hexp_eq] at hconc

end Papers.arxiv_2504_15153
