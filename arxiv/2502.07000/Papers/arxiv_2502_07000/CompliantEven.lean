module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales Ponce, "Multimodal Search on a Line",
   arXiv:2502.07000, https://arxiv.org/abs/2502.07000. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07000.CompliantCore
public import Papers.arxiv_2502_07000.CompliantOdd
public import Papers.arxiv_2502_07000.Defs
public import Papers.arxiv_2502_07000.Discriminant
public import Papers.arxiv_2502_07000.EvenLowerBound
public import Papers.arxiv_2502_07000.MultimodalAlg
public import Papers.arxiv_2502_07000.OddLowerBound
public import Papers.arxiv_2502_07000.RoundGeometry
public import Papers.arxiv_2502_07000.UpperBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Practical Finite-Turn Even-Mode Algorithm (Theorem 7) and Joint Witnesses

Formalization of Theorem 7 (`thm:even_compliant`, `main.tex:884-886`) from Section 4 of
Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce (`arXiv:2502.07000`), replacing Phase 1
(`ThoroughSearch`) in Algorithm 5 (`evenAlg`) with `CompliantThoroughSearch` (Algorithm 6),
together with the large-`ε` strict-inequality witness `even_compliant_large_eps_counterexample`
and unconditional non-degenerate joint witnesses across all main theorems.

## Main definitions

- `compliantEvenRound`, `compliantEvenDiscrete`, `compliantEvenAlg`: genuine finite-turn practical
  even-mode search algorithm (`thm:even_compliant`, `main.tex:884-886`).

## Main results

- `even_compliant` (Theorem 7, `thm:even_compliant`): for even `p ≥ 2` and any `ε > 0`,
  `compliantEvenAlg` achieves exact competitive ratio
  `evenOptCR p + min ε (p * evenOptR p * (evenOptA p ^ 2 - 1)) ≤ evenOptCR p + ε` (with exact
  equality `= evenOptCR p + ε` whenever `ε ≤ p * evenOptR p * (evenOptA p ^ 2 - 1)`) and makes
  at most `⌈(log 2)⁻¹ * log (81 + 400 * p / ε)⌉₊` calls to `CellSearch` per round
  (`main.tex:904`).
- `even_compliant_large_eps_counterexample`: witnesses that for large `ε` (e.g. `p = 2, ε = 200`),
  `compliantEvenAlg` uses 1 cell per round and achieves competitive ratio strictly below
  `evenOptCR p + ε`.
- `odd_p1_classical_witness`, `odd_p7_exact_witness`, `joint_even_and_compliant_witness`:
  unconditional non-degenerate joint witnesses for Theorems 1–7.
-/

public section

namespace Papers.arxiv_2502_07000

open scoped ENNReal

/-- Helper: `multimodalCumTime` expressed as a finite sum of round durations. -/
private lemma multimodalCumTime_eq_sum_even (p : ℕ) (a r : ℝ) (n : ℕ) :
    multimodalCumTime p a r n = ∑ j ∈ Finset.range n, multimodalRoundDur p a r j := by
  induction n with
  | zero => simp [multimodalCumTime_zero]
  | succ n ih => rw [multimodalCumTime_succ, Finset.sum_range_succ, ih]

/-- Round-`i` segment list for the practical compliant even-mode algorithm (Theorem 7):
replaces Phase 1 (`ThoroughSearch`) in Algorithm 5 with `compliantThoroughSegments` using
`c = evenOptCR p` and `ε > 0`, keeping Phase 2 (`cellSearchSegments`) unchanged. -/
noncomputable def compliantEvenRound {p : ℕ} (hpos : 0 < p) (ε : ℝ) (i : ℕ) :
    List (Segment p) :=
  let a := evenOptA p
  let r := evenOptR p
  let s := roundStartDist a i
  let m := roundMidDist a r i
  let d := roundDir i
  [Segment.move 0 (d * s) ⟨0, hpos⟩] ++
    compliantThoroughSegments p hpos (d * s) (s * r * (a ^ 2 - 1)) (evenOptCR p) ε d ++
    cellSearchSegments p (d * m) (s * (1 - r) * (a ^ 2 - 1)) d ++
    [Segment.move (d * m) 0 ⟨0, hpos⟩]

/-- Helper: `thoroughFactor p < evenOptCR p + ε` for even `p ≥ 2` and `ε > 0`. -/
private lemma thoroughFactor_lt_evenOptCR_add {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ}
    (hε : 0 < ε) : (thoroughFactor p : ℝ) < evenOptCR p + ε := by
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  rw [thoroughFactor_of_even hp]
  have hlo := (even_cr_bounds hp2).1
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  push_cast
  linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]

/-- Chain property of `compliantEvenRound`. -/
private lemma isChain_compliantEvenRound {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ}
    (hε : 0 < ε) (i : ℕ) : IsChain (compliantEvenRound hpos ε i) 0 0 := by
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  unfold compliantEvenRound
  set a := evenOptA p
  set r := evenOptR p
  have ha : 1 < a := one_lt_evenOptA hp2
  obtain ⟨hr0, hr1⟩ := evenOptR_mem_Ioo hp2
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hδ1 : 0 < s * r * (a ^ 2 - 1) := mul_pos (mul_pos hs hr0) (by nlinarith)
  have hx : roundDir i * s ≠ 0 := mul_ne_zero (roundDir_ne_zero i) hs.ne'
  have hc : (thoroughFactor p : ℝ) < evenOptCR p + ε := thoroughFactor_lt_evenOptCR_add hp hpos hε
  have h1 : IsChain [Segment.move 0 (roundDir i * s) ⟨0, hpos⟩] 0 (roundDir i * s) :=
    (isChain_singleton _ _ _).mpr ⟨Segment.move_startPos _ _ _, Segment.move_endPos _ _ _⟩
  have h2 := isChain_compliantThoroughSegments (dir := roundDir i) hp2 hx hδ1 hε hc
  have hmid : roundDir i * s + roundDir i * (s * r * (a ^ 2 - 1)) =
      roundDir i * roundMidDist a r i := by
    rw [roundMidDist_eq_mul ha r i]; ring
  rw [hmid] at h2
  have h3 : IsChain (cellSearchSegments p (roundDir i * roundMidDist a r i)
      (s * (1 - r) * (a ^ 2 - 1)) (roundDir i))
      (roundDir i * roundMidDist a r i) (roundDir i * roundMidDist a r i) := by
    have h := isChain_cellSearchSegments p (roundDir i * roundMidDist a r i)
      (s * (1 - r) * (a ^ 2 - 1)) (roundDir i)
    simp only [Nat.not_odd_iff_even.mpr hp, ↓reduceIte] at h
    exact h
  have h4 : IsChain [Segment.move (roundDir i * roundMidDist a r i) 0 ⟨0, hpos⟩]
      (roundDir i * roundMidDist a r i) 0 :=
    (isChain_singleton _ _ _).mpr ⟨Segment.move_startPos _ _ _, Segment.move_endPos _ _ _⟩
  exact ((h1.append h2).append h3).append h4

/-- Exact total duration of `compliantEvenRound` equals
`multimodalRoundDur p (evenOptA p) (evenOptR p) i`. -/
private lemma totalDuration_compliantEvenRound {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ}
    (hε : 0 < ε) (i : ℕ) :
    totalDuration (compliantEvenRound hpos ε i) =
      multimodalRoundDur p (evenOptA p) (evenOptR p) i := by
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  unfold compliantEvenRound
  set a := evenOptA p
  set r := evenOptR p
  have ha : 1 < a := one_lt_evenOptA hp2
  obtain ⟨hr0, hr1⟩ := evenOptR_mem_Ioo hp2
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hδ1 : 0 < s * r * (a ^ 2 - 1) := mul_pos (mul_pos hs hr0) (by nlinarith)
  have hδ2 : 0 ≤ s * (1 - r) * (a ^ 2 - 1) :=
    mul_nonneg (mul_nonneg hs.le (by linarith)) (by nlinarith)
  have hx : roundDir i * s ≠ 0 := mul_ne_zero (roundDir_ne_zero i) hs.ne'
  have hc : (thoroughFactor p : ℝ) < evenOptCR p + ε := thoroughFactor_lt_evenOptCR_add hp hpos hε
  rw [totalDuration_append, totalDuration_append, totalDuration_append,
    totalDuration_cons, totalDuration_nil, add_zero,
    totalDuration_cons, totalDuration_nil, add_zero,
    totalDuration_compliantThoroughSegments hp2 hx hδ1 hε hc (abs_roundDir i),
    totalDuration_cellSearchSegments p _ _ _ hδ2 (abs_roundDir i),
    Segment.move_duration, Segment.move_duration, thoroughFactor_of_even hp,
    multimodalRoundDur_eq_even hp ha r i]
  have h1 : |roundDir i * s - 0| = s := by
    rw [sub_zero, abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
  have h2 : |0 - roundDir i * roundMidDist a r i| = s * (1 + r * (a ^ 2 - 1)) := by
    rw [zero_sub, abs_neg, abs_mul, abs_roundDir, one_mul, roundMidDist_eq_mul ha r i,
      abs_of_pos (mul_pos hs (by nlinarith))]
  rw [h1, h2]
  push_cast
  ring

/-- Genuine finite-turn `DiscreteSearch p` implementing the practical compliant even-mode algorithm
of Theorem 7 (`thm:even_compliant`, `main.tex:884-886`). -/
noncomputable def compliantEvenDiscrete {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    DiscreteSearch p :=
  DiscreteSearch.ofRounds
    (compliantEvenRound hpos ε)
    (fun i ↦ by unfold compliantEvenRound; simp)
    (isChain_compliantEvenRound hp hpos hε)
    (2 / evenOptA p)
    (div_pos (by norm_num) (by
      have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
      linarith [one_lt_evenOptA hp2]))
    (fun i ↦ by
      have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
      obtain ⟨hr0, hr1⟩ := evenOptR_mem_Ioo hp2
      rw [totalDuration_compliantEvenRound hp hpos hε i]
      exact two_div_le_multimodalRoundDur (one_lt_evenOptA hp2) hr0.le hr1.le i)

/-- Basic parameter inequalities for even `p > 0`: `2 ≤ p`, `1 < evenOptA p`,
and `evenOptR p ∈ (0, 1)`. -/
private lemma evenOpt_basic {p : ℕ} (hp : Even p) (hpos : 0 < p) :
    2 ≤ p ∧ (2 : ℝ) ≤ (p : ℝ) ∧ 1 < evenOptA p ∧ 0 < evenOptR p ∧ evenOptR p < 1 ∧
      0 < evenOptA p ^ 2 - 1 := by
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have ha : 1 < evenOptA p := one_lt_evenOptA hp2
  obtain ⟨hr0, hr1⟩ := evenOptR_mem_Ioo hp2
  exact ⟨hp2, by exact_mod_cast hp2, ha, hr0, hr1, by nlinarith⟩

/-- Phase-1 exploration-time bound for `compliantEvenDiscrete` (`|y| ≤ roundMidDist a r i`). -/
private lemma compliantEvenDiscrete_phase1_bound {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ}
    (hε : 0 < ε) {i : ℕ} {y : ℝ} (hdiry : roundDir i * y = |y|)
    (hy_lo : roundStartDist (evenOptA p) i ≤ |y|)
    (hmid : |y| ≤ roundMidDist (evenOptA p) (evenOptR p) i) :
    let a := evenOptA p
    let r := evenOptR p
    let ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (evenOptCR p + ε_eff) * |y| ∧
      (compliantEvenDiscrete hp hpos hε).explored y t := by
  dsimp only
  obtain ⟨hp2, hpR, ha, hr0, hr1, ha2⟩ := evenOpt_basic hp hpos
  set a := evenOptA p
  set r := evenOptR p
  set C := evenOptCR p
  have hC_pos : 0 < C := by
    have := (even_cr_bounds hp2).1
    linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  set K : ℝ := 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)
  have hK_pos : 0 < K := by dsimp only [K]; nlinarith
  have hC_K : 1 + K / (a - 1) = C := by
    dsimp only [K, a, r, C]
    rw [← evenOpt_phase1_eq_cr hp2]
    field_simp [(show evenOptA p - 1 ≠ 0 by linarith)]; ring
  set ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
  set D := compliantEvenDiscrete hp hpos hε
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hδ1 : 0 < s * r * (a ^ 2 - 1) := mul_pos (mul_pos hs hr0) ha2
  have hx : roundDir i * s ≠ 0 := mul_ne_zero (roundDir_ne_zero i) hs.ne'
  have hc : (thoroughFactor p : ℝ) < C + ε := thoroughFactor_lt_evenOptCR_add hp hpos hε
  have hcum_eq : D.cumTime (DiscreteSearch.roundStart (compliantEvenRound hpos ε) i) =
      multimodalCumTime p a r i := by
    dsimp only [D, compliantEvenDiscrete]
    rw [DiscreteSearch.ofRounds_cumTime_roundStart, multimodalCumTime_eq_sum_even]
    refine Finset.sum_congr rfl fun j _ ↦ totalDuration_compliantEvenRound hp hpos hε j
  set T₀ := multimodalCumTime p a r i + s
  have hT0_nn : 0 ≤ T₀ := add_nonneg (multimodalCumTime_nonneg ha hr0.le hr1.le i) hs.le
  have hT0_le : T₀ ≤ C * s := by
    have hcum_i : multimodalCumTime p a r i ≤ s * (K / (a - 1)) := by
      rw [multimodalCumTime_even hp ha r i, show s = a ^ i / a from roundStartDist_eq_div a i]
      have ha0 : 0 < a := by linarith
      have ha1 : 0 < a - 1 := by linarith
      have hfrac : (a ^ i - 1) / (a * (a - 1)) ≤ a ^ i / a / (a - 1) := by
        rw [div_div, div_le_div_iff_of_pos_right (mul_pos ha0 ha1)]
        linarith
      calc
        (a ^ i - 1) / (a * (a - 1)) * K ≤ a ^ i / a / (a - 1) * K :=
          mul_le_mul_of_nonneg_right hfrac hK_pos.le
        _ = a ^ i / a * (K / (a - 1)) := by ring
    have hmul_C : s * (1 + K / (a - 1)) = C * s := by rw [hC_K]; ring
    dsimp only [T₀]
    linarith
  set W := compliantCellWidths p (roundDir i * s) (s * r * (a ^ 2 - 1)) C ε
  set L1 := compliantThoroughSegments p hpos (roundDir i * s) (s * r * (a ^ 2 - 1)) C ε (roundDir i)
  have hW_nn : ∀ w ∈ W, 0 ≤ w := fun w hw ↦ (compliantCellWidths_pos hp2 hx hδ1 hε hc hw).le
  set d := |y| - s
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hd_le : d ≤ s * r * (a ^ 2 - 1) := by
    dsimp only [d]
    have := roundMidDist_eq_mul ha r i
    linarith
  obtain ⟨j, hj, hF1, hF2, hvis⟩ := compliantThoroughSegments_cell_explore_le hp2 hx hδ1 hε hc
    (abs_roundDir i) hd0 hd_le
  set t_exp := T₀ + ((p : ℝ) + 1) * (W.take j).sum + (p : ℝ) * W[j] - (d - (W.take j).sum)
  have ht_nn : 0 ≤ t_exp := by
    have hF_nn : 0 ≤ (W.take j).sum := List.sum_nonneg fun w hw ↦ hW_nn w (List.mem_of_mem_take hw)
    have hsj_nn : 0 ≤ W[j] := hW_nn _ (List.getElem_mem hj)
    have hrem_le : d - (W.take j).sum ≤ W[j] := by linarith
    have hpW : W[j] ≤ (p : ℝ) * W[j] := by nlinarith
    have hpF : 0 ≤ ((p : ℝ) + 1) * (W.take j).sum := mul_nonneg (by linarith) hF_nn
    dsimp only [t_exp]
    linarith
  have ht_le : t_exp ≤ (C + ε_eff) * |y| := by
    have habs_xs : |roundDir i * s| = s := by
      rw [abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
    by_cases hbig : ε ≤ (p : ℝ) * r * (a ^ 2 - 1)
    · have hε_eq : ε_eff = ε := min_eq_left hbig
      rw [hε_eq]
      have hj_lt : j < compliantCellCount p (roundDir i * s) (s * r * (a ^ 2 - 1)) C ε := by
        simpa [W] using hj
      have hF_eq : (W.take j).sum = compliantUncappedPrefix p (roundDir i * s) C ε j :=
        compliantCellWidths_take_sum hj_lt
      have hs_le : W[j] ≤ compliantUncappedWidth p (roundDir i * s) C ε j :=
        compliantCellWidths_getElem_le hp2 hx hδ1 hε hc hj
      have h1 : (p : ℝ) * W[j] ≤ ε * s * compliantRatio p C ε ^ j := by
        have hmul := mul_le_mul_of_nonneg_left hs_le (show (0 : ℝ) ≤ (p : ℝ) by linarith)
        have hEq := compliantUncappedWidth_mul_sub_one hp2 (roundDir i * s) C ε j
        rw [thoroughFactor_of_even hp, habs_xs] at hEq
        push_cast at hEq
        have hsub : (p : ℝ) + 1 - 1 = (p : ℝ) := by ring
        rw [hsub] at hEq
        linarith
      have hF_closed := compliantUncappedPrefix_eq (xInit := roundDir i * s) hp2 hc j
      rw [thoroughFactor_of_even hp, habs_xs] at hF_closed
      push_cast at hF_closed
      have hgap_ne : C + ε - ((p : ℝ) + 1) ≠ 0 := by
        rw [thoroughFactor_of_even hp] at hc; push_cast at hc; linarith
      have hident :
          C * s + ((p : ℝ) + 1) * (W.take j).sum + ε * s * compliantRatio p C ε ^ j =
            (C + ε) * (s + (W.take j).sum) := by
        rw [hF_eq, hF_closed]
        field_simp [hgap_ne]
        ring
      have hrem_nn : 0 ≤ d - (W.take j).sum := by linarith
      have hCe_nn : 0 ≤ (C + ε) * (d - (W.take j).sum) := mul_nonneg (by linarith) hrem_nn
      have hy_eq : |y| = s + (W.take j).sum + (d - (W.take j).sum) := by dsimp only [d]; ring
      rw [hy_eq, mul_add]
      dsimp only [t_exp]
      linarith
    · have hε_eq : ε_eff = (p : ℝ) * r * (a ^ 2 - 1) := min_eq_right (not_le.mp hbig).le
      rw [hε_eq]
      have hle_div :
          s * r * (a ^ 2 - 1) ≤ ε * |roundDir i * s| / ((thoroughFactor p : ℝ) - 1) := by
        rw [thoroughFactor_of_even hp, habs_xs]
        push_cast
        have hsub : (p : ℝ) + 1 - 1 = (p : ℝ) := by ring
        rw [hsub, le_div_iff₀ (show (0 : ℝ) < (p : ℝ) by linarith)]
        have hlt_ε : (p : ℝ) * r * (a ^ 2 - 1) < ε := not_le.mp hbig
        have hmul_s := mul_lt_mul_of_pos_right hlt_ε hs
        linarith
      have hn1 : compliantCellCount p (roundDir i * s) (s * r * (a ^ 2 - 1)) C ε = 1 :=
        compliantCellCount_eq_one_of_le hp2 hx hδ1 hε hc hle_div
      have hj0 : j = 0 := by rw [compliantCellWidths_length, hn1] at hj; omega
      subst hj0
      have hW0 : W[0] = s * r * (a ^ 2 - 1) := by
        have h := compliantCellWidths_head_eq hp2 hx hδ1 hε hc
        rw [min_eq_right hle_div] at h
        exact h
      have hy_eq : |y| = s + d := by dsimp only [d]; ring
      dsimp only [t_exp]
      rw [hW0, hy_eq]
      simp only [List.take_zero, List.sum_nil, mul_zero, add_zero, sub_zero]
      have hCd_nn : 0 ≤ (C + (p : ℝ) * r * (a ^ 2 - 1)) * d :=
        mul_nonneg (by positivity) hd0
      have hR_eq : (C + (p : ℝ) * r * (a ^ 2 - 1)) * (s + d) =
          C * s + (p : ℝ) * (s * r * (a ^ 2 - 1)) + (C + (p : ℝ) * r * (a ^ 2 - 1)) * d := by ring
      linarith
  refine ⟨t_exp, ht_nn, ht_le, ?_⟩
  rw [DiscreteSearch.explored_iff]
  intro m
  rw [DiscreteSearch.exploredInMode_iff]
  right
  obtain ⟨idx, hidx, hmode, u, hu0, hud, htime, hval⟩ := hvis m
  change idx < L1.length at hidx
  set L2 := cellSearchSegments p (roundDir i * roundMidDist a r i)
    (s * (1 - r) * (a ^ 2 - 1)) (roundDir i)
  have hEq : compliantEvenRound hpos ε i =
      (([Segment.move 0 (roundDir i * s) ⟨0, hpos⟩] ++ L1) ++ L2) ++
        [Segment.move (roundDir i * roundMidDist a r i) 0 ⟨0, hpos⟩] := rfl
  set k := DiscreteSearch.roundStart (compliantEvenRound hpos ε) i + (1 + idx)
  have h1idx : 1 + idx < (compliantEvenRound hpos ε i).length := by
    rw [hEq]
    simp only [List.length_append, List.length_singleton]
    omega
  have hseg_eq : D.seg k = L1[idx] := by
    dsimp only [D, compliantEvenDiscrete, k]
    rw [DiscreteSearch.ofRounds_seg _ _ _ _ h1idx]
    simp only [hEq]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem_append_right (by simp)]
    simp
  have hcum_k : D.cumTime k = T₀ + totalDuration (L1.take idx) := by
    dsimp only [D, compliantEvenDiscrete, k]
    rw [DiscreteSearch.ofRounds_cumTime_add _ _ _ _ i (1 + idx) h1idx.le]
    change D.cumTime (DiscreteSearch.roundStart (compliantEvenRound hpos ε) i) +
      totalDuration ((compliantEvenRound hpos ε i).take (1 + idx)) = _
    rw [hcum_eq]
    have htake : (compliantEvenRound hpos ε i).take (1 + idx) =
        [Segment.move 0 (roundDir i * s) ⟨0, hpos⟩] ++ L1.take idx := by
      rw [hEq, List.take_append_of_le_length
          (by simp only [List.length_append, List.length_singleton]; omega),
        List.take_append_of_le_length
          (by simp only [List.length_append, List.length_singleton]; omega),
        List.take_append, List.take_of_length_le (by simp)]
      simp
    rw [htake, totalDuration_append, totalDuration_cons, totalDuration_nil, add_zero,
      Segment.move_duration, sub_zero, abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
    dsimp only [T₀]; ring
  have hval_y : roundDir i * s + roundDir i * d = y := by
    dsimp only [d]; rw [← hdiry]; linear_combination y * roundDir_mul_self i
  refine ⟨k, hseg_eq ▸ hmode, u, hu0, hseg_eq ▸ hud, ?_, ?_⟩
  · rw [hcum_k]
    have hnot_odd : ¬ Odd p := Nat.not_odd_iff_even.mpr hp
    rw [thoroughFactor_of_even hp] at htime
    simp only [hnot_odd, ↓reduceIte] at htime
    push_cast at htime
    dsimp only [t_exp]
    linarith
  · rw [hseg_eq, hval, hval_y]

/-- Phase-2 exploration-time bound for `compliantEvenDiscrete`
(`roundMidDist a r i < |y| ≤ roundEndDist a i`). -/
private lemma compliantEvenDiscrete_phase2_bound {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ}
    (hε : 0 < ε) {i : ℕ} {y : ℝ} (hdiry : roundDir i * y = |y|)
    (hm_lt : roundMidDist (evenOptA p) (evenOptR p) i < |y|)
    (hy_hi : |y| ≤ roundEndDist (evenOptA p) i) :
    let a := evenOptA p
    let r := evenOptR p
    let ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (evenOptCR p + ε_eff) * |y| ∧
      (compliantEvenDiscrete hp hpos hε).explored y t := by
  dsimp only
  obtain ⟨hp2, hpR, ha, hr0, hr1, ha2⟩ := evenOpt_basic hp hpos
  set a := evenOptA p
  set r := evenOptR p
  set C := evenOptCR p
  have hC_pos : 0 < C := by
    have := (even_cr_bounds hp2).1
    linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  set K : ℝ := 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)
  have hK_pos : 0 < K := by dsimp only [K]; nlinarith
  have hph2 : (a / (a - 1)) * K / (r * (a ^ 2 - 1) + 1) - 1 = C := evenOpt_phase2_eq_cr hp2
  set ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
  have hε_eff_nn : 0 ≤ ε_eff := le_min hε.le (by positivity)
  set D := compliantEvenDiscrete hp hpos hε
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hδ1 : 0 < s * r * (a ^ 2 - 1) := mul_pos (mul_pos hs hr0) ha2
  have hδ2 : 0 ≤ s * (1 - r) * (a ^ 2 - 1) := mul_nonneg (mul_nonneg hs.le (by linarith)) ha2.le
  have hx : roundDir i * s ≠ 0 := mul_ne_zero (roundDir_ne_zero i) hs.ne'
  have hc : (thoroughFactor p : ℝ) < C + ε := thoroughFactor_lt_evenOptCR_add hp hpos hε
  have hcum_eq : D.cumTime (DiscreteSearch.roundStart (compliantEvenRound hpos ε) i) =
      multimodalCumTime p a r i := by
    dsimp only [D, compliantEvenDiscrete]
    rw [DiscreteSearch.ofRounds_cumTime_roundStart, multimodalCumTime_eq_sum_even]
    refine Finset.sum_congr rfl fun j _ ↦ totalDuration_compliantEvenRound hp hpos hε j
  set t_exp := multimodalCumTime p a r (i + 1) - |y|
  have ht_nn : 0 ≤ t_exp := by
    dsimp only [t_exp]
    rw [multimodalCumTime_succ, multimodalRoundDur_eq_even hp ha r i]
    have hcum_nn := multimodalCumTime_nonneg (p := p) ha hr0.le hr1.le i
    have hstep : a ^ 2 ≤ 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep hs.le
    have hend := roundEndDist_eq ha i
    linarith
  have ht_le : t_exp ≤ (C + ε_eff) * |y| := by
    have hmid_val : roundMidDist a r i = s * (r * (a ^ 2 - 1) + 1) := by
      rw [roundMidDist_eq_mul ha r i]; ring
    have hcum_succ_le : multimodalCumTime p a r (i + 1) ≤ (C + 1) * roundMidDist a r i := by
      rw [multimodalCumTime_even hp ha r (i + 1), hmid_val,
        show s = a ^ i / a from roundStartDist_eq_div a i]
      have hph2_eq : (a / (a - 1)) * K = (C + 1) * (r * (a ^ 2 - 1) + 1) := by
        have hden : 0 < r * (a ^ 2 - 1) + 1 := by
          have : 0 < r * (a ^ 2 - 1) := mul_pos hr0 ha2; linarith
        exact (div_eq_iff hden.ne').mp (by linarith)
      have hfrac : (a ^ (i + 1) - 1) / (a * (a - 1)) ≤ a ^ i / a * (a / (a - 1)) := by
        have ha0 : 0 < a := by linarith
        have ha1 : 0 < a - 1 := by linarith
        have hEq : a ^ i / a * (a / (a - 1)) = a ^ (i + 1) / (a * (a - 1)) := by
          rw [pow_succ]; field_simp [ha0.ne', ha1.ne']
        rw [hEq, div_le_div_iff_of_pos_right (mul_pos ha0 ha1)]
        linarith
      calc
        (a ^ (i + 1) - 1) / (a * (a - 1)) * K
            ≤ a ^ i / a * (a / (a - 1)) * K := mul_le_mul_of_nonneg_right hfrac hK_pos.le
        _ = a ^ i / a * ((a / (a - 1)) * K) := by ring
        _ = a ^ i / a * ((C + 1) * (r * (a ^ 2 - 1) + 1)) := by rw [hph2_eq]
        _ = (C + 1) * (a ^ i / a * (r * (a ^ 2 - 1) + 1)) := by ring
    have h1 : (C + 1) * roundMidDist a r i ≤ (C + 1) * |y| :=
      mul_le_mul_of_nonneg_left hm_lt.le (by linarith)
    have h2 : 0 ≤ ε_eff * |y| := mul_nonneg hε_eff_nn (abs_nonneg y)
    dsimp only [t_exp]
    linarith
  refine ⟨t_exp, ht_nn, ht_le, ?_⟩
  rw [DiscreteSearch.explored_iff]
  intro m
  rw [DiscreteSearch.exploredInMode_iff]
  right
  set L1 := compliantThoroughSegments p hpos (roundDir i * s) (s * r * (a ^ 2 - 1)) C ε
    (roundDir i)
  set L2 := cellSearchSegments p (roundDir i * roundMidDist a r i) (s * (1 - r) * (a ^ 2 - 1))
    (roundDir i)
  have hEq : compliantEvenRound hpos ε i =
      (([Segment.move 0 (roundDir i * s) ⟨0, hpos⟩] ++ L1) ++ L2) ++
        [Segment.move (roundDir i * roundMidDist a r i) 0 ⟨0, hpos⟩] := rfl
  set d2 := |y| - roundMidDist a r i
  have hd2_0 : 0 ≤ d2 := by dsimp only [d2]; linarith
  have hd2_le : d2 ≤ s * (1 - r) * (a ^ 2 - 1) := by
    dsimp only [d2]
    have h1 := roundMidDist_eq_mul ha r i
    have h2 := roundEndDist_eq ha i
    linarith
  have hcm := cellSearchSegments_even_visit_time hp hpos (roundDir i * roundMidDist a r i)
    (s * (1 - r) * (a ^ 2 - 1)) (roundDir i) hδ2 (abs_roundDir i) hd2_0 hd2_le m
  dsimp only at hcm
  obtain ⟨hmode, u, hu0, hud, htime, hval⟩ := hcm
  set off := 1 + L1.length + m.1
  set k := DiscreteSearch.roundStart (compliantEvenRound hpos ε) i + off
  have hlen2 : L2.length = p := cellSearchSegments_length p _ _ _
  have hm2 := m.2
  have hoff_lt : off < (compliantEvenRound hpos ε i).length := by
    rw [hEq]
    simp only [List.length_append, List.length_singleton, hlen2]
    omega
  have hseg_eq : D.seg k = L2[m.1]'(by rw [hlen2]; exact hm2) := by
    dsimp only [D, compliantEvenDiscrete, k]
    rw [DiscreteSearch.ofRounds_seg _ _ _ _ hoff_lt]
    simp only [hEq]
    rw [List.getElem_append_left
        (by simp only [List.length_append, List.length_singleton, hlen2]; omega),
      List.getElem_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
    congr 1
    simp only [List.length_append, List.length_singleton, off]; omega
  have hcum_k : D.cumTime k = multimodalCumTime p a r i + s +
      ((p : ℝ) + 1) * (s * r * (a ^ 2 - 1)) + totalDuration (L2.take m.1) := by
    dsimp only [D, compliantEvenDiscrete, k]
    rw [DiscreteSearch.ofRounds_cumTime_add _ _ _ _ i off hoff_lt.le]
    change D.cumTime (DiscreteSearch.roundStart (compliantEvenRound hpos ε) i) +
      totalDuration ((compliantEvenRound hpos ε i).take off) = _
    rw [hcum_eq]
    have htake : (compliantEvenRound hpos ε i).take off =
        ([Segment.move 0 (roundDir i * s) ⟨0, hpos⟩] ++ L1) ++ L2.take m.1 := by
      rw [hEq, List.take_append_of_le_length
          (by simp only [List.length_append, List.length_singleton, hlen2]; omega),
        List.take_append, List.take_of_length_le
          (by simp only [List.length_append, List.length_singleton, off]; omega)]
      have hsub : off - ([Segment.move 0 (roundDir i * s) ⟨0, hpos⟩] ++ L1).length = m.1 := by
        simp only [List.length_append, List.length_singleton, off]; omega
      rw [hsub]
    rw [htake, totalDuration_append, totalDuration_append, totalDuration_cons, totalDuration_nil,
      add_zero, Segment.move_duration, sub_zero, abs_mul, abs_roundDir, one_mul, abs_of_pos hs,
      totalDuration_compliantThoroughSegments hp2 hx hδ1 hε hc (abs_roundDir i),
      thoroughFactor_of_even hp]
    push_cast; ring
  have hval_y : roundDir i * roundMidDist a r i + roundDir i * d2 = y := by
    dsimp only [d2]; rw [← hdiry]; linear_combination y * roundDir_mul_self i
  refine ⟨k, hseg_eq ▸ hmode, u, hu0, hseg_eq ▸ hud, ?_, ?_⟩
  · rw [hcum_k]
    dsimp only [t_exp]
    rw [multimodalCumTime_succ, multimodalRoundDur_eq_even hp ha r i]
    have hmid_val := roundMidDist_eq_mul ha r i
    dsimp only [d2] at htime
    linarith
  · rw [hseg_eq, hval, hval_y]

/-- Every coordinate `y` (`|y| ≥ 1`) is explored by `compliantEvenDiscrete` in time at most
`(evenOptCR p + min ε (p * evenOptR p * (evenOptA p ^ 2 - 1))) * |y|`. -/
private lemma compliantEvenDiscrete_explored_bound {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ}
    (hε : 0 < ε) {y : ℝ} (hy : 1 ≤ |y|) :
    let a := evenOptA p
    let r := evenOptR p
    let ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (evenOptCR p + ε_eff) * |y| ∧
      (compliantEvenDiscrete hp hpos hε).explored y t := by
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  obtain ⟨i, hdiry, hy_lo, hy_hi⟩ := exists_round_for_coord (one_lt_evenOptA hp2) hy
  have hlo : roundStartDist (evenOptA p) i ≤ |y| := by
    rcases hy_lo with h | ⟨_, h⟩ <;> linarith
  by_cases hmid : |y| ≤ roundMidDist (evenOptA p) (evenOptR p) i
  · exact compliantEvenDiscrete_phase1_bound hp hpos hε hdiry hlo hmid
  · exact compliantEvenDiscrete_phase2_bound hp hpos hε hdiry (not_le.mp hmid) hy_hi

/-- `SearchAlgorithm p` corresponding to `compliantEvenDiscrete` (Theorem 7). -/
noncomputable def compliantEvenAlg {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    SearchAlgorithm p :=
  (compliantEvenDiscrete hp hpos hε).toSearchAlgorithm fun y ↦ by
    by_cases hy : |y| < 1
    · exact ⟨0, le_rfl, (DiscreteSearch.explored_iff _ y 0).mpr fun m ↦
        (DiscreteSearch.exploredInMode_iff _ m y 0).mpr (Or.inl hy)⟩
    · obtain ⟨t, ht0, _, hexp⟩ := compliantEvenDiscrete_explored_bound hp hpos hε (not_lt.mp hy)
      exact ⟨t, ht0, hexp⟩

/-- Exact cell-0 lower bound on exploration time for `compliantEvenAlg`: for `i ≥ 2` and
`0 < d < w₀` (where `w₀ = min (ε * s_i / p) (s_i * r * (a^2 - 1))`), coordinate
`roundDir i * (s_i + d)` is not explored before `T_i + s_i + p * w₀ - d`. -/
private lemma compliantEvenAlg_not_explored_before {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ}
    (hε : 0 < ε) {i : ℕ} (hi : 2 ≤ i) {d t : ℝ} (hd0 : 0 < d)
    (hdw : d < min (ε * roundStartDist (evenOptA p) i / (p : ℝ))
      (roundStartDist (evenOptA p) i * evenOptR p * (evenOptA p ^ 2 - 1)))
    (ht : t < multimodalCumTime p (evenOptA p) (evenOptR p) i + roundStartDist (evenOptA p) i +
      (p : ℝ) * min (ε * roundStartDist (evenOptA p) i / (p : ℝ))
        (roundStartDist (evenOptA p) i * evenOptR p * (evenOptA p ^ 2 - 1)) - d) :
    ¬ (compliantEvenAlg hp hpos hε).explored
        (roundDir i * (roundStartDist (evenOptA p) i + d)) t := by
  obtain ⟨hp2, hpR, ha, hr0, hr1, ha2⟩ := evenOpt_basic hp hpos
  set a := evenOptA p
  set r := evenOptR p
  set C := evenOptCR p
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hge1 : 1 ≤ s := one_le_roundStartDist ha (i := i) (by omega)
  set y := roundDir i * (s + d)
  have habs_y : |y| = s + d := by
    dsimp only [y]; rw [abs_mul, abs_roundDir, one_mul, abs_of_pos (by linarith)]
  set w₀ := min (ε * s / (p : ℝ)) (s * r * (a ^ 2 - 1))
  intro hexp
  rw [compliantEvenAlg, DiscreteSearch.toSearchAlgorithm_explored] at hexp
  have hm := (DiscreteSearch.exploredInMode_iff _ ⟨p - 1, by omega⟩ y t).mp
    ((DiscreteSearch.explored_iff _ y t).mp hexp ⟨p - 1, by omega⟩)
  rcases hm with hlt1 | ⟨k, hmode, u, hu0, hud, hut, hval⟩
  · linarith
  · set rounds := compliantEvenRound hpos ε
    have hne : ∀ j, rounds j ≠ [] := fun j ↦ by unfold rounds compliantEvenRound; simp
    set j := DiscreteSearch.roundOf rounds hne k
    set idx := k - DiscreteSearch.roundStart rounds j
    have h1 : k < DiscreteSearch.roundStart rounds (j + 1) :=
      DiscreteSearch.lt_roundStart_roundOf_succ hne k
    have h2 : DiscreteSearch.roundStart rounds j ≤ k := DiscreteSearch.roundStart_roundOf_le hne k
    have hidx : idx < (rounds j).length := by rw [DiscreteSearch.roundStart_succ] at h1; omega
    have hk_eq : k = DiscreteSearch.roundStart rounds j + idx := by omega
    have hseg : (compliantEvenDiscrete hp hpos hε).seg k = (rounds j)[idx] := by
      rw [hk_eq]; exact DiscreteSearch.ofRounds_seg _ _ _ _ hidx
    rw [hseg] at hmode hud hval
    set sj := roundStartDist a j
    have hsj : 0 < sj := roundStartDist_pos ha j
    have hδ1j : 0 < sj * r * (a ^ 2 - 1) := mul_pos (mul_pos hsj hr0) ha2
    have hxj : roundDir j * sj ≠ 0 := mul_ne_zero (roundDir_ne_zero j) hsj.ne'
    have hc : (thoroughFactor p : ℝ) < C + ε := thoroughFactor_lt_evenOptCR_add hp hpos hε
    set L1j := compliantThoroughSegments p hpos (roundDir j * sj) (sj * r * (a ^ 2 - 1)) C ε
      (roundDir j)
    set L2j := cellSearchSegments p (roundDir j * roundMidDist a r j)
      (sj * (1 - r) * (a ^ 2 - 1)) (roundDir j)
    have hEq_rj : rounds j = (([Segment.move 0 (roundDir j * sj) ⟨0, hpos⟩] ++ L1j) ++ L2j) ++
        [Segment.move (roundDir j * roundMidDist a r j) 0 ⟨0, hpos⟩] := rfl
    have hidx_gt0 : 0 < idx := by
      by_contra h0
      have hidx0 : idx = 0 := by omega
      have hseg0 : (rounds j)[idx] = Segment.move 0 (roundDir j * sj) ⟨0, hpos⟩ := by
        simp [hEq_rj, hidx0]
      rw [hseg0, Segment.move_mode] at hmode
      have : 0 = p - 1 := congrArg Fin.val hmode; omega
    have hidx_lt_ret : idx < 1 + L1j.length + L2j.length := by
      by_contra hge
      have hlen_r : (rounds j).length = 1 + L1j.length + L2j.length + 1 := by
        rw [hEq_rj]; simp only [List.length_append, List.length_singleton]
      have hidx_last : idx = 1 + L1j.length + L2j.length := by omega
      have hseg_last : (rounds j)[idx] =
          Segment.move (roundDir j * roundMidDist a r j) 0 ⟨0, hpos⟩ := by
        simp only [hEq_rj]
        rw [List.getElem_append_right (by simp; omega)]
        simp [hidx_last, Nat.add_assoc]
      rw [hseg_last, Segment.move_mode] at hmode
      have : 0 = p - 1 := congrArg Fin.val hmode; omega
    have hdir_y_bounds : sj ≤ roundDir j * y ∧ roundDir j * y ≤ roundEndDist a j := by
      by_cases hIn1 : idx - 1 < L1j.length
      · have hget1 : (rounds j)[idx] = L1j[idx - 1] := by
          simp only [hEq_rj]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        rw [hget1] at hud hval
        have hmem := compliantThoroughSegments_mem_uIcc hp2 hxj hδ1j hε hc (abs_roundDir j)
          (List.getElem_mem hIn1) hu0 hud
        rw [hval] at hmem
        have hmid_eq : roundDir j * sj + roundDir j * (sj * r * (a ^ 2 - 1)) =
            roundDir j * roundMidDist a r j := by rw [roundMidDist_eq_mul ha r j]; ring
        rw [hmid_eq, Set.mem_uIcc] at hmem
        have hm1 := roundStartDist_le_roundMidDist ha hr0.le j
        have hm2 := roundMidDist_le_roundEndDist ha hr1.le j
        rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with hj1 | hj1 <;>
          rw [hj1] at hmem ⊢
        · rcases hmem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
        · rcases hmem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
      · have hidx2 : idx - (1 + L1j.length) < L2j.length := by omega
        have hget2 : (rounds j)[idx] = L2j[idx - (1 + L1j.length)] := by
          simp only [hEq_rj]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          congr 1
          simp only [List.length_append, List.length_singleton]
        rw [hget2] at hud hval
        have hmem := cellSearchSegments_mem_uIcc (List.getElem_mem hidx2) hu0 hud
        rw [hval] at hmem
        have hend_eq :
            roundDir j * roundMidDist a r j + roundDir j * (sj * (1 - r) * (a ^ 2 - 1)) =
              roundDir j * roundEndDist a j := by
          rw [roundMidDist_eq_mul ha r j, roundEndDist_eq ha j]; ring
        rw [hend_eq, Set.mem_uIcc] at hmem
        have hm1 := roundStartDist_le_roundMidDist ha hr0.le j
        have hm2 := roundMidDist_le_roundEndDist ha hr1.le j
        rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with hj1 | hj1 <;>
          rw [hj1] at hmem ⊢
        · rcases hmem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
        · rcases hmem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
    have hsame : roundDir j = roundDir i := by
      by_contra hne_d
      have hopp : roundDir j = -roundDir i := by
        rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with h1' | h1' <;>
          rcases abs_eq (by positivity) |>.mp (abs_roundDir i) with h2' | h2' <;> simp_all
      have hneg : roundDir j * y = -(s + d) := by
        dsimp only [y]; rw [hopp]; linear_combination -(s + d) * roundDir_mul_self i
      linarith [hdir_y_bounds.1]
    have hval_dir : roundDir j * y = s + d := by
      dsimp only [y]; rw [hsame]; linear_combination (s + d) * roundDir_mul_self i
    have hj_ge_i : i ≤ j := by
      by_contra hlt_ji
      have hji : j < i := not_le.mp hlt_ji
      have hle2 : j + 2 ≤ i := by
        by_contra hnot
        have hjeq : i = j + 1 := by omega
        subst hjeq
        exact roundDir_ne_zero j (by linarith [roundDir_succ j])
      have hend_le : roundEndDist a j ≤ s := roundEndDist_le_roundStartDist ha hle2
      linarith [hdir_y_bounds.2]
    have hcum_j : (compliantEvenDiscrete hp hpos hε).cumTime (DiscreteSearch.roundStart rounds j) =
        multimodalCumTime p a r j := by
      dsimp only [compliantEvenDiscrete]
      rw [DiscreteSearch.ofRounds_cumTime_roundStart, multimodalCumTime_eq_sum_even]
      refine Finset.sum_congr rfl fun l _ ↦ totalDuration_compliantEvenRound hp hpos hε l
    rcases lt_or_eq_of_le hj_ge_i with hlt | rfl
    · have hmono : multimodalCumTime p a r (i + 1) ≤ multimodalCumTime p a r j :=
        multimodalCumTime_mono ha hr0.le hr1.le (Nat.succ_le_of_lt hlt)
      have hdur : multimodalCumTime p a r (i + 1) =
          multimodalCumTime p a r i + s * (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) := by
        rw [multimodalCumTime_succ, multimodalRoundDur_eq_even hp ha r i]
      have hw₀_le : w₀ ≤ s * r * (a ^ 2 - 1) := min_le_right _ _
      have hcum_ge : multimodalCumTime p a r j ≤ (compliantEvenDiscrete hp hpos hε).cumTime k := by
        rw [hk_eq]
        dsimp only [compliantEvenDiscrete]
        rw [DiscreteSearch.ofRounds_cumTime_add _ _ _ _ j idx hidx.le]
        change (compliantEvenDiscrete hp hpos hε).cumTime (DiscreteSearch.roundStart rounds j) +
          totalDuration ((rounds j).take idx) ≥ _
        rw [hcum_j]
        linarith [totalDuration_nonneg ((rounds j).take idx)]
      have hstep : (p : ℝ) * w₀ ≤ s * (((p : ℝ) + 2 * r) * (a ^ 2 - 1)) := by
        have h1 : (p : ℝ) * w₀ ≤ (p : ℝ) * (s * r * (a ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_left hw₀_le (by linarith)
        have h2 : (p : ℝ) * r ≤ (p : ℝ) + 2 * r := by nlinarith
        have h3 : s * ((p : ℝ) * r) * (a ^ 2 - 1) ≤ s * ((p : ℝ) + 2 * r) * (a ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hs.le) ha2.le
        linarith
      linarith
    · have hIn1 : idx - 1 < L1j.length := by
        by_contra hnot1
        have hidx2 : idx - (1 + L1j.length) < L2j.length := by omega
        have hget2 : (rounds j)[idx] = L2j[idx - (1 + L1j.length)] := by
          simp only [hEq_rj]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          congr 1
          simp only [List.length_append, List.length_singleton]
        rw [hget2] at hud hval
        have hmem := cellSearchSegments_mem_uIcc (List.getElem_mem hidx2) hu0 hud
        rw [hval] at hmem
        have hend_eq :
            roundDir j * roundMidDist a r j + roundDir j * (sj * (1 - r) * (a ^ 2 - 1)) =
              roundDir j * roundEndDist a j := by
          rw [roundMidDist_eq_mul ha r j, roundEndDist_eq ha j]; ring
        rw [hend_eq, Set.mem_uIcc] at hmem
        have hm_le : roundMidDist a r j ≤ roundEndDist a j :=
          roundMidDist_le_roundEndDist ha hr1.le j
        have hdir_ge_mid : roundMidDist a r j ≤ roundDir j * y := by
          rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with hi1 | hi1 <;>
            rw [hi1] at hmem ⊢
          · rcases hmem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
          · rcases hmem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
        have hmid_val := roundMidDist_eq_mul ha r j
        have hw₀_le : w₀ ≤ s * r * (a ^ 2 - 1) := min_le_right _ _
        linarith
      have hget1 : (rounds j)[idx] = L1j[idx - 1] := by
        simp only [hEq_rj]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp
      rw [hget1] at hmode hud hval
      have hcum_k : (compliantEvenDiscrete hp hpos hε).cumTime k =
          multimodalCumTime p a r j + s + totalDuration (L1j.take (idx - 1)) := by
        rw [hk_eq]
        dsimp only [compliantEvenDiscrete]
        rw [DiscreteSearch.ofRounds_cumTime_add _ _ _ _ j idx hidx.le]
        change (compliantEvenDiscrete hp hpos hε).cumTime (DiscreteSearch.roundStart rounds j) +
          totalDuration ((rounds j).take idx) = _
        rw [hcum_j]
        have htake : (rounds j).take idx =
            [Segment.move 0 (roundDir j * sj) ⟨0, hpos⟩] ++ L1j.take (idx - 1) := by
          rw [hEq_rj, List.take_append_of_le_length (by simp; omega),
            List.take_append_of_le_length (by simp; omega),
            List.take_append, List.take_of_length_le (by simp; omega)]
          simp
        rw [htake, totalDuration_append, totalDuration_cons, totalDuration_nil, add_zero,
          Segment.move_duration, sub_zero, abs_mul, abs_roundDir, one_mul, abs_of_pos hsj]
        ring
      have habs_xs : |roundDir j * s| = s := by
        rw [abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
      have hdw' : d < min (ε * |roundDir j * s| / ((thoroughFactor p : ℝ) - 1))
          (s * r * (a ^ 2 - 1)) := by
        rw [thoroughFactor_of_even hp, habs_xs]
        push_cast
        have hsub : (p : ℝ) + 1 - 1 = (p : ℝ) := by ring
        rw [hsub]
        exact hdw
      have hval' : L1j[idx - 1].eval u = roundDir j * s + roundDir j * d := by
        rw [hval]; dsimp only [y]; ring
      have hge := compliantThoroughSegments_cell0_last_mode_ge hp2 hxj hδ1j hε hc
        (abs_roundDir j) hd0 hdw' hIn1 hmode hu0 hud hval'
      have hnot_odd : ¬ Odd p := Nat.not_odd_iff_even.mpr hp
      rw [thoroughFactor_of_even hp, habs_xs] at hge
      simp only [hnot_odd, ↓reduceIte] at hge
      push_cast at hge
      have hsub : (p : ℝ) + 1 - 1 = (p : ℝ) := by ring
      rw [hsub] at hge
      linarith

/-- Helper: lower bound
`ENNReal.ofReal (C + ε_eff) ≤ competitiveRatio (compliantEvenAlg hp hpos hε)`. -/
private lemma compliantEvenAlg_cr_ge {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ} (hε : 0 < ε)
    {a r C : ℝ} (ha_eq : a = evenOptA p) (hr_eq : r = evenOptR p) (hC_eq : C = evenOptCR p)
    (ha : 1 < a) (hr0 : 0 < r) (hr1 : r < 1)
    (hC_K : 1 + (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) / (a - 1) = C) :
    ENNReal.ofReal (C + min ε ((p : ℝ) * r * (a ^ 2 - 1))) ≤
      competitiveRatio (compliantEvenAlg hp hpos hε) := by
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have ha1 : 0 < a - 1 := by linarith
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  set K : ℝ := 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)
  have hK_pos : 0 < K := by dsimp only [K]; nlinarith
  set ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
  have hε_eff_pos : 0 < ε_eff := lt_min hε (by positivity)
  have hC_pos : 0 < C := by have : 0 < K / (a - 1) := div_pos hK_pos ha1; linarith
  have hC_eff_pos : 0 < C + ε_eff := by linarith
  by_contra hlt
  push Not at hlt
  set c := (competitiveRatio (compliantEvenAlg hp hpos hε)).toReal
  have hne_top : competitiveRatio (compliantEvenAlg hp hpos hε) ≠ ⊤ := ne_top_of_lt hlt
  have hc_eq : ENNReal.ofReal c = competitiveRatio (compliantEvenAlg hp hpos hε) :=
    ENNReal.ofReal_toReal hne_top
  have hc_lt : c < C + ε_eff := by
    rw [← hc_eq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hC_eff_pos).mp hlt
  have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
  set δ := (C + ε_eff - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨i₀, hi₀⟩ := exists_nat_gt ((K / (a - 1)) / δ / (a - 1))
  set i := max 2 i₀
  have hi2 : 2 ≤ i := le_max_left 2 i₀
  have hpow_large : K / (a - 1) / δ < a ^ i := by
    have hbern := bernoulli_pow_ge ha.le i
    have hi_ge : (i₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_max_right 2 i₀
    have h1 := (div_lt_iff₀ ha1).mp hi₀
    nlinarith
  have hinv_small : K / (a - 1) / a ^ i < δ := by
    rw [div_lt_iff₀ (pow_pos (by linarith) i)]
    linarith [(div_lt_iff₀ hδ).mp hpow_large]
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hT_ratio : C - δ < 1 + multimodalCumTime p a r i / s := by
    rw [multimodalCumTime_even hp ha r i, show s = a ^ i / a from roundStartDist_eq_div a i]
    have ha_ne : a ≠ 0 := by linarith
    have hpow_ne : a ^ i ≠ 0 := pow_ne_zero i ha_ne
    have hsimp :
        (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a) = K / (a - 1) - K / (a - 1) / a ^ i := by
      field_simp [ha_ne, ha1.ne', hpow_ne]
    change C - δ < 1 + (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a)
    rw [hsimp]
    linarith
  set α := min (ε / (p : ℝ)) (r * (a ^ 2 - 1))
  have hα_pos : 0 < α := lt_min (div_pos hε (by linarith)) (mul_pos hr0 ha2)
  have hα_mul : (p : ℝ) * α = ε_eff := by
    dsimp only [α, ε_eff]
    rw [mul_min_of_nonneg _ _ (show (0 : ℝ) ≤ (p : ℝ) by linarith)]
    congr 1
    · field_simp [(show (p : ℝ) ≠ 0 by linarith)]
    · ring
  have hw0_eq : min (ε * s / (p : ℝ)) (s * r * (a ^ 2 - 1)) = s * α := by
    dsimp only [α]
    rw [mul_min_of_nonneg _ _ hs.le]
    congr 1 <;> ring
  set x := min (α / 2) (δ / (2 * (c + 2)))
  have hx_pos : 0 < x := lt_min (by linarith) (div_pos hδ (by linarith))
  have hx_lt : x < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx_small : x ≤ δ / (2 * (c + 2)) := min_le_right _ _
  set d := s * x
  have hd0 : 0 < d := mul_pos hs hx_pos
  have hdw : d < min (ε * s / (p : ℝ)) (s * r * (a ^ 2 - 1)) := by
    rw [hw0_eq]; exact mul_lt_mul_of_pos_left hx_lt hs
  set y := roundDir i * (s + d)
  have habs_y : |y| = s * (1 + x) := by
    dsimp only [y, d]; rw [abs_mul, abs_roundDir, one_mul, abs_of_pos (by linarith)]; ring
  have hy1 : 1 ≤ |y| := by
    rw [habs_y]
    have hs1 := one_le_roundStartDist ha (i := i) (by omega)
    nlinarith
  have hstrict : c * |y| <
      multimodalCumTime p a r i + s +
        (p : ℝ) * min (ε * s / (p : ℝ)) (s * r * (a ^ 2 - 1)) - d := by
    have h1 : (C - δ) * s < s + multimodalCumTime p a r i := by
      have := (lt_div_iff₀ hs).mp (show C - δ - 1 < multimodalCumTime p a r i / s by linarith)
      linarith
    have h2 : (c + 1) * x ≤ δ / 2 := by
      have hcx : (c + 1) * x ≤ (c + 1) * (δ / (2 * (c + 2))) :=
        mul_le_mul_of_nonneg_left hx_small (by linarith)
      have hle1 : (c + 1) / (c + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hEq : (c + 1) * (δ / (2 * (c + 2))) = ((c + 1) / (c + 2)) * (δ / 2) := by
        field_simp [(show c + 2 ≠ 0 by linarith)]
      nlinarith
    rw [habs_y, hw0_eq]
    have hterm : (p : ℝ) * (s * α) = s * ε_eff := by rw [← hα_mul]; ring
    rw [hterm]
    have hgap : c * (1 + x) + x < C + ε_eff - δ := by dsimp only [δ] at h2 ⊢; linarith
    have hmul := mul_lt_mul_of_pos_right hgap hs
    have hL : c * (s * (1 + x)) + s * x = (c * (1 + x) + x) * s := by ring
    have hR : (C + ε_eff - δ) * s = (C - δ) * s + s * ε_eff := by ring
    dsimp only [d]
    linarith
  set t_mid := (c * |y| + (multimodalCumTime p a r i + s +
    (p : ℝ) * min (ε * s / (p : ℝ)) (s * r * (a ^ 2 - 1)) - d)) / 2
  have ht_lt : t_mid < multimodalCumTime p a r i + s +
      (p : ℝ) * min (ε * s / (p : ℝ)) (s * r * (a ^ 2 - 1)) - d := by
    dsimp only [t_mid]; linarith
  have ht_gt : c * |y| < t_mid := by dsimp only [t_mid]; linarith
  have hnot : ¬ (compliantEvenAlg hp hpos hε).explored y t_mid := by
    subst ha_eq hr_eq hC_eq
    exact compliantEvenAlg_not_explored_before hp hpos hε hi2 hd0 hdw ht_lt
  have hle := le_mul_abs_of_not_explored (compliantEvenAlg hp hpos hε) hc_nn hc_eq.ge hy1 hnot
  linarith

/-- **Theorem 7** (`thm:even_compliant`, `main.tex:884-886`): for even `p ≥ 2` and any `ε > 0`,
the practical finite-turn algorithm `compliantEvenAlg` replacing every `ThoroughSearch` call in
Algorithm 5 with `CompliantThoroughSearch` achieves:
1. Exact competitive ratio `evenOptCR p + min ε (p * evenOptR p * (evenOptA p ^ 2 - 1))`
   (hence `≤ evenOptCR p + ε` for all `ε > 0`, and exact equality `= evenOptCR p + ε` whenever
   `ε ≤ p * evenOptR p * (evenOptA p ^ 2 - 1)`),
2. At most `⌈(log 2)⁻¹ * log (81 + 400 * p / ε)⌉₊` calls to `CellSearch` per round
   (`main.tex:904`). -/
theorem even_compliant {p : ℕ} (hp : Even p) (hpos : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    let a := evenOptA p
    let r := evenOptR p
    let C := evenOptCR p
    let ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
    competitiveRatio (compliantEvenAlg hp hpos hε) = ENNReal.ofReal (C + ε_eff) ∧
    competitiveRatio (compliantEvenAlg hp hpos hε) ≤ ENNReal.ofReal (C + ε) ∧
    (ε ≤ (p : ℝ) * r * (a ^ 2 - 1) →
      competitiveRatio (compliantEvenAlg hp hpos hε) = ENNReal.ofReal (C + ε)) ∧
    ∀ i : ℕ,
      compliantCellCount p (roundDir i * roundStartDist a i)
          (roundStartDist a i * r * (a ^ 2 - 1)) C ε ≤
        Nat.ceil ((Real.log 2)⁻¹ * Real.log (81 + 400 * (p : ℝ) / ε)) := by
  dsimp only
  obtain ⟨hp2, hpR, ha, hr0, hr1, ha2⟩ := evenOpt_basic hp hpos
  set a := evenOptA p
  set r := evenOptR p
  set C := evenOptCR p
  set ε_eff := min ε ((p : ℝ) * r * (a ^ 2 - 1))
  have hε_eff_pos : 0 < ε_eff := lt_min hε (by positivity)
  have hC_lo := (even_cr_bounds hp2).1
  have hC_hi := (even_cr_bounds hp2).2
  have hC_pos : 0 < C := by linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  have hC_eff_nn : 0 ≤ C + ε_eff := by linarith
  have hph1 : 1 + 2 / (a - 1) + ((p : ℝ) + 2 * r) * (a + 1) = C := evenOpt_phase1_eq_cr hp2
  have hC_K : 1 + (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) / (a - 1) = C := by
    rw [← hph1]; field_simp [(show a - 1 ≠ 0 by linarith)]; ring
  have hcr_eq : competitiveRatio (compliantEvenAlg hp hpos hε) = ENNReal.ofReal (C + ε_eff) := by
    apply le_antisymm
    · rw [competitiveRatio_le_ofReal_iff]
      intro y hy
      rw [pointCR_le_ofReal_iff _ hy hC_eff_nn]
      obtain ⟨t, ht0, htle, hexp⟩ := compliantEvenDiscrete_explored_bound hp hpos hε hy
      have hexp' : (compliantEvenAlg hp hpos hε).explored y t := by
        rw [compliantEvenAlg, DiscreteSearch.toSearchAlgorithm_explored]
        exact hexp
      exact le_trans (explorationTime_le _ ht0 hexp') (ENNReal.ofReal_le_ofReal htle)
    · exact compliantEvenAlg_cr_ge hp hpos hε rfl rfl rfl ha hr0 hr1 hC_K
  refine ⟨hcr_eq, ?_, ?_, ?_⟩
  · rw [hcr_eq]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε ((p : ℝ) * r * (a ^ 2 - 1))])
  · intro hsmall
    rw [hcr_eq]
    dsimp only [ε_eff]
    rw [min_eq_left hsmall]
  · intro i
    have hscale : roundStartDist a i * r * (a ^ 2 - 1) =
        roundStartDist a i * (r * (a ^ 2 - 1)) := by ring
    rw [hscale, compliantCellCount_scale p (abs_roundDir i) (roundStartDist_pos ha i)]
    have hc := thoroughFactor_lt_evenOptCR_add hp hpos hε
    refine compliantCellCount_le_ceil one_ne_zero (mul_pos hr0 ha2) hε hc
      (by norm_num : (1 : ℝ) < 2) ?_ ?_
    · rw [thoroughFactor_of_even hp]
      push_cast
      have hsub : (p : ℝ) + 1 - 1 = (p : ℝ) := by ring
      rw [hsub, le_div_iff₀ (by linarith)]
      linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
    · rw [thoroughFactor_of_even hp, abs_one, mul_one]
      push_cast
      have ha_le9 : a ≤ 9 := evenOptA_le_nine hp2
      have ha2_le80 : a ^ 2 - 1 ≤ 80 := by nlinarith
      have hr_a2_le80 : r * (a ^ 2 - 1) ≤ 80 := by nlinarith
      have hsqrt_le : Real.sqrt (8 * (p : ℝ)) ≤ 3 * (p : ℝ) := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 * (p : ℝ) by linarith)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hCp_le : C - ((p : ℝ) + 1) ≤ 5 * (p : ℝ) := by linarith
      have hgap_pos : 0 < C + ε - ((p : ℝ) + 1) := by
        linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
      have hnum : (C + ε - ((p : ℝ) + 1)) * (r * (a ^ 2 - 1)) ≤ (5 * (p : ℝ) + ε) * 80 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum hε.le
      have hR : 1 + (5 * (p : ℝ) + ε) * 80 / ε = 81 + 400 * (p : ℝ) / ε := by
        field_simp [hε.ne']; ring
      linarith

/-- Counterexample showing that for large `ε` (`ε > p * evenOptR p * (evenOptA p ^ 2 - 1)`),
Algorithm 6 uses a single cell per round and achieves competitive ratio strictly less than
`evenOptCR p + ε` (`main.tex:885` writes `CR_B = CR_A + ε`). At `p = 2` and `ε = 200`,
`2 * evenOptR 2 * (evenOptA 2 ^ 2 - 1) < 160 < 200`. -/
theorem even_compliant_large_eps_counterexample :
    competitiveRatio
        (compliantEvenAlg (p := 2) (by decide) (by decide) (show (0 : ℝ) < 200 by norm_num)) <
      ENNReal.ofReal (evenOptCR 2 + 200) := by
  have h := (even_compliant (p := 2) (by decide) (by decide) (show (0 : ℝ) < 200 by norm_num)).1
  rw [h]
  have ha1 : 1 < evenOptA 2 := one_lt_evenOptA (by omega)
  have ha9 : evenOptA 2 ≤ 9 := evenOptA_le_nine (by omega)
  obtain ⟨hr0, hr1⟩ := evenOptR_mem_Ioo (p := 2) (by omega)
  have hlt_real :
      evenOptCR 2 + min 200 (((2 : ℕ) : ℝ) * evenOptR 2 * (evenOptA 2 ^ 2 - 1)) <
        evenOptCR 2 + 200 := by
    have ha2 : evenOptA 2 ^ 2 - 1 ≤ 80 := by nlinarith
    have hprod : ((2 : ℕ) : ℝ) * evenOptR 2 * (evenOptA 2 ^ 2 - 1) < 200 := by
      push_cast; nlinarith
    linarith [min_le_right (200 : ℝ) (((2 : ℕ) : ℝ) * evenOptR 2 * (evenOptA 2 ^ 2 - 1))]
  have hpos : 0 < evenOptCR 2 + 200 := by
    have h1 := (even_cr_bounds (p := 2) (by omega)).1
    have hsq := Real.sqrt_nonneg (8 * (((2 : ℕ) : ℝ) - 1))
    push_cast at h1 hsq ⊢
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt_real

/-! ### Unconditional Non-Degenerate Joint Witnesses -/

/-- Classical linear search (`p = 1`): `oddOptCR 1 = 9`, `oddOptA 1 = 2`, and `oddAlg` achieves
exact optimal competitive ratio `9` (`main.tex:916`). -/
theorem odd_p1_classical_witness :
    oddOptA 1 = 2 ∧
    oddOptCR 1 = 9 ∧
    competitiveRatio (oddAlg (p := 1) (by decide) (oddOptA 1) (one_lt_oddOptA 1)) =
      ENNReal.ofReal 9 ∧
    ∀ A : SearchAlgorithm 1, ENNReal.ofReal 9 ≤ competitiveRatio A := by
  refine ⟨oddOptA_one, oddOptCR_one, ?_, fun A ↦ ?_⟩
  · rw [odd_upbound (p := 1) (by decide), oddOptCR_one]
  · simpa only [oddOptCR_one] using odd_lowbound (p := 1) (by decide) A

/-- Exact rational non-degenerate odd-mode witness at `p = 7`: `oddOptA 7 = 3 / 2` and
`oddOptCR 7 = 25`. -/
theorem odd_p7_exact_witness :
    oddOptA 7 = 3 / 2 ∧
    oddOptCR 7 = 25 ∧
    competitiveRatio (oddAlg (p := 7) (by decide) (oddOptA 7) (one_lt_oddOptA 7)) =
      ENNReal.ofReal 25 :=
  ⟨oddOptA_seven, oddOptCR_seven, by rw [odd_upbound (p := 7) (by decide), oddOptCR_seven]⟩

/-- Joint non-degenerate witness for even `p = 2` (Theorems 2, 4, 5) and compliant odd `p = 3`
(Theorem 6) with `ε = 1 / 10`. -/
theorem joint_even_and_compliant_witness :
    (7 + Real.sqrt 8 ≤ evenOptCR 2 ∧ evenOptCR 2 ≤ 11) ∧
    (∃ A : SearchAlgorithm 2, competitiveRatio A = ENNReal.ofReal (evenOptCR 2) ∧
      ∀ B : SearchAlgorithm 2, competitiveRatio A ≤ competitiveRatio B) ∧
    competitiveRatio
        (compliantOddAlg (p := 3) (by decide) (by decide) (show (0 : ℝ) < 1 / 10 by norm_num)) =
      ENNReal.ofReal (oddOptCR 3 + 1 / 10) := by
  have hb := even_cr_bounds (p := 2) (by omega)
  have hlo : 7 + Real.sqrt 8 ≤ evenOptCR 2 := by
    have h1 := hb.1; norm_num at h1; linarith
  have hhi : evenOptCR 2 ≤ 11 := by
    have h2 := hb.2
    have h16 : (8 : ℝ) * ((2 : ℕ) : ℝ) = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)] at h2
    norm_num at h2
    linarith
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
  · refine ⟨evenAlg (p := 2) (by decide) (by decide) (evenOptA 2) (evenOptR 2)
        (one_lt_evenOptA (by omega)) (evenOptR_mem_Ioo (p := 2) (by omega)).1.le
        (evenOptR_mem_Ioo (p := 2) (by omega)).2.le,
      even_upbound (p := 2) (by decide) (by decide), fun B ↦ ?_⟩
    rw [even_upbound (p := 2) (by decide) (by decide)]
    exact even_lowbound (p := 2) (by decide) (by decide) B
  · have hsmall : (1 / 10 : ℝ) ≤ ((((3 : ℕ) : ℝ) - 1) * (oddOptA 3 ^ 2 - 1)) := by
      have hgt := three_halves_lt_oddOptA_three
      push_cast
      nlinarith
    exact (odd_compliant (p := 3) (by decide) (by decide)
      (show (0 : ℝ) < 1 / 10 by norm_num)).2.2.1 hsmall

end Papers.arxiv_2502_07000
