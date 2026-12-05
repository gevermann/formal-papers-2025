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
public import Papers.arxiv_2502_07000.Defs
public import Papers.arxiv_2502_07000.Discriminant
public import Papers.arxiv_2502_07000.MultimodalAlg
public import Papers.arxiv_2502_07000.RoundGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Practical Finite-Turn Odd-Mode Algorithm (Theorem 6)

Formalization of Theorem 6 (`thm:odd_compliant`, `main.tex:859-861`) from Section 4 of
Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce (`arXiv:2502.07000`), replacing every
`ThoroughSearch` call in Algorithm 4 (`oddAlg`) with `CompliantThoroughSearch` (Algorithm 6),
together with the large-`ε` strict-inequality witness `odd_compliant_large_eps_counterexample`.

## Main definitions

- `compliantOddRound`, `compliantOddDiscrete`, `compliantOddAlg`: genuine finite-turn practical
  odd-mode search algorithm (`thm:odd_compliant`, `main.tex:859-861`).

## Main results

- `odd_compliant` (Theorem 6, `thm:odd_compliant`): for odd `p ≥ 3` and any `ε > 0`,
  `compliantOddAlg` achieves exact competitive ratio
  `oddOptCR p + min ε ((p - 1) * (oddOptA p ^ 2 - 1)) ≤ oddOptCR p + ε` (with exact equality
  `= oddOptCR p + ε` whenever `ε ≤ (p - 1) * (oddOptA p ^ 2 - 1)`) and makes at most
  `⌈(log 2)⁻¹ * log (4 + 18 * p / ε)⌉₊` calls to `CellSearch` per round (`main.tex:877`).
- `odd_compliant_large_eps_counterexample`: witnesses that for large `ε` (e.g. `p = 3, ε = 10`),
  `compliantOddAlg` uses 1 cell per round and achieves competitive ratio strictly below
  `oddOptCR p + ε`.
-/

public section

namespace Papers.arxiv_2502_07000

open scoped ENNReal

/-- Helper: `multimodalCumTime` expressed as a finite sum of round durations. -/
private lemma multimodalCumTime_eq_sum_odd (p : ℕ) (a r : ℝ) (n : ℕ) :
    multimodalCumTime p a r n = ∑ j ∈ Finset.range n, multimodalRoundDur p a r j := by
  induction n with
  | zero => simp [multimodalCumTime_zero]
  | succ n ih => rw [multimodalCumTime_succ, Finset.sum_range_succ, ih]

/-- Round-`i` segment list for the practical compliant odd-mode algorithm (Theorem 6):
replaces `ThoroughSearch` in Algorithm 4 with `compliantThoroughSegments` using `c = oddOptCR p`
and user tolerance `ε > 0`. -/
noncomputable def compliantOddRound {p : ℕ} (hp : Odd p) (ε : ℝ) (i : ℕ) : List (Segment p) :=
  let a := oddOptA p
  let s := roundStartDist a i
  let e := roundEndDist a i
  let d := roundDir i
  [Segment.move 0 (d * s) ⟨0, hp.pos⟩] ++
    compliantThoroughSegments p hp.pos (d * s) (s * (a ^ 2 - 1)) (oddOptCR p) ε d ++
    [Segment.move (d * e) 0 ⟨0, hp.pos⟩]

/-- Helper: `oddOptCR p + ε > thoroughFactor p` for odd `p ≥ 3` and `ε > 0`. -/
private lemma thoroughFactor_lt_oddOptCR_add {p : ℕ} (hp : Odd p) {ε : ℝ} (hε : 0 < ε) :
    (thoroughFactor p : ℝ) < oddOptCR p + ε := by
  rw [thoroughFactor_of_odd hp]
  linarith [oddOptCR_ge_two_mul_add_three p]

/-- Chain property of `compliantOddRound`. -/
private lemma isChain_compliantOddRound {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {ε : ℝ} (hε : 0 < ε)
    (i : ℕ) : IsChain (compliantOddRound hp ε i) 0 0 := by
  unfold compliantOddRound
  set a := oddOptA p
  have ha : 1 < a := one_lt_oddOptA p
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hδ : 0 < s * (a ^ 2 - 1) := mul_pos hs (by nlinarith)
  have hx : roundDir i * s ≠ 0 := mul_ne_zero (roundDir_ne_zero i) hs.ne'
  have hc : (thoroughFactor p : ℝ) < oddOptCR p + ε := thoroughFactor_lt_oddOptCR_add hp hε
  have h1 : IsChain [Segment.move 0 (roundDir i * s) ⟨0, hp.pos⟩] 0 (roundDir i * s) :=
    (isChain_singleton _ _ _).mpr ⟨Segment.move_startPos _ _ _, Segment.move_endPos _ _ _⟩
  have h2 := isChain_compliantThoroughSegments (dir := roundDir i) (by omega : 2 ≤ p) hx hδ hε hc
  have hend : roundDir i * s + roundDir i * (s * (a ^ 2 - 1)) = roundDir i * roundEndDist a i := by
    rw [roundEndDist_eq ha i]; ring
  rw [hend] at h2
  have h3 : IsChain [Segment.move (roundDir i * roundEndDist a i) 0 ⟨0, hp.pos⟩]
      (roundDir i * roundEndDist a i) 0 :=
    (isChain_singleton _ _ _).mpr ⟨Segment.move_startPos _ _ _, Segment.move_endPos _ _ _⟩
  exact (h1.append h2).append h3

/-- Exact total duration of `compliantOddRound` equals `multimodalRoundDur p (oddOptA p) 1 i`. -/
private lemma totalDuration_compliantOddRound {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {ε : ℝ}
    (hε : 0 < ε) (i : ℕ) :
    totalDuration (compliantOddRound hp ε i) = multimodalRoundDur p (oddOptA p) 1 i := by
  unfold compliantOddRound
  set a := oddOptA p
  have ha : 1 < a := one_lt_oddOptA p
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hδ : 0 < s * (a ^ 2 - 1) := mul_pos hs (by nlinarith)
  have hx : roundDir i * s ≠ 0 := mul_ne_zero (roundDir_ne_zero i) hs.ne'
  have hc : (thoroughFactor p : ℝ) < oddOptCR p + ε := thoroughFactor_lt_oddOptCR_add hp hε
  rw [totalDuration_append, totalDuration_append, totalDuration_cons, totalDuration_nil, add_zero,
    totalDuration_cons, totalDuration_nil, add_zero,
    totalDuration_compliantThoroughSegments (by omega : 2 ≤ p) hx hδ hε hc (abs_roundDir i),
    Segment.move_duration, Segment.move_duration, thoroughFactor_of_odd hp,
    multimodalRoundDur_eq_odd hp ha i]
  have h1 : |roundDir i * s - 0| = s := by
    rw [sub_zero, abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
  have h2 : |0 - roundDir i * roundEndDist a i| = a ^ 2 * s := by
    rw [zero_sub, abs_neg, abs_mul, abs_roundDir, one_mul, roundEndDist_eq ha i,
      abs_of_pos (mul_pos (by nlinarith) hs)]
  rw [h1, h2]
  ring

/-- Genuine finite-turn `DiscreteSearch p` implementing the practical compliant odd-mode algorithm
of Theorem 6 (`thm:odd_compliant`, `main.tex:859-861`). -/
noncomputable def compliantOddDiscrete {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    DiscreteSearch p :=
  DiscreteSearch.ofRounds
    (compliantOddRound hp ε)
    (fun i ↦ by unfold compliantOddRound; simp)
    (isChain_compliantOddRound hp hp3 hε)
    (2 / oddOptA p)
    (div_pos (by norm_num) (by linarith [one_lt_oddOptA p]))
    (fun i ↦ by
      rw [totalDuration_compliantOddRound hp hp3 hε i]
      exact two_div_le_multimodalRoundDur (one_lt_oddOptA p) zero_le_one le_rfl i)

/-- Every coordinate `y` (`|y| ≥ 1`) is explored by `compliantOddDiscrete` in time at most
`(oddOptCR p + min ε ((p - 1) * (oddOptA p ^ 2 - 1))) * |y|`. -/
private lemma compliantOddDiscrete_explored_bound {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {ε : ℝ}
    (hε : 0 < ε) {y : ℝ} (hy : 1 ≤ |y|) :
    let a := oddOptA p
    let ε_eff := min ε (((p : ℝ) - 1) * (a ^ 2 - 1))
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (oddOptCR p + ε_eff) * |y| ∧
      (compliantOddDiscrete hp hp3 hε).explored y t := by
  dsimp only
  set a := oddOptA p
  have ha : 1 < a := one_lt_oddOptA p
  set C := oddOptCR p
  set ε_eff := min ε (((p : ℝ) - 1) * (a ^ 2 - 1))
  set D := compliantOddDiscrete hp hp3 hε
  obtain ⟨i, hdiry, hy_lo, hy_hi⟩ := exists_round_for_coord ha hy
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hδ : 0 < s * (a ^ 2 - 1) := mul_pos hs (by nlinarith)
  have hx : roundDir i * s ≠ 0 := mul_ne_zero (roundDir_ne_zero i) hs.ne'
  have hc : (thoroughFactor p : ℝ) < C + ε := thoroughFactor_lt_oddOptCR_add hp hε
  have hrx_ge : s ≤ roundDir i * y := by rw [hdiry]; rcases hy_lo with h | ⟨_, h⟩ <;> linarith
  have hcum_eq : D.cumTime (DiscreteSearch.roundStart (compliantOddRound hp ε) i) =
      multimodalCumTime p a 1 i := by
    dsimp only [D, compliantOddDiscrete]
    rw [DiscreteSearch.ofRounds_cumTime_roundStart, multimodalCumTime_eq_sum_odd]
    refine Finset.sum_congr rfl fun j _ ↦ totalDuration_compliantOddRound hp hp3 hε j
  set T₀ := multimodalCumTime p a 1 i + s
  have hT0_nn : 0 ≤ T₀ := add_nonneg (multimodalCumTime_nonneg ha zero_le_one le_rfl i) hs.le
  have hT0_le : T₀ ≤ C * s := by
    have hC_eq : C = 1 + (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) / (a - 1) := by
      have h := oddOptA_cr_formula p
      have ha1 : a - 1 ≠ 0 := by linarith
      dsimp only [C, a] at ha1 ⊢
      rw [← h]
      field_simp [ha1]
      ring
    have hcum_i : multimodalCumTime p a 1 i ≤
        s * ((((p : ℝ) + 1) * (a ^ 2 - 1) + 2) / (a - 1)) := by
      rw [multimodalCumTime_odd hp ha i]
      have hs_eq : s = a ^ i / a := roundStartDist_eq_div a i
      rw [hs_eq]
      have ha0 : 0 < a := by linarith
      have ha1 : 0 < a - 1 := by linarith
      have ha2 : 0 < a ^ 2 - 1 := by nlinarith
      have hK_nn : 0 ≤ ((p : ℝ) + 1) * (a ^ 2 - 1) + 2 := by positivity
      have hfrac : (a ^ i - 1) / (a * (a - 1)) ≤ a ^ i / a / (a - 1) := by
        rw [div_div, div_le_div_iff_of_pos_right (mul_pos ha0 ha1)]
        linarith
      calc
        (a ^ i - 1) / (a * (a - 1)) * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2)
            ≤ a ^ i / a / (a - 1) * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) :=
              mul_le_mul_of_nonneg_right hfrac hK_nn
        _ = a ^ i / a * ((((p : ℝ) + 1) * (a ^ 2 - 1) + 2) / (a - 1)) := by ring
    dsimp only [T₀]
    nlinarith
  set W := compliantCellWidths p (roundDir i * s) (s * (a ^ 2 - 1)) C ε
  set L := compliantThoroughSegments p hp.pos (roundDir i * s) (s * (a ^ 2 - 1)) C ε (roundDir i)
  have hW_nn : ∀ w ∈ W, 0 ≤ w := fun w hw ↦
    (compliantCellWidths_pos (by omega : 2 ≤ p) hx hδ hε hc hw).le
  set d := |y| - s
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith [hdiry ▸ hrx_ge]
  have hd_le : d ≤ s * (a ^ 2 - 1) := by
    dsimp only [d]
    have := roundEndDist_eq ha i
    linarith
  obtain ⟨j, hj, hF1, hF2, hvis⟩ := compliantThoroughSegments_cell_explore_le (by omega : 2 ≤ p)
    hx hδ hε hc (abs_roundDir i) hd0 hd_le
  set t_exp := T₀ + (p : ℝ) * (W.take j).sum + ((p : ℝ) - 1) * W[j] + (d - (W.take j).sum)
  have ht_nn : 0 ≤ t_exp := by
    have hF_nn : 0 ≤ (W.take j).sum := List.sum_nonneg fun w hw ↦ hW_nn w (List.mem_of_mem_take hw)
    have hsj_nn : 0 ≤ W[j] := hW_nn _ (List.getElem_mem hj)
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    dsimp only [t_exp]
    nlinarith
  have ht_le : t_exp ≤ (C + ε_eff) * |y| := by
    have hC_ge1 : 1 ≤ C := by linarith [oddOptCR_ge_two_mul_add_three p]
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have habs_xs : |roundDir i * s| = s := by
      rw [abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
    by_cases hbig : ε ≤ ((p : ℝ) - 1) * (a ^ 2 - 1)
    · have hε_eq : ε_eff = ε := min_eq_left hbig
      rw [hε_eq]
      have hj_lt : j < compliantCellCount p (roundDir i * s) (s * (a ^ 2 - 1)) C ε := by
        simpa [W] using hj
      have hF_eq : (W.take j).sum = compliantUncappedPrefix p (roundDir i * s) C ε j :=
        compliantCellWidths_take_sum hj_lt
      have hs_le : W[j] ≤ compliantUncappedWidth p (roundDir i * s) C ε j :=
        compliantCellWidths_getElem_le (by omega : 2 ≤ p) hx hδ hε hc hj
      have h1 : ((p : ℝ) - 1) * W[j] ≤ ε * s * compliantRatio p C ε ^ j := by
        have hmul := mul_le_mul_of_nonneg_left hs_le (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)
        have hEq := compliantUncappedWidth_mul_sub_one (by omega : 2 ≤ p) (roundDir i * s) C ε j
        rw [thoroughFactor_of_odd hp, habs_xs] at hEq
        linarith
      have hF_closed := compliantUncappedPrefix_eq (xInit := roundDir i * s) (by omega : 2 ≤ p) hc j
      rw [thoroughFactor_of_odd hp, habs_xs] at hF_closed
      have hgap_ne : C + ε - (p : ℝ) ≠ 0 := by
        rw [thoroughFactor_of_odd hp] at hc; linarith
      have hident :
          C * s + (p : ℝ) * (W.take j).sum + ε * s * compliantRatio p C ε ^ j =
            (C + ε) * (s + (W.take j).sum) := by
        rw [hF_eq, hF_closed]
        field_simp [hgap_ne]
        ring
      have hy_eq : |y| = s + (W.take j).sum + (d - (W.take j).sum) := by dsimp only [d]; ring
      rw [hy_eq]
      dsimp only [t_exp]
      nlinarith
    · have hε_eq : ε_eff = ((p : ℝ) - 1) * (a ^ 2 - 1) := min_eq_right (not_le.mp hbig).le
      rw [hε_eq]
      have hle_div : s * (a ^ 2 - 1) ≤ ε * |roundDir i * s| / ((thoroughFactor p : ℝ) - 1) := by
        rw [thoroughFactor_of_odd hp, habs_xs, le_div_iff₀ (show (0 : ℝ) < (p : ℝ) - 1 by linarith)]
        have hlt_ε : ((p : ℝ) - 1) * (a ^ 2 - 1) < ε := not_le.mp hbig
        have hmul_s := mul_lt_mul_of_pos_right hlt_ε hs
        linarith
      have hn1 : compliantCellCount p (roundDir i * s) (s * (a ^ 2 - 1)) C ε = 1 :=
        compliantCellCount_eq_one_of_le (by omega : 2 ≤ p) hx hδ hε hc hle_div
      have hj0 : j = 0 := by rw [compliantCellWidths_length, hn1] at hj; omega
      subst hj0
      have hW0 : W[0] = s * (a ^ 2 - 1) := by
        have h := compliantCellWidths_head_eq (by omega : 2 ≤ p) hx hδ hε hc
        rw [min_eq_right hle_div] at h
        exact h
      have hy_eq : |y| = s + d := by dsimp only [d]; ring
      dsimp only [t_exp]
      rw [hW0, hy_eq]
      simp only [List.take_zero, List.sum_nil, mul_zero, add_zero, sub_zero]
      have h1 : 1 ≤ C + ((p : ℝ) - 1) * (a ^ 2 - 1) := by nlinarith
      have h2 : d ≤ (C + ((p : ℝ) - 1) * (a ^ 2 - 1)) * d := by nlinarith
      have hR : (C + ((p : ℝ) - 1) * (a ^ 2 - 1)) * (s + d) =
          C * s + ((p : ℝ) - 1) * (s * (a ^ 2 - 1)) +
            (C + ((p : ℝ) - 1) * (a ^ 2 - 1)) * d := by ring
      linarith
  refine ⟨t_exp, ht_nn, ht_le, ?_⟩
  rw [DiscreteSearch.explored_iff]
  intro m
  rw [DiscreteSearch.exploredInMode_iff]
  right
  obtain ⟨idx, hidx, hmode, u, hu0, hud, htime, hval⟩ := hvis m
  change idx < L.length at hidx
  have hEq : compliantOddRound hp ε i =
      ([Segment.move 0 (roundDir i * s) ⟨0, hp.pos⟩] ++ L) ++
        [Segment.move (roundDir i * roundEndDist a i) 0 ⟨0, hp.pos⟩] := rfl
  set k := DiscreteSearch.roundStart (compliantOddRound hp ε) i + (1 + idx)
  have h1idx : 1 + idx < (compliantOddRound hp ε i).length := by
    rw [hEq]
    simp only [List.length_append, List.length_singleton]
    omega
  have hseg_eq : D.seg k = L[idx] := by
    dsimp only [D, compliantOddDiscrete, k]
    rw [DiscreteSearch.ofRounds_seg _ _ _ _ h1idx]
    simp only [hEq]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem_append_right (by simp)]
    simp
  have hcum_k : D.cumTime k = T₀ + totalDuration (L.take idx) := by
    dsimp only [D, compliantOddDiscrete, k]
    rw [DiscreteSearch.ofRounds_cumTime_add _ _ _ _ i (1 + idx) h1idx.le]
    change D.cumTime (DiscreteSearch.roundStart (compliantOddRound hp ε) i) +
      totalDuration ((compliantOddRound hp ε i).take (1 + idx)) = _
    rw [hcum_eq]
    have htake : (compliantOddRound hp ε i).take (1 + idx) =
        [Segment.move 0 (roundDir i * s) ⟨0, hp.pos⟩] ++ L.take idx := by
      rw [hEq, List.take_append_of_le_length
        (by simp only [List.length_append, List.length_singleton]; omega),
        List.take_append, List.take_of_length_le (by simp)]
      simp
    rw [htake, totalDuration_append, totalDuration_cons, totalDuration_nil, add_zero,
      Segment.move_duration, sub_zero, abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
    dsimp only [T₀]
    ring
  have hval_y : roundDir i * s + roundDir i * d = y := by
    dsimp only [d]
    rw [← hdiry]
    linear_combination y * roundDir_mul_self i
  refine ⟨k, hseg_eq ▸ hmode, u, hu0, hseg_eq ▸ hud, ?_, ?_⟩
  · rw [hcum_k]
    rw [thoroughFactor_of_odd hp] at htime
    simp only [hp, ↓reduceIte] at htime
    dsimp only [t_exp]
    linarith
  · rw [hseg_eq, hval, hval_y]

/-- `SearchAlgorithm p` corresponding to `compliantOddDiscrete` (Theorem 6). -/
noncomputable def compliantOddAlg {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    SearchAlgorithm p :=
  (compliantOddDiscrete hp hp3 hε).toSearchAlgorithm fun y ↦ by
    by_cases hy : |y| < 1
    · exact ⟨0, le_rfl, (DiscreteSearch.explored_iff _ y 0).mpr fun m ↦
        (DiscreteSearch.exploredInMode_iff _ m y 0).mpr (Or.inl hy)⟩
    · obtain ⟨t, ht0, _, hexp⟩ := compliantOddDiscrete_explored_bound hp hp3 hε (not_lt.mp hy)
      exact ⟨t, ht0, hexp⟩

/-- Exact cell-0 lower bound on exploration time for `compliantOddAlg`: for `i ≥ 2` and
`0 < d < w₀` (where `w₀ = min (ε * s_i / (p - 1)) (s_i * (a^2 - 1))`), coordinate
`roundDir i * (s_i + d)` is not explored before `T_i + s_i + (p - 1) * w₀ + d`. -/
private lemma compliantOddAlg_not_explored_before {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {ε : ℝ}
    (hε : 0 < ε) {i : ℕ} (hi : 2 ≤ i) {d t : ℝ} (hd0 : 0 < d)
    (hdw : d < min (ε * roundStartDist (oddOptA p) i / ((p : ℝ) - 1))
      (roundStartDist (oddOptA p) i * (oddOptA p ^ 2 - 1)))
    (ht : t < multimodalCumTime p (oddOptA p) 1 i + roundStartDist (oddOptA p) i +
      ((p : ℝ) - 1) * min (ε * roundStartDist (oddOptA p) i / ((p : ℝ) - 1))
        (roundStartDist (oddOptA p) i * (oddOptA p ^ 2 - 1)) + d) :
    ¬ (compliantOddAlg hp hp3 hε).explored
        (roundDir i * (roundStartDist (oddOptA p) i + d)) t := by
  set a := oddOptA p
  have ha : 1 < a := one_lt_oddOptA p
  set C := oddOptCR p
  set s := roundStartDist a i
  have hs : 0 < s := roundStartDist_pos ha i
  have hge1 : 1 ≤ s := one_le_roundStartDist ha (i := i) (by omega)
  set y := roundDir i * (s + d)
  have habs_y : |y| = s + d := by
    dsimp only [y]; rw [abs_mul, abs_roundDir, one_mul, abs_of_pos (by linarith)]
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  set w₀ := min (ε * s / ((p : ℝ) - 1)) (s * (a ^ 2 - 1))
  intro hexp
  rw [compliantOddAlg, DiscreteSearch.toSearchAlgorithm_explored] at hexp
  have hm := (DiscreteSearch.exploredInMode_iff _ ⟨p - 1, by omega⟩ y t).mp
    ((DiscreteSearch.explored_iff _ y t).mp hexp ⟨p - 1, by omega⟩)
  rcases hm with hlt1 | ⟨k, hmode, u, hu0, hud, hut, hval⟩
  · linarith
  · set rounds := compliantOddRound hp ε
    have hne : ∀ j, rounds j ≠ [] := fun j ↦ by unfold rounds compliantOddRound; simp
    set j := DiscreteSearch.roundOf rounds hne k
    set idx := k - DiscreteSearch.roundStart rounds j
    have h1 : k < DiscreteSearch.roundStart rounds (j + 1) :=
      DiscreteSearch.lt_roundStart_roundOf_succ hne k
    have h2 : DiscreteSearch.roundStart rounds j ≤ k := DiscreteSearch.roundStart_roundOf_le hne k
    have hidx : idx < (rounds j).length := by
      rw [DiscreteSearch.roundStart_succ] at h1; omega
    have hk_eq : k = DiscreteSearch.roundStart rounds j + idx := by omega
    have hseg : (compliantOddDiscrete hp hp3 hε).seg k = (rounds j)[idx] := by
      rw [hk_eq]
      exact DiscreteSearch.ofRounds_seg _ _ _ _ hidx
    rw [hseg] at hmode hud hval
    set sj := roundStartDist a j
    have hsj : 0 < sj := roundStartDist_pos ha j
    have hδj : 0 < sj * (a ^ 2 - 1) := mul_pos hsj (by nlinarith)
    have hxj : roundDir j * sj ≠ 0 := mul_ne_zero (roundDir_ne_zero j) hsj.ne'
    have hc : (thoroughFactor p : ℝ) < C + ε := thoroughFactor_lt_oddOptCR_add hp hε
    set L_j := compliantThoroughSegments p hp.pos (roundDir j * sj) (sj * (a ^ 2 - 1)) C ε
      (roundDir j)
    have hEq_rj : rounds j = ([Segment.move 0 (roundDir j * sj) ⟨0, hp.pos⟩] ++ L_j) ++
        [Segment.move (roundDir j * roundEndDist a j) 0 ⟨0, hp.pos⟩] := rfl
    have hidx_gt0 : 0 < idx := by
      by_contra h0
      have hidx0 : idx = 0 := by omega
      have hseg0 : (rounds j)[idx] = Segment.move 0 (roundDir j * sj) ⟨0, hp.pos⟩ := by
        simp [hEq_rj, hidx0]
      rw [hseg0, Segment.move_mode] at hmode
      have : 0 = p - 1 := congrArg Fin.val hmode
      omega
    have hidx_lt : idx - 1 < L_j.length := by
      by_contra hge
      have hlen_r : (rounds j).length = 1 + L_j.length + 1 := by
        rw [hEq_rj]; simp only [List.length_append, List.length_singleton]
      have hidx_last : idx = 1 + L_j.length := by omega
      have hseg_last : (rounds j)[idx] =
          Segment.move (roundDir j * roundEndDist a j) 0 ⟨0, hp.pos⟩ := by
        simp only [hEq_rj]
        rw [List.getElem_append_right (by simp; omega)]
        simp [hidx_last]
      rw [hseg_last, Segment.move_mode] at hmode
      have : 0 = p - 1 := congrArg Fin.val hmode
      omega
    have hget_L : (rounds j)[idx] = L_j[idx - 1] := by
      simp only [hEq_rj]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
    rw [hget_L] at hmode hud hval
    have hy_mem : y ∈ Set.uIcc (roundDir j * sj)
        (roundDir j * sj + roundDir j * (sj * (a ^ 2 - 1))) := by
      rw [← hval]
      exact compliantThoroughSegments_mem_uIcc (by omega : 2 ≤ p) hxj hδj hε hc (abs_roundDir j)
        (List.getElem_mem hidx_lt) hu0 hud
    have hdir_y_bounds : sj ≤ roundDir j * y ∧ roundDir j * y ≤ roundEndDist a j := by
      have hend : roundDir j * sj + roundDir j * (sj * (a ^ 2 - 1)) =
          roundDir j * roundEndDist a j := by rw [roundEndDist_eq ha j]; ring
      rw [hend, Set.mem_uIcc] at hy_mem
      rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with hj1 | hj1 <;>
        rw [hj1] at hy_mem ⊢
      · rcases hy_mem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;>
          linarith [roundStartDist_lt_end ha j]
      · rcases hy_mem with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;>
          linarith [roundStartDist_lt_end ha j]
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
    have hcum_j : (compliantOddDiscrete hp hp3 hε).cumTime (DiscreteSearch.roundStart rounds j) =
        multimodalCumTime p a 1 j := by
      dsimp only [compliantOddDiscrete]
      rw [DiscreteSearch.ofRounds_cumTime_roundStart, multimodalCumTime_eq_sum_odd]
      refine Finset.sum_congr rfl fun l _ ↦ totalDuration_compliantOddRound hp hp3 hε l
    have hcum_k : (compliantOddDiscrete hp hp3 hε).cumTime k =
        multimodalCumTime p a 1 j + sj + totalDuration (L_j.take (idx - 1)) := by
      rw [hk_eq]
      dsimp only [compliantOddDiscrete]
      rw [DiscreteSearch.ofRounds_cumTime_add _ _ _ _ j idx hidx.le]
      change (compliantOddDiscrete hp hp3 hε).cumTime (DiscreteSearch.roundStart rounds j) +
        totalDuration ((rounds j).take idx) = _
      rw [hcum_j]
      have htake : (rounds j).take idx =
          [Segment.move 0 (roundDir j * sj) ⟨0, hp.pos⟩] ++ L_j.take (idx - 1) := by
        rw [hEq_rj, List.take_append_of_le_length (by simp; omega), List.take_append,
          List.take_of_length_le (by simp; omega)]
        simp
      rw [htake, totalDuration_append, totalDuration_cons, totalDuration_nil, add_zero,
        Segment.move_duration, sub_zero, abs_mul, abs_roundDir, one_mul, abs_of_pos hsj]
      ring
    rcases lt_or_eq_of_le hj_ge_i with hlt | rfl
    · have hmono : multimodalCumTime p a 1 (i + 1) ≤ multimodalCumTime p a 1 j :=
        multimodalCumTime_mono ha zero_le_one le_rfl (Nat.succ_le_of_lt hlt)
      have hdur : multimodalCumTime p a 1 (i + 1) =
          multimodalCumTime p a 1 i + s * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) := by
        rw [multimodalCumTime_succ, multimodalRoundDur_eq_odd hp ha i]
      have hw₀_le : w₀ ≤ s * (a ^ 2 - 1) := min_le_right _ _
      have hnn : 0 ≤ totalDuration (L_j.take (idx - 1)) := totalDuration_nonneg _
      have ha2 : 0 < a ^ 2 - 1 := by nlinarith
      nlinarith
    · have habs_xs : |roundDir j * s| = s := by
        rw [abs_mul, abs_roundDir, one_mul, abs_of_pos hs]
      have hdw' : d < min (ε * |roundDir j * s| / ((thoroughFactor p : ℝ) - 1))
          (s * (a ^ 2 - 1)) := by
        rw [thoroughFactor_of_odd hp, habs_xs]; exact hdw
      have hval' : L_j[idx - 1].eval u = roundDir j * s + roundDir j * d := by
        rw [hval]; dsimp only [y]; ring
      have hge := compliantThoroughSegments_cell0_last_mode_ge (by omega : 2 ≤ p) hxj hδj hε hc
        (abs_roundDir j) hd0 hdw' hidx_lt hmode hu0 hud hval'
      rw [thoroughFactor_of_odd hp, habs_xs] at hge
      simp only [hp, ↓reduceIte] at hge
      linarith

/-- **Theorem 6** (`thm:odd_compliant`, `main.tex:859-861`): for odd `p ≥ 3` and any `ε > 0`, the
practical finite-turn algorithm `compliantOddAlg` replacing every `ThoroughSearch` call in
Algorithm 4 with `CompliantThoroughSearch` achieves:
1. Exact competitive ratio `oddOptCR p + min ε ((p - 1) * (oddOptA p ^ 2 - 1))` (hence
   `≤ oddOptCR p + ε` for all `ε > 0`, and exact equality `= oddOptCR p + ε` whenever
   `ε ≤ (p - 1) * (oddOptA p ^ 2 - 1)`),
2. At most `⌈(log 2)⁻¹ * log (4 + 18 * p / ε)⌉₊` calls to `CellSearch` per round
   (`main.tex:877`). -/
theorem odd_compliant {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    let a := oddOptA p
    let C := oddOptCR p
    let ε_eff := min ε (((p : ℝ) - 1) * (a ^ 2 - 1))
    competitiveRatio (compliantOddAlg hp hp3 hε) = ENNReal.ofReal (C + ε_eff) ∧
    competitiveRatio (compliantOddAlg hp hp3 hε) ≤ ENNReal.ofReal (C + ε) ∧
    (ε ≤ ((p : ℝ) - 1) * (a ^ 2 - 1) →
      competitiveRatio (compliantOddAlg hp hp3 hε) = ENNReal.ofReal (C + ε)) ∧
    ∀ i : ℕ,
      compliantCellCount p (roundDir i * roundStartDist a i)
          (roundStartDist a i * (a ^ 2 - 1)) C ε ≤
        Nat.ceil ((Real.log 2)⁻¹ * Real.log (4 + 18 * (p : ℝ) / ε)) := by
  dsimp only
  set a := oddOptA p
  have ha : 1 < a := one_lt_oddOptA p
  set C := oddOptCR p
  set ε_eff := min ε (((p : ℝ) - 1) * (a ^ 2 - 1))
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hε_eff_pos : 0 < ε_eff := lt_min hε (mul_pos (by linarith) ha2)
  have hC_pos : 0 < C := by linarith [oddOptCR_ge_two_mul_add_three p]
  have hC_eff_pos : 0 < C + ε_eff := by linarith
  have hcr_eq : competitiveRatio (compliantOddAlg hp hp3 hε) = ENNReal.ofReal (C + ε_eff) := by
    apply le_antisymm
    · rw [competitiveRatio_le_ofReal_iff]
      intro y hy
      rw [pointCR_le_ofReal_iff _ hy hC_eff_pos.le]
      obtain ⟨t, ht0, htle, hexp⟩ := compliantOddDiscrete_explored_bound hp hp3 hε hy
      have hexp' : (compliantOddAlg hp hp3 hε).explored y t := by
        rw [compliantOddAlg, DiscreteSearch.toSearchAlgorithm_explored]
        exact hexp
      exact le_trans (explorationTime_le _ ht0 hexp') (ENNReal.ofReal_le_ofReal htle)
    · by_contra hlt
      push Not at hlt
      set c := (competitiveRatio (compliantOddAlg hp hp3 hε)).toReal
      have hne_top : competitiveRatio (compliantOddAlg hp hp3 hε) ≠ ⊤ := ne_top_of_lt hlt
      have hc_eq : ENNReal.ofReal c = competitiveRatio (compliantOddAlg hp hp3 hε) :=
        ENNReal.ofReal_toReal hne_top
      have hc_lt : c < C + ε_eff := by
        rw [← hc_eq] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hC_eff_pos).mp hlt
      have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
      set δ := (C + ε_eff - c) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      set K := ((p : ℝ) + 1) * (a ^ 2 - 1) + 2
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have ha1 : 0 < a - 1 := by linarith
      have hC_eq : C = 1 + K / (a - 1) := by
        have h := oddOptA_cr_formula p
        dsimp only [C, K, a] at ha1 ⊢
        rw [← h]; field_simp [ha1.ne']; ring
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
      have hT_ratio : C - δ < 1 + multimodalCumTime p a 1 i / s := by
        rw [multimodalCumTime_odd hp ha i]
        have hs_eq : s = a ^ i / a := roundStartDist_eq_div a i
        rw [hs_eq]
        have ha_ne : a ≠ 0 := by linarith
        have hpow_ne : a ^ i ≠ 0 := pow_ne_zero i ha_ne
        have hsimp :
            (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a) =
              K / (a - 1) - K / (a - 1) / a ^ i := by
          field_simp [ha_ne, ha1.ne', hpow_ne]
        change C - δ < 1 + (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a)
        rw [hsimp, hC_eq]
        linarith
      set α := min (ε / ((p : ℝ) - 1)) (a ^ 2 - 1)
      have hα_pos : 0 < α := lt_min (div_pos hε (by linarith)) ha2
      have hα_mul : ((p : ℝ) - 1) * α = ε_eff := by
        dsimp only [α, ε_eff]
        rw [mul_min_of_nonneg _ _ (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]
        congr 1
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]
      have hw0_eq : min (ε * s / ((p : ℝ) - 1)) (s * (a ^ 2 - 1)) = s * α := by
        dsimp only [α]
        rw [mul_min_of_nonneg _ _ hs.le]
        congr 1; ring
      set x := min (α / 2) (δ / (2 * (c + 1)))
      have hx_pos : 0 < x := lt_min (by linarith) (div_pos hδ (by linarith))
      have hx_lt : x < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hx_small : x ≤ δ / (2 * (c + 1)) := min_le_right _ _
      set d := s * x
      have hd0 : 0 < d := mul_pos hs hx_pos
      have hdw : d < min (ε * s / ((p : ℝ) - 1)) (s * (a ^ 2 - 1)) := by
        rw [hw0_eq]; exact mul_lt_mul_of_pos_left hx_lt hs
      set y := roundDir i * (s + d)
      have habs_y : |y| = s * (1 + x) := by
        dsimp only [y, d]
        rw [abs_mul, abs_roundDir, one_mul, abs_of_pos (by linarith)]
        ring
      have hy1 : 1 ≤ |y| := by
        rw [habs_y]
        have hs1 := one_le_roundStartDist ha (i := i) (by omega)
        nlinarith
      have hstrict : c * |y| <
          multimodalCumTime p a 1 i + s +
            ((p : ℝ) - 1) * min (ε * s / ((p : ℝ) - 1)) (s * (a ^ 2 - 1)) + d := by
        have h1 : (C - δ) * s < s + multimodalCumTime p a 1 i := by
          have := (lt_div_iff₀ hs).mp
            (show C - δ - 1 < multimodalCumTime p a 1 i / s by linarith)
          linarith
        have h2 : c * x ≤ δ / 2 := by
          have hcx : c * x ≤ c * (δ / (2 * (c + 1))) := mul_le_mul_of_nonneg_left hx_small hc_nn
          have hle1 : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hEq : c * (δ / (2 * (c + 1))) = (c / (c + 1)) * (δ / 2) := by
            field_simp [(show c + 1 ≠ 0 by linarith)]
          nlinarith
        rw [habs_y, hw0_eq]
        have hterm : ((p : ℝ) - 1) * (s * α) = s * ε_eff := by rw [← hα_mul]; ring
        rw [hterm]
        have hgap : c * (1 + x) < C + ε_eff - δ := by dsimp only [δ] at h2 ⊢; linarith
        have hmul := mul_lt_mul_of_pos_right hgap hs
        have hL : c * (s * (1 + x)) = c * (1 + x) * s := by ring
        have hR : (C + ε_eff - δ) * s = (C - δ) * s + s * ε_eff := by ring
        linarith
      set t_mid := (c * |y| + (multimodalCumTime p a 1 i + s +
        ((p : ℝ) - 1) * min (ε * s / ((p : ℝ) - 1)) (s * (a ^ 2 - 1)) + d)) / 2
      have ht_lt : t_mid < multimodalCumTime p a 1 i + s +
          ((p : ℝ) - 1) * min (ε * s / ((p : ℝ) - 1)) (s * (a ^ 2 - 1)) + d := by
        dsimp only [t_mid]; linarith
      have ht_gt : c * |y| < t_mid := by dsimp only [t_mid]; linarith
      have hnot := compliantOddAlg_not_explored_before hp hp3 hε hi2 hd0 hdw ht_lt
      have hle := le_mul_abs_of_not_explored (compliantOddAlg hp hp3 hε) hc_nn hc_eq.ge hy1 hnot
      linarith
  refine ⟨hcr_eq, ?_, ?_, ?_⟩
  · rw [hcr_eq]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (((p : ℝ) - 1) * (a ^ 2 - 1))])
  · intro hsmall
    rw [hcr_eq]
    dsimp only [ε_eff]
    rw [min_eq_left hsmall]
  · intro i
    rw [compliantCellCount_scale p (abs_roundDir i) (roundStartDist_pos ha i)]
    have hc := thoroughFactor_lt_oddOptCR_add hp hε
    refine compliantCellCount_le_ceil one_ne_zero ha2 hε hc
      (by norm_num : (1 : ℝ) < 2) ?_ ?_
    · rw [thoroughFactor_of_odd hp, le_div_iff₀ (by linarith)]
      linarith [oddOptCR_ge_two_mul_add_three p]
    · rw [thoroughFactor_of_odd hp, abs_one, mul_one]
      have ha_lt2 : a < 2 := oddOptA_lt_two (by omega)
      have ha2_lt3 : a ^ 2 - 1 < 3 := by nlinarith
      have hCp_le : C - (p : ℝ) ≤ 6 * (p : ℝ) := oddOptCR_sub_le_six_mul hp3
      have hnum : (C + ε - (p : ℝ)) * (a ^ 2 - 1) ≤ (6 * (p : ℝ) + ε) * 3 := by
        have h1 : 0 < C + ε - (p : ℝ) := by linarith [oddOptCR_ge_two_mul_add_three p]
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum hε.le
      have hR : 1 + (6 * (p : ℝ) + ε) * 3 / ε = 4 + 18 * (p : ℝ) / ε := by
        field_simp [hε.ne']; ring
      linarith

/-- Counterexample showing that for large `ε` (`ε > (p - 1) * (oddOptA p ^ 2 - 1)`),
Algorithm 6 uses a single cell per round and achieves competitive ratio strictly less than
`oddOptCR p + ε` (`main.tex:860` writes `CR_B = CR_A + ε`). At `p = 3` and `ε = 10`,
`(3 - 1) * (oddOptA 3 ^ 2 - 1) < 6 < 10`. -/
theorem odd_compliant_large_eps_counterexample :
    competitiveRatio
        (compliantOddAlg (p := 3) (by decide) (by decide) (show (0 : ℝ) < 10 by norm_num)) <
      ENNReal.ofReal (oddOptCR 3 + 10) := by
  have h := (odd_compliant (p := 3) (by decide) (by decide) (show (0 : ℝ) < 10 by norm_num)).1
  rw [h]
  have ha_lt2 : oddOptA 3 < 2 := oddOptA_lt_two (by omega)
  have ha_gt1 : 1 < oddOptA 3 := one_lt_oddOptA 3
  have hlt_real :
      oddOptCR 3 + min 10 ((((3 : ℕ) : ℝ) - 1) * (oddOptA 3 ^ 2 - 1)) < oddOptCR 3 + 10 := by
    have h1 : ((((3 : ℕ) : ℝ) - 1) * (oddOptA 3 ^ 2 - 1)) < 10 := by
      push_cast; nlinarith
    linarith [min_le_right (10 : ℝ) ((((3 : ℕ) : ℝ) - 1) * (oddOptA 3 ^ 2 - 1))]
  have hpos : 0 < oddOptCR 3 + 10 := by
    have hge := oddOptCR_ge_two_mul_add_three 3
    push_cast at hge
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt_real

end Papers.arxiv_2502_07000
