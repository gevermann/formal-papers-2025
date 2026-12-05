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


public import Papers.arxiv_2502_07000.RoundGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Multimodal Search Algorithms (Algorithms 4 and 5)

Construction of Algorithm 4 (`alg:odd`, `oddAlg`) and Algorithm 5 (`alg:even`, `evenAlg`) as
genuine `SearchAlgorithm p` trajectories with explicit `DiscreteThoroughSearch` (Algorithm 2)
approximability proofs (`arXiv:2502.07000`, Sections 2.2–2.3).

## Main definitions

- `roundMidDist`, `multimodalRoundDur`, `multimodalCumTime`: round timing of Algorithms 4–5.
- `multimodalApproxRound`, `multimodalApproxDiscrete`: finite-turn discrete approximants.
- `multimodalAlg`: unified valid `SearchAlgorithm p` family.
- `oddAlg`, `evenAlg`: Algorithms 4 and 5.
-/

public section

namespace Papers.arxiv_2502_07000

/-- Phase-1 midpoint distance `m_i = rStart i + r * (rEnd i - rStart i)` for round `i`. -/
noncomputable def roundMidDist (a r : ℝ) (i : ℕ) : ℝ :=
  roundStartDist a i + r * (roundEndDist a i - roundStartDist a i)

/-- At `r = 1`, `roundMidDist a 1 i = roundEndDist a i`. -/
lemma roundMidDist_one (a : ℝ) (i : ℕ) : roundMidDist a 1 i = roundEndDist a i := by
  unfold roundMidDist
  ring

/-- Multiplicative form of `roundMidDist` for `a > 1`. -/
lemma roundMidDist_eq_mul {a : ℝ} (ha : 1 < a) (r : ℝ) (i : ℕ) :
    roundMidDist a r i = roundStartDist a i * (1 + r * (a ^ 2 - 1)) := by
  unfold roundMidDist
  rw [roundEndDist_eq ha i]
  ring

/-- `roundStartDist a i ≤ roundMidDist a r i` for `a > 1` and `0 ≤ r`. -/
lemma roundStartDist_le_roundMidDist {a r : ℝ} (ha : 1 < a) (hr0 : 0 ≤ r) (i : ℕ) :
    roundStartDist a i ≤ roundMidDist a r i := by
  unfold roundMidDist
  exact le_add_of_nonneg_right (mul_nonneg hr0 (by linarith [roundStartDist_lt_end ha i]))

/-- `roundMidDist a r i ≤ roundEndDist a i` for `a > 1` and `r ≤ 1`. -/
lemma roundMidDist_le_roundEndDist {a r : ℝ} (ha : 1 < a) (hr1 : r ≤ 1) (i : ℕ) :
    roundMidDist a r i ≤ roundEndDist a i := by
  unfold roundMidDist
  have hlt := (roundStartDist_lt_end ha i).le
  have : r * (roundEndDist a i - roundStartDist a i) ≤
      1 * (roundEndDist a i - roundStartDist a i) :=
    mul_le_mul_of_nonneg_right hr1 (by linarith)
  linarith

/-- Duration of round `i` of the unified optimal algorithm (`r = 1` for odd `p`,
`0 ≤ r ≤ 1` for even `p`). -/
noncomputable def multimodalRoundDur (p : ℕ) (a r : ℝ) (i : ℕ) : ℝ :=
  roundStartDist a i +
    (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) +
    (p : ℝ) * (roundEndDist a i - roundMidDist a r i) +
    roundMidDist a r i

/-- Closed-form round duration: for odd `p` (`r = 1`), `a^{i-1}((p+1)(a^2 - 1) + 2)`;
for even `p`, `a^{i-1}(2 + (p + 2r)(a^2 - 1))`. -/
lemma multimodalRoundDur_eq_odd {p : ℕ} (hp : Odd p) {a : ℝ} (ha : 1 < a) (i : ℕ) :
    multimodalRoundDur p a 1 i =
      roundStartDist a i * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) := by
  unfold multimodalRoundDur roundMidDist
  rw [thoroughFactor_of_odd hp, roundEndDist_eq ha i]
  ring

/-- Closed-form round duration for even `p` (`main.tex:490`). -/
lemma multimodalRoundDur_eq_even {p : ℕ} (hp : Even p) {a : ℝ} (ha : 1 < a) (r : ℝ) (i : ℕ) :
    multimodalRoundDur p a r i =
      roundStartDist a i * (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) := by
  unfold multimodalRoundDur roundMidDist
  rw [thoroughFactor_of_even hp, roundEndDist_eq ha i]
  push_cast
  ring

/-- Cumulative time elapsed before round `n` of the unified optimal algorithm. -/
noncomputable def multimodalCumTime (p : ℕ) (a r : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, multimodalRoundDur p a r i

/-- Cumulative time at round `0` is `0`. -/
@[simp]
lemma multimodalCumTime_zero (p : ℕ) (a r : ℝ) : multimodalCumTime p a r 0 = 0 := by
  simp [multimodalCumTime]

/-- Cumulative time recurrence. -/
lemma multimodalCumTime_succ (p : ℕ) (a r : ℝ) (n : ℕ) :
    multimodalCumTime p a r (n + 1) = multimodalCumTime p a r n + multimodalRoundDur p a r n := by
  simp [multimodalCumTime, Finset.sum_range_succ]

/-- Uniform positive lower bound `2 / a ≤ multimodalRoundDur p a r i` for `a > 1`, `r ∈ [0, 1]`. -/
lemma two_div_le_multimodalRoundDur {p : ℕ} {a r : ℝ} (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (i : ℕ) :
    2 / a ≤ multimodalRoundDur p a r i := by
  have hs_ge : 1 / a ≤ roundStartDist a i := by
    rw [roundStartDist_eq_div]
    have hpow : (1 : ℝ) ≤ a ^ i := one_le_pow₀ ha.le
    exact div_le_div_of_nonneg_right hpow (by linarith)
  have hm1 : roundStartDist a i ≤ roundMidDist a r i := roundStartDist_le_roundMidDist ha hr0 i
  have hm2 : roundMidDist a r i ≤ roundEndDist a i := roundMidDist_le_roundEndDist ha hr1 i
  unfold multimodalRoundDur
  have h1 : 0 ≤ (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h2 : 0 ≤ (p : ℝ) * (roundEndDist a i - roundMidDist a r i) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h2a : (2 : ℝ) / a = 1 / a + 1 / a := by ring
  linarith

/-- Closed-form cumulative time before round `i` for odd `p` (`r = 1`, `main.tex:409`). -/
lemma multimodalCumTime_odd {p : ℕ} (hp : Odd p) {a : ℝ} (ha : 1 < a) (n : ℕ) :
    multimodalCumTime p a 1 n =
      (a ^ n - 1) / (a * (a - 1)) * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) := by
  unfold multimodalCumTime
  simp_rw [multimodalRoundDur_eq_odd hp ha]
  rw [← Finset.sum_mul, sum_roundStartDist ha n]

/-- Closed-form cumulative time before round `i` for even `p` (`main.tex:491`). -/
lemma multimodalCumTime_even {p : ℕ} (hp : Even p) {a : ℝ} (ha : 1 < a) (r : ℝ) (n : ℕ) :
    multimodalCumTime p a r n =
      (a ^ n - 1) / (a * (a - 1)) * (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) := by
  unfold multimodalCumTime
  simp_rw [multimodalRoundDur_eq_even hp ha r]
  rw [← Finset.sum_mul, sum_roundStartDist ha n]

/-- `multimodalCumTime` is nonnegative for `a > 1` and `r ∈ [0, 1]`. -/
lemma multimodalCumTime_nonneg {p : ℕ} {a r : ℝ} (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (n : ℕ) : 0 ≤ multimodalCumTime p a r n := by
  unfold multimodalCumTime
  exact Finset.sum_nonneg fun j _ ↦
    le_trans (by positivity) (two_div_le_multimodalRoundDur (p := p) ha hr0 hr1 j)

/-- `multimodalCumTime` is monotone in the round index for `a > 1` and `r ∈ [0, 1]`. -/
lemma multimodalCumTime_mono {p : ℕ} {a r : ℝ} (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Monotone (multimodalCumTime p a r) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [multimodalCumTime_succ]
  have hpos : (0 : ℝ) < 2 / a := by positivity
  linarith [two_div_le_multimodalRoundDur (p := p) ha hr0 hr1 n]

/-- Discrete round segments approximating round `i` of `multimodalAlg` using
`DiscreteThoroughSearch` (Algorithm 2) with cell size `s > 0` for Phase 1 and `CellSearch`
(Algorithm 1) for Phase 2 (when `r < 1`). -/
noncomputable def multimodalApproxRound (p : ℕ) (hp : 0 < p) (a r s : ℝ) (i : ℕ) :
    List (Segment p) :=
  let dir := roundDir i
  let xStart := dir * roundStartDist a i
  let xMid := dir * roundMidDist a r i
  let δ₁ := roundMidDist a r i - roundStartDist a i
  let δ₂ := roundEndDist a i - roundMidDist a r i
  [Segment.move 0 xStart ⟨0, hp⟩] ++
    discreteThoroughSegments p hp xStart δ₁ s dir ++
    (if r < 1 then cellSearchSegments p xMid δ₂ dir else []) ++
    [Segment.move xMid 0 ⟨0, hp⟩]

/-- `multimodalApproxRound` is always nonempty. -/
lemma multimodalApproxRound_ne_nil (p : ℕ) (hp : 0 < p) (a r s : ℝ) (i : ℕ) :
    multimodalApproxRound p hp a r s i ≠ [] := by
  unfold multimodalApproxRound
  simp

/-- `multimodalApproxRound` forms a chain from `0` to `0` (when `Odd p → r = 1`). -/
lemma isChain_multimodalApproxRound (p : ℕ) (hp : 0 < p) (a r s : ℝ)
    (hodd_or : Odd p → r = 1) (i : ℕ) :
    IsChain (multimodalApproxRound p hp a r s i) 0 0 := by
  unfold multimodalApproxRound
  dsimp only
  set dir := roundDir i
  set xStart := dir * roundStartDist a i
  set xMid := dir * roundMidDist a r i
  set δ₁ := roundMidDist a r i - roundStartDist a i
  set δ₂ := roundEndDist a i - roundMidDist a r i
  have h1 : IsChain [Segment.move 0 xStart ⟨0, hp⟩] 0 xStart := by
    simp [isChain_singleton]
  have h2 : IsChain (discreteThoroughSegments p hp xStart δ₁ s dir) xStart xMid := by
    have hc := isChain_discreteThoroughSegments p hp xStart δ₁ s dir
    rwa [show xStart + dir * δ₁ = xMid by dsimp only [xStart, xMid, δ₁]; ring] at hc
  have h3 : IsChain (if r < 1 then cellSearchSegments p xMid δ₂ dir else []) xMid xMid := by
    split_ifs with hr
    · have hnot_odd : ¬ Odd p := fun ho ↦ by linarith [hodd_or ho]
      simpa [hnot_odd] using isChain_cellSearchSegments p xMid δ₂ dir
    · rw [isChain_nil]
  have h4 : IsChain [Segment.move xMid 0 ⟨0, hp⟩] xMid 0 := by
    simp [isChain_singleton]
  exact ((h1.append h2).append h3).append h4

/-- Total duration of `multimodalApproxRound` equals `multimodalRoundDur p a r i` exactly. -/
lemma totalDuration_multimodalApproxRound (p : ℕ) (hp : 0 < p) {a r : ℝ} (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) (i : ℕ) :
    totalDuration (multimodalApproxRound p hp a r s i) = multimodalRoundDur p a r i := by
  unfold multimodalApproxRound multimodalRoundDur
  dsimp only
  set dir := roundDir i
  have hdir : |dir| = 1 := abs_roundDir i
  have hs_pos : 0 < roundStartDist a i := roundStartDist_pos ha i
  have hδ₁ : 0 ≤ roundMidDist a r i - roundStartDist a i := by
    linarith [roundStartDist_le_roundMidDist ha hr0 i]
  have hδ₂ : 0 ≤ roundEndDist a i - roundMidDist a r i := by
    linarith [roundMidDist_le_roundEndDist ha hr1 i]
  have hm_nn : 0 ≤ roundMidDist a r i := by linarith
  rw [totalDuration_append, totalDuration_append, totalDuration_append,
    totalDuration_discreteThoroughSegments p hp _ _ s dir hδ₁ hdir]
  have hd1 : totalDuration [Segment.move (p := p) 0 (dir * roundStartDist a i) ⟨0, hp⟩] =
      roundStartDist a i := by
    simp only [totalDuration_cons, totalDuration_nil, add_zero, Segment.move_duration, sub_zero,
      abs_mul, hdir, one_mul, abs_of_pos hs_pos]
  have hd4 : totalDuration [Segment.move (p := p) (dir * roundMidDist a r i) 0 ⟨0, hp⟩] =
      roundMidDist a r i := by
    simp only [totalDuration_cons, totalDuration_nil, add_zero, Segment.move_duration, zero_sub,
      abs_neg, abs_mul, hdir, one_mul, abs_of_nonneg hm_nn]
  have hd3 : totalDuration (if r < 1 then
        cellSearchSegments p (dir * roundMidDist a r i)
          (roundEndDist a i - roundMidDist a r i) dir
      else []) = (p : ℝ) * (roundEndDist a i - roundMidDist a r i) := by
    split_ifs with hr
    · exact totalDuration_cellSearchSegments p _ _ dir hδ₂ hdir
    · have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hr)
      subst hr_eq
      simp [roundMidDist_one]
  rw [hd1, hd3, hd4]

/-- Discrete approximant `DiscreteSearch p` of `multimodalAlg` with cell size `s > 0`. -/
noncomputable def multimodalApproxDiscrete (p : ℕ) (hp : 0 < p) {a r : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (s : ℝ) :
    DiscreteSearch p :=
  DiscreteSearch.ofRounds
    (multimodalApproxRound p hp a r s)
    (multimodalApproxRound_ne_nil p hp a r s)
    (isChain_multimodalApproxRound p hp a r s hodd_or)
    (2 / a)
    (by positivity)
    (fun i ↦ by
      rw [totalDuration_multimodalApproxRound p hp ha hr0 hr1 s i]
      exact two_div_le_multimodalRoundDur ha hr0 hr1 i)

/-- Cumulative time at the start of round `n` in `multimodalApproxDiscrete`. -/
private lemma multimodalApproxDiscrete_cumTime_roundStart (p : ℕ) (hp : 0 < p) {a r : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (s : ℝ) (n : ℕ) :
    (multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s).cumTime
        (DiscreteSearch.roundStart (multimodalApproxRound p hp a r s) n) =
      multimodalCumTime p a r n := by
  unfold multimodalApproxDiscrete
  rw [DiscreteSearch.ofRounds_cumTime_roundStart]
  unfold multimodalCumTime
  exact Finset.sum_congr rfl fun j _ ↦ totalDuration_multimodalApproxRound p hp ha hr0 hr1 s j

/-- Segment lookup within round `i` in `multimodalApproxDiscrete`. -/
private lemma multimodalApproxDiscrete_seg (p : ℕ) (hp : 0 < p) {a r : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (s : ℝ) {i idx : ℕ}
    (hidx : idx < (multimodalApproxRound p hp a r s i).length) :
    (multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s).seg
        (DiscreteSearch.roundStart (multimodalApproxRound p hp a r s) i + idx) =
      (multimodalApproxRound p hp a r s i)[idx] := by
  unfold multimodalApproxDiscrete
  exact DiscreteSearch.ofRounds_seg _ _ _ _ hidx

/-- Cumulative time at offset `idx` within round `i` in `multimodalApproxDiscrete`. -/
private lemma multimodalApproxDiscrete_cumTime_add (p : ℕ) (hp : 0 < p) {a r : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (s : ℝ) {i idx : ℕ}
    (hidx : idx ≤ (multimodalApproxRound p hp a r s i).length) :
    (multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s).cumTime
        (DiscreteSearch.roundStart (multimodalApproxRound p hp a r s) i + idx) =
      multimodalCumTime p a r i +
        totalDuration ((multimodalApproxRound p hp a r s i).take idx) := by
  have h0 := multimodalApproxDiscrete_cumTime_roundStart p hp ha hr0 hr1 hodd_or s i
  unfold multimodalApproxDiscrete at h0 ⊢
  rw [DiscreteSearch.ofRounds_cumTime_add _ _ _ _ i idx hidx, h0]

/-- Active round index at time `t ≥ 0` in `multimodalAlg`. -/
private lemma exists_lt_multimodalCumTime (p : ℕ) {a r : ℝ} (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℝ) :
    ∃ i : ℕ, t < multimodalCumTime p a r (i + 1) := by
  have hδ : 0 < 2 / a := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (t / (2 / a))
  refine ⟨n, ?_⟩
  have h1 : t < (n : ℝ) * (2 / a) := (div_lt_iff₀ hδ).mp hn
  have h2 : (n : ℝ) * (2 / a) ≤ multimodalCumTime p a r n := by
    unfold multimodalCumTime
    calc
      (n : ℝ) * (2 / a) = ∑ _i ∈ Finset.range n, (2 / a) := by simp
      _ ≤ ∑ i ∈ Finset.range n, multimodalRoundDur p a r i :=
        Finset.sum_le_sum fun i _ ↦ two_div_le_multimodalRoundDur ha hr0 hr1 i
  have h3 : multimodalCumTime p a r n ≤ multimodalCumTime p a r (n + 1) := by
    rw [multimodalCumTime_succ]
    linarith [two_div_le_multimodalRoundDur (p := p) ha hr0 hr1 n]
  linarith

/-- Position of `multimodalAlg` at time `t ≥ 0` within round `i` at elapsed offset `u`. -/
private noncomputable def multimodalRoundPos (p : ℕ) (a r : ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  let dir := roundDir i
  let d₁ := roundStartDist a i
  let δ₁ := roundMidDist a r i - roundStartDist a i
  let d₂ := (thoroughFactor p : ℝ) * δ₁
  let δ₂ := roundEndDist a i - roundMidDist a r i
  let d₃ := (p : ℝ) * δ₂
  if u ≤ d₁ then
    dir * u
  else if u ≤ d₁ + d₂ then
    dir * (roundStartDist a i + (u - d₁) / (thoroughFactor p : ℝ))
  else if u ≤ d₁ + d₂ + d₃ then
    cellSearchPos p (dir * roundMidDist a r i) δ₂ dir (u - (d₁ + d₂))
  else
    dir * (roundMidDist a r i - (u - (d₁ + d₂ + d₃)))

/-- Phase-3 evaluation of `multimodalRoundPos` matches `cellSearchSegments`. -/
private lemma multimodalRoundPos_phase3 {p : ℕ} (hp : 0 < p) {a r : ℝ} (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (i : ℕ) {j : ℕ} (hj : j < p) {v : ℝ} (hv0 : 0 ≤ v)
    (hv_le : v ≤ roundEndDist a i - roundMidDist a r i) :
    multimodalRoundPos p a r i
      (roundStartDist a i +
        (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) +
        ((j : ℝ) * (roundEndDist a i - roundMidDist a r i) + v)) =
      ((cellSearchSegments p (roundDir i * roundMidDist a r i)
        (roundEndDist a i - roundMidDist a r i) (roundDir i))[j]'(by simpa using hj)).eval v := by
  have hdir : |roundDir i| = 1 := abs_roundDir i
  have hδ₁_nn : 0 ≤ roundMidDist a r i - roundStartDist a i := by
    linarith [roundStartDist_le_roundMidDist ha hr0 i]
  have hδ₂_pos : 0 < roundEndDist a i - roundMidDist a r i := by
    rw [roundMidDist_eq_mul ha r i, roundEndDist_eq ha i]
    have hs : 0 < roundStartDist a i := roundStartDist_pos ha i
    have ha2 : 0 < a ^ 2 - 1 := by nlinarith
    have h1 : 0 < (1 - r) * (a ^ 2 - 1) := mul_pos (by linarith) ha2
    nlinarith
  have hp'_pos : (0 : ℝ) < (thoroughFactor p : ℝ) := by exact_mod_cast thoroughFactor_pos hp
  have hd₂_nn : 0 ≤ (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) :=
    mul_nonneg hp'_pos.le hδ₁_nn
  have hjv_nn : 0 ≤ (j : ℝ) * (roundEndDist a i - roundMidDist a r i) + v :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg j) hδ₂_pos.le) hv0
  have hjv_le : (j : ℝ) * (roundEndDist a i - roundMidDist a r i) + v ≤
      (p : ℝ) * (roundEndDist a i - roundMidDist a r i) := by
    have hj_le : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    nlinarith
  have h0_eval : ∀ (hj0 : j = 0) (hv0' : v = 0),
      ((cellSearchSegments p (roundDir i * roundMidDist a r i)
        (roundEndDist a i - roundMidDist a r i) (roundDir i))[j]'(by simpa using hj)).eval v =
        roundDir i * roundMidDist a r i := by
    rintro rfl rfl
    rw [Segment.eval_zero, cellSearchSegments_getElem p _ _ _ 0 (by simpa using hp)]
    have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [he0, ↓reduceIte, Segment.move_startPos]
  unfold multimodalRoundPos
  dsimp only
  split_ifs with h1 h2 h3
  · have hd₂0 : (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) = 0 := by
      linarith
    have hjv0 : (j : ℝ) * (roundEndDist a i - roundMidDist a r i) + v = 0 := by linarith
    have hδ₁0 : roundMidDist a r i - roundStartDist a i = 0 :=
      (mul_eq_zero.mp hd₂0).resolve_left hp'_pos.ne'
    have hj0 : j = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      nlinarith
    have hv0' : v = 0 := by
      rw [hj0] at hjv0
      simp only [Nat.cast_zero, zero_mul, zero_add] at hjv0
      exact hjv0
    rw [h0_eval hj0 hv0', hd₂0, hjv0, add_zero, add_zero,
      show roundMidDist a r i = roundStartDist a i by linarith]
  · have hjv0 : (j : ℝ) * (roundEndDist a i - roundMidDist a r i) + v = 0 := by linarith
    have hj0 : j = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      nlinarith
    have hv0' : v = 0 := by
      rw [hj0] at hjv0
      simp only [Nat.cast_zero, zero_mul, zero_add] at hjv0
      exact hjv0
    rw [h0_eval hj0 hv0', hjv0, add_zero]
    field_simp [hp'_pos.ne']
    ring
  · rw [add_sub_cancel_left]
    exact cellSearchPos_eq_getElem _ _ _ hδ₂_pos hdir hj hv0 hv_le
  · exfalso
    linarith

/-- Phase-4 evaluation of `multimodalRoundPos` equals `roundDir i * (roundMidDist a r i - v)`. -/
private lemma multimodalRoundPos_phase4 {p : ℕ} (hp : 0 < p) {a r : ℝ} (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (i : ℕ) {v : ℝ} (hv0 : 0 ≤ v) :
    multimodalRoundPos p a r i
      (roundStartDist a i +
        (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) +
        (p : ℝ) * (roundEndDist a i - roundMidDist a r i) + v) =
      roundDir i * (roundMidDist a r i - v) := by
  have hdir : |roundDir i| = 1 := abs_roundDir i
  have hδ₁_nn : 0 ≤ roundMidDist a r i - roundStartDist a i := by
    linarith [roundStartDist_le_roundMidDist ha hr0 i]
  have hδ₂_nn : 0 ≤ roundEndDist a i - roundMidDist a r i := by
    linarith [roundMidDist_le_roundEndDist ha hr1 i]
  have hp'_pos : (0 : ℝ) < (thoroughFactor p : ℝ) := by exact_mod_cast thoroughFactor_pos hp
  have hd₂_nn : 0 ≤ (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) :=
    mul_nonneg hp'_pos.le hδ₁_nn
  have hd₃_nn : 0 ≤ (p : ℝ) * (roundEndDist a i - roundMidDist a r i) :=
    mul_nonneg (Nat.cast_nonneg p) hδ₂_nn
  have hsum_pos :
      0 < (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) +
        (p : ℝ) * (roundEndDist a i - roundMidDist a r i) := by
    have hlt' : 0 < roundEndDist a i - roundStartDist a i := by
      linarith [roundStartDist_lt_end ha i]
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp'R : (1 : ℝ) ≤ (thoroughFactor p : ℝ) := by exact_mod_cast thoroughFactor_pos hp
    nlinarith
  unfold multimodalRoundPos
  dsimp only
  split_ifs with h1 h2 h3
  · exfalso; linarith
  · have hv_eq0 : v = 0 := by linarith
    have hd₃0 : (p : ℝ) * (roundEndDist a i - roundMidDist a r i) = 0 := by linarith
    rw [hv_eq0, hd₃0, add_zero, add_zero]
    field_simp [hp'_pos.ne']
    ring
  · have hv_eq0 : v = 0 := by linarith
    have hd₃_pos : 0 < (p : ℝ) * (roundEndDist a i - roundMidDist a r i) := by linarith
    have hδ₂_pos : 0 < roundEndDist a i - roundMidDist a r i := by
      by_contra hle
      have h0 : roundEndDist a i - roundMidDist a r i = 0 := le_antisymm (not_lt.mp hle) hδ₂_nn
      rw [h0, mul_zero] at hd₃_pos
      exact lt_irrefl _ hd₃_pos
    have hr_lt : r < 1 := by
      by_contra hge
      have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hge)
      rw [hr_eq, roundMidDist_one] at hδ₂_pos
      linarith
    have heven_p : Even p := Nat.not_odd_iff_even.mp (fun ho ↦ by linarith [hodd_or ho])
    rw [hv_eq0, add_zero, add_sub_cancel_left]
    have hd₃_split :
        (p : ℝ) * (roundEndDist a i - roundMidDist a r i) =
          ((p - 1 : ℕ) : ℝ) * (roundEndDist a i - roundMidDist a r i) +
            (roundEndDist a i - roundMidDist a r i) := by
      rw [Nat.cast_sub hp, Nat.cast_one]
      ring
    rw [hd₃_split, cellSearchPos_eq_getElem _ _ _ hδ₂_pos hdir (by omega) hδ₂_pos.le le_rfl,
      cellSearchSegments_getElem p _ _ _ (p - 1) (by simp; omega)]
    have hodd_last : ¬ Even (p - 1) := by
      obtain ⟨m, hm⟩ := heven_p
      intro ⟨k, hk⟩
      omega
    simp only [hodd_last, ↓reduceIte]
    have hdir' : |-roundDir i| = 1 := by rwa [abs_neg]
    have hmv' := Segment.move_eval_of_dir (p := p)
      (roundDir i * roundMidDist a r i + roundDir i * (roundEndDist a i - roundMidDist a r i))
      (roundEndDist a i - roundMidDist a r i) hδ₂_pos.le (-roundDir i) hdir'
      ⟨p - 1, by omega⟩ hδ₂_pos.le le_rfl
    have hdest' :
        roundDir i * roundMidDist a r i + roundDir i * (roundEndDist a i - roundMidDist a r i) +
          -roundDir i * (roundEndDist a i - roundMidDist a r i) =
          roundDir i * roundMidDist a r i := by ring
    rw [hdest'] at hmv'
    rw [hmv']
    ring
  · rw [add_sub_cancel_left]

/-- Exact global position `P_A(t)` of `multimodalAlg`. -/
private noncomputable def multimodalPos (p : ℕ) {a r : ℝ} (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : ℝ) : ℝ := by
  classical
  exact if 0 ≤ t then
    let i := Nat.find (exists_lt_multimodalCumTime p ha hr0 hr1 t)
    multimodalRoundPos p a r i (t - multimodalCumTime p a r i)
  else 0

/-- Exact exploration predicate `E_A(x, t)` of `multimodalAlg`. -/
def multimodalExplored (p : ℕ) (a r : ℝ) (x t : ℝ) : Prop :=
  |x| < 1 ∨ ∃ i : ℕ,
    (roundStartDist a i ≤ roundDir i * x ∧ roundDir i * x ≤ roundMidDist a r i ∧
      multimodalCumTime p a r i + roundStartDist a i +
        (thoroughFactor p : ℝ) * (roundDir i * x - roundStartDist a i) ≤ t) ∨
    (roundMidDist a r i ≤ roundDir i * x ∧ roundDir i * x ≤ roundEndDist a i ∧
      multimodalCumTime p a r (i + 1) - roundDir i * x ≤ t)

/-- Basic properties of the uniform cell-width list with `n = max 1 ⌈δ₁ / s⌉₊`. -/
private lemma uniformCellWidths_ceil_spec {δ₁ s : ℝ} (hδ₁ : 0 ≤ δ₁) (hs : 0 < s) :
    let n := max 1 (Nat.ceil (δ₁ / s))
    0 < n ∧ uniformCellWidths δ₁ n ≠ [] ∧
      (∀ w ∈ uniformCellWidths δ₁ n, 0 ≤ w) ∧
      (∀ w ∈ uniformCellWidths δ₁ n, w ≤ s) := by
  dsimp only
  set n := max 1 (Nat.ceil (δ₁ / s))
  have hn : 0 < n := by omega
  refine ⟨hn, uniformCellWidths_ne_nil hn, ?_, ?_⟩
  · intro w hw
    rw [mem_uniformCellWidths] at hw
    rw [hw.2]
    exact div_nonneg hδ₁ (Nat.cast_nonneg n)
  · intro w hw
    rw [mem_uniformCellWidths] at hw
    rw [hw.2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hn_pos]
    have hceil : δ₁ / s ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    linarith [(div_le_iff₀ hs).mp hceil]

/-- Position approximation between `multimodalApproxDiscrete` and `multimodalPos`: at every time
`t ≥ 0`, `|(multimodalApproxDiscrete ... s).pos t - multimodalPos ... t| ≤ s`. -/
private lemma multimodalApproxDiscrete_pos_close (p : ℕ) (hp : 0 < p) {a r s : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (hs : 0 < s)
    {t : ℝ} (ht : 0 ≤ t) :
    |(multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s).pos t -
        multimodalPos p ha hr0 hr1 t| ≤ s := by
  classical
  set D := multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s
  set rounds := multimodalApproxRound p hp a r s
  have hcum : ∀ n, D.cumTime (DiscreteSearch.roundStart rounds n) = multimodalCumTime p a r n :=
    multimodalApproxDiscrete_cumTime_roundStart p hp ha hr0 hr1 hodd_or s
  set i := Nat.find (exists_lt_multimodalCumTime p ha hr0 hr1 t)
  have hi_lt : t < multimodalCumTime p a r (i + 1) :=
    Nat.find_spec (exists_lt_multimodalCumTime p ha hr0 hr1 t)
  have hi_le : multimodalCumTime p a r i ≤ t := by
    cases h : i with
    | zero => simpa using ht
    | succ i' =>
      have hmin : ¬ (t < multimodalCumTime p a r (i' + 1)) :=
        Nat.find_min (exists_lt_multimodalCumTime p ha hr0 hr1 t) (by omega)
      exact not_lt.mp hmin
  have hposA : multimodalPos p ha hr0 hr1 t =
      multimodalRoundPos p a r i (t - multimodalCumTime p a r i) := by
    unfold multimodalPos
    simp only [ht, ↓reduceIte]
    rfl
  rw [hposA]
  set u := t - multimodalCumTime p a r i
  have hu0 : 0 ≤ u := sub_nonneg.mpr hi_le
  have hu_lt : u < multimodalRoundDur p a r i := by
    rw [multimodalCumTime_succ] at hi_lt; linarith
  -- Locate the segment `k = roundStart rounds i + idx` of `D` active at time `t`.
  set k := D.segIndex t
  have hk1 : D.cumTime k ≤ t := D.cumTime_segIndex_le ht
  have hk2 : t < D.cumTime (k + 1) := D.lt_cumTime_segIndex_succ t
  have hk_ge : DiscreteSearch.roundStart rounds i ≤ k := by
    by_contra hlt
    have hlt' : k + 1 ≤ DiscreteSearch.roundStart rounds i := Nat.succ_le_of_lt (not_le.mp hlt)
    have h1 := D.cumTime_mono hlt'
    rw [hcum i] at h1
    linarith
  have hk_lt : k < DiscreteSearch.roundStart rounds (i + 1) := by
    by_contra hge
    have h1 := D.cumTime_mono (not_lt.mp hge)
    rw [hcum (i + 1)] at h1
    linarith
  set idx := k - DiscreteSearch.roundStart rounds i
  have hidx_lt : idx < (rounds i).length := by
    rw [DiscreteSearch.roundStart_succ] at hk_lt; omega
  have hk_eq : k = DiscreteSearch.roundStart rounds i + idx := by omega
  have hseg_eq : D.seg k = (rounds i)[idx] := by
    rw [hk_eq]
    exact multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt
  have hcum_k : D.cumTime k = multimodalCumTime p a r i + totalDuration ((rounds i).take idx) := by
    rw [hk_eq]
    exact multimodalApproxDiscrete_cumTime_add p hp ha hr0 hr1 hodd_or s hidx_lt.le
  set v := t - D.cumTime k
  have hv0 : 0 ≤ v := sub_nonneg.mpr hk1
  have hvd : v ≤ (D.seg k).duration := by
    rw [D.cumTime_succ k] at hk2; linarith
  have hposD : D.pos t = ((rounds i)[idx]).eval v := by
    rw [D.pos_eq_eval_of_mem hk1 hk2.le, hseg_eq]
  have huv : totalDuration ((rounds i).take idx) + v = u := by
    dsimp only [u, v]
    rw [hcum_k]
    ring
  rw [hposD]
  -- Now compare `((rounds i)[idx]).eval v` against the 4 phases of `multimodalRoundPos`.
  set dir := roundDir i
  have hdir : |dir| = 1 := abs_roundDir i
  have hdir_sq : dir * dir = 1 := roundDir_mul_self i
  set xStart := dir * roundStartDist a i
  set xMid := dir * roundMidDist a r i
  set d₁ := roundStartDist a i
  set δ₁ := roundMidDist a r i - roundStartDist a i
  set d₂ := (thoroughFactor p : ℝ) * δ₁
  set δ₂ := roundEndDist a i - roundMidDist a r i
  set d₃ := (p : ℝ) * δ₂
  have hd₁_pos : 0 < d₁ := roundStartDist_pos ha i
  have hδ₁_nn : 0 ≤ δ₁ := by linarith [roundStartDist_le_roundMidDist ha hr0 i]
  have hδ₂_nn : 0 ≤ δ₂ := by linarith [roundMidDist_le_roundEndDist ha hr1 i]
  have hm_nn : 0 ≤ roundMidDist a r i := by dsimp only [δ₁] at hδ₁_nn; linarith
  set L1 : List (Segment p) := [Segment.move 0 xStart ⟨0, hp⟩]
  set L2 : List (Segment p) := discreteThoroughSegments p hp xStart δ₁ s dir
  set L3 : List (Segment p) := if r < 1 then cellSearchSegments p xMid δ₂ dir else []
  set L4 : List (Segment p) := [Segment.move xMid 0 ⟨0, hp⟩]
  have hrounds_eq : rounds i = L1 ++ L2 ++ L3 ++ L4 := rfl
  have hdur1 : totalDuration L1 = d₁ := by
    simp only [L1, totalDuration_cons, totalDuration_nil, add_zero, Segment.move_duration, sub_zero,
      xStart, abs_mul, hdir, one_mul]
    exact abs_of_pos hd₁_pos
  have hdur2 : totalDuration L2 = d₂ :=
    totalDuration_discreteThoroughSegments p hp xStart δ₁ s dir hδ₁_nn hdir
  have hdur3 : totalDuration L3 = d₃ := by
    dsimp only [L3]
    split_ifs with hr
    · exact totalDuration_cellSearchSegments p xMid δ₂ dir hδ₂_nn hdir
    · have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hr)
      dsimp only [d₃, δ₂]; rw [hr_eq, roundMidDist_one]; simp
  have hdur4 : totalDuration L4 = roundMidDist a r i := by
    simp only [L4, totalDuration_cons, totalDuration_nil, add_zero, Segment.move_duration, zero_sub,
      abs_neg, xMid, abs_mul, hdir, one_mul, abs_of_nonneg hm_nn]
  -- Case split on which of the 4 blocks `L1, L2, L3, L4` contains `idx`.
  by_cases h1 : idx < L1.length
  · have hidx0 : idx = 0 := by simp [L1] at h1; omega
    have hseg0 : (rounds i)[idx] = Segment.move 0 xStart ⟨0, hp⟩ := by
      simp [hrounds_eq, hidx0, L1]
    have htake0 : totalDuration ((rounds i).take idx) = 0 := by simp [hidx0]
    have hu_eq : u = v := by linarith
    have hv_le_d1 : v ≤ d₁ := by
      rw [hseg_eq, hseg0] at hvd
      have hdur_mv : (Segment.move (p := p) 0 xStart ⟨0, hp⟩).duration = d₁ := by
        simp only [Segment.move_duration, sub_zero, xStart, abs_mul, hdir, one_mul]
        exact abs_of_pos hd₁_pos
      exact hdur_mv ▸ hvd
    rw [hseg0]
    unfold multimodalRoundPos
    dsimp only
    simp only [show u ≤ roundStartDist a i by linarith, ↓reduceIte]
    have hmv := Segment.move_eval_of_dir (p := p) 0 d₁ hd₁_pos.le dir hdir ⟨0, hp⟩ hv0 hv_le_d1
    have hdest : 0 + dir * d₁ = xStart := by dsimp only [xStart, d₁]; ring
    rw [hdest] at hmv
    rw [hmv, hu_eq, zero_add]
    dsimp only [dir]
    rw [sub_self, abs_zero]
    exact hs.le
  · by_cases h2 : idx < (L1 ++ L2).length
    · set j := idx - L1.length
      have hj_lt : j < L2.length := by rw [List.length_append] at h2; omega
      have hseg2 : (rounds i)[idx] = L2[j] := by
        have h1' : L1.length ≤ idx := not_lt.mp h1
        simp only [hrounds_eq]
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left h2, List.getElem_append_right h1']
      have htake2 : totalDuration ((rounds i).take idx) = d₁ + totalDuration (L2.take j) := by
        have h1' : L1.length ≤ idx := not_lt.mp h1
        simp only [hrounds_eq]
        rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
          List.take_append_of_le_length h2.le, List.take_append, List.take_of_length_le h1',
          totalDuration_append, hdur1]
      have hu_ge_d1 : d₁ ≤ u := by
        linarith [totalDuration_nonneg (L2.take j)]
      have hu_le_d12 : u ≤ d₁ + d₂ := by
        have hle := totalDuration_take_add_le hj_lt (hseg2 ▸ (hseg_eq ▸ hvd))
        rw [hdur2] at hle
        linarith
      set n := max 1 (Nat.ceil (δ₁ / s))
      obtain ⟨hn, hw_ne, hw_nn, hw_le_s⟩ := uniformCellWidths_ceil_spec hδ₁_nn hs
      have hL2_eq : L2 = partitionedThoroughSegments p hp dir xStart (uniformCellWidths δ₁ n) :=
        discreteThoroughSegments_eq p hp xStart δ₁ s dir
      have hvd2 : v ≤ ((partitionedThoroughSegments p hp dir xStart
          (uniformCellWidths δ₁ n))[j]'(hL2_eq ▸ hj_lt)).duration := by
        have h : v ≤ L2[j].duration := hseg2 ▸ (hseg_eq ▸ hvd)
        simpa only [hL2_eq] using h
      have happrox := (partitionedThoroughSegments_approx hp dir xStart hdir
        (uniformCellWidths δ₁ n) hw_ne hw_nn hw_le_s).1 j (hL2_eq ▸ hj_lt) v hv0 hvd2
      have hpos_val : multimodalRoundPos p a r i u =
          xStart + dir * ((totalDuration (L2.take j) + v) / (thoroughFactor p : ℝ)) := by
        unfold multimodalRoundPos
        dsimp only
        by_cases hu_eq_d1 : u ≤ roundStartDist a i
        · simp only [hu_eq_d1, ↓reduceIte]
          have huv0 : totalDuration (L2.take j) + v = 0 := by
            linarith [totalDuration_nonneg (L2.take j)]
          have hu_d1 : u = d₁ := le_antisymm hu_eq_d1 hu_ge_d1
          rw [hu_d1, huv0]
          dsimp only [xStart, d₁, dir]
          ring
        · have hu_le2 : u ≤ roundStartDist a i +
              (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) := hu_le_d12
          simp only [hu_eq_d1, hu_le2, ↓reduceIte]
          have hsub : u - roundStartDist a i = totalDuration (L2.take j) + v := by linarith
          rw [hsub]
          dsimp only [xStart, dir]
          ring
      rw [hseg2, hpos_val]
      simpa only [hL2_eq] using happrox
    · by_cases h3 : idx < (L1 ++ L2 ++ L3).length
      · have h2' : (L1 ++ L2).length ≤ idx := not_lt.mp h2
        set j := idx - (L1 ++ L2).length
        have hj_lt : j < L3.length := by rw [List.length_append] at h3; omega
        have hr_lt : r < 1 := by
          by_contra hge
          simp only [L3, hge, ↓reduceIte, List.length_nil] at hj_lt
          omega
        have hL3_eq : L3 = cellSearchSegments p xMid δ₂ dir := by simp [L3, hr_lt]
        have hj_p : j < p := by simpa [hL3_eq] using hj_lt
        have hseg3 : (rounds i)[idx] =
            (cellSearchSegments p xMid δ₂ dir)[j]'(by simpa using hj_p) := by
          simp only [hrounds_eq]
          rw [List.getElem_append_left h3, List.getElem_append_right h2']
          simp [hL3_eq, j]
        have htake3 : totalDuration ((rounds i).take idx) = d₁ + d₂ + (j : ℝ) * δ₂ := by
          simp only [hrounds_eq]
          rw [List.take_append_of_le_length h3.le, List.take_append,
            List.take_of_length_le h2', totalDuration_append, totalDuration_append,
            hdur1, hdur2, hL3_eq,
            totalDuration_take_cellSearchSegments xMid δ₂ dir hδ₂_nn hdir hj_p.le]
        have hv_le_δ₂ : v ≤ δ₂ := by
          have hdur_j :
              ((cellSearchSegments p xMid δ₂ dir)[j]'(by simpa using hj_p)).duration = δ₂ := by
            rw [cellSearchSegments_getElem p xMid δ₂ dir j (by simpa using hj_p)]
            split_ifs <;> simp only [Segment.move_duration]
            · rw [show xMid + dir * δ₂ - xMid = dir * δ₂ by ring, abs_mul, hdir, one_mul,
                abs_of_nonneg hδ₂_nn]
            · rw [show xMid - (xMid + dir * δ₂) = -(dir * δ₂) by ring, abs_neg, abs_mul, hdir,
                one_mul, abs_of_nonneg hδ₂_nn]
          exact hdur_j ▸ (hseg3 ▸ (hseg_eq ▸ hvd))
        have hu_eq : u = d₁ + d₂ + ((j : ℝ) * δ₂ + v) := by linarith
        rw [hseg3, hu_eq]
        have hpos3 := multimodalRoundPos_phase3 hp ha hr0 hr_lt i hj_p hv0 hv_le_δ₂
        rw [hpos3, sub_self, abs_zero]
        exact hs.le
      · -- Phase 4: return `xMid → 0`
        have h3' : (L1 ++ L2 ++ L3).length ≤ idx := not_lt.mp h3
        have hj0 : idx - (L1 ++ L2 ++ L3).length = 0 := by
          rw [hrounds_eq, List.length_append] at hidx_lt
          simp only [L4, List.length_singleton] at hidx_lt
          omega
        have hseg4 : (rounds i)[idx] = Segment.move xMid 0 ⟨0, hp⟩ := by
          simp only [hrounds_eq]
          rw [List.getElem_append_right h3']
          simp [L4]
        have htake4 : totalDuration ((rounds i).take idx) = d₁ + d₂ + d₃ := by
          simp only [hrounds_eq]
          rw [List.take_append, List.take_of_length_le h3', hj0, List.take_zero, List.append_nil,
            totalDuration_append, totalDuration_append, hdur1, hdur2, hdur3]
        have hv_le_m : v ≤ roundMidDist a r i := by
          have hdur_mv : (Segment.move (p := p) xMid 0 ⟨0, hp⟩).duration = roundMidDist a r i := by
            simp only [Segment.move_duration, zero_sub, abs_neg, xMid, abs_mul, hdir, one_mul,
              abs_of_nonneg hm_nn]
          exact hdur_mv ▸ (hseg4 ▸ (hseg_eq ▸ hvd))
        have hmv := Segment.move_eval_of_dir (p := p) xMid (roundMidDist a r i) hm_nn (-dir)
          (by rwa [abs_neg]) ⟨0, hp⟩ hv0 hv_le_m
        have hdest : xMid + -dir * roundMidDist a r i = 0 := by dsimp only [xMid]; ring
        rw [hdest] at hmv
        have hu_eq : u = d₁ + d₂ + d₃ + v := by linarith
        rw [hseg4, hmv, hu_eq, multimodalRoundPos_phase4 hp ha hr0 hr1 hodd_or i hv0]
        have hzero : xMid + -dir * v - roundDir i * (roundMidDist a r i - v) = 0 := by
          dsimp only [xMid, dir]; ring
        rw [hzero, abs_zero]
        exact hs.le

/-- `multimodalPos` is 1-Lipschitz on `[0, ∞)` (deduced immediately from its discrete
approximants). -/
private lemma multimodalPos_lipschitz (p : ℕ) (hp : 0 < p) {a r : ℝ} (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |multimodalPos p ha hr0 hr1 t₁ - multimodalPos p ha hr0 hr1 t₂| ≤ |t₁ - t₂| := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (|multimodalPos p ha hr0 hr1 t₁ - multimodalPos p ha hr0 hr1 t₂| - |t₁ - t₂|) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set D := multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or ε
  have h1 := multimodalApproxDiscrete_pos_close p hp ha hr0 hr1 hodd_or hε ht₁
  have h2 := multimodalApproxDiscrete_pos_close p hp ha hr0 hr1 hodd_or hε ht₂
  have hD := D.lipschitz_pos ht₁ ht₂
  have htri :
      |multimodalPos p ha hr0 hr1 t₁ - multimodalPos p ha hr0 hr1 t₂| ≤
        |D.pos t₁ - multimodalPos p ha hr0 hr1 t₁| +
          |D.pos t₁ - D.pos t₂| + |D.pos t₂ - multimodalPos p ha hr0 hr1 t₂| := by
    have hEq :
        multimodalPos p ha hr0 hr1 t₁ - multimodalPos p ha hr0 hr1 t₂ =
          -(D.pos t₁ - multimodalPos p ha hr0 hr1 t₁) +
            ((D.pos t₁ - D.pos t₂) + (D.pos t₂ - multimodalPos p ha hr0 hr1 t₂)) := by ring
    rw [hEq]
    calc
      |-(D.pos t₁ - multimodalPos p ha hr0 hr1 t₁) +
          ((D.pos t₁ - D.pos t₂) + (D.pos t₂ - multimodalPos p ha hr0 hr1 t₂))|
          ≤ |-(D.pos t₁ - multimodalPos p ha hr0 hr1 t₁)| +
              |(D.pos t₁ - D.pos t₂) + (D.pos t₂ - multimodalPos p ha hr0 hr1 t₂)| := abs_add_le _ _
      _ ≤ |D.pos t₁ - multimodalPos p ha hr0 hr1 t₁| +
            (|D.pos t₁ - D.pos t₂| + |D.pos t₂ - multimodalPos p ha hr0 hr1 t₂|) := by
              rw [abs_neg]
              linarith [abs_add_le (D.pos t₁ - D.pos t₂) (D.pos t₂ - multimodalPos p ha hr0 hr1 t₂)]
      _ = _ := by ring
  dsimp only [ε] at h1 h2
  linarith

/-- Phase-1 helper for `multimodalApproxDiscrete_explored_upper`. -/
private lemma multimodalApproxDiscrete_phase1_explored (p : ℕ) (hp : 0 < p) {a r ε : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (hε : 0 < ε)
    {i : ℕ} {x t : ℝ} (hx1 : roundStartDist a i ≤ roundDir i * x)
    (hx2 : roundDir i * x ≤ roundMidDist a r i)
    (ht_le : multimodalCumTime p a r i + roundStartDist a i +
      (thoroughFactor p : ℝ) * (roundDir i * x - roundStartDist a i) ≤ t) :
    (multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or (ε / (thoroughFactor p : ℝ))).explored
      x (t + ε) := by
  set p' : ℝ := (thoroughFactor p : ℝ)
  have hp'_pos : 0 < p' := by dsimp only [p']; exact_mod_cast thoroughFactor_pos hp
  set s : ℝ := ε / p'
  have hs : 0 < s := div_pos hε hp'_pos
  set D := multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s
  set rounds := multimodalApproxRound p hp a r s
  have hcum : D.cumTime (DiscreteSearch.roundStart rounds i) = multimodalCumTime p a r i :=
    multimodalApproxDiscrete_cumTime_roundStart p hp ha hr0 hr1 hodd_or s i
  set dir := roundDir i
  have hdir : |dir| = 1 := abs_roundDir i
  have hdir_sq : dir * dir = 1 := roundDir_mul_self i
  set xStart := dir * roundStartDist a i
  set δ₁ := roundMidDist a r i - roundStartDist a i
  have hδ₁_nn : 0 ≤ δ₁ := by linarith [roundStartDist_le_roundMidDist ha hr0 i]
  set n := max 1 (Nat.ceil (δ₁ / s))
  obtain ⟨hn, hw_ne, hw_nn, hw_le_s⟩ := uniformCellWidths_ceil_spec hδ₁_nn hs
  set d : ℝ := dir * x - roundStartDist a i
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hd_le : d ≤ (uniformCellWidths δ₁ n).sum := by
    rw [sum_uniformCellWidths hn]; dsimp only [d, δ₁]; linarith
  have hx_eq : xStart + dir * d = x := by
    dsimp only [xStart, d]
    linear_combination x * hdir_sq
  rw [DiscreteSearch.explored_iff]
  intro m
  rw [DiscreteSearch.exploredInMode_iff]
  right
  obtain ⟨j, hj, hmode, u, hu0, hud, htime, hval⟩ :=
    (partitionedThoroughSegments_approx hp dir xStart hdir
      (uniformCellWidths δ₁ n) hw_ne hw_nn hw_le_s).2.1 d hd0 hd_le m
  set L1 : List (Segment p) := [Segment.move 0 xStart ⟨0, hp⟩]
  set L2 : List (Segment p) := discreteThoroughSegments p hp xStart δ₁ s dir
  set L3 : List (Segment p) :=
    if r < 1 then cellSearchSegments p (dir * roundMidDist a r i)
      (roundEndDist a i - roundMidDist a r i) dir else []
  set L4 : List (Segment p) := [Segment.move (dir * roundMidDist a r i) 0 ⟨0, hp⟩]
  have hrounds_eq : rounds i = L1 ++ L2 ++ L3 ++ L4 := rfl
  have hL2_eq : L2 = partitionedThoroughSegments p hp dir xStart (uniformCellWidths δ₁ n) :=
    discreteThoroughSegments_eq p hp xStart δ₁ s dir
  have hj_L2 : j < L2.length := hL2_eq.symm ▸ hj
  have hidx_lt : L1.length + j < (rounds i).length := by
    rw [hrounds_eq]
    simp only [List.length_append]
    omega
  have hget : (rounds i)[L1.length + j] = L2[j] := by
    simp only [hrounds_eq]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  have htake : totalDuration ((rounds i).take (L1.length + j)) =
      roundStartDist a i + totalDuration (L2.take j) := by
    simp only [hrounds_eq]
    rw [List.take_append_of_le_length (by simp only [List.length_append]; omega),
      List.take_append_of_le_length (by simp only [List.length_append]; omega),
      List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, totalDuration_append]
    have hd1 : totalDuration L1 = roundStartDist a i := by
      simp only [L1, totalDuration_cons, totalDuration_nil, add_zero, Segment.move_duration,
        sub_zero, xStart, abs_mul, hdir, one_mul, abs_of_pos (roundStartDist_pos ha i)]
    rw [hd1]
  refine ⟨DiscreteSearch.roundStart rounds i + (L1.length + j), ?_, u, hu0, ?_, ?_, ?_⟩
  · rw [multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt, hget]
    simpa only [hL2_eq] using hmode
  · rw [multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt, hget]
    simpa only [hL2_eq] using hud
  · rw [multimodalApproxDiscrete_cumTime_add p hp ha hr0 hr1 hodd_or s hidx_lt.le, htake]
    have hp's : p' * s = ε := by dsimp only [s]; field_simp [hp'_pos.ne']
    rw [hL2_eq]
    linarith
  · rw [multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt, hget]
    simpa only [hL2_eq, hx_eq] using hval

/-- Forward exploration approximation: if `multimodalExplored p a r x t` holds (`0 ≤ t`), then the
discrete approximant with cell size `s = ε / thoroughFactor p` explores `x` by time `t + ε`. -/
private lemma multimodalApproxDiscrete_explored_upper (p : ℕ) (hp : 0 < p) {a r ε : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (hε : 0 < ε)
    {x t : ℝ} (hexp : multimodalExplored p a r x t) :
    (multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or (ε / (thoroughFactor p : ℝ))).explored
      x (t + ε) := by
  set p' : ℝ := (thoroughFactor p : ℝ)
  have hp'_pos : 0 < p' := by dsimp only [p']; exact_mod_cast thoroughFactor_pos hp
  set s : ℝ := ε / p'
  set D := multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s
  set rounds := multimodalApproxRound p hp a r s
  rcases hexp with hunit | ⟨i, hph1 | hph2⟩
  · rw [DiscreteSearch.explored_iff]
    intro m
    rw [DiscreteSearch.exploredInMode_iff]
    exact Or.inl hunit
  · obtain ⟨hx1, hx2, ht_le⟩ := hph1
    exact multimodalApproxDiscrete_phase1_explored p hp ha hr0 hr1 hodd_or hε hx1 hx2 ht_le
  · -- Phase 2 in round `i`: either `r < 1` (`Even p`, `cellSearchSegments_even_visit_time`)
    -- or `r = 1` (falls back to Phase 1).
    obtain ⟨hx1, hx2, ht_le⟩ := hph2
    set dir := roundDir i
    have hdir : |dir| = 1 := abs_roundDir i
    have hdir_sq : dir * dir = 1 := roundDir_mul_self i
    by_cases hr_lt : r < 1
    · have heven_p : Even p := Nat.not_odd_iff_even.mp (fun ho ↦ by linarith [hodd_or ho])
      set xStart := dir * roundStartDist a i
      set xMid := dir * roundMidDist a r i
      set δ₁ := roundMidDist a r i - roundStartDist a i
      set δ₂ := roundEndDist a i - roundMidDist a r i
      have hδ₁_nn : 0 ≤ δ₁ := by linarith [roundStartDist_le_roundMidDist ha hr0 i]
      have hδ₂_nn : 0 ≤ δ₂ := by linarith [roundMidDist_le_roundEndDist ha hr1 i]
      set d : ℝ := dir * x - roundMidDist a r i
      have hd0 : 0 ≤ d := by dsimp only [d]; linarith
      have hd_le : d ≤ δ₂ := by dsimp only [d, δ₂]; linarith
      have hx_eq : xMid + dir * d = x := by
        dsimp only [xMid, d]
        linear_combination x * hdir_sq
      set L1 : List (Segment p) := [Segment.move 0 xStart ⟨0, hp⟩]
      set L2 : List (Segment p) := discreteThoroughSegments p hp xStart δ₁ s dir
      set L3 : List (Segment p) := cellSearchSegments p xMid δ₂ dir
      rw [DiscreteSearch.explored_iff]
      intro m
      rw [DiscreteSearch.exploredInMode_iff]
      right
      have hcv := cellSearchSegments_even_visit_time heven_p hp xMid δ₂ dir hδ₂_nn hdir hd0 hd_le m
      dsimp only at hcv
      obtain ⟨hmode, u, hu0, hud, htime, hval⟩ := hcv
      have hm_L3 : m.1 < L3.length := by rw [cellSearchSegments_length]; exact m.2
      have hidx_lt : (L1 ++ L2).length + m.1 < (rounds i).length := by
        change (L1 ++ L2).length + m.1 <
          (L1 ++ L2 ++ (if r < 1 then L3 else []) ++ _).length
        simp only [hr_lt, ↓reduceIte, List.length_append]
        omega
      have hget : (rounds i)[(L1 ++ L2).length + m.1] = L3[m.1] := by
        change (L1 ++ L2 ++ (if r < 1 then L3 else []) ++ _)[(L1 ++ L2).length + m.1] = L3[m.1]
        simp only [hr_lt, ↓reduceIte]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have htake : totalDuration ((rounds i).take ((L1 ++ L2).length + m.1)) =
          roundStartDist a i + p' * δ₁ + totalDuration (L3.take m.1) := by
        change totalDuration ((L1 ++ L2 ++ (if r < 1 then L3 else []) ++ _).take
          ((L1 ++ L2).length + m.1)) = _
        simp only [hr_lt, ↓reduceIte]
        rw [List.take_append_of_le_length (by simp only [List.length_append]; omega),
          List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, totalDuration_append, totalDuration_append]
        have hd1 : totalDuration L1 = roundStartDist a i := by
          simp only [L1, totalDuration_cons, totalDuration_nil, add_zero, Segment.move_duration,
            sub_zero, xStart, abs_mul, hdir, one_mul, abs_of_pos (roundStartDist_pos ha i)]
        have hd2 : totalDuration L2 = p' * δ₁ :=
          totalDuration_discreteThoroughSegments p hp xStart δ₁ s dir hδ₁_nn hdir
        rw [hd1, hd2]
      refine ⟨DiscreteSearch.roundStart rounds i + ((L1 ++ L2).length + m.1),
        ?_, u, hu0, ?_, ?_, ?_⟩
      · rw [multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt, hget]; exact hmode
      · rw [multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt, hget]; exact hud
      · rw [multimodalApproxDiscrete_cumTime_add p hp ha hr0 hr1 hodd_or s hidx_lt.le, htake]
        have hcum_succ : multimodalCumTime p a r (i + 1) =
            multimodalCumTime p a r i + roundStartDist a i + p' * δ₁ +
              (p : ℝ) * δ₂ + roundMidDist a r i := by
          rw [multimodalCumTime_succ]
          unfold multimodalRoundDur
          dsimp only [p', δ₁, δ₂]
          ring
        have hrel : multimodalCumTime p a r (i + 1) - dir * x =
            multimodalCumTime p a r i + roundStartDist a i + p' * δ₁ + ((p : ℝ) * δ₂ - d) := by
          rw [hcum_succ]
          dsimp only [d]
          ring
        linarith
      · rw [multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt, hget, hval, hx_eq]
    · have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hr_lt)
      have hmid_eq : roundMidDist a r i = roundEndDist a i := by rw [hr_eq, roundMidDist_one]
      have hdirx_eq : dir * x = roundEndDist a i := le_antisymm hx2 (hmid_eq ▸ hx1)
      have hph1_time :
          multimodalCumTime p a r i + roundStartDist a i +
            (thoroughFactor p : ℝ) * (dir * x - roundStartDist a i) ≤ t := by
        have hcum_succ : multimodalCumTime p a r (i + 1) =
            multimodalCumTime p a r i + roundStartDist a i +
              (thoroughFactor p : ℝ) * (roundEndDist a i - roundStartDist a i) +
              roundEndDist a i := by
          rw [multimodalCumTime_succ]
          unfold multimodalRoundDur
          rw [hmid_eq, sub_self, mul_zero, add_zero]
          ring
        rw [hdirx_eq] at ht_le ⊢
        linarith
      exact multimodalApproxDiscrete_phase1_explored p hp ha hr0 hr1 hodd_or hε
        (by linarith [roundStartDist_lt_end ha i]) (by linarith) hph1_time

/-- Reverse exploration approximation: if the discrete approximant with cell size
`s = ε / thoroughFactor p` explores `x` by time `t - ε`, then `multimodalExplored p a r x t`. -/
private lemma multimodalApproxDiscrete_explored_lower (p : ℕ) (hp : 0 < p) {a r ε : ℝ}
    (ha : 1 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) (hε : 0 < ε)
    {x t : ℝ}
    (hexp : (multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or (ε / (thoroughFactor p : ℝ))).explored
      x (t - ε)) :
    multimodalExplored p a r x t := by
  by_cases hunit : |x| < 1
  · exact Or.inl hunit
  · have hx1 : 1 ≤ |x| := not_lt.mp hunit
    set p' : ℝ := (thoroughFactor p : ℝ)
    have hp'_pos : 0 < p' := by dsimp only [p']; exact_mod_cast thoroughFactor_pos hp
    set s : ℝ := ε / p'
    have hs : 0 < s := div_pos hε hp'_pos
    have hp's : p' * s = ε := by dsimp only [s]; field_simp [hp'_pos.ne']
    set D := multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or s
    set rounds := multimodalApproxRound p hp a r s
    -- Pick the canonical round `i` covering `x`.
    obtain ⟨i, hdirx, hx_lo, hx_hi⟩ := exists_round_for_coord ha hx1
    have hrx_ge : roundStartDist a i ≤ roundDir i * x := by
      rw [hdirx]; rcases hx_lo with h | ⟨_, h⟩ <;> linarith
    -- Pick the visit of `x` in the last mode `m_last = ⟨p - 1, _⟩`.
    rw [DiscreteSearch.explored_iff] at hexp
    have hmlast := hexp ⟨p - 1, by omega⟩
    rw [DiscreteSearch.exploredInMode_iff] at hmlast
    rcases hmlast with hlt | ⟨k, hmode, u, hu0, hud, hut, hval⟩
    · exact (hunit hlt).elim
    set j := DiscreteSearch.roundOf rounds (multimodalApproxRound_ne_nil p hp a r s) k
    set idx := k - DiscreteSearch.roundStart rounds j
    have hj1 : DiscreteSearch.roundStart rounds j ≤ k :=
      DiscreteSearch.roundStart_roundOf_le _ k
    have hj2 : k < DiscreteSearch.roundStart rounds (j + 1) :=
      DiscreteSearch.lt_roundStart_roundOf_succ _ k
    have hidx_lt : idx < (rounds j).length := by
      rw [DiscreteSearch.roundStart_succ] at hj2; omega
    have hk_eq : k = DiscreteSearch.roundStart rounds j + idx := by omega
    have hseg_eq : D.seg k = (rounds j)[idx] := by
      rw [hk_eq]; exact multimodalApproxDiscrete_seg p hp ha hr0 hr1 hodd_or s hidx_lt
    have hcum_k :
        D.cumTime k = multimodalCumTime p a r j + totalDuration ((rounds j).take idx) := by
      rw [hk_eq]; exact multimodalApproxDiscrete_cumTime_add p hp ha hr0 hr1 hodd_or s hidx_lt.le
    -- Every segment of `rounds j` stays inside `[0, roundDir j * roundEndDist a j]`.
    have hseg_range : ∀ seg ∈ rounds j, ∀ v, 0 ≤ v → v ≤ seg.duration →
        0 ≤ roundDir j * seg.eval v ∧ roundDir j * seg.eval v ≤ roundEndDist a j := by
      intro seg hseg v hv0 hvd
      have hdirj := abs_roundDir j
      have hsqj := roundDir_mul_self j
      have hm_le_end : roundMidDist a r j ≤ roundEndDist a j := by
        unfold roundMidDist
        have hlt' := (roundStartDist_lt_end ha j).le
        have : r * (roundEndDist a j - roundStartDist a j) ≤
            1 * (roundEndDist a j - roundStartDist a j) :=
          mul_le_mul_of_nonneg_right hr1 (by linarith)
        linarith
      have hs_le_m : roundStartDist a j ≤ roundMidDist a r j := by
        unfold roundMidDist
        exact le_add_of_nonneg_right (mul_nonneg hr0 (by linarith [roundStartDist_lt_end ha j]))
      have hs_pos := roundStartDist_pos ha j
      have huIcc_bound : ∀ y lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ roundEndDist a j →
          y ∈ Set.uIcc (roundDir j * lo) (roundDir j * hi) →
          0 ≤ roundDir j * y ∧ roundDir j * y ≤ roundEndDist a j := by
        intro y lo hi hlo hli hhi hy
        rw [Set.mem_uIcc] at hy
        rcases abs_eq (by positivity) |>.mp hdirj with h1 | h1
        · rw [h1] at hy ⊢
          rcases hy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
        · rw [h1] at hy ⊢
          rcases hy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
      unfold rounds multimodalApproxRound at hseg
      simp only [List.mem_append, List.mem_singleton] at hseg
      rcases hseg with ((rfl | h2) | h3) | rfl
      · exact huIcc_bound _ 0 (roundStartDist a j) le_rfl hs_pos.le
          (roundStartDist_lt_end ha j).le
          (by simpa [Segment.move_startPos, Segment.move_endPos] using
            (Segment.move (p := p) 0 _ ⟨0, hp⟩).eval_mem_uIcc hv0 hvd)
      · -- Inside `discreteThoroughSegments`
        set δ₁ := roundMidDist a r j - roundStartDist a j
        have hδ₁ : 0 ≤ δ₁ := by linarith
        set n := max 1 (Nat.ceil (δ₁ / s))
        have hn : 0 < n := by omega
        have hwnn : ∀ w ∈ uniformCellWidths δ₁ n, 0 ≤ w := by
          intro w hw; rw [mem_uniformCellWidths] at hw
          rw [hw.2]; exact div_nonneg hδ₁ (Nat.cast_nonneg n)
        rw [discreteThoroughSegments_eq] at h2
        have hmem := partitionedThoroughSegments_mem_uIcc hp hdirj hwnn h2 hv0 hvd
        rw [sum_uniformCellWidths hn,
          show roundDir j * roundStartDist a j + roundDir j * δ₁ =
            roundDir j * roundMidDist a r j by dsimp only [δ₁]; ring] at hmem
        exact huIcc_bound _ (roundStartDist a j) (roundMidDist a r j) hs_pos.le hs_le_m
          hm_le_end hmem
      · split_ifs at h3 with hrlt
        · have hm := cellSearchSegments_mem_uIcc h3 hv0 hvd
          rw [show roundDir j * roundMidDist a r j +
              roundDir j * (roundEndDist a j - roundMidDist a r j) =
              roundDir j * roundEndDist a j by ring] at hm
          exact huIcc_bound _ (roundMidDist a r j) (roundEndDist a j)
            (le_trans hs_pos.le hs_le_m) hm_le_end le_rfl hm
        · simp at h3
      · have hm := (Segment.move (p := p) (roundDir j * roundMidDist a r j) 0 ⟨0, hp⟩).eval_mem_uIcc
          hv0 hvd
        rw [Set.uIcc_comm] at hm
        exact huIcc_bound _ 0 (roundMidDist a r j) le_rfl (le_trans hs_pos.le hs_le_m) hm_le_end
          (by simpa [Segment.move_startPos, Segment.move_endPos] using hm)
    have hx_in_j := hseg_range ((rounds j)[idx]) (List.getElem_mem hidx_lt) u hu0 (hseg_eq ▸ hud)
    rw [← hseg_eq, hval] at hx_in_j
    -- Show `i ≤ j` (impossible to visit `x` in any round `j < i`).
    have hi_le_j : i ≤ j := by
      by_contra hlt
      have hji : j < i := not_le.mp hlt
      -- Check if `roundDir j = roundDir i` (same parity) or opposite parity.
      by_cases hsame : roundDir j = roundDir i
      · have hle2 : j + 2 ≤ i := by
          by_contra hnot
          have hjeq : i = j + 1 := by omega
          subst hjeq
          have hopp : roundDir (j + 1) = -roundDir j := roundDir_succ j
          have hnz : roundDir j ≠ 0 := roundDir_ne_zero j
          exact hnz (by linarith)
        have hi_ge2 : 2 ≤ i := by omega
        have hx_strict : roundStartDist a i < |x| := by
          rcases hx_lo with h | ⟨heq, _⟩
          · exact h
          · omega
        have hend_le : roundEndDist a j ≤ roundStartDist a i :=
          roundEndDist_le_roundStartDist ha hle2
        rw [hsame, hdirx] at hx_in_j
        linarith
      · have hopp : roundDir j = -roundDir i := by
          rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with hj | hj <;>
            rcases abs_eq (by positivity) |>.mp (abs_roundDir i) with hi' | hi' <;>
            rw [hj, hi'] at hsame ⊢
          all_goals first | exact (hsame rfl).elim | norm_num
        rw [hopp, neg_mul, hdirx] at hx_in_j
        linarith
    -- Now either `i < j` (trivial!) or `i = j` (check the 4 phases of round `j`).
    have hcum_mono : Monotone (multimodalCumTime p a r) := multimodalCumTime_mono ha hr0 hr1
    -- Helper: exploring `x` in round `i` always completes by `multimodalCumTime p a r (i + 1)`.
    have hexp_at_round_end : multimodalExplored p a r x (multimodalCumTime p a r (i + 1)) := by
      right
      refine ⟨i, ?_⟩
      by_cases hmid : roundDir i * x ≤ roundMidDist a r i
      · left
        refine ⟨hrx_ge, hmid, ?_⟩
        rw [multimodalCumTime_succ]
        unfold multimodalRoundDur
        have hδ₂ : 0 ≤ roundEndDist a i - roundMidDist a r i := by
          linarith [roundMidDist_le_roundEndDist ha hr1 i]
        have hmid_nn : 0 ≤ roundMidDist a r i := le_trans (roundStartDist_pos ha i).le (by linarith)
        have h1 : (thoroughFactor p : ℝ) * (roundDir i * x - roundStartDist a i) ≤
            (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have h2 : 0 ≤ (p : ℝ) * (roundEndDist a i - roundMidDist a r i) :=
          mul_nonneg (Nat.cast_nonneg _) hδ₂
        linarith
      · right
        refine ⟨(not_le.mp hmid).le, hdirx ▸ hx_hi, ?_⟩
        linarith [show 0 ≤ roundDir i * x by linarith [roundStartDist_pos ha i]]
    rcases lt_or_eq_of_le hi_le_j with hlt | rfl
    · have ht_ge : multimodalCumTime p a r (i + 1) ≤ t := by
        have h1 : multimodalCumTime p a r (i + 1) ≤ multimodalCumTime p a r j :=
          hcum_mono (Nat.succ_le_of_lt hlt)
        have h2 : 0 ≤ totalDuration ((rounds j).take idx) := totalDuration_nonneg _
        linarith
      rcases hexp_at_round_end with h0 | ⟨i', ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i', Or.inl ⟨a1, a2, le_trans a3 ht_ge⟩⟩
      · exact Or.inr ⟨i', Or.inr ⟨a1, a2, le_trans a3 ht_ge⟩⟩
    · -- `i = j`: inspect which of the 4 blocks `L1, L2, L3, L4` of `rounds j` contains `idx`.
      set dir := roundDir j
      have hdir : |dir| = 1 := abs_roundDir j
      have hdir_sq : dir * dir = 1 := roundDir_mul_self j
      set xStart := dir * roundStartDist a j
      set xMid := dir * roundMidDist a r j
      set d₁ := roundStartDist a j
      set δ₁ := roundMidDist a r j - roundStartDist a j
      set δ₂ := roundEndDist a j - roundMidDist a r j
      have hd₁_pos : 0 < d₁ := roundStartDist_pos ha j
      have hδ₁_nn : 0 ≤ δ₁ := by linarith [roundStartDist_le_roundMidDist ha hr0 j]
      have hδ₂_nn : 0 ≤ δ₂ := by linarith [roundMidDist_le_roundEndDist ha hr1 j]
      have hm_nn : 0 ≤ roundMidDist a r j := by dsimp only [δ₁] at hδ₁_nn; linarith
      set L1 : List (Segment p) := [Segment.move 0 xStart ⟨0, hp⟩]
      set L2 : List (Segment p) := discreteThoroughSegments p hp xStart δ₁ s dir
      set L3 : List (Segment p) := if r < 1 then cellSearchSegments p xMid δ₂ dir else []
      set L4 : List (Segment p) := [Segment.move xMid 0 ⟨0, hp⟩]
      have hrounds_eq : rounds j = L1 ++ L2 ++ L3 ++ L4 := rfl
      have hdur1 : totalDuration L1 = d₁ := by
        simp only [L1, totalDuration_cons, totalDuration_nil, add_zero, Segment.move_duration,
          sub_zero, xStart, abs_mul, hdir, one_mul]
        exact abs_of_pos hd₁_pos
      have hdur2 : totalDuration L2 = p' * δ₁ :=
        totalDuration_discreteThoroughSegments p hp xStart δ₁ s dir hδ₁_nn hdir
      have hdur3 : totalDuration L3 = (p : ℝ) * δ₂ := by
        dsimp only [L3]
        split_ifs with hr
        · exact totalDuration_cellSearchSegments p xMid δ₂ dir hδ₂_nn hdir
        · have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hr)
          dsimp only [δ₂]; rw [hr_eq, roundMidDist_one]; simp
      by_cases h1 : idx < L1.length
      · -- Phase 0 (`0 → xStart`): can only hit `x` at `dir * x = d₁` and `u = d₁`.
        have hidx0 : idx = 0 := by simp [L1] at h1; omega
        have hseg0 : (rounds j)[idx] = Segment.move 0 xStart ⟨0, hp⟩ := by
          simp [hrounds_eq, hidx0, L1]
        have hu_le_d1 : u ≤ d₁ := by
          have hdur_mv : (Segment.move (p := p) 0 xStart ⟨0, hp⟩).duration = d₁ := by
            simp only [Segment.move_duration, sub_zero, xStart, abs_mul, hdir, one_mul]
            exact abs_of_pos hd₁_pos
          exact hdur_mv ▸ (hseg0 ▸ (hseg_eq ▸ hud))
        have hmv := Segment.move_eval_of_dir (p := p) 0 d₁ hd₁_pos.le dir hdir ⟨0, hp⟩ hu0 hu_le_d1
        have hdest : 0 + dir * d₁ = xStart := by dsimp only [xStart, d₁]; ring
        rw [hdest] at hmv
        rw [hseg_eq, hseg0, hmv, zero_add] at hval
        have hu_eq_dirx : u = dir * x := by
          rw [← hval]
          linear_combination -u * hdir_sq
        have hdirx_eq : dir * x = d₁ := le_antisymm (hu_eq_dirx ▸ hu_le_d1) hrx_ge
        right
        refine ⟨j, Or.inl ⟨hrx_ge, by linarith, ?_⟩⟩
        rw [hdirx_eq, sub_self, mul_zero, add_zero]
        have htake0 : totalDuration ((rounds j).take idx) = 0 := by simp [hidx0]
        linarith
      · by_cases h2 : idx < (L1 ++ L2).length
        · -- Phase 1 (`discreteThoroughSegments`): apply `partitionedThoroughSegments_approx` (3)!
          have h1' : L1.length ≤ idx := not_lt.mp h1
          set idx2 := idx - L1.length
          have hidx2 : idx2 < L2.length := by rw [List.length_append] at h2; omega
          have hseg2 : (rounds j)[idx] = L2[idx2] := by
            simp only [hrounds_eq]
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_left h2, List.getElem_append_right h1']
          have htake2 :
              totalDuration ((rounds j).take idx) = d₁ + totalDuration (L2.take idx2) := by
            simp only [hrounds_eq]
            rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
              List.take_append_of_le_length h2.le, List.take_append, List.take_of_length_le h1',
              totalDuration_append, hdur1]
          set n := max 1 (Nat.ceil (δ₁ / s))
          obtain ⟨hn, hw_ne, hw_nn, hw_le_s⟩ := uniformCellWidths_ceil_spec hδ₁_nn hs
          have hL2_eq : L2 = partitionedThoroughSegments p hp dir xStart (uniformCellWidths δ₁ n) :=
            discreteThoroughSegments_eq p hp xStart δ₁ s dir
          -- Also `x` lies in `[xStart, xMid]`, so `dir * x ≤ roundMidDist a r j`.
          have hx_le_mid : dir * x ≤ roundMidDist a r j := by
            have hmem_L2 : L2[idx2] ∈ partitionedThoroughSegments p hp dir xStart
                (uniformCellWidths δ₁ n) := by
              rw [← hL2_eq]; exact List.getElem_mem hidx2
            have hmem := partitionedThoroughSegments_mem_uIcc hp hdir hw_nn hmem_L2 hu0
              (hseg2 ▸ (hseg_eq ▸ hud))
            rw [sum_uniformCellWidths hn,
              show xStart + dir * δ₁ = xMid by dsimp only [xStart, xMid, δ₁]; ring,
              ← hseg2, ← hseg_eq, hval, Set.mem_uIcc] at hmem
            rcases abs_eq (by positivity) |>.mp hdir with h' | h'
            · dsimp only [xStart, xMid] at hmem; rw [h'] at hmem ⊢
              rcases hmem with ⟨_, a2⟩ | ⟨_, a2⟩ <;> linarith
            · dsimp only [xStart, xMid] at hmem; rw [h'] at hmem ⊢
              rcases hmem with ⟨a1, _⟩ | ⟨a1, _⟩ <;> linarith
          have hval_d : L2[idx2].eval u = xStart + dir * (dir * x - d₁) := by
            rw [← hseg2, ← hseg_eq, hval]
            dsimp only [xStart, d₁]
            linear_combination -x * hdir_sq
          have hud2 : u ≤ ((partitionedThoroughSegments p hp dir xStart
              (uniformCellWidths δ₁ n))[idx2]'(hL2_eq ▸ hidx2)).duration := by
            have h : u ≤ L2[idx2].duration := hseg2 ▸ (hseg_eq ▸ hud)
            simpa only [hL2_eq] using h
          have hval_d2 : ((partitionedThoroughSegments p hp dir xStart
              (uniformCellWidths δ₁ n))[idx2]'(hL2_eq ▸ hidx2)).eval u =
              xStart + dir * (dir * x - d₁) := by
            simpa only [hL2_eq] using hval_d
          have happrox3 := (partitionedThoroughSegments_approx hp dir xStart hdir
            (uniformCellWidths δ₁ n) hw_ne hw_nn hw_le_s).2.2 idx2 (hL2_eq ▸ hidx2) u
            (dir * x - d₁) hu0 hud2 hval_d2
          rw [← hL2_eq] at happrox3
          right
          refine ⟨j, Or.inl ⟨hrx_ge, hx_le_mid, ?_⟩⟩
          linarith
        · by_cases h3 : idx < (L1 ++ L2 ++ L3).length
          · -- Phase 2 (`cellSearchSegments`, only active when `r < 1` and `Even p`):
            have h2' : (L1 ++ L2).length ≤ idx := not_lt.mp h2
            set idx3 := idx - (L1 ++ L2).length
            have hidx3 : idx3 < L3.length := by rw [List.length_append] at h3; omega
            have hr_lt : r < 1 := by
              by_contra hge
              simp only [L3, hge, ↓reduceIte, List.length_nil] at hidx3
              omega
            have heven_p : Even p := Nat.not_odd_iff_even.mp (fun ho ↦ by linarith [hodd_or ho])
            have hL3_eq : L3 = cellSearchSegments p xMid δ₂ dir := by simp [L3, hr_lt]
            have hidx3_c : idx3 < (cellSearchSegments p xMid δ₂ dir).length := hL3_eq ▸ hidx3
            have hseg3 : (rounds j)[idx] = (cellSearchSegments p xMid δ₂ dir)[idx3] := by
              simp only [hrounds_eq]
              rw [List.getElem_append_left h3, List.getElem_append_right h2']
              simp [hL3_eq, idx3]
            have htake3 : totalDuration ((rounds j).take idx) =
                d₁ + p' * δ₁ + totalDuration ((cellSearchSegments p xMid δ₂ dir).take idx3) := by
              simp only [hrounds_eq]
              rw [List.take_append_of_le_length h3.le, List.take_append,
                List.take_of_length_le h2', totalDuration_append, totalDuration_append,
                hdur1, hdur2, hL3_eq]
            have hmem3 := cellSearchSegments_mem_uIcc (List.getElem_mem hidx3_c) hu0
              (hseg3 ▸ (hseg_eq ▸ hud))
            rw [← hseg3, ← hseg_eq, hval,
              show xMid + dir * δ₂ = dir * roundEndDist a j by dsimp only [xMid, δ₂]; ring,
              Set.mem_uIcc] at hmem3
            have hmid_le_x : roundMidDist a r j ≤ dir * x := by
              rcases abs_eq (by positivity) |>.mp hdir with h' | h'
              · dsimp only [xMid] at hmem3; rw [h'] at hmem3 ⊢
                rcases hmem3 with ⟨a1, _⟩ | ⟨a1, _⟩ <;> linarith
              · dsimp only [xMid] at hmem3; rw [h'] at hmem3 ⊢
                rcases hmem3 with ⟨_, a2⟩ | ⟨_, a2⟩ <;> linarith
            have hval_d : (cellSearchSegments p xMid δ₂ dir)[idx3].eval u =
                xMid + dir * (dir * x - roundMidDist a r j) := by
              rw [← hseg3, ← hseg_eq, hval]
              dsimp only [xMid]
              linear_combination -x * hdir_sq
            have hlast_t := cellSearchSegments_even_last_mode_time heven_p hp xMid δ₂ dir hδ₂_nn
              hdir hidx3_c (hseg3 ▸ (hseg_eq ▸ hmode)) hu0 (hseg3 ▸ (hseg_eq ▸ hud)) hval_d
            have hcum_succ : multimodalCumTime p a r (j + 1) =
                multimodalCumTime p a r j + d₁ + p' * δ₁ + (p : ℝ) * δ₂ + roundMidDist a r j := by
              rw [multimodalCumTime_succ]
              unfold multimodalRoundDur
              dsimp only [p', d₁, δ₁, δ₂]
              ring
            right
            refine ⟨j, Or.inr ⟨hmid_le_x, hdirx ▸ hx_hi, ?_⟩⟩
            linarith
          · -- Phase 3 (return `xMid → 0`): hits only `dir * x ≤ roundMidDist a r j`, already
            -- explored by Phase 1 at or before `multimodalCumTime j + d₁ + p' * δ₁ ≤ D.cumTime k`!
            have h3' : (L1 ++ L2 ++ L3).length ≤ idx := not_lt.mp h3
            have hj0 : idx - (L1 ++ L2 ++ L3).length = 0 := by
              rw [hrounds_eq, List.length_append] at hidx_lt
              simp only [L4, List.length_singleton] at hidx_lt
              omega
            have hseg4 : (rounds j)[idx] = Segment.move xMid 0 ⟨0, hp⟩ := by
              simp only [hrounds_eq]
              rw [List.getElem_append_right h3']
              simp [L4]
            have htake4 : totalDuration ((rounds j).take idx) = d₁ + p' * δ₁ + (p : ℝ) * δ₂ := by
              simp only [hrounds_eq]
              rw [List.take_append, List.take_of_length_le h3', hj0, List.take_zero,
                List.append_nil, totalDuration_append, totalDuration_append, hdur1, hdur2, hdur3]
            have hmem4 := (Segment.move (p := p) xMid 0 ⟨0, hp⟩).eval_mem_uIcc hu0
              (hseg4 ▸ (hseg_eq ▸ hud))
            simp only [Segment.move_startPos, Segment.move_endPos] at hmem4
            rw [← hseg4, ← hseg_eq, hval, Set.mem_uIcc] at hmem4
            have hx_le_mid : dir * x ≤ roundMidDist a r j := by
              rcases abs_eq (by positivity) |>.mp hdir with h' | h'
              · dsimp only [xMid] at hmem4; rw [h'] at hmem4 ⊢
                rcases hmem4 with ⟨_, a2⟩ | ⟨_, a2⟩ <;> linarith
              · dsimp only [xMid] at hmem4; rw [h'] at hmem4 ⊢
                rcases hmem4 with ⟨a1, _⟩ | ⟨a1, _⟩ <;> linarith
            right
            refine ⟨j, Or.inl ⟨hrx_ge, hx_le_mid, ?_⟩⟩
            have h1 : (thoroughFactor p : ℝ) * (dir * x - d₁) ≤ p' * δ₁ :=
              mul_le_mul_of_nonneg_left (by dsimp only [δ₁]; linarith) (Nat.cast_nonneg _)
            have h2 : 0 ≤ (p : ℝ) * δ₂ := mul_nonneg (Nat.cast_nonneg _) hδ₂_nn
            linarith

/-- Unified valid `SearchAlgorithm p` realizing Algorithm 4 (`r = 1`, odd `p`) and Algorithm 5
(`0 ≤ r ≤ 1`, even `p ≥ 2`). -/
noncomputable def multimodalAlg (p : ℕ) (hp : 0 < p) (a r : ℝ) (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hodd_or : Odd p → r = 1) : SearchAlgorithm p where
  pos := multimodalPos p ha hr0 hr1
  explored := multimodalExplored p a r
  pos_zero := by
    have h0 : ∀ ε : ℝ, 0 < ε → |multimodalPos p ha hr0 hr1 0| ≤ ε := by
      intro ε hε
      have hc := multimodalApproxDiscrete_pos_close p hp ha hr0 hr1 hodd_or hε le_rfl
      simpa [DiscreteSearch.pos_zero] using hc
    by_contra hne
    have hpos : 0 < |multimodalPos p ha hr0 hr1 0| := abs_pos.mpr hne
    linarith [h0 (|multimodalPos p ha hr0 hr1 0| / 2) (by linarith)]
  lipschitz_pos _ _ ht₁ ht₂ := multimodalPos_lipschitz p hp ha hr0 hr1 hodd_or ht₁ ht₂
  explored_unit _ _ hx := Or.inl hx
  explored_mono x _ _ _ hle hexp := by
    rcases hexp with hunit | ⟨i, ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩⟩
    · exact Or.inl hunit
    · exact Or.inr ⟨i, Or.inl ⟨a1, a2, le_trans a3 hle⟩⟩
    · exact Or.inr ⟨i, Or.inr ⟨a1, a2, le_trans a3 hle⟩⟩
  successful x := by
    by_cases hunit : |x| < 1
    · exact ⟨0, le_rfl, Or.inl hunit⟩
    · obtain ⟨i, hdirx, hx_lo, hx_hi⟩ := exists_round_for_coord ha (not_lt.mp hunit)
      have hcum_nn : 0 ≤ multimodalCumTime p a r (i + 1) := by
        unfold multimodalCumTime
        exact Finset.sum_nonneg fun j _ ↦
          le_trans (by positivity) (two_div_le_multimodalRoundDur (p := p) ha hr0 hr1 j)
      refine ⟨multimodalCumTime p a r (i + 1), hcum_nn, Or.inr ⟨i, ?_⟩⟩
      have hrx_ge : roundStartDist a i ≤ roundDir i * x := by
        rw [hdirx]; rcases hx_lo with h | ⟨_, h⟩ <;> linarith
      by_cases hmid : roundDir i * x ≤ roundMidDist a r i
      · left
        refine ⟨hrx_ge, hmid, ?_⟩
        rw [multimodalCumTime_succ]
        unfold multimodalRoundDur
        have hδ₂ : 0 ≤ roundEndDist a i - roundMidDist a r i := by
          unfold roundMidDist
          have hlt' := (roundStartDist_lt_end ha i).le
          have : r * (roundEndDist a i - roundStartDist a i) ≤
              1 * (roundEndDist a i - roundStartDist a i) :=
            mul_le_mul_of_nonneg_right hr1 (by linarith)
          linarith
        have hm_nn : 0 ≤ roundMidDist a r i := le_trans (roundStartDist_pos ha i).le (by linarith)
        have h1 : (thoroughFactor p : ℝ) * (roundDir i * x - roundStartDist a i) ≤
            (thoroughFactor p : ℝ) * (roundMidDist a r i - roundStartDist a i) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have h2 : 0 ≤ (p : ℝ) * (roundEndDist a i - roundMidDist a r i) :=
          mul_nonneg (Nat.cast_nonneg _) hδ₂
        linarith
      · right
        refine ⟨(not_le.mp hmid).le, hdirx ▸ hx_hi, ?_⟩
        linarith [show 0 ≤ roundDir i * x by linarith [roundStartDist_pos ha i]]
  approximable _ ε _ hε := by
    set p' : ℝ := (thoroughFactor p : ℝ)
    have hp'_ge1 : 1 ≤ p' := by dsimp only [p']; exact_mod_cast thoroughFactor_pos hp
    have hs : 0 < ε / p' := div_pos hε (by linarith)
    refine ⟨multimodalApproxDiscrete p hp ha hr0 hr1 hodd_or (ε / p'), ?_, ?_, ?_⟩
    · intro t ht1 _
      have hc := multimodalApproxDiscrete_pos_close p hp ha hr0 hr1 hodd_or hs ht1
      have hle : ε / p' ≤ ε := div_le_self hε.le hp'_ge1
      linarith
    · intro t x _ _ hexp
      exact multimodalApproxDiscrete_explored_upper p hp ha hr0 hr1 hodd_or hε hexp
    · intro t x _ _ hexp
      exact multimodalApproxDiscrete_explored_lower p hp ha hr0 hr1 hodd_or hε hexp

/-- Algorithm 4 (`alg:odd`, `main.tex:387-400`): Multimodal search for odd `p` with growth factor
`a > 1`. -/
noncomputable def oddAlg {p : ℕ} (hp : Odd p) (a : ℝ) (ha : 1 < a) : SearchAlgorithm p :=
  multimodalAlg p hp.pos a 1 ha zero_le_one le_rfl (fun _ ↦ rfl)

/-- Algorithm 5 (`alg:even`, `main.tex:456-472`): Multimodal search for even `p ≥ 2` with growth
factor `a > 1` and thorough-search fraction `r ∈ [0, 1]`. -/
noncomputable def evenAlg {p : ℕ} (hp : Even p) (hpos : 0 < p) (a r : ℝ) (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : SearchAlgorithm p :=
  multimodalAlg p hpos a r ha hr0 hr1 (fun ho ↦ (Nat.not_odd_iff_even.mpr hp ho).elim)

/-! ### Theorem 1: Upper Bound for Odd `p` (`thm:odd_upbound`) -/


/-- Characterization of `oddAlg.explored` via `multimodalExplored`. -/
lemma oddAlg_explored_iff {p : ℕ} (hp : Odd p) {a : ℝ} (ha : 1 < a) (x t : ℝ) :
    (oddAlg hp a ha).explored x t ↔ multimodalExplored p a 1 x t := by
  rfl

/-- Characterization of `evenAlg.explored` via `multimodalExplored`. -/
lemma evenAlg_explored_iff {p : ℕ} (hp : Even p) (hpos : 0 < p) {a r : ℝ} (ha : 1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x t : ℝ) :
    (evenAlg hp hpos a r ha hr0 hr1).explored x t ↔ multimodalExplored p a r x t := by
  rfl

/-- Characterization of `multimodalExplored`. -/
lemma multimodalExplored_iff (p : ℕ) (a r x t : ℝ) :
    multimodalExplored p a r x t ↔
      |x| < 1 ∨ ∃ i : ℕ,
        (roundStartDist a i ≤ roundDir i * x ∧ roundDir i * x ≤ roundMidDist a r i ∧
          multimodalCumTime p a r i + roundStartDist a i +
            (thoroughFactor p : ℝ) * (roundDir i * x - roundStartDist a i) ≤ t) ∨
        (roundMidDist a r i ≤ roundDir i * x ∧ roundDir i * x ≤ roundEndDist a i ∧
          multimodalCumTime p a r (i + 1) - roundDir i * x ≤ t) := by
  rfl

end Papers.arxiv_2502_07000
