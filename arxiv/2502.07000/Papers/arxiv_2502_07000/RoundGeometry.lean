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


public import Papers.arxiv_2502_07000.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Round Geometry and Discrete Thorough-Search Approximation

Shared round-coordinate geometry and segment-level semantics for `CellSearch` (Algorithm 1) and
`DiscreteThoroughSearch` / `partitionedThoroughSegments` (Algorithm 2) from Section 2 of
`arXiv:2502.07000`.

## Main definitions

- `roundDir`, `roundStartDist`, `roundEndDist`: alternating round coordinates `(-1)^i a^(i-1)`
  and `(-1)^i a^(i+1)`.
- `cellSearchPos`: continuous position along `cellSearchSegments`.

## Main results

- `exists_round_for_coord`: every coordinate `|x| ≥ 1` belongs to a canonical round `i`.
- `cellSearchSegments_even_visit_time`, `cellSearchSegments_even_last_mode_time`: exact
  completion-time bounds for `CellSearch` with even `p`.
- `partitionedThoroughSegments_approx`: uniform position and two-sided exploration-time
  approximation of `ThoroughSearch` by partitioned cell searches.
-/

public section

namespace Papers.arxiv_2502_07000

/-- Alternating sign `(-1)^i` for round `i`. -/
def roundDir (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i

/-- `|roundDir i| = 1`. -/
@[simp]
lemma abs_roundDir (i : ℕ) : |roundDir i| = 1 := by
  simp [roundDir]

/-- `roundDir i * roundDir i = 1`. -/
@[simp]
lemma roundDir_mul_self (i : ℕ) : roundDir i * roundDir i = 1 := by
  unfold roundDir
  rw [← mul_pow]
  simp

/-- `roundDir (i + 1) = -roundDir i`. -/
lemma roundDir_succ (i : ℕ) : roundDir (i + 1) = -roundDir i := by
  unfold roundDir
  rw [pow_succ]
  ring

/-- `roundDir i ≠ 0`. -/
lemma roundDir_ne_zero (i : ℕ) : roundDir i ≠ 0 := by
  intro h0
  have h := abs_roundDir i
  rw [h0, abs_zero] at h
  linarith

/-- Starting distance `a^{i - 1} = a^i / a` for round `i`. -/
noncomputable def roundStartDist (a : ℝ) (i : ℕ) : ℝ :=
  a ^ i / a

/-- Explicit quotient formula for `roundStartDist`. -/
lemma roundStartDist_eq_div (a : ℝ) (i : ℕ) : roundStartDist a i = a ^ i / a := by
  rfl

/-- Ending distance `a^{i + 1}` for round `i`. -/
noncomputable def roundEndDist (a : ℝ) (i : ℕ) : ℝ :=
  a ^ (i + 1)

/-- For `a > 1` and `i ≥ 1`, `1 ≤ roundStartDist a i`. -/
lemma one_le_roundStartDist {a : ℝ} (ha : 1 < a) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ roundStartDist a i := by
  unfold roundStartDist
  rw [le_div_iff₀ (by linarith), one_mul]
  exact le_trans (by rw [pow_one]) (pow_le_pow_right₀ ha.le hi)

/-- For `a > 1` and `j + 2 ≤ i`, `roundEndDist a j ≤ roundStartDist a i`. -/
lemma roundEndDist_le_roundStartDist {a : ℝ} (ha : 1 < a) {j i : ℕ} (h : j + 2 ≤ i) :
    roundEndDist a j ≤ roundStartDist a i := by
  unfold roundEndDist roundStartDist
  rw [le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ ha.le h

/-- For `a > 1`, `roundStartDist a i > 0`. -/
lemma roundStartDist_pos {a : ℝ} (ha : 1 < a) (i : ℕ) : 0 < roundStartDist a i := by
  unfold roundStartDist
  positivity

/-- For `a > 1`, `roundEndDist a i = a^2 * roundStartDist a i`. -/
lemma roundEndDist_eq {a : ℝ} (ha : 1 < a) (i : ℕ) :
    roundEndDist a i = a ^ 2 * roundStartDist a i := by
  unfold roundEndDist roundStartDist
  have ha0 : a ≠ 0 := by linarith
  rw [pow_succ]
  field_simp [ha0]

/-- `roundStartDist a i < roundEndDist a i` for `a > 1`. -/
lemma roundStartDist_lt_end {a : ℝ} (ha : 1 < a) (i : ℕ) :
    roundStartDist a i < roundEndDist a i := by
  rw [roundEndDist_eq ha i]
  have hs : 0 < roundStartDist a i := roundStartDist_pos ha i
  have ha2 : 1 < a ^ 2 := by nlinarith
  nlinarith

/-- Geometric sum identity for `roundStartDist`:
`∑ j < n, roundStartDist a j = (a^n - 1) / (a * (a - 1))`. -/
lemma sum_roundStartDist {a : ℝ} (ha : 1 < a) (n : ℕ) :
    ∑ j ∈ Finset.range n, roundStartDist a j = (a ^ n - 1) / (a * (a - 1)) := by
  have ha0 : a ≠ 0 := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, roundStartDist, pow_succ]
    field_simp [ha0, ha1]
    ring

/-- Bernoulli's inequality `1 + k * (a - 1) ≤ a^k` for `a ≥ 1`. -/
lemma bernoulli_pow_ge {a : ℝ} (ha : 1 ≤ a) (k : ℕ) :
    1 + (k : ℝ) * (a - 1) ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 + (k : ℝ) * (a - 1)) * a ≤ a ^ k * a :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * (a - 1) ^ 2 := by positivity
    linarith

/-- Every `x : ℝ` with `|x| ≥ 1` belongs to a round `i` with matching direction `roundDir i`,
satisfying `roundStartDist a i < |x|` (or `i = 1` and `|x| = 1`) and `|x| ≤ roundEndDist a i`. -/
lemma exists_round_for_coord {a : ℝ} (ha : 1 < a) {x : ℝ} (hx : 1 ≤ |x|) :
    ∃ i : ℕ, roundDir i * x = |x| ∧
      (roundStartDist a i < |x| ∨ (i = 1 ∧ roundStartDist a i = |x|)) ∧
      |x| ≤ roundEndDist a i := by
  have hpow_unb : ∀ M : ℝ, ∃ k : ℕ, M < a ^ k := by
    intro M
    have hgt : 0 < a - 1 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (M / (a - 1))
    refine ⟨k, ?_⟩
    have hbern := bernoulli_pow_ge ha.le k
    have h1 : M < (k : ℝ) * (a - 1) := (div_lt_iff₀ hgt).mp hk
    linarith
  by_cases hpos : 0 < x
  · have h2 : ∃ k : ℕ, |x| ≤ a ^ (2 * k + 1) := by
      obtain ⟨m, hm⟩ := hpow_unb |x|
      refine ⟨m, le_trans hm.le ?_⟩
      exact pow_le_pow_right₀ ha.le (by omega)
    classical
    set k := Nat.find h2 with hk_def
    have hk_le : |x| ≤ a ^ (2 * k + 1) := Nat.find_spec h2
    refine ⟨2 * k, ?_, ?_, hk_le⟩
    · simp only [roundDir, pow_mul, neg_one_sq, one_pow, one_mul, abs_of_pos hpos]
    · cases hk_eq : k with
      | zero =>
        left
        unfold roundStartDist
        rw [pow_zero, one_div]
        have : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
        linarith
      | succ k' =>
        left
        have hlt_find : k' < Nat.find h2 := by omega
        have hnot : ¬ (|x| ≤ a ^ (2 * k' + 1)) := Nat.find_min h2 hlt_find
        have hlt : a ^ (2 * k' + 1) < |x| := not_le.mp hnot
        have heq : roundStartDist a (2 * (k' + 1)) = a ^ (2 * k' + 1) := by
          unfold roundStartDist
          rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, pow_succ]
          field_simp [(show a ≠ 0 by linarith)]
        rwa [heq]
  · have hneg : x < 0 := by
      have hne : x ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hx
        linarith
      exact lt_of_le_of_ne (not_lt.mp hpos) hne
    have h2 : ∃ k : ℕ, |x| ≤ a ^ (2 * k + 2) := by
      obtain ⟨m, hm⟩ := hpow_unb |x|
      refine ⟨m, le_trans hm.le ?_⟩
      exact pow_le_pow_right₀ ha.le (by omega)
    classical
    set k := Nat.find h2 with hk_def
    have hk_le : |x| ≤ a ^ (2 * k + 2) := Nat.find_spec h2
    refine ⟨2 * k + 1, ?_, ?_, ?_⟩
    · simp only [roundDir, abs_of_neg hneg]
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    · cases hk_eq : k with
      | zero =>
        unfold roundStartDist
        rw [pow_one, div_self (show a ≠ 0 by linarith)]
        rcases eq_or_lt_of_le hx with heq | hlt
        · exact Or.inr ⟨rfl, heq⟩
        · exact Or.inl hlt
      | succ k' =>
        left
        have hlt_find : k' < Nat.find h2 := by omega
        have hnot : ¬ (|x| ≤ a ^ (2 * k' + 2)) := Nat.find_min h2 hlt_find
        have hlt : a ^ (2 * k' + 2) < |x| := not_le.mp hnot
        have heq : roundStartDist a (2 * (k' + 1) + 1) = a ^ (2 * k' + 2) := by
          unfold roundStartDist
          rw [show 2 * (k' + 1) + 1 = (2 * k' + 2) + 1 by omega, pow_succ]
          field_simp [(show a ≠ 0 by linarith)]
        rwa [heq]
    · unfold roundEndDist
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using hk_le

/-! ### Algorithm 1 (`CellSearch`) and Algorithm 2 (`DiscreteThoroughSearch`) -/

/-- Recursive prefix helper for `cellSearchSegments` (first `k` modes out of `p`). -/
private noncomputable def cellSearchAux (p : ℕ) (xInit δ dir : ℝ) :
    (k : ℕ) → k ≤ p → List (Segment p)
  | 0, _ => []
  | k + 1, hk =>
    cellSearchAux p xInit δ dir k (Nat.le_of_succ_le hk) ++
      [if Even k then Segment.move xInit (xInit + dir * δ) ⟨k, hk⟩
       else Segment.move (xInit + dir * δ) xInit ⟨k, hk⟩]

/-- Exact segment list for Algorithm 1 (`alg:cellsearch`: `CellSearch(x_init, δ, p)`), exploring
the interval from `x_init` to `x_init + dir * δ` (`dir ∈ {-1, 1}`, `δ ≥ 0`) in all `p` modes by
alternating passes of length `δ`. -/
noncomputable def cellSearchSegments (p : ℕ) (xInit δ dir : ℝ) : List (Segment p) :=
  cellSearchAux p xInit δ dir p le_rfl

/-- Length of `cellSearchAux` is `k`. -/
private lemma cellSearchAux_length (p : ℕ) (xInit δ dir : ℝ) (k : ℕ) (hk : k ≤ p) :
    (cellSearchAux p xInit δ dir k hk).length = k := by
  induction k with
  | zero => simp [cellSearchAux]
  | succ k ih =>
    simp [cellSearchAux, ih (Nat.le_of_succ_le hk)]

/-- Length of `cellSearchSegments` is `p`. -/
@[simp]
lemma cellSearchSegments_length (p : ℕ) (xInit δ dir : ℝ) :
    (cellSearchSegments p xInit δ dir).length = p :=
  cellSearchAux_length p xInit δ dir p le_rfl

/-- Element access for `cellSearchAux`. -/
private lemma cellSearchAux_getElem (p : ℕ) (xInit δ dir : ℝ) (k : ℕ) (hk : k ≤ p)
    (i : ℕ) (hi : i < (cellSearchAux p xInit δ dir k hk).length) :
    (cellSearchAux p xInit δ dir k hk)[i] =
      if Even i then Segment.move xInit (xInit + dir * δ) ⟨i, by
        have := cellSearchAux_length p xInit δ dir k hk; omega⟩
      else Segment.move (xInit + dir * δ) xInit ⟨i, by
        have := cellSearchAux_length p xInit δ dir k hk; omega⟩ := by
  induction k with
  | zero => simp [cellSearchAux] at hi
  | succ k ih =>
    have hlen : (cellSearchAux p xInit δ dir k (Nat.le_of_succ_le hk)).length = k :=
      cellSearchAux_length p xInit δ dir k (Nat.le_of_succ_le hk)
    have hlen' : (cellSearchAux p xInit δ dir (k + 1) hk).length = k + 1 :=
      cellSearchAux_length p xInit δ dir (k + 1) hk
    simp only [cellSearchAux]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by omega)]
      exact ih (Nat.le_of_succ_le hk) (by omega)
    · have heq : i = k := by omega
      subst heq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- Element access for `cellSearchSegments`: the `i`-th segment searches in mode `i`. -/
lemma cellSearchSegments_getElem (p : ℕ) (xInit δ dir : ℝ) (i : ℕ)
    (hi : i < (cellSearchSegments p xInit δ dir).length) :
    (cellSearchSegments p xInit δ dir)[i] =
      if Even i then Segment.move xInit (xInit + dir * δ) ⟨i, by simpa using hi⟩
      else Segment.move (xInit + dir * δ) xInit ⟨i, by simpa using hi⟩ :=
  cellSearchAux_getElem p xInit δ dir p le_rfl i hi

/-- Total duration of `cellSearchAux` is `k * δ`. -/
private lemma totalDuration_cellSearchAux (p : ℕ) (xInit δ dir : ℝ)
    (hδ : 0 ≤ δ) (hdir : |dir| = 1) (k : ℕ) (hk : k ≤ p) :
    totalDuration (cellSearchAux p xInit δ dir k hk) = (k : ℝ) * δ := by
  induction k with
  | zero => simp [cellSearchAux]
  | succ k ih =>
    rw [cellSearchAux, totalDuration_append, ih (Nat.le_of_succ_le hk),
      totalDuration_cons, totalDuration_nil, add_zero]
    have hstep : (if Even k then Segment.move xInit (xInit + dir * δ) ⟨k, hk⟩
        else Segment.move (xInit + dir * δ) xInit ⟨k, hk⟩).duration = δ := by
      split_ifs <;> simp only [Segment.move_duration]
      · rw [show xInit + dir * δ - xInit = dir * δ by ring, abs_mul, hdir, one_mul,
          abs_of_nonneg hδ]
      · rw [show xInit - (xInit + dir * δ) = -(dir * δ) by ring, abs_neg, abs_mul, hdir,
          one_mul, abs_of_nonneg hδ]
    rw [hstep]
    push_cast
    ring

/-- Total duration of `cellSearchSegments` is `p * δ` (for `δ ≥ 0`, `|dir| = 1`). -/
lemma totalDuration_cellSearchSegments (p : ℕ) (xInit δ dir : ℝ)
    (hδ : 0 ≤ δ) (hdir : |dir| = 1) :
    totalDuration (cellSearchSegments p xInit δ dir) = (p : ℝ) * δ :=
  totalDuration_cellSearchAux p xInit δ dir hδ hdir p le_rfl

/-- `cellSearchAux` is a chain ending at `xInit + dir * δ` for odd `k` and `xInit` for even `k`. -/
private lemma isChain_cellSearchAux (p : ℕ) (xInit δ dir : ℝ) (k : ℕ) (hk : k ≤ p) :
    IsChain (cellSearchAux p xInit δ dir k hk) xInit
      (if Odd k then xInit + dir * δ else xInit) := by
  induction k with
  | zero => simp [cellSearchAux]
  | succ k ih =>
    simp only [cellSearchAux]
    refine (ih (Nat.le_of_succ_le hk)).append ?_
    by_cases hodd : Odd k
    · have hnot_even : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      have hnot_odd_succ : ¬ Odd (k + 1) := by
        rw [Nat.odd_add_one]
        exact not_not.mpr hodd
      simp [hodd, hnot_even, hnot_odd_succ, isChain_singleton]
    · have heven : Even k := Nat.not_odd_iff_even.mp hodd
      have hodd_succ : Odd (k + 1) := by
        rw [Nat.odd_add_one]
        exact hodd
      simp [hodd, heven, hodd_succ, isChain_singleton]

/-- `cellSearchSegments` forms a chain starting at `xInit` and ending at `xInit + dir * δ` when `p`
is odd, or back at `xInit` when `p` is even. -/
lemma isChain_cellSearchSegments (p : ℕ) (xInit δ dir : ℝ) :
    IsChain (cellSearchSegments p xInit δ dir) xInit
      (if Odd p then xInit + dir * δ else xInit) :=
  isChain_cellSearchAux p xInit δ dir p le_rfl

/-- One cell step of `DiscreteThoroughSearch` / `CompliantThoroughSearch`: run `cellSearchSegments`
and, if `p` is even, traverse the cell one extra time to finish at `xInit + dir * δ`. -/
noncomputable def thoroughCellSegments (p : ℕ) (hp : 0 < p) (xInit δ dir : ℝ) : List (Segment p) :=
  if Odd p then
    cellSearchSegments p xInit δ dir
  else
    cellSearchSegments p xInit δ dir ++ [Segment.move xInit (xInit + dir * δ) ⟨0, hp⟩]

/-- Expansion of `thoroughCellSegments` for odd `p`. -/
lemma thoroughCellSegments_of_odd {p : ℕ} (hp : Odd p) (xInit δ dir : ℝ) :
    thoroughCellSegments p hp.pos xInit δ dir = cellSearchSegments p xInit δ dir := by
  unfold thoroughCellSegments
  simp [hp]

/-- Expansion of `thoroughCellSegments` for even `p`. -/
lemma thoroughCellSegments_of_even {p : ℕ} (hp : Even p) (hpos : 0 < p) (xInit δ dir : ℝ) :
    thoroughCellSegments p hpos xInit δ dir =
      cellSearchSegments p xInit δ dir ++ [Segment.move xInit (xInit + dir * δ) ⟨0, hpos⟩] := by
  unfold thoroughCellSegments
  simp [Nat.not_odd_iff_even.mpr hp]

/-- `thoroughCellSegments` is a chain from `xInit` to `xInit + dir * δ` for every `p ≥ 1`. -/
lemma isChain_thoroughCellSegments (p : ℕ) (hp : 0 < p) (xInit δ dir : ℝ) :
    IsChain (thoroughCellSegments p hp xInit δ dir) xInit (xInit + dir * δ) := by
  unfold thoroughCellSegments
  have hcell := isChain_cellSearchSegments p xInit δ dir
  split_ifs with hodd
  · simpa [hodd] using hcell
  · simp only [hodd, ↓reduceIte] at hcell
    exact hcell.append (by simp [isChain_singleton])

/-- Total duration of `thoroughCellSegments` is `thoroughFactor p * δ`. -/
lemma totalDuration_thoroughCellSegments (p : ℕ) (hp : 0 < p) (xInit δ dir : ℝ)
    (hδ : 0 ≤ δ) (hdir : |dir| = 1) :
    totalDuration (thoroughCellSegments p hp xInit δ dir) = (thoroughFactor p : ℝ) * δ := by
  rcases Nat.even_or_odd p with hev | hodd
  · rw [thoroughCellSegments_of_even hev hp, thoroughFactor_of_even hev, totalDuration_append,
      totalDuration_cellSearchSegments p xInit δ dir hδ hdir, totalDuration_cons,
      totalDuration_nil, add_zero, Segment.move_duration]
    rw [show xInit + dir * δ - xInit = dir * δ by ring, abs_mul, hdir, one_mul, abs_of_nonneg hδ]
    push_cast
    ring
  · rw [thoroughCellSegments_of_odd hodd, thoroughFactor_of_odd hodd]
    exact totalDuration_cellSearchSegments p xInit δ dir hδ hdir

/-- Segment list for a partition of `[xInit, xInit + dir * δ]` into cells of explicit widths
`widths : List ℝ` (used by both Algorithm 2 `DiscreteThoroughSearch` and Algorithm 6
`CompliantThoroughSearch`). -/
noncomputable def partitionedThoroughSegments (p : ℕ) (hp : 0 < p) (dir : ℝ) :
    ℝ → List ℝ → List (Segment p)
  | _, [] => []
  | cur, w :: rest =>
    thoroughCellSegments p hp cur w dir ++
      partitionedThoroughSegments p hp dir (cur + dir * w) rest

/-- Empty-list simplification for `partitionedThoroughSegments`. -/
@[simp]
lemma partitionedThoroughSegments_nil (p : ℕ) (hp : 0 < p) (dir xInit : ℝ) :
    partitionedThoroughSegments p hp dir xInit [] = [] := by
  rfl

/-- Cons simplification for `partitionedThoroughSegments`. -/
@[simp]
lemma partitionedThoroughSegments_cons (p : ℕ) (hp : 0 < p) (dir xInit w : ℝ) (rest : List ℝ) :
    partitionedThoroughSegments p hp dir xInit (w :: rest) =
      thoroughCellSegments p hp xInit w dir ++
        partitionedThoroughSegments p hp dir (xInit + dir * w) rest := by
  rfl

/-- `partitionedThoroughSegments` forms a chain from `xInit` to `xInit + dir * widths.sum`. -/
lemma isChain_partitionedThoroughSegments (p : ℕ) (hp : 0 < p) (dir xInit : ℝ)
    (widths : List ℝ) :
    IsChain (partitionedThoroughSegments p hp dir xInit widths) xInit
      (xInit + dir * widths.sum) := by
  induction widths generalizing xInit with
  | nil => simp [partitionedThoroughSegments]
  | cons w rest ih =>
    simp only [partitionedThoroughSegments, List.sum_cons]
    refine (isChain_thoroughCellSegments p hp xInit w dir).append ?_
    have h := ih (xInit + dir * w)
    rwa [show xInit + dir * w + dir * rest.sum = xInit + dir * (w + rest.sum) by ring] at h

/-- Total duration of `partitionedThoroughSegments` is `thoroughFactor p * widths.sum`. -/
lemma totalDuration_partitionedThoroughSegments (p : ℕ) (hp : 0 < p) (dir xInit : ℝ)
    (widths : List ℝ) (hw : ∀ w ∈ widths, 0 ≤ w) (hdir : |dir| = 1) :
    totalDuration (partitionedThoroughSegments p hp dir xInit widths) =
      (thoroughFactor p : ℝ) * widths.sum := by
  induction widths generalizing xInit with
  | nil => simp [partitionedThoroughSegments]
  | cons w rest ih =>
    simp only [partitionedThoroughSegments, List.sum_cons, totalDuration_append]
    rw [totalDuration_thoroughCellSegments p hp xInit w dir (hw w (by simp)) hdir,
      ih (xInit + dir * w) (fun u hu ↦ hw u (List.mem_cons_of_mem w hu))]
    ring

/-- Cell width list for Algorithm 2 (`alg:discrete-thorough`: `DiscreteThoroughSearch`) splitting
length `δ ≥ 0` into `n` uniform cells of size `δ / n` (for `n ≥ 1`). -/
noncomputable def uniformCellWidths (δ : ℝ) (n : ℕ) : List ℝ :=
  List.replicate n (δ / (n : ℝ))

/-- Membership in `uniformCellWidths δ n`. -/
lemma mem_uniformCellWidths {δ : ℝ} {n : ℕ} {w : ℝ} :
    w ∈ uniformCellWidths δ n ↔ n ≠ 0 ∧ w = δ / (n : ℝ) := by
  unfold uniformCellWidths
  exact List.mem_replicate

/-- `uniformCellWidths δ n` is nonempty whenever `0 < n`. -/
lemma uniformCellWidths_ne_nil {δ : ℝ} {n : ℕ} (hn : 0 < n) :
    uniformCellWidths δ n ≠ [] := by
  unfold uniformCellWidths
  simp [hn.ne']

/-- Sum of `uniformCellWidths δ n` equals `δ` when `n ≥ 1`. -/
lemma sum_uniformCellWidths {δ : ℝ} {n : ℕ} (hn : 0 < n) :
    (uniformCellWidths δ n).sum = δ := by
  unfold uniformCellWidths
  rw [List.sum_replicate, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn']

/-- Segment list for Algorithm 2 (`alg:discrete-thorough`: `DiscreteThoroughSearch`) using
`n = max 1 ⌈δ / s⌉₊` uniform cells. -/
noncomputable def discreteThoroughSegments (p : ℕ) (hp : 0 < p) (xInit δ s dir : ℝ) :
    List (Segment p) :=
  let n := max 1 (Nat.ceil (δ / s))
  partitionedThoroughSegments p hp dir xInit (uniformCellWidths δ n)

/-- Unfolding identity for `discreteThoroughSegments`. -/
lemma discreteThoroughSegments_eq (p : ℕ) (hp : 0 < p) (xInit δ s dir : ℝ) :
    discreteThoroughSegments p hp xInit δ s dir =
      partitionedThoroughSegments p hp dir xInit
        (uniformCellWidths δ (max 1 (Nat.ceil (δ / s)))) := by
  rfl

/-- `discreteThoroughSegments` forms a chain from `xInit` to `xInit + dir * δ`. -/
lemma isChain_discreteThoroughSegments (p : ℕ) (hp : 0 < p) (xInit δ s dir : ℝ) :
    IsChain (discreteThoroughSegments p hp xInit δ s dir) xInit (xInit + dir * δ) := by
  unfold discreteThoroughSegments
  dsimp only
  have hn : 0 < max 1 (Nat.ceil (δ / s)) := by omega
  have h := isChain_partitionedThoroughSegments p hp dir xInit
    (uniformCellWidths δ (max 1 (Nat.ceil (δ / s))))
  rwa [sum_uniformCellWidths hn] at h

/-- Total duration of `discreteThoroughSegments` equals `thoroughFactor p * δ`. -/
lemma totalDuration_discreteThoroughSegments (p : ℕ) (hp : 0 < p) (xInit δ s dir : ℝ)
    (hδ : 0 ≤ δ) (hdir : |dir| = 1) :
    totalDuration (discreteThoroughSegments p hp xInit δ s dir) =
      (thoroughFactor p : ℝ) * δ := by
  unfold discreteThoroughSegments
  dsimp only
  set n := max 1 (Nat.ceil (δ / s))
  have hn : 0 < n := by omega
  have hw : ∀ w ∈ uniformCellWidths δ n, 0 ≤ w := by
    intro w hw
    rw [uniformCellWidths, List.mem_replicate] at hw
    rw [hw.2]
    exact div_nonneg hδ (Nat.cast_nonneg n)
  rw [totalDuration_partitionedThoroughSegments p hp dir xInit _ hw hdir,
    sum_uniformCellWidths hn]

/-! ### Exact Semantics of `cellSearchSegments` and `partitionedThoroughSegments` -/

/-- Every segment of `cellSearchSegments p xInit δ dir` stays within `[xInit, xInit + dir * δ]`. -/
lemma cellSearchSegments_mem_uIcc {p : ℕ} {xInit δ dir : ℝ} {s : Segment p}
    (hs : s ∈ cellSearchSegments p xInit δ dir) {u : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ s.duration) :
    s.eval u ∈ Set.uIcc xInit (xInit + dir * δ) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  rw [cellSearchSegments_getElem p xInit δ dir i hi] at hud ⊢
  split_ifs at hud ⊢
  · simpa only [Segment.move_startPos, Segment.move_endPos] using
      (Segment.move xInit (xInit + dir * δ) _).eval_mem_uIcc hu0 hud
  · have h := (Segment.move (xInit + dir * δ) xInit _).eval_mem_uIcc hu0 hud
    simpa only [Segment.move_startPos, Segment.move_endPos, Set.uIcc_comm] using h

/-- Every segment of `thoroughCellSegments p hp xInit δ dir` evaluates inside
`Set.uIcc xInit (xInit + dir * δ)`. -/
lemma thoroughCellSegments_mem_uIcc {p : ℕ} (hp : 0 < p) {xInit δ dir : ℝ} {s : Segment p}
    (hs : s ∈ thoroughCellSegments p hp xInit δ dir) {u : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ s.duration) :
    s.eval u ∈ Set.uIcc xInit (xInit + dir * δ) := by
  rcases Nat.even_or_odd p with hev | hodd
  · rw [thoroughCellSegments_of_even hev hp, List.mem_append] at hs
    rcases hs with h1 | h2
    · exact cellSearchSegments_mem_uIcc h1 hu0 hud
    · rw [List.mem_singleton] at h2
      subst h2
      simpa only [Segment.move_startPos, Segment.move_endPos] using
        (Segment.move xInit (xInit + dir * δ) _).eval_mem_uIcc hu0 hud
  · rw [thoroughCellSegments_of_odd hodd] at hs
    exact cellSearchSegments_mem_uIcc hs hu0 hud

/-- Every segment of `partitionedThoroughSegments p hp dir xInit widths` (with nonnegative widths
and `|dir| = 1`) evaluates inside `Set.uIcc xInit (xInit + dir * widths.sum)`. -/
lemma partitionedThoroughSegments_mem_uIcc {p : ℕ} (hp : 0 < p) {dir xInit : ℝ}
    (hdir : |dir| = 1) {widths : List ℝ} (hw : ∀ w ∈ widths, 0 ≤ w) {s : Segment p}
    (hs : s ∈ partitionedThoroughSegments p hp dir xInit widths) {u : ℝ} (hu0 : 0 ≤ u)
    (hud : u ≤ s.duration) :
    s.eval u ∈ Set.uIcc xInit (xInit + dir * widths.sum) := by
  induction widths generalizing xInit with
  | nil => simp [partitionedThoroughSegments] at hs
  | cons w rest ih =>
    simp only [partitionedThoroughSegments, List.mem_append, List.sum_cons] at hs ⊢
    have hw0 : 0 ≤ w := hw w (by simp)
    have hrest0 : 0 ≤ rest.sum := List.sum_nonneg fun z hz ↦ hw z (List.mem_cons_of_mem w hz)
    rcases hs with hc | hr
    · have hm := thoroughCellSegments_mem_uIcc hp hc hu0 hud
      rw [Set.mem_uIcc] at hm ⊢
      rcases abs_eq (by positivity) |>.mp hdir with h1 | h1
      · rw [h1] at hm ⊢; rcases hm with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> left <;> constructor <;> linarith
      · rw [h1] at hm ⊢; rcases hm with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> right <;> constructor <;> linarith
    · have hm := ih (fun z hz ↦ hw z (List.mem_cons_of_mem w hz)) hr
      rw [Set.mem_uIcc] at hm ⊢
      rcases abs_eq (by positivity) |>.mp hdir with h1 | h1
      · rw [h1] at hm ⊢; rcases hm with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> left <;> constructor <;> linarith
      · rw [h1] at hm ⊢; rcases hm with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> right <;> constructor <;> linarith

/-- For any mode `m : Fin p` and `x ∈ Set.uIcc xInit (xInit + dir * δ)`, `x` is visited by segment
`m.1` of `cellSearchSegments p xInit δ dir`. -/
lemma cellSearchSegments_visits_mode {p : ℕ} (xInit δ dir : ℝ) (m : Fin p) {x : ℝ}
    (hx : x ∈ Set.uIcc xInit (xInit + dir * δ)) :
    let L := cellSearchSegments p xInit δ dir
    have hm : m.1 < L.length := by rw [cellSearchSegments_length]; exact m.2
    L[m.1].mode = m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[m.1].duration ∧ L[m.1].eval u = x := by
  intro L hm
  have hget := cellSearchSegments_getElem p xInit δ dir m.1 hm
  dsimp only [L]
  rw [hget]
  split_ifs
  · refine ⟨by simp, ?_⟩
    exact (Segment.move xInit (xInit + dir * δ) m).exists_eval_eq_of_mem_uIcc
      (by simpa only [Segment.move_startPos, Segment.move_endPos] using hx)
  · refine ⟨by simp, ?_⟩
    have hx' : x ∈ Set.uIcc (xInit + dir * δ) xInit := by rwa [Set.uIcc_comm]
    exact (Segment.move (xInit + dir * δ) xInit m).exists_eval_eq_of_mem_uIcc
      (by simpa only [Segment.move_startPos, Segment.move_endPos] using hx')

/-- In `thoroughCellSegments`, every mode `m` visits every `x ∈ Set.uIcc xInit (xInit + dir * δ)`
at some segment index `idx < L.length`. -/
lemma thoroughCellSegments_visits_mode {p : ℕ} (hp : 0 < p) (xInit δ dir : ℝ) (m : Fin p) {x : ℝ}
    (hx : x ∈ Set.uIcc xInit (xInit + dir * δ)) :
    let L := thoroughCellSegments p hp xInit δ dir
    ∃ idx, ∃ (hidx : idx < L.length), L[idx].mode = m ∧
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[idx].duration ∧ L[idx].eval u = x := by
  intro L
  have hcm := cellSearchSegments_visits_mode xInit δ dir m hx
  dsimp only at hcm
  have hlen_c : m.1 < (cellSearchSegments p xInit δ dir).length := by
    rw [cellSearchSegments_length]; exact m.2
  rcases Nat.even_or_odd p with hev | hodd
  · have hL_eq : L = cellSearchSegments p xInit δ dir ++
        [Segment.move xInit (xInit + dir * δ) ⟨0, hp⟩] := thoroughCellSegments_of_even hev hp _ _ _
    have hlt : m.1 < L.length := by rw [hL_eq, List.length_append]; omega
    refine ⟨m.1, hlt, ?_⟩
    have hget : L[m.1] = (cellSearchSegments p xInit δ dir)[m.1] := by
      simp only [hL_eq]
      exact List.getElem_append_left hlen_c
    rw [hget]
    exact hcm
  · have hL_eq : L = cellSearchSegments p xInit δ dir := thoroughCellSegments_of_odd hodd _ _ _
    refine ⟨m.1, by rw [hL_eq]; exact hlen_c, ?_⟩
    simpa only [hL_eq] using hcm

/-- Cumulative elapsed time before segment `k` in `cellSearchSegments` is `k * δ`. -/
lemma totalDuration_take_cellSearchSegments {p : ℕ} (xInit δ dir : ℝ)
    (hδ : 0 ≤ δ) (hdir : |dir| = 1) {k : ℕ} (hk : k ≤ p) :
    totalDuration ((cellSearchSegments p xInit δ dir).take k) = (k : ℝ) * δ := by
  set L := cellSearchSegments p xInit δ dir
  have hlen : (L.take k).length = k := by simp [L, hk]
  have hmap : (L.take k).map Segment.duration = List.replicate k δ := by
    refine List.ext_getElem (by simp [L, hk]) fun j hj1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
    have hjL : j < L.length := by
      simp only [List.length_map, List.length_take, L, cellSearchSegments_length] at hj1 ⊢
      omega
    rw [cellSearchSegments_getElem p xInit δ dir j hjL]
    split_ifs <;> simp only [Segment.move_duration]
    · rw [show xInit + dir * δ - xInit = dir * δ by ring, abs_mul, hdir, one_mul, abs_of_nonneg hδ]
    · rw [show xInit - (xInit + dir * δ) = -(dir * δ) by ring, abs_neg, abs_mul, hdir, one_mul,
        abs_of_nonneg hδ]
  rw [totalDuration_eq_sum_map, hmap, List.sum_replicate, nsmul_eq_mul]

/-- Exact completion time of `cellSearchSegments` on `xInit + dir * d` (`0 ≤ d ≤ δ`) for even
`p ≥ 2`: every mode visits `xInit + dir * d` by elapsed time `p * δ - d`, and mode `p - 1`
visits it at exact elapsed time `p * δ - d`. -/
lemma cellSearchSegments_even_visit_time {p : ℕ} (hp : Even p) (hpos : 0 < p)
    (xInit δ dir : ℝ) (hδ : 0 ≤ δ) (hdir : |dir| = 1) {d : ℝ} (hd0 : 0 ≤ d) (hdδ : d ≤ δ) :
    ∀ m : Fin p,
      let L := cellSearchSegments p xInit δ dir
      have hm : m.1 < L.length := by rw [cellSearchSegments_length]; exact m.2
      L[m.1].mode = m ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[m.1].duration ∧
          totalDuration (L.take m.1) + u ≤ (p : ℝ) * δ - d ∧
          L[m.1].eval u = xInit + dir * d := by
  intro m L hm
  have hx : xInit + dir * d ∈ Set.uIcc xInit (xInit + dir * δ) := by
    rw [Set.mem_uIcc]
    rcases abs_eq (by positivity) |>.mp hdir with rfl | rfl
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have htake : totalDuration (L.take m.1) = (m.1 : ℝ) * δ :=
    totalDuration_take_cellSearchSegments xInit δ dir hδ hdir m.2.le
  have hget := cellSearchSegments_getElem p xInit δ dir m.1 hm
  dsimp only [L]
  rw [htake, hget]
  by_cases hlast : m.1 = p - 1
  · have hodd_m : ¬ Even m.1 := by
      obtain ⟨k, hk⟩ := hp
      intro ⟨j, hj⟩
      omega
    simp only [hodd_m, ↓reduceIte]
    refine ⟨by simp, δ - d, by linarith, ?_, ?_, ?_⟩
    · simp only [Segment.move_duration]
      rw [show xInit - (xInit + dir * δ) = -(dir * δ) by ring, abs_neg, abs_mul, hdir, one_mul,
        abs_of_nonneg hδ]
      linarith
    · have hm_cast : (m.1 : ℝ) = (p : ℝ) - 1 := by
        rw [hlast, Nat.cast_sub hpos, Nat.cast_one]
      rw [hm_cast]
      linarith
    · have hdir' : |-dir| = 1 := by rwa [abs_neg]
      have hmv := Segment.move_eval_of_dir (xInit + dir * δ) δ hδ (-dir) hdir' m
        (u := δ - d) (by linarith) (by linarith)
      have hdest : xInit + dir * δ + -dir * δ = xInit := by ring
      rw [hdest] at hmv
      rw [hmv]
      ring
  · have hcm := cellSearchSegments_visits_mode xInit δ dir m hx
    dsimp only at hcm
    rw [hget] at hcm
    obtain ⟨hmode, u, hu0, hud, hval⟩ := hcm
    refine ⟨hmode, u, hu0, hud, ?_, hval⟩
    have hdur : (if Even m.1 then Segment.move xInit (xInit + dir * δ) m
        else Segment.move (xInit + dir * δ) xInit m).duration = δ := by
      split_ifs <;> simp only [Segment.move_duration]
      · rw [show xInit + dir * δ - xInit = dir * δ by ring, abs_mul, hdir, one_mul,
          abs_of_nonneg hδ]
      · rw [show xInit - (xInit + dir * δ) = -(dir * δ) by ring, abs_neg, abs_mul, hdir, one_mul,
          abs_of_nonneg hδ]
    have hcast : (m.1 : ℝ) + 1 ≤ (p : ℝ) - 1 := by
      have : m.1 + 1 + 1 ≤ p := by omega
      have hR : ((m.1 + 1 + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      push_cast at hR
      linarith
    have hu_le_δ : u ≤ δ := hdur ▸ hud
    nlinarith

/-- Lower bound on visit time in mode `p - 1` during `cellSearchSegments` for even `p ≥ 2`:
mode `p - 1` appears ONLY at index `p - 1`, where `xInit + dir * d` is visited at exact elapsed
time `p * δ - d`. -/
lemma cellSearchSegments_even_last_mode_time {p : ℕ} (hp : Even p) (hpos : 0 < p)
    (xInit δ dir : ℝ) (hδ : 0 ≤ δ) (hdir : |dir| = 1) {idx : ℕ}
    (hidx : idx < (cellSearchSegments p xInit δ dir).length)
    (hmode : (cellSearchSegments p xInit δ dir)[idx].mode = ⟨p - 1, by omega⟩)
    {u d : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ (cellSearchSegments p xInit δ dir)[idx].duration)
    (hval : (cellSearchSegments p xInit δ dir)[idx].eval u = xInit + dir * d) :
    totalDuration ((cellSearchSegments p xInit δ dir).take idx) + u = (p : ℝ) * δ - d := by
  have hget := cellSearchSegments_getElem p xInit δ dir idx hidx
  have hidx_eq : idx = p - 1 := by
    rw [hget] at hmode
    split_ifs at hmode <;>
    · simp only [Segment.move_mode] at hmode
      exact congrArg Fin.val hmode
  subst hidx_eq
  rw [totalDuration_take_cellSearchSegments xInit δ dir hδ hdir (Nat.sub_le p 1)]
  rw [hget] at hval hud
  have hodd_last : ¬ Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp
    intro ⟨j, hj⟩
    omega
  simp only [hodd_last, ↓reduceIte] at hval hud
  have hdur : (Segment.move (xInit + dir * δ) xInit ⟨p - 1, by omega⟩).duration = δ := by
    simp only [Segment.move_duration]
    rw [show xInit - (xInit + dir * δ) = -(dir * δ) by ring, abs_neg, abs_mul, hdir, one_mul,
      abs_of_nonneg hδ]
  have hu_le_δ : u ≤ δ := by
    rw [Segment.move_duration] at hud
    rw [show xInit - (xInit + dir * δ) = -(dir * δ) by ring, abs_neg, abs_mul, hdir, one_mul,
      abs_of_nonneg hδ] at hud
    exact hud
  have hdir' : |-dir| = 1 := by rwa [abs_neg]
  have hmv := Segment.move_eval_of_dir (p := p) (xInit + dir * δ) δ hδ (-dir) hdir'
    ⟨p - 1, by omega⟩ hu0 hu_le_δ
  have hdest : xInit + dir * δ + -dir * δ = xInit := by ring
  rw [hdest] at hmv
  rw [hmv] at hval
  have hd_eq : d = δ - u := by
    have hmul : dir * d = dir * (δ - u) := by linarith
    have hdir_ne : dir ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hdir
      linarith
    exact mul_left_cancel₀ hdir_ne hmul
  have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hp_cast, hd_eq]
  ring

/-- Helper: `totalDuration (L.take idx) + u ≤ totalDuration L` for `idx < L.length` and
`u ≤ L[idx].duration`. -/
lemma totalDuration_take_add_le {p : ℕ} {L : List (Segment p)} {idx : ℕ} (hidx : idx < L.length)
    {u : ℝ} (hud : u ≤ L[idx].duration) :
    totalDuration (L.take idx) + u ≤ totalDuration L := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons s rest ih =>
    cases idx with
    | zero =>
      simp only [List.take_zero, totalDuration_nil, zero_add, List.getElem_cons_zero] at hud ⊢
      rw [totalDuration_cons]
      linarith [totalDuration_nonneg rest]
    | succ idx' =>
      simp only [List.take_succ_cons, totalDuration_cons, List.getElem_cons_succ] at hud ⊢
      have hidx' : idx' < rest.length := by simpa using hidx
      linarith [ih hidx' hud]

/-- Uniform approximation lemma for `partitionedThoroughSegments`: when every cell width `w`
satisfies `0 ≤ w ≤ sMax` and `widths ≠ []`, `partitionedThoroughSegments` approximates continuous
`ThoroughSearch` (speed `1 / p'`) within `sMax` in position and `p' * sMax` in exploration time
from both sides. -/
lemma partitionedThoroughSegments_approx {p : ℕ} (hp : 0 < p) (dir xInit : ℝ) (hdir : |dir| = 1)
    (widths : List ℝ) (hne : widths ≠ []) (hw0 : ∀ w ∈ widths, 0 ≤ w)
    {sMax : ℝ} (hws : ∀ w ∈ widths, w ≤ sMax) :
    let L := partitionedThoroughSegments p hp dir xInit widths
    let p' : ℝ := (thoroughFactor p : ℝ)
    (∀ idx (hidx : idx < L.length) (u : ℝ), 0 ≤ u → u ≤ L[idx].duration →
      |L[idx].eval u - (xInit + dir * ((totalDuration (L.take idx) + u) / p'))| ≤ sMax) ∧
    (∀ d : ℝ, 0 ≤ d → d ≤ widths.sum → ∀ m : Fin p,
      ∃ idx, ∃ (hidx : idx < L.length), L[idx].mode = m ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ L[idx].duration ∧
          totalDuration (L.take idx) + u ≤ p' * d + p' * sMax ∧
          L[idx].eval u = xInit + dir * d) ∧
    (∀ idx (hidx : idx < L.length) (u d : ℝ), 0 ≤ u → u ≤ L[idx].duration →
      L[idx].eval u = xInit + dir * d →
      p' * d ≤ totalDuration (L.take idx) + u + p' * sMax) := by
  have hp'_pos : (0 : ℝ) < (thoroughFactor p : ℝ) := by
    exact_mod_cast thoroughFactor_pos hp
  have hdir_sq : dir * dir = 1 := by
    rcases abs_eq (by positivity) |>.mp hdir with rfl | rfl <;> ring
  have hdir_ne : dir ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdir; linarith
  induction widths generalizing xInit with
  | nil => exact (hne rfl).elim
  | cons w rest ih =>
    have hw_nn : 0 ≤ w := hw0 w (by simp)
    have hw_le : w ≤ sMax := hws w (by simp)
    set C := thoroughCellSegments p hp xInit w dir
    set R := partitionedThoroughSegments p hp dir (xInit + dir * w) rest
    have hC_dur : totalDuration C = (thoroughFactor p : ℝ) * w :=
      totalDuration_thoroughCellSegments p hp xInit w dir hw_nn hdir
    have hL_eq : partitionedThoroughSegments p hp dir xInit (w :: rest) = C ++ R :=
      partitionedThoroughSegments_cons p hp dir xInit w rest
    -- Helper: any point `y ∈ Set.uIcc xInit (xInit + dir * w)` has `dir * (y - xInit) ∈ [0, w]`.
    have huIcc_coord : ∀ y, y ∈ Set.uIcc xInit (xInit + dir * w) →
        0 ≤ dir * (y - xInit) ∧ dir * (y - xInit) ≤ w := by
      intro y hy
      rw [Set.mem_uIcc] at hy
      rcases abs_eq (by positivity) |>.mp hdir with rfl | rfl
      · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    cases rest with
    | nil =>
      have hR_nil : R = [] := partitionedThoroughSegments_nil p hp dir (xInit + dir * w)
      have hL_C : partitionedThoroughSegments p hp dir xInit [w] = C := by
        simp [hL_eq, hR_nil]
      dsimp only
      rw [hL_C]
      refine ⟨?_, ?_, ?_⟩
      · intro idx hidx u hu0 hud
        have hmem : C[idx].eval u ∈ Set.uIcc xInit (xInit + dir * w) :=
          thoroughCellSegments_mem_uIcc hp (List.getElem_mem hidx) hu0 hud
        have hy := huIcc_coord _ hmem
        have hel0 : 0 ≤ totalDuration (C.take idx) + u :=
          add_nonneg (totalDuration_nonneg _) hu0
        have hel1 : totalDuration (C.take idx) + u ≤ (thoroughFactor p : ℝ) * w :=
          hC_dur ▸ totalDuration_take_add_le hidx hud
        have hq0 : 0 ≤ (totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ) :=
          div_nonneg hel0 hp'_pos.le
        have hq1 : (totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ) ≤ w :=
          (div_le_iff₀ hp'_pos).mpr (by linarith)
        have hdiff :
            C[idx].eval u -
              (xInit + dir * ((totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ))) =
              dir * (dir * (C[idx].eval u - xInit) -
                (totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ)) := by
          linear_combination -(C[idx].eval u - xInit) * hdir_sq
        rw [hdiff, abs_mul, hdir, one_mul, abs_le]
        constructor <;> linarith
      · intro d hd0 hdsum m
        simp only [List.sum_cons, List.sum_nil, add_zero] at hdsum
        have hx : xInit + dir * d ∈ Set.uIcc xInit (xInit + dir * w) := by
          rw [Set.mem_uIcc]
          rcases abs_eq (by positivity) |>.mp hdir with rfl | rfl
          · left; constructor <;> linarith
          · right; constructor <;> linarith
        obtain ⟨idx, hidx, hmode, u, hu0, hud, hval⟩ :=
          thoroughCellSegments_visits_mode hp xInit w dir m hx
        refine ⟨idx, hidx, hmode, u, hu0, hud, ?_, hval⟩
        have hle := totalDuration_take_add_le hidx hud
        rw [hC_dur] at hle
        nlinarith
      · intro idx hidx u d hu0 hud hval
        have hmem : C[idx].eval u ∈ Set.uIcc xInit (xInit + dir * w) :=
          thoroughCellSegments_mem_uIcc hp (List.getElem_mem hidx) hu0 hud
        have hy := huIcc_coord _ hmem
        rw [hval] at hy
        have hd_eq : dir * (xInit + dir * d - xInit) = d := by
          linear_combination d * hdir_sq
        rw [hd_eq] at hy
        have hel0 : 0 ≤ totalDuration (C.take idx) + u :=
          add_nonneg (totalDuration_nonneg _) hu0
        nlinarith
    | cons w₂ rest₂ =>
      have hrest_ne : w₂ :: rest₂ ≠ [] := by simp
      obtain ⟨ih1, ih2, ih3⟩ := ih (xInit + dir * w) hrest_ne
        (fun x hx ↦ hw0 x (List.mem_cons_of_mem w hx))
        (fun x hx ↦ hws x (List.mem_cons_of_mem w hx))
      dsimp only at ih1 ih2 ih3 ⊢
      rw [hL_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro idx hidx u hu0 hud
        by_cases hlt : idx < C.length
        · have hget : (C ++ R)[idx] = C[idx] := List.getElem_append_left hlt
          have htake : (C ++ R).take idx = C.take idx := List.take_append_of_le_length hlt.le
          rw [hget] at hud ⊢
          rw [htake]
          have hmem : C[idx].eval u ∈ Set.uIcc xInit (xInit + dir * w) :=
            thoroughCellSegments_mem_uIcc hp (List.getElem_mem hlt) hu0 hud
          have hy := huIcc_coord _ hmem
          have hel0 : 0 ≤ totalDuration (C.take idx) + u :=
            add_nonneg (totalDuration_nonneg _) hu0
          have hel1 : totalDuration (C.take idx) + u ≤ (thoroughFactor p : ℝ) * w :=
            hC_dur ▸ totalDuration_take_add_le hlt hud
          have hq0 : 0 ≤ (totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ) :=
            div_nonneg hel0 hp'_pos.le
          have hq1 : (totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ) ≤ w :=
            (div_le_iff₀ hp'_pos).mpr (by linarith)
          have hdiff :
              C[idx].eval u -
                (xInit + dir * ((totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ))) =
                dir * (dir * (C[idx].eval u - xInit) -
                  (totalDuration (C.take idx) + u) / (thoroughFactor p : ℝ)) := by
            linear_combination -(C[idx].eval u - xInit) * hdir_sq
          rw [hdiff, abs_mul, hdir, one_mul, abs_le]
          constructor <;> linarith
        · have hge : C.length ≤ idx := not_lt.mp hlt
          have hidx' : idx - C.length < R.length := by
            rw [List.length_append] at hidx; omega
          have hget : (C ++ R)[idx] = R[idx - C.length] := List.getElem_append_right hge
          have htake : (C ++ R).take idx = C ++ R.take (idx - C.length) := by
            rw [List.take_append, List.take_of_length_le hge]
          rw [hget] at hud ⊢
          rw [htake, totalDuration_append, hC_dur]
          have hshift :
              xInit + dir * (((thoroughFactor p : ℝ) * w +
                  totalDuration (R.take (idx - C.length)) + u) / (thoroughFactor p : ℝ)) =
                (xInit + dir * w) + dir * ((totalDuration (R.take (idx - C.length)) + u) /
                  (thoroughFactor p : ℝ)) := by
            have hp'ne : (thoroughFactor p : ℝ) ≠ 0 := hp'_pos.ne'
            field_simp [hp'ne]
            ring
          rw [hshift]
          exact ih1 (idx - C.length) hidx' u hu0 hud
      · intro d hd0 hdsum m
        simp only [List.sum_cons] at hdsum
        by_cases hdw : d ≤ w
        · have hx : xInit + dir * d ∈ Set.uIcc xInit (xInit + dir * w) := by
            rw [Set.mem_uIcc]
            rcases abs_eq (by positivity) |>.mp hdir with rfl | rfl
            · left; constructor <;> linarith
            · right; constructor <;> linarith
          obtain ⟨idx, hidx, hmode, u, hu0, hud, hval⟩ :=
            thoroughCellSegments_visits_mode hp xInit w dir m hx
          have hlt : idx < (C ++ R).length := by
            rw [List.length_append]
            exact Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)
          have hget : (C ++ R)[idx] = C[idx] := List.getElem_append_left hidx
          have htake : (C ++ R).take idx = C.take idx := List.take_append_of_le_length hidx.le
          refine ⟨idx, hlt, hget ▸ hmode, u, hu0, hget ▸ hud, ?_, hget ▸ hval⟩
          rw [htake]
          have hle := totalDuration_take_add_le hidx hud
          rw [hC_dur] at hle
          nlinarith
        · have hwd : 0 ≤ d - w := by linarith
          have hd_rest : d - w ≤ (w₂ :: rest₂).sum := by
            simp only [List.sum_cons]
            linarith
          obtain ⟨idx', hidx', hmode, u, hu0, hud, htime, hval⟩ := ih2 (d - w) hwd hd_rest m
          have hlt : C.length + idx' < (C ++ R).length := by
            rw [List.length_append]
            exact Nat.add_lt_add_left hidx' C.length
          have hget : (C ++ R)[C.length + idx'] = R[idx'] := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have htake : (C ++ R).take (C.length + idx') = C ++ R.take idx' := by
            rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
            simp
          refine ⟨C.length + idx', hlt, hget ▸ hmode, u, hu0, hget ▸ hud, ?_, ?_⟩
          · rw [htake, totalDuration_append, hC_dur]
            linarith
          · rw [hget, hval]
            ring
      · intro idx hidx u d hu0 hud hval
        by_cases hlt : idx < C.length
        · have hget : (C ++ R)[idx] = C[idx] := List.getElem_append_left hlt
          have htake : (C ++ R).take idx = C.take idx := List.take_append_of_le_length hlt.le
          rw [hget] at hud hval
          rw [htake]
          have hmem : C[idx].eval u ∈ Set.uIcc xInit (xInit + dir * w) :=
            thoroughCellSegments_mem_uIcc hp (List.getElem_mem hlt) hu0 hud
          have hy := huIcc_coord _ hmem
          rw [hval] at hy
          have hd_eq : dir * (xInit + dir * d - xInit) = d := by
            linear_combination d * hdir_sq
          rw [hd_eq] at hy
          have hel0 : 0 ≤ totalDuration (C.take idx) + u :=
            add_nonneg (totalDuration_nonneg _) hu0
          nlinarith
        · have hge : C.length ≤ idx := not_lt.mp hlt
          have hidx' : idx - C.length < R.length := by
            rw [List.length_append] at hidx; omega
          have hget : (C ++ R)[idx] = R[idx - C.length] := List.getElem_append_right hge
          have htake : (C ++ R).take idx = C ++ R.take (idx - C.length) := by
            rw [List.take_append, List.take_of_length_le hge]
          rw [hget] at hud hval
          rw [htake, totalDuration_append, hC_dur]
          have hval' : R[idx - C.length].eval u = (xInit + dir * w) + dir * (d - w) := by
            rw [hval]; ring
          have hih := ih3 (idx - C.length) hidx' u (d - w) hu0 hud hval'
          linarith

/-! ### Unified Optimal Algorithm Family (Algorithms 4 and 5) -/

/-- Position of `cellSearchSegments p xInit δ dir` at offset `u ∈ [0, p * δ]`, used to define
the exact continuous position of Phase 2 in Algorithm 5 (`evenAlg`). -/
noncomputable def cellSearchPos (p : ℕ) (xInit δ dir u : ℝ) : ℝ :=
  if δ ≤ 0 then xInit
  else
    let k := min (p - 1) (Nat.floor (u / δ))
    let rem := u - (k : ℝ) * δ
    if Even k then xInit + dir * rem else xInit + dir * (δ - rem)

/-- `cellSearchPos` matches the segment evaluation of `cellSearchSegments p xInit δ dir` on
every segment `idx < p` and offset `u ∈ [0, δ]`. -/
lemma cellSearchPos_eq_getElem {p : ℕ} (xInit δ dir : ℝ)
    (hδ : 0 < δ) (hdir : |dir| = 1) {idx : ℕ} (hidx : idx < p) {u : ℝ}
    (hu0 : 0 ≤ u) (huδ : u ≤ δ) :
    cellSearchPos p xInit δ dir ((idx : ℝ) * δ + u) =
      ((cellSearchSegments p xInit δ dir)[idx]'(by simpa using hidx)).eval u := by
  have hget := cellSearchSegments_getElem p xInit δ dir idx (by simpa using hidx)
  rw [hget]
  unfold cellSearchPos
  simp only [not_le.mpr hδ, ↓reduceIte]
  have hdiv : ((idx : ℝ) * δ + u) / δ = (idx : ℝ) + u / δ := by
    field_simp [hδ.ne']
  have hfloor : Nat.floor (((idx : ℝ) * δ + u) / δ) =
      if u < δ then idx else idx + 1 := by
    rw [hdiv]
    split_ifs with hlt
    · rw [Nat.floor_eq_iff (by positivity)]
      have hq0 : 0 ≤ u / δ := div_nonneg hu0 hδ.le
      have hq1 : u / δ < 1 := (div_lt_one hδ).mpr hlt
      constructor <;> linarith
    · have hu_eq : u = δ := le_antisymm huδ (not_lt.mp hlt)
      rw [hu_eq, div_self hδ.ne']
      rw [Nat.floor_eq_iff (by positivity)]
      push_cast
      constructor <;> linarith
  by_cases hlt : u < δ
  · rw [hfloor]
    simp only [hlt, ↓reduceIte, min_eq_right (by omega : idx ≤ p - 1)]
    have hrem : (idx : ℝ) * δ + u - (idx : ℝ) * δ = u := by ring
    rw [hrem]
    split_ifs
    · exact (Segment.move_eval_of_dir xInit δ hδ.le dir hdir ⟨idx, hidx⟩ hu0 huδ).symm
    · have hdir' : |-dir| = 1 := by rwa [abs_neg]
      have hmv := Segment.move_eval_of_dir (xInit + dir * δ) δ hδ.le (-dir) hdir' ⟨idx, hidx⟩
        hu0 huδ
      have hdest : xInit + dir * δ + -dir * δ = xInit := by ring
      rw [hdest] at hmv
      rw [hmv]
      ring
  · have hu_eq : u = δ := le_antisymm huδ (not_lt.mp hlt)
    rw [hfloor, hu_eq]
    simp only [lt_self_iff_false, ↓reduceIte]
    by_cases hlast : idx = p - 1
    · rw [min_eq_left (by omega : p - 1 ≤ idx + 1)]
      have hrem : (idx : ℝ) * δ + δ - ((p - 1 : ℕ) : ℝ) * δ = δ := by
        rw [← hlast]; ring
      rw [hrem, ← hlast]
      split_ifs
      · exact (Segment.move_eval_of_dir xInit δ hδ.le dir hdir ⟨idx, hidx⟩ hδ.le le_rfl).symm
      · have hdir' : |-dir| = 1 := by rwa [abs_neg]
        have hmv := Segment.move_eval_of_dir (xInit + dir * δ) δ hδ.le (-dir) hdir' ⟨idx, hidx⟩
          hδ.le le_rfl
        have hdest : xInit + dir * δ + -dir * δ = xInit := by ring
        rw [hdest] at hmv
        rw [hmv]
        ring
    · rw [min_eq_right (by omega : idx + 1 ≤ p - 1)]
      have hrem : (idx : ℝ) * δ + δ - ((idx + 1 : ℕ) : ℝ) * δ = 0 := by
        push_cast; ring
      rw [hrem]
      by_cases heven : Even idx
      · have hnot_even : ¬ Even (idx + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr heven
        simp only [hnot_even, heven, ↓reduceIte, sub_zero]
        exact (Segment.move_eval_of_dir xInit δ hδ.le dir hdir ⟨idx, hidx⟩ hδ.le le_rfl).symm
      · have heven_succ : Even (idx + 1) := by
          rw [Nat.even_add_one]
          exact heven
        simp only [heven_succ, heven, ↓reduceIte, mul_zero, add_zero]
        have hdir' : |-dir| = 1 := by rwa [abs_neg]
        have hmv := Segment.move_eval_of_dir (xInit + dir * δ) δ hδ.le (-dir) hdir' ⟨idx, hidx⟩
          hδ.le le_rfl
        have hdest : xInit + dir * δ + -dir * δ = xInit := by ring
        rw [hdest] at hmv
        rw [hmv]

end Papers.arxiv_2502_07000
