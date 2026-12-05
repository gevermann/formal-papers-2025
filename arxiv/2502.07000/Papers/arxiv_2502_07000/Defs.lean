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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multimodal Search on a Line: Core Model and Building-Block Procedures

Core definitions for the multimodal linear search problem introduced in
Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce (`arXiv:2502.07000`, Sections 1.1, 2.1, and 3.1).

## Main definitions

- `thoroughFactor`: the effective slow-down factor `p'` (`p` for odd `p`, `p + 1` for even `p`).
- `Segment`: a single constant-mode linear motion segment with speed at most `1`.
- `IsChain`, `totalDuration`, `totalLength`: continuity and cost of finite segment lists.
- `DiscreteSearch`: a non-Zeno piecewise-linear multimodal search trajectory executing finitely
  many segments (and hence finitely many mode/direction switches) in every bounded time interval.
- `SearchAlgorithm`: a general (possibly infinitesimal, e.g., `ThoroughSearch`-based) multimodal
  search algorithm defined as a limit of `DiscreteSearch` trajectories (Section 3.1).
- `explorationTime`, `pointCR`, `competitiveRatio`: `ℝ≥0∞`-valued exploration time and competitive
  ratio avoiding real-`sSup`/`sInf` junk values.

## Main results

- `DiscreteSearch.ofRounds`: builds a `DiscreteSearch` from an infinite sequence of origin-to-origin
  rounds.
- `DiscreteSearch.toSearchAlgorithm`: every discrete search is a valid `SearchAlgorithm`.
- `SearchAlgorithm.reflect_competitiveRatio`: reflection symmetry preserves the competitive ratio.
-/

public section

namespace Papers.arxiv_2502_07000

open scoped ENNReal

/-- The effective slow-down factor `p'` of `ThoroughSearch` (Algorithm 3) and
`CompliantThoroughSearch` (Algorithm 6): `p` when `p` is odd and `p + 1` when `p` is even. -/
def thoroughFactor (p : ℕ) : ℕ :=
  if Odd p then p else p + 1

/-- For odd `p`, `thoroughFactor p = p`. -/
@[simp]
lemma thoroughFactor_of_odd {p : ℕ} (hp : Odd p) : thoroughFactor p = p := by
  unfold thoroughFactor
  simp [hp]

/-- For even `p`, `thoroughFactor p = p + 1`. -/
@[simp]
lemma thoroughFactor_of_even {p : ℕ} (hp : Even p) : thoroughFactor p = p + 1 := by
  unfold thoroughFactor
  simp [Nat.not_odd_iff_even.mpr hp]

/-- For `p ≥ 1`, `thoroughFactor p` is positive. -/
lemma thoroughFactor_pos {p : ℕ} (hp : 0 < p) : 0 < thoroughFactor p := by
  unfold thoroughFactor
  split_ifs <;> omega

/-- For `p ≥ 2`, `thoroughFactor p ≥ 3`. -/
lemma three_le_thoroughFactor {p : ℕ} (hp : 2 ≤ p) : 3 ≤ thoroughFactor p := by
  unfold thoroughFactor
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    omega
  · omega

/-- A single linear motion segment of a searcher with `p` search modes moving from `startPos` to
`endPos` during `duration` units of time in `mode` at speed at most `1`. -/
@[ext]
structure Segment (p : ℕ) where
  /-- Position at the start of the segment. -/
  startPos : ℝ
  /-- Position at the end of the segment. -/
  endPos : ℝ
  /-- Elapsed time for the segment. -/
  duration : ℝ
  /-- Active search mode during the segment. -/
  mode : Fin p
  /-- Maximum speed `1` constraint: distance traveled is at most `duration`. -/
  speed_le : |endPos - startPos| ≤ duration

namespace Segment

variable {p : ℕ}

/-- Every segment has nonnegative duration. -/
lemma duration_nonneg (s : Segment p) : 0 ≤ s.duration :=
  le_trans (abs_nonneg _) s.speed_le

/-- Linear interpolation of position along `s` at elapsed offset `u ∈ [0, s.duration]`. -/
noncomputable def eval (s : Segment p) (u : ℝ) : ℝ :=
  if s.duration = 0 then s.startPos
  else s.startPos + (u / s.duration) * (s.endPos - s.startPos)

/-- Position at offset `0` is `s.startPos`. -/
@[simp]
lemma eval_zero (s : Segment p) : s.eval 0 = s.startPos := by
  unfold eval
  split_ifs <;> simp

/-- Position at offset `s.duration` is `s.endPos`. -/
@[simp]
lemma eval_duration (s : Segment p) : s.eval s.duration = s.endPos := by
  unfold eval
  split_ifs with h
  · have habs : |s.endPos - s.startPos| ≤ 0 := h ▸ s.speed_le
    have hzero : s.endPos - s.startPos = 0 := abs_nonpos_iff.mp habs
    linarith
  · field_simp [h]
    ring

/-- `s.eval` is 1-Lipschitz on `ℝ`. -/
lemma abs_eval_sub_eval_le (s : Segment p) (u₁ u₂ : ℝ) :
    |s.eval u₁ - s.eval u₂| ≤ |u₁ - u₂| := by
  unfold eval
  split_ifs with h
  · simp
  · have hd : 0 < s.duration := lt_of_le_of_ne s.duration_nonneg (Ne.symm h)
    have hEq :
        s.startPos + (u₁ / s.duration) * (s.endPos - s.startPos) -
          (s.startPos + (u₂ / s.duration) * (s.endPos - s.startPos)) =
        (u₁ - u₂) * ((s.endPos - s.startPos) / s.duration) := by
      ring
    rw [hEq, abs_mul, abs_div, abs_of_pos hd]
    have hratio : |s.endPos - s.startPos| / s.duration ≤ 1 :=
      (div_le_one hd).mpr s.speed_le
    calc
      |u₁ - u₂| * (|s.endPos - s.startPos| / s.duration) ≤ |u₁ - u₂| * 1 :=
        mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ = |u₁ - u₂| := mul_one _

/-- For `u ∈ [0, s.duration]`, `s.eval u` lies in `Set.uIcc s.startPos s.endPos`. -/
lemma eval_mem_uIcc (s : Segment p) {u : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ s.duration) :
    s.eval u ∈ Set.uIcc s.startPos s.endPos := by
  unfold eval
  split_ifs with h
  · exact Set.left_mem_uIcc
  · have hd : 0 < s.duration := lt_of_le_of_ne s.duration_nonneg (Ne.symm h)
    set θ : ℝ := u / s.duration
    have hθ0 : 0 ≤ θ := div_nonneg hu0 hd.le
    have hθ1 : θ ≤ 1 := (div_le_one hd).mpr hud
    have hval : s.startPos + θ * (s.endPos - s.startPos) =
        (1 - θ) * s.startPos + θ * s.endPos := by ring
    rw [hval, Set.mem_uIcc]
    rcases le_total s.startPos s.endPos with hle | hle
    · left
      constructor <;> nlinarith
    · right
      constructor <;> nlinarith

/-- Any point in `Set.uIcc s.startPos s.endPos` is attained by `s.eval` on `[0, s.duration]`. -/
lemma exists_eval_eq_of_mem_uIcc (s : Segment p) {x : ℝ}
    (hx : x ∈ Set.uIcc s.startPos s.endPos) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ s.duration ∧ s.eval u = x := by
  by_cases hEq : s.endPos = s.startPos
  · refine ⟨0, le_rfl, s.duration_nonneg, ?_⟩
    rw [eval_zero]
    rw [hEq, Set.uIcc_self, Set.mem_singleton_iff] at hx
    exact hx.symm
  · have hd : 0 < s.duration :=
      lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hEq)) s.speed_le
    set u : ℝ := ((x - s.startPos) / (s.endPos - s.startPos)) * s.duration
    have hθ : 0 ≤ (x - s.startPos) / (s.endPos - s.startPos) ∧
        (x - s.startPos) / (s.endPos - s.startPos) ≤ 1 := by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpos : 0 < s.endPos - s.startPos :=
          lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hEq).symm
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · have hneg : s.endPos - s.startPos < 0 :=
          lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hEq)
        refine ⟨div_nonneg_of_nonpos (by linarith) hneg.le, ?_⟩
        rw [div_le_iff_of_neg hneg]
        linarith
    refine ⟨u, mul_nonneg hθ.1 hd.le, ?_, ?_⟩
    · calc
        u ≤ 1 * s.duration := mul_le_mul_of_nonneg_right hθ.2 hd.le
        _ = s.duration := one_mul _
    · unfold eval
      simp only [hd.ne', ↓reduceIte]
      have hne : s.endPos - s.startPos ≠ 0 := sub_ne_zero.mpr hEq
      dsimp only [u]
      field_simp [hd.ne', hne]
      ring

/-- Subsegment of `s` restricted to elapsed times `[u, v]` with `u ≤ v`. -/
noncomputable def subseg (s : Segment p) (u v : ℝ) (huv : u ≤ v) : Segment p where
  startPos := s.eval u
  endPos := s.eval v
  duration := v - u
  mode := s.mode
  speed_le := by
    calc
      |s.eval v - s.eval u| ≤ |v - u| := s.abs_eval_sub_eval_le v u
      _ = v - u := abs_of_nonneg (sub_nonneg.mpr huv)

/-- Starting position of `s.subseg u v`. -/
@[simp]
lemma subseg_startPos (s : Segment p) (u v : ℝ) (huv : u ≤ v) :
    (s.subseg u v huv).startPos = s.eval u := by
  unfold subseg
  rfl

/-- Ending position of `s.subseg u v`. -/
@[simp]
lemma subseg_endPos (s : Segment p) (u v : ℝ) (huv : u ≤ v) :
    (s.subseg u v huv).endPos = s.eval v := by
  unfold subseg
  rfl

/-- Duration of `s.subseg u v`. -/
@[simp]
lemma subseg_duration (s : Segment p) (u v : ℝ) (huv : u ≤ v) :
    (s.subseg u v huv).duration = v - u := by
  unfold subseg
  rfl

/-- Mode of `s.subseg u v`. -/
@[simp]
lemma subseg_mode (s : Segment p) (u v : ℝ) (huv : u ≤ v) :
    (s.subseg u v huv).mode = s.mode := by
  unfold subseg
  rfl

/-- For `u ≤ t ≤ v`, `s.eval t` lies in `Set.uIcc (s.eval u) (s.eval v)`. -/
lemma eval_mem_uIcc_of_between (s : Segment p) {u t v : ℝ} (hut : u ≤ t) (htv : t ≤ v) :
    s.eval t ∈ Set.uIcc (s.eval u) (s.eval v) := by
  unfold eval
  split_ifs with h
  · exact Set.left_mem_uIcc
  · have hd : 0 < s.duration := lt_of_le_of_ne s.duration_nonneg (Ne.symm h)
    rw [Set.mem_uIcc]
    rcases le_total s.startPos s.endPos with hle | hle
    · left
      have hslope : 0 ≤ (s.endPos - s.startPos) / s.duration :=
        div_nonneg (sub_nonneg.mpr hle) hd.le
      constructor
      · have h1 : 0 ≤ (t - u) * ((s.endPos - s.startPos) / s.duration) :=
          mul_nonneg (by linarith) hslope
        have hEq :
            s.startPos + t / s.duration * (s.endPos - s.startPos) -
              (s.startPos + u / s.duration * (s.endPos - s.startPos)) =
            (t - u) * ((s.endPos - s.startPos) / s.duration) := by ring
        linarith
      · have h1 : 0 ≤ (v - t) * ((s.endPos - s.startPos) / s.duration) :=
          mul_nonneg (by linarith) hslope
        have hEq :
            s.startPos + v / s.duration * (s.endPos - s.startPos) -
              (s.startPos + t / s.duration * (s.endPos - s.startPos)) =
            (v - t) * ((s.endPos - s.startPos) / s.duration) := by ring
        linarith
    · right
      have hslope : (s.endPos - s.startPos) / s.duration ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hd.le
      constructor
      · have h1 : (v - t) * ((s.endPos - s.startPos) / s.duration) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hslope
        have hEq :
            s.startPos + v / s.duration * (s.endPos - s.startPos) -
              (s.startPos + t / s.duration * (s.endPos - s.startPos)) =
            (v - t) * ((s.endPos - s.startPos) / s.duration) := by ring
        linarith
      · have h1 : (t - u) * ((s.endPos - s.startPos) / s.duration) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hslope
        have hEq :
            s.startPos + t / s.duration * (s.endPos - s.startPos) -
              (s.startPos + u / s.duration * (s.endPos - s.startPos)) =
            (t - u) * ((s.endPos - s.startPos) / s.duration) := by ring
        linarith

/-- Reflection of a segment across the origin (`x ↦ -x`). -/
def reflect (s : Segment p) : Segment p where
  startPos := -s.startPos
  endPos := -s.endPos
  duration := s.duration
  mode := s.mode
  speed_le := by
    have hEq : |-s.endPos - -s.startPos| = |s.endPos - s.startPos| := by
      rw [show -s.endPos - -s.startPos = -(s.endPos - s.startPos) by ring, abs_neg]
    rw [hEq]
    exact s.speed_le

/-- Reflection negates segment evaluation. -/
@[simp]
lemma reflect_eval (s : Segment p) (u : ℝ) : s.reflect.eval u = -s.eval u := by
  unfold reflect eval
  dsimp only
  split_ifs <;> ring

/-- Direct unit-speed move segment from `a` to `b` in mode `m`. -/
noncomputable def move (a b : ℝ) (m : Fin p) : Segment p where
  startPos := a
  endPos := b
  duration := |b - a|
  mode := m
  speed_le := le_rfl

/-- Starting position of `Segment.move`. -/
@[simp]
lemma move_startPos (a b : ℝ) (m : Fin p) : (Segment.move a b m).startPos = a := by
  unfold move; rfl

/-- Ending position of `Segment.move`. -/
@[simp]
lemma move_endPos (a b : ℝ) (m : Fin p) : (Segment.move a b m).endPos = b := by
  unfold move; rfl

/-- Duration of `Segment.move`. -/
@[simp]
lemma move_duration (a b : ℝ) (m : Fin p) : (Segment.move a b m).duration = |b - a| := by
  unfold move; rfl

/-- Mode of `Segment.move`. -/
@[simp]
lemma move_mode (a b : ℝ) (m : Fin p) : (Segment.move a b m).mode = m := by
  unfold move; rfl

/-- Evaluation of `Segment.move` moving in unit direction `dir` (`|dir| = 1`) for distance `δ ≥ 0`
at offset `u ∈ [0, δ]`. -/
lemma move_eval_of_dir (a δ : ℝ) (hδ : 0 ≤ δ) (dir : ℝ) (hdir : |dir| = 1) (m : Fin p)
    {u : ℝ} (hu0 : 0 ≤ u) (huδ : u ≤ δ) :
    (Segment.move a (a + dir * δ) m).eval u = a + dir * u := by
  have habs : |a + dir * δ - a| = δ := by
    rw [show a + dir * δ - a = dir * δ by ring, abs_mul, hdir, one_mul, abs_of_nonneg hδ]
  simp only [move, eval, habs]
  split_ifs with h
  · have hu : u = 0 := by linarith
    rw [hu]
    ring
  · field_simp [h]
    ring

end Segment

/-! ### Segment Chains and Durations -/

section SegmentLists

variable {p : ℕ}

/-- A finite list of segments forms a continuous chain from `u` to `v`. -/
def IsChain : List (Segment p) → ℝ → ℝ → Prop
  | [], u, v => u = v
  | s :: rest, u, v => s.startPos = u ∧ IsChain rest s.endPos v

/-- The empty list is a chain from `u` to `v` iff `u = v`. -/
@[simp]
lemma isChain_nil (u v : ℝ) : IsChain ([] : List (Segment p)) u v ↔ u = v := Iff.rfl

/-- Cons characterization of `IsChain`. -/
lemma isChain_cons (s : Segment p) (rest : List (Segment p)) (u v : ℝ) :
    IsChain (s :: rest) u v ↔ s.startPos = u ∧ IsChain rest s.endPos v := Iff.rfl

/-- Singleton chain characterization. -/
lemma isChain_singleton (s : Segment p) (u v : ℝ) :
    IsChain [s] u v ↔ s.startPos = u ∧ s.endPos = v := Iff.rfl

/-- Concatenation of two chains is a chain. -/
lemma IsChain.append {L₁ L₂ : List (Segment p)} {u v w : ℝ}
    (h₁ : IsChain L₁ u v) (h₂ : IsChain L₂ v w) :
    IsChain (L₁ ++ L₂) u w := by
  induction L₁ generalizing u with
  | nil =>
    simp only [IsChain] at h₁
    subst h₁
    simpa using h₂
  | cons s rest ih =>
    exact ⟨h₁.1, ih h₁.2⟩

/-- Head `startPos` of a nonempty chain equals its left endpoint. -/
lemma IsChain.head_startPos {L : List (Segment p)} {u v : ℝ}
    (h : IsChain L u v) (hne : L ≠ []) :
    (L.head hne).startPos = u := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons s rest => exact h.1

/-- Last `endPos` of a nonempty chain equals its right endpoint. -/
lemma IsChain.getLast_endPos {L : List (Segment p)} {u v : ℝ}
    (h : IsChain L u v) (hne : L ≠ []) :
    (L.getLast hne).endPos = v := by
  induction L generalizing u with
  | nil => exact (hne rfl).elim
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [IsChain] at h
      exact h.2
    | cons s' rest' =>
      simpa using ih h.2 (by simp)

/-- Consecutive segments in a chain share their meeting endpoint. -/
lemma IsChain.getElem_succ_startPos {L : List (Segment p)} {u v : ℝ}
    (h : IsChain L u v) {i : ℕ} (hi : i + 1 < L.length) :
    L[i + 1].startPos = L[i].endPos := by
  induction L generalizing u i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      cases rest with
      | nil => simp at hi
      | cons s' rest' => exact h.2.1
    | succ j =>
      exact ih h.2 (Nat.lt_of_succ_lt_succ hi)

/-- Total elapsed duration of a finite list of segments. -/
def totalDuration (L : List (Segment p)) : ℝ :=
  (L.map Segment.duration).sum

/-- Total duration of the empty segment list is `0`. -/
@[simp]
lemma totalDuration_nil : totalDuration ([] : List (Segment p)) = 0 := by
  simp [totalDuration]

/-- Total duration of `s :: rest` is `s.duration + totalDuration rest`. -/
@[simp]
lemma totalDuration_cons (s : Segment p) (rest : List (Segment p)) :
    totalDuration (s :: rest) = s.duration + totalDuration rest := by
  simp [totalDuration]

/-- Expansion of `totalDuration` as the sum of mapped durations. -/
lemma totalDuration_eq_sum_map (L : List (Segment p)) :
    totalDuration L = (L.map Segment.duration).sum := by
  rfl

/-- Total geometric path length of a finite list of segments. -/
def totalLength (L : List (Segment p)) : ℝ :=
  (L.map fun s ↦ |s.endPos - s.startPos|).sum

/-- Total length of the empty segment list is `0`. -/
@[simp]
lemma totalLength_nil : totalLength ([] : List (Segment p)) = 0 := by
  simp [totalLength]

/-- Total length of `s :: rest` is `|s.endPos - s.startPos| + totalLength rest`. -/
@[simp]
lemma totalLength_cons (s : Segment p) (rest : List (Segment p)) :
    totalLength (s :: rest) = |s.endPos - s.startPos| + totalLength rest := by
  simp [totalLength]

/-- Total duration of `L₁ ++ L₂` is the sum of total durations. -/
@[simp]
lemma totalDuration_append (L₁ L₂ : List (Segment p)) :
    totalDuration (L₁ ++ L₂) = totalDuration L₁ + totalDuration L₂ := by
  simp [totalDuration]

/-- Total length of `L₁ ++ L₂` is the sum of total lengths. -/
@[simp]
lemma totalLength_append (L₁ L₂ : List (Segment p)) :
    totalLength (L₁ ++ L₂) = totalLength L₁ + totalLength L₂ := by
  simp [totalLength]

/-- Total duration of any segment list is nonnegative. -/
lemma totalDuration_nonneg (L : List (Segment p)) : 0 ≤ totalDuration L := by
  induction L with
  | nil => simp [totalDuration]
  | cons s rest ih =>
    simp only [totalDuration, List.map_cons, List.sum_cons]
    exact add_nonneg s.duration_nonneg ih

/-- Geometric path length never exceeds total duration. -/
lemma totalLength_le_totalDuration (L : List (Segment p)) :
    totalLength L ≤ totalDuration L := by
  induction L with
  | nil => simp [totalLength, totalDuration]
  | cons s rest ih =>
    simp only [totalLength, totalDuration, List.map_cons, List.sum_cons]
    exact add_le_add s.speed_le ih

end SegmentLists

/-! ### Discrete Multimodal Search Trajectories -/

/-- A discrete (non-Zeno, piecewise-linear) multimodal search strategy with `p` search modes:
an infinite contiguous sequence of constant-mode linear segments starting at `0` with speed at
most `1` and diverging cumulative elapsed time (finitely many segments and turns per finite time
interval). -/
structure DiscreteSearch (p : ℕ) where
  /-- Sequence of motion segments. -/
  seg : ℕ → Segment p
  /-- The searcher begins at the origin `0`. -/
  start_zero : (seg 0).startPos = 0
  /-- Consecutive segments meet continuously. -/
  continuous_seg : ∀ k, (seg (k + 1)).startPos = (seg k).endPos
  /-- Cumulative elapsed time is unbounded (non-Zeno: finitely many segments in any `[0, T]`). -/
  time_unbounded : ∀ T : ℝ, ∃ k : ℕ, T ≤ ∑ j ∈ Finset.range k, (seg j).duration

namespace DiscreteSearch

variable {p : ℕ}

/-- Cumulative elapsed time before segment `k`. -/
def cumTime (D : DiscreteSearch p) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (D.seg j).duration

/-- Cumulative time at `0` is `0`. -/
@[simp]
lemma cumTime_zero (D : DiscreteSearch p) : D.cumTime 0 = 0 := by
  simp [cumTime]

/-- Cumulative time recurrence. -/
lemma cumTime_succ (D : DiscreteSearch p) (k : ℕ) :
    D.cumTime (k + 1) = D.cumTime k + (D.seg k).duration := by
  simp [cumTime, Finset.sum_range_succ]

/-- Cumulative time is nonnegative. -/
lemma cumTime_nonneg (D : DiscreteSearch p) (k : ℕ) : 0 ≤ D.cumTime k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cumTime_succ]
    exact add_nonneg ih (D.seg k).duration_nonneg

/-- Cumulative time is monotone in segment index. -/
lemma cumTime_mono (D : DiscreteSearch p) : Monotone D.cumTime := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [cumTime_succ]
  linarith [(D.seg k).duration_nonneg]

/-- For every time `t`, there is a segment index `k` with `t < D.cumTime (k + 1)`. -/
lemma exists_lt_cumTime_succ (D : DiscreteSearch p) (t : ℝ) :
    ∃ k : ℕ, t < D.cumTime (k + 1) := by
  obtain ⟨m, hm⟩ := D.time_unbounded (t + 1)
  refine ⟨m, ?_⟩
  have h1 : t < D.cumTime m := by
    change t < ∑ j ∈ Finset.range m, (D.seg j).duration
    linarith
  exact lt_of_lt_of_le h1 (D.cumTime_mono (Nat.le_succ m))

/-- Canonical segment index active at time `t ≥ 0`: the least `k` with `t < D.cumTime (k + 1)`. -/
noncomputable def segIndex (D : DiscreteSearch p) (t : ℝ) : ℕ := by
  classical
  exact Nat.find (D.exists_lt_cumTime_succ t)

/-- `t < D.cumTime (D.segIndex t + 1)`. -/
lemma lt_cumTime_segIndex_succ (D : DiscreteSearch p) (t : ℝ) :
    t < D.cumTime (D.segIndex t + 1) := by
  classical
  exact Nat.find_spec (D.exists_lt_cumTime_succ t)

/-- For `t ≥ 0`, `D.cumTime (D.segIndex t) ≤ t`. -/
lemma cumTime_segIndex_le (D : DiscreteSearch p) {t : ℝ} (ht : 0 ≤ t) :
    D.cumTime (D.segIndex t) ≤ t := by
  classical
  cases h : D.segIndex t with
  | zero => simpa using ht
  | succ k =>
    have hlt : k < D.segIndex t := by omega
    have hnot : ¬ (t < D.cumTime (k + 1)) := Nat.find_min (D.exists_lt_cumTime_succ t) hlt
    exact not_lt.mp hnot

/-- `D.segIndex` is monotone on `ℝ`. -/
lemma segIndex_mono (D : DiscreteSearch p) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    D.segIndex t₁ ≤ D.segIndex t₂ := by
  classical
  exact Nat.find_le (lt_of_le_of_lt h (D.lt_cumTime_segIndex_succ t₂))

/-- Position of discrete searcher `D` at time `t ≥ 0` (and `0` for `t < 0`). -/
noncomputable def pos (D : DiscreteSearch p) (t : ℝ) : ℝ :=
  if 0 ≤ t then (D.seg (D.segIndex t)).eval (t - D.cumTime (D.segIndex t)) else 0

/-- Position agrees with `(D.seg k).eval (t - D.cumTime k)` whenever `t` lies in segment `k`'s
closed time interval `[D.cumTime k, D.cumTime (k + 1)]`. -/
lemma pos_eq_eval_of_mem (D : DiscreteSearch p) {k : ℕ} {t : ℝ}
    (h1 : D.cumTime k ≤ t) (h2 : t ≤ D.cumTime (k + 1)) :
    D.pos t = (D.seg k).eval (t - D.cumTime k) := by
  have ht : 0 ≤ t := le_trans (D.cumTime_nonneg k) h1
  unfold pos
  simp only [ht, ↓reduceIte]
  set k' := D.segIndex t
  have hk'1 : D.cumTime k' ≤ t := D.cumTime_segIndex_le ht
  have hk'2 : t < D.cumTime (k' + 1) := D.lt_cumTime_segIndex_succ t
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · have hsucc_le : D.cumTime (k + 1) ≤ D.cumTime k' := D.cumTime_mono (Nat.succ_le_of_lt hlt)
    have ht_eq : t = D.cumTime (k + 1) := le_antisymm h2 (le_trans hsucc_le hk'1)
    have hcum_eq : D.cumTime k' = D.cumTime (k + 1) := le_antisymm (ht_eq ▸ hk'1) hsucc_le
    have hpos_chain : ∀ m, k + 1 ≤ m → m ≤ k' → (D.seg m).startPos = (D.seg k).endPos := by
      intro m hkm hmk'
      induction m with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le hkm with heq | hltm
        · have hm : m = k := by omega
          subst hm
          exact D.continuous_seg m
        · have hprev := ihm (by omega) (by omega)
          have hdur0 : (D.seg m).duration = 0 := by
            have hle1 : D.cumTime (k + 1) ≤ D.cumTime m := D.cumTime_mono (by omega)
            have hle2 : D.cumTime (m + 1) ≤ D.cumTime k' := D.cumTime_mono hmk'
            have hsucc := D.cumTime_succ m
            linarith [(D.seg m).duration_nonneg]
          have hseg_eq : (D.seg m).endPos = (D.seg m).startPos := by
            have habs : |(D.seg m).endPos - (D.seg m).startPos| ≤ 0 :=
              hdur0 ▸ (D.seg m).speed_le
            linarith [abs_nonpos_iff.mp habs]
          rw [D.continuous_seg m, hseg_eq, hprev]
    have hsub1 : t - D.cumTime k' = 0 := by linarith
    have hsub2 : t - D.cumTime k = (D.seg k).duration := by
      rw [ht_eq, D.cumTime_succ k]
      ring
    rw [hsub1, Segment.eval_zero, hsub2, Segment.eval_duration]
    exact hpos_chain k' (Nat.succ_le_of_lt hlt) le_rfl
  · rfl
  · have hle : D.cumTime (k' + 1) ≤ D.cumTime k := D.cumTime_mono (Nat.succ_le_of_lt hgt)
    linarith

/-- Position at cumulative time `D.cumTime k` is `(D.seg k).startPos`. -/
@[simp]
lemma pos_cumTime (D : DiscreteSearch p) (k : ℕ) :
    D.pos (D.cumTime k) = (D.seg k).startPos := by
  have hle : D.cumTime k ≤ D.cumTime (k + 1) := D.cumTime_mono (Nat.le_succ k)
  rw [D.pos_eq_eval_of_mem le_rfl hle, sub_self, Segment.eval_zero]

/-- Position at `t = 0` is `0`. -/
@[simp]
lemma pos_zero (D : DiscreteSearch p) : D.pos 0 = 0 := by
  have h := D.pos_cumTime 0
  simpa [D.start_zero] using h

/-- Distance moved between cumulative timestamps `D.cumTime j₁` and `D.cumTime j₂` is at most
elapsed time. -/
private lemma abs_pos_cumTime_sub_le (D : DiscreteSearch p) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    |D.pos (D.cumTime j₂) - D.pos (D.cumTime j₁)| ≤ D.cumTime j₂ - D.cumTime j₁ := by
  induction j₂ with
  | zero =>
    have hj : j₁ = 0 := by omega
    subst hj
    simp
  | succ j₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hprev := ih (Nat.le_of_lt_succ hlt)
      have hstep : |D.pos (D.cumTime (j₂ + 1)) - D.pos (D.cumTime j₂)| ≤
          D.cumTime (j₂ + 1) - D.cumTime j₂ := by
        rw [D.pos_cumTime j₂, D.pos_cumTime (j₂ + 1), D.continuous_seg j₂,
          D.cumTime_succ j₂, add_sub_cancel_left]
        exact (D.seg j₂).speed_le
      calc
        |D.pos (D.cumTime (j₂ + 1)) - D.pos (D.cumTime j₁)|
            = |(D.pos (D.cumTime (j₂ + 1)) - D.pos (D.cumTime j₂)) +
                (D.pos (D.cumTime j₂) - D.pos (D.cumTime j₁))| := by ring_nf
        _ ≤ |D.pos (D.cumTime (j₂ + 1)) - D.pos (D.cumTime j₂)| +
              |D.pos (D.cumTime j₂) - D.pos (D.cumTime j₁)| := abs_add_le _ _
        _ ≤ (D.cumTime (j₂ + 1) - D.cumTime j₂) + (D.cumTime j₂ - D.cumTime j₁) :=
              add_le_add hstep hprev
        _ = D.cumTime (j₂ + 1) - D.cumTime j₁ := by ring

/-- `D.pos` is 1-Lipschitz on `[0, ∞)`. -/
lemma lipschitz_pos (D : DiscreteSearch p) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |D.pos t₁ - D.pos t₂| ≤ |t₁ - t₂| := by
  suffices hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |D.pos b - D.pos a| ≤ b - a by
    rcases le_total t₁ t₂ with h | h
    · rw [abs_sub_comm (D.pos t₁), abs_sub_comm t₁, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle t₁ t₂ ht₁ h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle t₂ t₁ ht₂ h
  intro a b ha hab
  have hb : 0 ≤ b := le_trans ha hab
  set ka := D.segIndex a
  set kb := D.segIndex b
  have hka1 : D.cumTime ka ≤ a := D.cumTime_segIndex_le ha
  have hka2 : a ≤ D.cumTime (ka + 1) := (D.lt_cumTime_segIndex_succ a).le
  have hkb1 : D.cumTime kb ≤ b := D.cumTime_segIndex_le hb
  have hkb2 : b ≤ D.cumTime (kb + 1) := (D.lt_cumTime_segIndex_succ b).le
  rcases eq_or_lt_of_le (D.segIndex_mono hab) with hEq | hlt
  · have hEq' : ka = kb := hEq
    have hkb1' : D.cumTime ka ≤ b := hEq' ▸ hkb1
    have hkb2' : b ≤ D.cumTime (ka + 1) := hEq' ▸ hkb2
    rw [D.pos_eq_eval_of_mem hka1 hka2, D.pos_eq_eval_of_mem hkb1' hkb2']
    calc
      |(D.seg ka).eval (b - D.cumTime ka) - (D.seg ka).eval (a - D.cumTime ka)|
          ≤ |(b - D.cumTime ka) - (a - D.cumTime ka)| := (D.seg ka).abs_eval_sub_eval_le _ _
      _ = |b - a| := by ring_nf
      _ = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
  · have h1 : |D.pos (D.cumTime (ka + 1)) - D.pos a| ≤ D.cumTime (ka + 1) - a := by
      rw [D.pos_eq_eval_of_mem hka1 hka2,
        D.pos_eq_eval_of_mem (D.cumTime_mono (Nat.le_succ ka)) le_rfl]
      calc
        |(D.seg ka).eval (D.cumTime (ka + 1) - D.cumTime ka) -
            (D.seg ka).eval (a - D.cumTime ka)|
            ≤ |(D.cumTime (ka + 1) - D.cumTime ka) - (a - D.cumTime ka)| :=
              (D.seg ka).abs_eval_sub_eval_le _ _
        _ = |D.cumTime (ka + 1) - a| := by ring_nf
        _ = D.cumTime (ka + 1) - a := abs_of_nonneg (sub_nonneg.mpr hka2)
    have h2 : |D.pos (D.cumTime kb) - D.pos (D.cumTime (ka + 1))| ≤
        D.cumTime kb - D.cumTime (ka + 1) :=
      D.abs_pos_cumTime_sub_le (Nat.succ_le_of_lt hlt)
    have h3 : |D.pos b - D.pos (D.cumTime kb)| ≤ b - D.cumTime kb := by
      rw [D.pos_eq_eval_of_mem hkb1 hkb2,
        D.pos_eq_eval_of_mem le_rfl (D.cumTime_mono (Nat.le_succ kb))]
      calc
        |(D.seg kb).eval (b - D.cumTime kb) - (D.seg kb).eval (D.cumTime kb - D.cumTime kb)|
            ≤ |(b - D.cumTime kb) - (D.cumTime kb - D.cumTime kb)| :=
              (D.seg kb).abs_eval_sub_eval_le _ _
        _ = |b - D.cumTime kb| := by ring_nf
        _ = b - D.cumTime kb := abs_of_nonneg (sub_nonneg.mpr hkb1)
    calc
      |D.pos b - D.pos a|
          = |(D.pos b - D.pos (D.cumTime kb)) +
              ((D.pos (D.cumTime kb) - D.pos (D.cumTime (ka + 1))) +
                (D.pos (D.cumTime (ka + 1)) - D.pos a))| := by ring_nf
      _ ≤ |D.pos b - D.pos (D.cumTime kb)| +
            |(D.pos (D.cumTime kb) - D.pos (D.cumTime (ka + 1))) +
              (D.pos (D.cumTime (ka + 1)) - D.pos a)| := abs_add_le _ _
      _ ≤ |D.pos b - D.pos (D.cumTime kb)| +
            (|D.pos (D.cumTime kb) - D.pos (D.cumTime (ka + 1))| +
              |D.pos (D.cumTime (ka + 1)) - D.pos a|) := by
                linarith [abs_add_le (D.pos (D.cumTime kb) - D.pos (D.cumTime (ka + 1)))
                  (D.pos (D.cumTime (ka + 1)) - D.pos a)]
      _ ≤ (b - D.cumTime kb) + ((D.cumTime kb - D.cumTime (ka + 1)) +
            (D.cumTime (ka + 1) - a)) := by linarith
      _ = b - a := by ring

/-- Event that coordinate `x` has been explored in mode `m` by discrete trajectory `D` at or
before time `t`. Coordinates with `|x| < 1` are always explored (Section 1.1). -/
def exploredInMode (D : DiscreteSearch p) (m : Fin p) (x t : ℝ) : Prop :=
  |x| < 1 ∨ ∃ k : ℕ, (D.seg k).mode = m ∧
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ (D.seg k).duration ∧ D.cumTime k + u ≤ t ∧ (D.seg k).eval u = x

/-- Event that coordinate `x` has been explored in all `p` modes by `D` at or before time `t`. -/
def explored (D : DiscreteSearch p) (x t : ℝ) : Prop :=
  ∀ m : Fin p, D.exploredInMode m x t

/-- Characterization of `DiscreteSearch.exploredInMode`. -/
lemma exploredInMode_iff (D : DiscreteSearch p) (m : Fin p) (x t : ℝ) :
    D.exploredInMode m x t ↔
      |x| < 1 ∨ ∃ k : ℕ, (D.seg k).mode = m ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ (D.seg k).duration ∧ D.cumTime k + u ≤ t ∧ (D.seg k).eval u = x :=
  Iff.rfl

/-- Characterization of `DiscreteSearch.explored`. -/
lemma explored_iff (D : DiscreteSearch p) (x t : ℝ) :
    D.explored x t ↔ ∀ m : Fin p, D.exploredInMode m x t :=
  Iff.rfl

/-- `D.exploredInMode` is monotone in time. -/
lemma exploredInMode_mono (D : DiscreteSearch p) (m : Fin p) (x : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    D.exploredInMode m x t₁ → D.exploredInMode m x t₂ := by
  rintro (hunit | ⟨k, hm, u, hu0, hud, hut, hval⟩)
  · exact Or.inl hunit
  · exact Or.inr ⟨k, hm, u, hu0, hud, le_trans hut h, hval⟩

/-- `D.explored` is monotone in time. -/
lemma explored_mono (D : DiscreteSearch p) (x : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    D.explored x t₁ → D.explored x t₂ :=
  fun hexp m ↦ D.exploredInMode_mono m x h (hexp m)

/-- At `t = 0`, no coordinate `x` with `|x| ≥ 1` is explored by `D` when `p ≥ 1`. -/
lemma not_explored_zero (D : DiscreteSearch p) (hp : 0 < p) {x : ℝ} (hx : 1 ≤ |x|) :
    ¬ D.explored x 0 := by
  intro hexp
  have hm := hexp ⟨0, hp⟩
  rcases hm with hlt | ⟨k, _, u, hu0, hud, hut, hval⟩
  · linarith
  · have hku : D.cumTime k + u = 0 := le_antisymm hut (add_nonneg (D.cumTime_nonneg k) hu0)
    have hpos : D.pos (D.cumTime k + u) = x := by
      have h1 : D.cumTime k ≤ D.cumTime k + u := by linarith
      have h2 : D.cumTime k + u ≤ D.cumTime (k + 1) := by rw [D.cumTime_succ k]; linarith
      rw [D.pos_eq_eval_of_mem h1 h2, add_sub_cancel_left, hval]
    rw [hku, D.pos_zero] at hpos
    rw [← hpos, abs_zero] at hx
    linarith

/-- If `1 ≤ |x|`, `¬ D.explored x t₁`, and `D.explored x t₂`, then `D.pos` hits `x` at some time
`s ∈ [t₁, t₂]`. -/
lemma exists_pos_eq_of_explored_diff (D : DiscreteSearch p) {x t₁ t₂ : ℝ}
    (hx : 1 ≤ |x|) (hnot : ¬ D.explored x t₁) (hexp : D.explored x t₂) :
    ∃ s : ℝ, t₁ ≤ s ∧ s ≤ t₂ ∧ D.pos s = x := by
  have hm_exists : ∃ m : Fin p, ¬ D.exploredInMode m x t₁ := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨m, hm_not⟩ := hm_exists
  rcases hexp m with hlt | ⟨k, hmode, u, hu0, hud, hut, hval⟩
  · linarith
  · have ht1_le : t₁ ≤ D.cumTime k + u := by
      by_contra hlt'
      push Not at hlt'
      exact hm_not (Or.inr ⟨k, hmode, u, hu0, hud, hlt'.le, hval⟩)
    refine ⟨D.cumTime k + u, ht1_le, hut, ?_⟩
    have h1 : D.cumTime k ≤ D.cumTime k + u := by linarith
    have h2 : D.cumTime k + u ≤ D.cumTime (k + 1) := by rw [D.cumTime_succ k]; linarith
    rw [D.pos_eq_eval_of_mem h1 h2, add_sub_cancel_left, hval]

/-- Reflection of a discrete search trajectory across the origin (`x ↦ -x`). -/
def reflect (D : DiscreteSearch p) : DiscreteSearch p where
  seg k := (D.seg k).reflect
  start_zero := by simp [Segment.reflect, D.start_zero]
  continuous_seg k := by simp [Segment.reflect, D.continuous_seg k]
  time_unbounded T := D.time_unbounded T

/-- Reflection preserves `cumTime`. -/
@[simp]
lemma reflect_cumTime (D : DiscreteSearch p) (k : ℕ) : D.reflect.cumTime k = D.cumTime k := by
  simp [cumTime, reflect, Segment.reflect]

/-- Reflection negates `pos`. -/
@[simp]
lemma reflect_pos (D : DiscreteSearch p) (t : ℝ) : D.reflect.pos t = -D.pos t := by
  by_cases ht : 0 ≤ t
  · have h1 : D.cumTime (D.segIndex t) ≤ t := D.cumTime_segIndex_le ht
    have h2 : t ≤ D.cumTime (D.segIndex t + 1) := (D.lt_cumTime_segIndex_succ t).le
    rw [D.reflect.pos_eq_eval_of_mem (k := D.segIndex t) h1 h2,
      D.pos_eq_eval_of_mem h1 h2]
    exact (D.seg (D.segIndex t)).reflect_eval _
  · simp [pos, ht]

/-- Reflection negates coordinates in `explored`. -/
@[simp]
lemma reflect_explored (D : DiscreteSearch p) (x t : ℝ) :
    D.reflect.explored x t ↔ D.explored (-x) t := by
  constructor <;> intro h m
  · rcases h m with hlt | ⟨k, hm, u, hu0, hud, hut, hval⟩
    · exact Or.inl (by simpa using hlt)
    · refine Or.inr ⟨k, hm, u, hu0, hud, hut, ?_⟩
      simp only [reflect, Segment.reflect_eval] at hval
      linarith
  · rcases h m with hlt | ⟨k, hm, u, hu0, hud, hut, hval⟩
    · exact Or.inl (by simpa using hlt)
    · refine Or.inr ⟨k, hm, u, hu0, hud, hut, ?_⟩
      simp only [reflect, Segment.reflect_eval]
      linarith

/-! ### Round-Based Builder `DiscreteSearch.ofRounds` -/

/-- Starting global segment index for round `i` in a round-based discrete search. -/
def roundStart (rounds : ℕ → List (Segment p)) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (rounds j).length

/-- `roundStart` at `0` is `0`. -/
@[simp]
lemma roundStart_zero (rounds : ℕ → List (Segment p)) : roundStart rounds 0 = 0 := by
  simp [roundStart]

/-- `roundStart` recurrence. -/
lemma roundStart_succ (rounds : ℕ → List (Segment p)) (i : ℕ) :
    roundStart rounds (i + 1) = roundStart rounds i + (rounds i).length := by
  simp [roundStart, Finset.sum_range_succ]

/-- When every round is nonempty, `i ≤ roundStart rounds i`. -/
lemma le_roundStart {rounds : ℕ → List (Segment p)} (hne : ∀ i, rounds i ≠ []) (i : ℕ) :
    i ≤ roundStart rounds i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [roundStart_succ]
    have hpos : 0 < (rounds i).length := List.length_pos_of_ne_nil (hne i)
    omega

/-- Round index containing global segment `k`. -/
noncomputable def roundOf (rounds : ℕ → List (Segment p)) (hne : ∀ i, rounds i ≠ []) (k : ℕ) :
    ℕ := by
  classical
  exact Nat.find (show ∃ i, k < roundStart rounds (i + 1) from
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_roundStart hne (k + 1))⟩)

/-- `k < roundStart rounds (roundOf rounds hne k + 1)`. -/
lemma lt_roundStart_roundOf_succ {rounds : ℕ → List (Segment p)}
    (hne : ∀ i, rounds i ≠ []) (k : ℕ) :
    k < roundStart rounds (roundOf rounds hne k + 1) := by
  classical
  exact Nat.find_spec (show ∃ i, k < roundStart rounds (i + 1) from
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_roundStart hne (k + 1))⟩)

/-- `roundStart rounds (roundOf rounds hne k) ≤ k`. -/
lemma roundStart_roundOf_le {rounds : ℕ → List (Segment p)}
    (hne : ∀ i, rounds i ≠ []) (k : ℕ) :
    roundStart rounds (roundOf rounds hne k) ≤ k := by
  classical
  have hspec : ∃ i, k < roundStart rounds (i + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_roundStart hne (k + 1))⟩
  cases h : roundOf rounds hne k with
  | zero => simp
  | succ r =>
    have hlt : r < Nat.find hspec := by
      have : roundOf rounds hne k = Nat.find hspec := rfl
      omega
    have hnot : ¬ (k < roundStart rounds (r + 1)) := Nat.find_min hspec hlt
    exact not_lt.mp hnot

/-- `roundOf` recovers `i` on `roundStart rounds i + idx` when `idx < (rounds i).length`. -/
lemma roundOf_add {rounds : ℕ → List (Segment p)} (hne : ∀ i, rounds i ≠ [])
    {i idx : ℕ} (hidx : idx < (rounds i).length) :
    roundOf rounds hne (roundStart rounds i + idx) = i := by
  have hmono : StrictMono (roundStart rounds) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    rw [roundStart_succ]
    have hpos : 0 < (rounds j).length := List.length_pos_of_ne_nil (hne j)
    omega
  set r := roundOf rounds hne (roundStart rounds i + idx)
  have hr1 : roundStart rounds r ≤ roundStart rounds i + idx := roundStart_roundOf_le hne _
  have hr2 : roundStart rounds i + idx < roundStart rounds (r + 1) :=
    lt_roundStart_roundOf_succ hne _
  by_contra hne_ri
  rcases lt_or_gt_of_ne hne_ri with hlt | hgt
  · have hle : roundStart rounds (r + 1) ≤ roundStart rounds i :=
      hmono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : roundStart rounds (i + 1) ≤ roundStart rounds r :=
      hmono.monotone (Nat.succ_le_of_lt hgt)
    rw [roundStart_succ] at hle
    omega

/-- Segment lookup helper for `ofRounds`. -/
private noncomputable def ofRoundsSeg (rounds : ℕ → List (Segment p))
    (hne : ∀ i, rounds i ≠ []) (k : ℕ) : Segment p :=
  let r := roundOf rounds hne k
  have hlt : k - roundStart rounds r < (rounds r).length := by
    have h1 : k < roundStart rounds (r + 1) := lt_roundStart_roundOf_succ hne k
    have h2 : roundStart rounds r ≤ k := roundStart_roundOf_le hne k
    rw [roundStart_succ] at h1
    omega
  (rounds r)[k - roundStart rounds r]

/-- `ofRoundsSeg` evaluates to `(rounds i)[idx]` at `roundStart rounds i + idx`. -/
private lemma ofRoundsSeg_add {rounds : ℕ → List (Segment p)} (hne : ∀ i, rounds i ≠ [])
    {i idx : ℕ} (hidx : idx < (rounds i).length) :
    ofRoundsSeg rounds hne (roundStart rounds i + idx) = (rounds i)[idx] := by
  unfold ofRoundsSeg
  dsimp only
  have hr := roundOf_add hne hidx
  simp [hr]

/-- Build a `DiscreteSearch p` from an infinite sequence of nonempty origin-to-origin rounds whose
durations are uniformly bounded below by a positive constant `δ₀`. -/
noncomputable def ofRounds (rounds : ℕ → List (Segment p))
    (hne : ∀ i, rounds i ≠ [])
    (hchain : ∀ i, IsChain (rounds i) 0 0)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hdur : ∀ i, δ₀ ≤ totalDuration (rounds i)) :
    DiscreteSearch p where
  seg := ofRoundsSeg rounds hne
  start_zero := by
    have h0 : 0 = roundStart rounds 0 + 0 := by simp
    have hlen : 0 < (rounds 0).length := List.length_pos_of_ne_nil (hne 0)
    rw [h0, ofRoundsSeg_add hne hlen]
    simpa [List.head_eq_getElem] using (hchain 0).head_startPos (hne 0)
  continuous_seg k := by
    set r := roundOf rounds hne k
    set idx := k - roundStart rounds r
    have h1 : k < roundStart rounds (r + 1) := lt_roundStart_roundOf_succ hne k
    have h2 : roundStart rounds r ≤ k := roundStart_roundOf_le hne k
    have hidx : idx < (rounds r).length := by rw [roundStart_succ] at h1; omega
    have hk_eq : k = roundStart rounds r + idx := by omega
    by_cases hlast : idx + 1 < (rounds r).length
    · rw [show k + 1 = roundStart rounds r + (idx + 1) by omega,
        ofRoundsSeg_add hne hlast, hk_eq, ofRoundsSeg_add hne hidx]
      exact (hchain r).getElem_succ_startPos hlast
    · have hk1_eq : k + 1 = roundStart rounds (r + 1) + 0 := by
        rw [roundStart_succ]; omega
      have hlen1 : 0 < (rounds (r + 1)).length := List.length_pos_of_ne_nil (hne (r + 1))
      rw [hk1_eq, ofRoundsSeg_add hne hlen1, hk_eq, ofRoundsSeg_add hne hidx]
      have hhead : ((rounds (r + 1))[0]).startPos = 0 := by
        simpa [List.head_eq_getElem] using (hchain (r + 1)).head_startPos (hne (r + 1))
      have hgetLast : ((rounds r)[idx]).endPos = 0 := by
        have hl := (hchain r).getLast_endPos (hne r)
        rw [List.getLast_eq_getElem] at hl
        simpa [show (rounds r).length - 1 = idx by omega] using hl
      rw [hhead, hgetLast]
  time_unbounded T := by
    have hsum_round : ∀ n : ℕ,
        ∑ j ∈ Finset.range (roundStart rounds n), (ofRoundsSeg rounds hne j).duration =
          ∑ i ∈ Finset.range n, totalDuration (rounds i) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [roundStart_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        have hcongr : ∀ x : Fin (rounds n).length,
            (ofRoundsSeg rounds hne (roundStart rounds n + x.1)).duration =
              ((rounds n)[x.1]).duration := fun x ↦ by
          rw [ofRoundsSeg_add hne x.2]
        simp_rw [hcongr]
        unfold totalDuration
        rw [← List.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
    obtain ⟨n, hn⟩ := exists_nat_gt (T / δ₀)
    refine ⟨roundStart rounds n, ?_⟩
    rw [hsum_round n]
    have h1 : (n : ℝ) * δ₀ ≤ ∑ i ∈ Finset.range n, totalDuration (rounds i) := by
      calc
        (n : ℝ) * δ₀ = ∑ _i ∈ Finset.range n, δ₀ := by simp
        _ ≤ ∑ i ∈ Finset.range n, totalDuration (rounds i) :=
          Finset.sum_le_sum fun i _ ↦ hdur i
    have h2 : T < (n : ℝ) * δ₀ := (div_lt_iff₀ hδ₀).mp hn
    linarith

/-- Segment access in `ofRounds` at round `i` and offset `idx < (rounds i).length`. -/
lemma ofRounds_seg {rounds : ℕ → List (Segment p)}
    (hne : ∀ i, rounds i ≠ []) (hchain : ∀ i, IsChain (rounds i) 0 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hdur : ∀ i, δ₀ ≤ totalDuration (rounds i))
    {i idx : ℕ} (hidx : idx < (rounds i).length) :
    (ofRounds rounds hne hchain δ₀ hδ₀ hdur).seg (roundStart rounds i + idx) =
      (rounds i)[idx] :=
  ofRoundsSeg_add hne hidx

/-- Cumulative time at the start of round `n` in `ofRounds` equals the sum of prior round
durations. -/
lemma ofRounds_cumTime_roundStart {rounds : ℕ → List (Segment p)}
    (hne : ∀ i, rounds i ≠ []) (hchain : ∀ i, IsChain (rounds i) 0 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hdur : ∀ i, δ₀ ≤ totalDuration (rounds i)) (n : ℕ) :
    (ofRounds rounds hne hchain δ₀ hδ₀ hdur).cumTime (roundStart rounds n) =
      ∑ i ∈ Finset.range n, totalDuration (rounds i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [roundStart_succ]
    change ∑ j ∈ Finset.range (roundStart rounds n + (rounds n).length),
      ((ofRounds rounds hne hchain δ₀ hδ₀ hdur).seg j).duration = _
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have hprev : ∑ j ∈ Finset.range (roundStart rounds n),
        ((ofRounds rounds hne hchain δ₀ hδ₀ hdur).seg j).duration =
        ∑ i ∈ Finset.range n, totalDuration (rounds i) := ih
    rw [hprev]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : ∀ x : Fin (rounds n).length,
        ((ofRounds rounds hne hchain δ₀ hδ₀ hdur).seg (roundStart rounds n + x.1)).duration =
          ((rounds n)[x.1]).duration := fun x ↦ by
      rw [ofRounds_seg hne hchain hδ₀ hdur x.2]
    simp_rw [hcongr]
    unfold totalDuration
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp

/-- Cumulative time at offset `idx ≤ (rounds i).length` within round `i` of `ofRounds`. -/
lemma ofRounds_cumTime_add {rounds : ℕ → List (Segment p)}
    (hne : ∀ i, rounds i ≠ []) (hchain : ∀ i, IsChain (rounds i) 0 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hdur : ∀ i, δ₀ ≤ totalDuration (rounds i))
    (i idx : ℕ) (hidx : idx ≤ (rounds i).length) :
    (ofRounds rounds hne hchain δ₀ hδ₀ hdur).cumTime (roundStart rounds i + idx) =
      (ofRounds rounds hne hchain δ₀ hδ₀ hdur).cumTime (roundStart rounds i) +
        totalDuration ((rounds i).take idx) := by
  induction idx with
  | zero => simp [totalDuration]
  | succ idx ih =>
    have hlt : idx < (rounds i).length := by omega
    rw [show roundStart rounds i + (idx + 1) = (roundStart rounds i + idx) + 1 by omega,
      cumTime_succ, ih (by omega), ofRounds_seg hne hchain hδ₀ hdur hlt,
      List.take_succ_eq_append_getElem hlt, totalDuration_append]
    simp only [totalDuration, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

end DiscreteSearch

/-! ### General Multimodal Search Algorithms and Competitive Ratio -/

/-- A general valid multimodal search algorithm with `p` search modes (Sections 1.1 and 3.1).
Arbitrary continuous trajectories—including infinitesimal procedures such as `ThoroughSearch`—are
valid iff they are approximable arbitrarily well in position and exploration events on every finite
horizon `[0, T]` by `DiscreteSearch p` trajectories. -/
structure SearchAlgorithm (p : ℕ) where
  /-- Searcher position `P_A(t)` at time `t ≥ 0`. -/
  pos : ℝ → ℝ
  /-- Exploration predicate `E_A(x, t)`: coordinate `x` is explored in all `p` modes by `t`. -/
  explored : ℝ → ℝ → Prop
  /-- The searcher starts at the origin. -/
  pos_zero : pos 0 = 0
  /-- Maximum speed `1` constraint (`1`-Lipschitz on `[0, ∞)`). -/
  lipschitz_pos : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → |pos t₁ - pos t₂| ≤ |t₁ - t₂|
  /-- Coordinates with `|x| < 1` are defined to be always explored (Section 1.1). -/
  explored_unit : ∀ x t, |x| < 1 → explored x t
  /-- Exploration is monotone in time. -/
  explored_mono : ∀ x t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → explored x t₁ → explored x t₂
  /-- The algorithm is successful: every coordinate `x` is explored in finite time (Section 1.1). -/
  successful : ∀ x : ℝ, ∃ t : ℝ, 0 ≤ t ∧ explored x t
  /-- Discrete approximability (Section 3.1): on every horizon `[0, T]` and tolerance `ε > 0`,
  there exists a finite-turn `DiscreteSearch p` matching `pos` and `explored` within `ε`. -/
  approximable : ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∃ D : DiscreteSearch p,
      (∀ t, 0 ≤ t → t ≤ T → |D.pos t - pos t| ≤ ε) ∧
      (∀ t x, 0 ≤ t → t ≤ T → explored x t → D.explored x (t + ε)) ∧
      (∀ t x, ε ≤ t → t ≤ T → D.explored x (t - ε) → explored x t)

/-- Every successful `DiscreteSearch p` defines a valid `SearchAlgorithm p`. -/
noncomputable def DiscreteSearch.toSearchAlgorithm {p : ℕ} (D : DiscreteSearch p)
    (hsucc : ∀ x : ℝ, ∃ t : ℝ, 0 ≤ t ∧ D.explored x t) : SearchAlgorithm p where
  pos := D.pos
  explored := D.explored
  pos_zero := D.pos_zero
  lipschitz_pos _ _ ht₁ ht₂ := D.lipschitz_pos ht₁ ht₂
  explored_unit _ _ hx _ := Or.inl hx
  explored_mono x _ _ _ hle hexp := D.explored_mono x hle hexp
  successful := hsucc
  approximable _ ε _ hε :=
    ⟨D,
      fun _ _ _ ↦ by simpa using hε.le,
      fun t x _ _ hexp ↦ D.explored_mono x (by linarith) hexp,
      fun t x _ _ hexp ↦ D.explored_mono x (by linarith) hexp⟩

/-- Position trajectory of `D.toSearchAlgorithm` equals `D.pos`. -/
@[simp]
lemma DiscreteSearch.toSearchAlgorithm_pos {p : ℕ} (D : DiscreteSearch p)
    (hsucc : ∀ x : ℝ, ∃ t : ℝ, 0 ≤ t ∧ D.explored x t) (t : ℝ) :
    (D.toSearchAlgorithm hsucc).pos t = D.pos t := by
  rfl

/-- Exploration predicate of `D.toSearchAlgorithm` coincides with `D.explored`. -/
@[simp]
lemma DiscreteSearch.toSearchAlgorithm_explored {p : ℕ} (D : DiscreteSearch p)
    (hsucc : ∀ x : ℝ, ∃ t : ℝ, 0 ≤ t ∧ D.explored x t) (x t : ℝ) :
    (D.toSearchAlgorithm hsucc).explored x t ↔ D.explored x t := by
  rfl

/-- Exploration time `T_A(x) = inf { t ≥ 0 : E_A(x, t) }` valued in `ℝ≥0∞`. -/
noncomputable def explorationTime {p : ℕ} (A : SearchAlgorithm p) (x : ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t ∧ A.explored x t), ENNReal.ofReal t

/-- Pointwise competitive ratio `CR_A(x) = T_A(x) / |x|` valued in `ℝ≥0∞`. -/
noncomputable def pointCR {p : ℕ} (A : SearchAlgorithm p) (x : ℝ) : ℝ≥0∞ :=
  explorationTime A x / ENNReal.ofReal |x|

/-- Overall competitive ratio `CR_A = sup_x CR_A(x)` valued in `ℝ≥0∞`. -/
noncomputable def competitiveRatio {p : ℕ} (A : SearchAlgorithm p) : ℝ≥0∞ :=
  ⨆ x : ℝ, pointCR A x

/-- For `|x| < 1`, `explorationTime A x = 0`. -/
lemma explorationTime_eq_zero_of_abs_lt_one {p : ℕ} (A : SearchAlgorithm p) {x : ℝ}
    (hx : |x| < 1) : explorationTime A x = 0 := by
  apply le_antisymm _ bot_le
  calc
    explorationTime A x ≤ ENNReal.ofReal 0 := by
      refine iInf₂_le (0 : ℝ) ⟨le_rfl, A.explored_unit x 0 hx⟩
    _ = 0 := ENNReal.ofReal_zero

/-- For `|x| < 1`, `pointCR A x = 0`. -/
lemma pointCR_eq_zero_of_abs_lt_one {p : ℕ} (A : SearchAlgorithm p) {x : ℝ}
    (hx : |x| < 1) : pointCR A x = 0 := by
  rw [pointCR, explorationTime_eq_zero_of_abs_lt_one A hx, ENNReal.zero_div]

/-- Upper bound on `explorationTime A x` from a witnessing exploration time `t ≥ 0`. -/
lemma explorationTime_le {p : ℕ} (A : SearchAlgorithm p) {x t : ℝ}
    (ht : 0 ≤ t) (hexp : A.explored x t) :
    explorationTime A x ≤ ENNReal.ofReal t :=
  iInf₂_le t ⟨ht, hexp⟩

/-- Lower bound on `explorationTime A x` when `x` is not yet explored at time `t`. -/
lemma ofReal_le_explorationTime {p : ℕ} (A : SearchAlgorithm p) {x t : ℝ}
    (hnot : ¬ A.explored x t) :
    ENNReal.ofReal t ≤ explorationTime A x := by
  refine le_iInf₂ fun s hs ↦ ?_
  apply ENNReal.ofReal_le_ofReal
  by_contra hlt
  push Not at hlt
  exact hnot (A.explored_mono x s t hs.1 hlt.le hs.2)

/-- Characterization of `pointCR A x ≤ ENNReal.ofReal c` for `1 ≤ |x|` and `0 ≤ c`. -/
lemma pointCR_le_ofReal_iff {p : ℕ} (A : SearchAlgorithm p) {x c : ℝ}
    (hx : 1 ≤ |x|) (hc : 0 ≤ c) :
    pointCR A x ≤ ENNReal.ofReal c ↔ explorationTime A x ≤ ENNReal.ofReal (c * |x|) := by
  have hx0 : 0 < |x| := by linarith
  have hne0 : ENNReal.ofReal |x| ≠ 0 := (ENNReal.ofReal_pos.mpr hx0).ne'
  have hnet : ENNReal.ofReal |x| ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [pointCR, ENNReal.div_le_iff hne0 hnet, ← ENNReal.ofReal_mul hc]

/-- Upper bound `competitiveRatio A ≤ ENNReal.ofReal c` holds iff every `|x| ≥ 1` has
`pointCR A x ≤ ENNReal.ofReal c`. -/
lemma competitiveRatio_le_ofReal_iff {p : ℕ} (A : SearchAlgorithm p) {c : ℝ} :
    competitiveRatio A ≤ ENNReal.ofReal c ↔
      ∀ x : ℝ, 1 ≤ |x| → pointCR A x ≤ ENNReal.ofReal c := by
  constructor
  · intro h x _
    exact le_trans (le_iSup (pointCR A) x) h
  · intro h
    refine iSup_le fun x ↦ ?_
    by_cases hx : 1 ≤ |x|
    · exact h x hx
    · rw [pointCR_eq_zero_of_abs_lt_one A (not_le.mp hx)]
      exact bot_le

/-- Pointwise bound: if `competitiveRatio A ≤ ENNReal.ofReal c` (`0 ≤ c`) and `1 ≤ |x|`, then for
every `t` with `¬ A.explored x t`, `t ≤ c * |x|`. -/
lemma le_mul_abs_of_not_explored {p : ℕ} (A : SearchAlgorithm p) {c x t : ℝ}
    (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c) (hx : 1 ≤ |x|)
    (hnot : ¬ A.explored x t) :
    t ≤ c * |x| := by
  have h1 : ENNReal.ofReal t ≤ explorationTime A x := ofReal_le_explorationTime A hnot
  have h2 : explorationTime A x ≤ ENNReal.ofReal (c * |x|) :=
    (pointCR_le_ofReal_iff A hx hc).mp ((competitiveRatio_le_ofReal_iff A).mp hcr x hx)
  have h3 : ENNReal.ofReal t ≤ ENNReal.ofReal (c * |x|) := le_trans h1 h2
  have hcx : 0 ≤ c * |x| := mul_nonneg hc (abs_nonneg x)
  by_cases ht : 0 ≤ t
  · exact (ENNReal.ofReal_le_ofReal_iff hcx).mp h3
  · linarith

/-- Reflection of a `SearchAlgorithm p` across the origin (`x ↦ -x`). -/
def SearchAlgorithm.reflect {p : ℕ} (A : SearchAlgorithm p) : SearchAlgorithm p where
  pos t := -A.pos t
  explored x t := A.explored (-x) t
  pos_zero := by simp [A.pos_zero]
  lipschitz_pos t₁ t₂ ht₁ ht₂ := by
    rw [show -A.pos t₁ - -A.pos t₂ = -(A.pos t₁ - A.pos t₂) by ring, abs_neg]
    exact A.lipschitz_pos t₁ t₂ ht₁ ht₂
  explored_unit x t hx := A.explored_unit (-x) t (by simpa using hx)
  explored_mono x t₁ t₂ ht₁ hle hexp := A.explored_mono (-x) t₁ t₂ ht₁ hle hexp
  successful x := A.successful (-x)
  approximable T ε hT hε := by
    obtain ⟨D, hpos, hup, hlo⟩ := A.approximable T ε hT hε
    refine ⟨D.reflect, ?_, ?_, ?_⟩
    · intro t ht1 ht2
      rw [D.reflect_pos, show -D.pos t - -A.pos t = -(D.pos t - A.pos t) by ring, abs_neg]
      exact hpos t ht1 ht2
    · intro t x ht1 ht2 hexp
      rw [D.reflect_explored]
      exact hup t (-x) ht1 ht2 hexp
    · intro t x ht1 ht2 hexp
      rw [D.reflect_explored] at hexp
      exact hlo t (-x) ht1 ht2 hexp

/-- Reflecting a search algorithm negates its position. -/
@[simp]
lemma SearchAlgorithm.reflect_pos {p : ℕ} (A : SearchAlgorithm p) (t : ℝ) :
    A.reflect.pos t = -A.pos t := by
  rfl

/-- Reflecting a search algorithm negates explored coordinates. -/
@[simp]
lemma SearchAlgorithm.reflect_explored {p : ℕ} (A : SearchAlgorithm p) (x t : ℝ) :
    A.reflect.explored x t ↔ A.explored (-x) t := by
  rfl

/-- Reflecting a search algorithm preserves its competitive ratio. -/
lemma SearchAlgorithm.reflect_competitiveRatio {p : ℕ} (A : SearchAlgorithm p) :
    competitiveRatio A.reflect = competitiveRatio A := by
  have hpt : ∀ x : ℝ, pointCR A.reflect x = pointCR A (-x) := fun x ↦ by
    simp [pointCR, explorationTime, SearchAlgorithm.reflect]
  unfold competitiveRatio
  simp_rw [hpt]
  exact Equiv.iSup_comp (g := pointCR A) (Equiv.neg ℝ)

end Papers.arxiv_2502_07000
