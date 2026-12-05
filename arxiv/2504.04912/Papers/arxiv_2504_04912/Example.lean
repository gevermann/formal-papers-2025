module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yair Censor and Alexander J. Zaslavski, "An iterative process for the feasibility-seeking problem
with sets that are unions of convex sets", arXiv:2504.04912 (v1),
https://arxiv.org/abs/2504.04912v1.
Original paper copyright (c) 2025 Yair Censor and Alexander J. Zaslavski (and supplied notice
"(c) 2022 Communications in Optimization Theory"), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright
holders is implied. See Papers/arxiv_2504_04912/README.md.
-/

public import Papers.arxiv_2504_04912.Convergence

/-!
# Planar Closed-Ball UCS Example, Retained/Discarded Orbits, and Convergence to the Origin

This module formalizes under standard Lean axioms the concrete two-dimensional Euclidean
closed-ball union-of-convex-sets (UCS) problem from Yair Censor and Alexander J. Zaslavski,
*An iterative process for the feasibility-seeking problem with sets that are unions of convex sets*,
`arXiv:2504.04912v1`.

On `EuclideanSpace ℝ (Fin 2)`, we construct the six translated unit closed balls forming the two
UCS sets (`4` balls in `planarBallUCS 0` and `2` balls in `planarBallUCS 1`) and prove:

1. **Closed-ball UCS structure and subproblem geometry**: `planarBallUCS` is a valid `IsUCSFamily`,
   the first convex branch `planarBallUCS 0 0 ∩ planarBallUCS 1 0` has the unique solution `{0}`,
   the second convex branch `planarBallUCS 0 1 ∩ planarBallUCS 1 1` is inconsistent (`∅`), and the
   overall feasible intersection `ucsIntersection planarBallUCS` equals `{0}`.
2. **Uniform piece selectivity and first-sweep pruning**: `planarBallUCS` satisfies
   `IsPieceSelective`, with explicit piece transitions `(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(0, 2) ↦ 1`,
   `(0, 3) ↦ 0`, `(1, 0) ↦ 0`, and `(1, 1) ↦ 1`, first-sweep end pieces `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`,
   and `3 ↦ 0`, discarded set `pucsDiscardedSet = {2, 3}` (1-indexed `{3, 4}`), and retained set
   `pucsRetainedSet = {0, 1}` (1-indexed `{1, 2}`).
3. **Instantiated PUCS convergence**: every PUCS orbit initialized in `planarBallUCS 0 0` (including
   `pucsIter` starting from the ball center `planarVec 0 1`) simultaneously satisfies asymptotic
   regularity `‖y k - y (k + 1)‖ → 0`, vanishing distance to both large UCS sets, and norm
   convergence `y k → 0` in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `planarVec`, `norm_planarVec_sq`, `planarPieceCount`,
  `planarBallUCS`: planar vector constructor, squared Euclidean norm formula, piece
  counts, and the translated closed-ball UCS family on `EuclideanSpace ℝ (Fin 2)`.
* `planarBallUCS_zero_one`, `planarBallUCS_zero_two`,
  `planarBallUCS_zero_three`, `planarBallUCS_one_one`: explicit
  closed-ball center simplifications for the translated pieces.
* `isUCSFamily_planarBallUCS`, `planarBallUCS_zero_zero_inter_one_zero`,
  `planarBallUCS_zero_one_inter_one_one`, `ucsIntersection_planarBallUCS`,
  `Papers.arxiv_2504_04912.nonempty_ucsIntersection_planarBallUCS`,
  `nonempty_ucsIntersection_inter_zero_planarBallUCS`: UCS decomposition verification,
  unique origin intersection `{0}` on the first branch, inconsistency `∅` on the second branch, and
  global intersection `{0}`.
* `Papers.arxiv_2504_04912.isPieceSelective_planarBallUCS`,
  `Papers.arxiv_2504_04912.pieceTransition_planarBallUCS_zero_zero`,
  `Papers.arxiv_2504_04912.pieceTransition_planarBallUCS_zero_one`,
  `Papers.arxiv_2504_04912.pieceTransition_planarBallUCS_zero_two`,
  `Papers.arxiv_2504_04912.pieceTransition_planarBallUCS_zero_three`,
  `Papers.arxiv_2504_04912.pieceTransition_planarBallUCS_one_zero`,
  `Papers.arxiv_2504_04912.pieceTransition_planarBallUCS_one_one`,
  `Papers.arxiv_2504_04912.pucsFirstSweepEndPiece_planarBallUCS_zero`,
  `Papers.arxiv_2504_04912.pucsFirstSweepEndPiece_planarBallUCS_one`,
  `Papers.arxiv_2504_04912.pucsFirstSweepEndPiece_planarBallUCS_two`,
  `Papers.arxiv_2504_04912.pucsFirstSweepEndPiece_planarBallUCS_three`,
  `pucsDiscardedSet_planarBallUCS`, `pucsDiscardedSet_planarBallUCS_ne`,
  `pucsRetainedSet_planarBallUCS`: piece-selectivity proof, exact piece transitions,
  first-sweep end pieces, and exact discarded and retained index sets.
* `Papers.arxiv_2504_04912.planarVec_zero_one_mem_planarBallUCS_zero_zero`,
  `Papers.arxiv_2504_04912.planarBallUCS_tendsto_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.planarBallUCS_pucsIter_tendsto_zero`,
  `planarBallUCS_pucsIter_center_tendsto_zero`: concrete initial witness and joint
  asymptotic-regularity, UCS-distance, and norm-to-origin convergence for PUCS orbits.

## Source correspondence

* Section 4, Example 4.4 (`\label{example:example}`, lines 526–544):
  - Translated closed-ball definitions (lines 529–538): `Papers.arxiv_2504_04912.planarVec`,
    `Papers.arxiv_2504_04912.planarPieceCount`, `Papers.arxiv_2504_04912.planarBallUCS`,
    `planarBallUCS_zero_one`, `planarBallUCS_zero_two`,
    `planarBallUCS_zero_three`, `planarBallUCS_one_one`,
    `Papers.arxiv_2504_04912.isUCSFamily_planarBallUCS`.
  - Condition 4.1 verification and first-sweep index sets (line 539):
    `isPieceSelective_planarBallUCS`, `pucsDiscardedSet_planarBallUCS`,
    `pucsDiscardedSet_planarBallUCS_ne`, `pucsRetainedSet_planarBallUCS`.
  - Retained convex subproblems for $r = 1$ (unique solution $(0, 0)$) and $r = 2$ (inconsistent),
    together with PUCS convergence to $(0, 0)$ (lines 539–544):
    `Papers.arxiv_2504_04912.planarBallUCS_zero_zero_inter_one_zero`,
    `Papers.arxiv_2504_04912.planarBallUCS_zero_one_inter_one_one`,
    `Papers.arxiv_2504_04912.ucsIntersection_planarBallUCS`,
    `Papers.arxiv_2504_04912.planarBallUCS_tendsto_of_isPUCSOrbit`,
    `Papers.arxiv_2504_04912.planarBallUCS_pucsIter_tendsto_zero`.
-/

@[expose] public section

open Filter Metric Set
open scoped Pointwise Topology

namespace Papers.arxiv_2504_04912

/-! ### Planar vectors and closed-ball distance inequalities -/

/-- Two-dimensional vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- Defining formula for `Papers.arxiv_2504_04912.planarVec`. -/
theorem planarVec_def (a b : ℝ) :
    planarVec a b = WithLp.toLp 2 ![a, b] := rfl

@[simp, grind =]
theorem planarVec_apply_zero (a b : ℝ) :
    planarVec a b 0 = a := rfl

@[simp, grind =]
theorem planarVec_apply_one (a b : ℝ) :
    planarVec a b 1 = b := rfl

@[simp]
theorem planarVec_zero_zero :
    planarVec 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise addition formula for `Papers.arxiv_2504_04912.planarVec`. -/
theorem planarVec_add (a₁ b₁ a₂ b₂ : ℝ) :
    planarVec a₁ b₁ + planarVec a₂ b₂ = planarVec (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise subtraction formula for `Papers.arxiv_2504_04912.planarVec`. -/
theorem planarVec_sub (a₁ b₁ a₂ b₂ : ℝ) :
    planarVec a₁ b₁ - planarVec a₂ b₂ = planarVec (a₁ - a₂) (b₁ - b₂) := by
  ext i
  fin_cases i <;> simp

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Squared Euclidean norm `‖planarVec a b‖ ^ 2 = a ^ 2 + b ^ 2`. -/
theorem norm_planarVec_sq (a b : ℝ) :
    ‖planarVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_eq_coords, planarVec_apply_zero, planarVec_apply_one]

private lemma lt_norm_planarVec_sub {a₁ b₁ a₂ b₂ c : ℝ}
    (h : c ^ 2 < (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) :
    c < ‖planarVec a₁ b₁ - planarVec a₂ b₂‖ := by
  have hsq : ‖planarVec a₁ b₁ - planarVec a₂ b₂‖ ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
    rw [planarVec_sub, norm_planarVec_sq]
  by_contra! hle
  have hpow := pow_le_pow_left₀ (norm_nonneg (planarVec a₁ b₁ - planarVec a₂ b₂)) hle 2
  linarith

private lemma norm_planarVec_sub_le {a₁ b₁ a₂ b₂ c : ℝ} (hc : 0 ≤ c)
    (h : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 ≤ c ^ 2) :
    ‖planarVec a₁ b₁ - planarVec a₂ b₂‖ ≤ c := by
  have hsq : ‖planarVec a₁ b₁ - planarVec a₂ b₂‖ ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
    rw [planarVec_sub, norm_planarVec_sq]
  by_contra! hlt
  nlinarith [norm_nonneg (planarVec a₁ b₁ - planarVec a₂ b₂), hc, hsq]

private lemma disjoint_closedBall_one_planarVec {a₁ b₁ a₂ b₂ : ℝ}
    (h : 4 < (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) :
    Disjoint (Metric.closedBall (planarVec a₁ b₁) 1) (Metric.closedBall (planarVec a₂ b₂) 1) := by
  have hlt : (2 : ℝ) < ‖planarVec a₁ b₁ - planarVec a₂ b₂‖ :=
    lt_norm_planarVec_sub (by linarith)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_closedBall_iff_norm] at hx₁ hx₂
  have htri := norm_sub_le_norm_sub_add_norm_sub (planarVec a₁ b₁) x (planarVec a₂ b₂)
  rw [norm_sub_rev (planarVec a₁ b₁) x] at htri
  linarith

private lemma infDist_closedBall_one_planarVec_lt {a b a₁ b₁ a₂ b₂ u : ℝ} (hu : 0 ≤ u)
    (hnear : (a - a₁) ^ 2 + (b - b₁) ^ 2 ≤ u ^ 2)
    (hfar : (u + 2) ^ 2 < (a - a₂) ^ 2 + (b - b₂) ^ 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall (planarVec a b) 1) :
    Metric.infDist x (Metric.closedBall (planarVec a₁ b₁) 1) <
      Metric.infDist x (Metric.closedBall (planarVec a₂ b₂) 1) := by
  rw [mem_closedBall_iff_norm] at hx
  rw [infDist_closedBall_eq_max zero_le_one, infDist_closedBall_eq_max zero_le_one]
  have hle : ‖planarVec a b - planarVec a₁ b₁‖ ≤ u := norm_planarVec_sub_le hu hnear
  have hlt : u + 2 < ‖planarVec a b - planarVec a₂ b₂‖ := lt_norm_planarVec_sub hfar
  have htri₁ := norm_sub_le_norm_sub_add_norm_sub x (planarVec a b) (planarVec a₁ b₁)
  have htri₂ := norm_sub_le_norm_sub_add_norm_sub (planarVec a b) x (planarVec a₂ b₂)
  rw [norm_sub_rev (planarVec a b) x] at htri₂
  have hmax_le : max (‖x - planarVec a₁ b₁‖ - 1) 0 ≤ u := max_le (by linarith) hu
  have hlt_max : u < max (‖x - planarVec a₂ b₂‖ - 1) 0 :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  exact lt_of_le_of_lt hmax_le hlt_max

/-! ### Planar closed-ball UCS family and subproblem intersections -/

/-- Piece counts `(4, 2)` for the planar closed-ball UCS family. -/
def planarPieceCount : Fin 2 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 2

@[simp]
theorem planarPieceCount_zero : planarPieceCount 0 = 4 := rfl

@[simp]
theorem planarPieceCount_one : planarPieceCount 1 = 2 := rfl

/-- Every piece count `planarPieceCount i` is nonzero, enabling numeric literals in
`Fin (planarPieceCount i)`. -/
instance instNeZeroPlanarPieceCount : ∀ i : Fin 2, NeZero (planarPieceCount i)
  | ⟨0, _⟩ => ⟨Nat.succ_ne_zero _⟩
  | ⟨1, _⟩ => ⟨Nat.succ_ne_zero _⟩

/-- Two-set planar UCS family on `EuclideanSpace ℝ (Fin 2)` consisting of four translated unit
closed balls in `planarBallUCS 0` and two translated unit closed balls in `planarBallUCS 1`. -/
noncomputable def planarBallUCS :
    ∀ i : Fin 2, Fin (planarPieceCount i) → Set (EuclideanSpace ℝ (Fin 2))
  | ⟨0, _⟩, ⟨0, _⟩ => Metric.closedBall (planarVec 0 1) 1
  | ⟨0, _⟩, ⟨1, _⟩ => Metric.closedBall (planarVec 0 1) 1 + {planarVec 100 1}
  | ⟨0, _⟩, ⟨2, _⟩ => Metric.closedBall (planarVec 0 1) 1 + {planarVec 200 1}
  | ⟨0, _⟩, ⟨3, _⟩ => Metric.closedBall (planarVec 0 1) 1 + {planarVec (-100) 1}
  | ⟨1, _⟩, ⟨0, _⟩ => Metric.closedBall (planarVec 0 (-1)) 1
  | ⟨1, _⟩, ⟨1, _⟩ => Metric.closedBall (planarVec 0 (-1)) 1 + {planarVec 100 (-1)}

/-- Defining formula for `planarBallUCS 0 0`. -/
theorem planarBallUCS_zero_zero :
    planarBallUCS 0 0 = Metric.closedBall (planarVec 0 1) 1 := rfl

/-- Defining translation formula for `planarBallUCS 0 1`. -/
theorem planarBallUCS_zero_one_def :
    planarBallUCS 0 1 = Metric.closedBall (planarVec 0 1) 1 + {planarVec 100 1} := rfl

/-- Defining translation formula for `planarBallUCS 0 2`. -/
theorem planarBallUCS_zero_two_def :
    planarBallUCS 0 2 = Metric.closedBall (planarVec 0 1) 1 + {planarVec 200 1} := rfl

/-- Defining translation formula for `planarBallUCS 0 3`. -/
theorem planarBallUCS_zero_three_def :
    planarBallUCS 0 3 = Metric.closedBall (planarVec 0 1) 1 + {planarVec (-100) 1} := rfl

/-- Defining formula for `planarBallUCS 1 0`. -/
theorem planarBallUCS_one_zero :
    planarBallUCS 1 0 = Metric.closedBall (planarVec 0 (-1)) 1 := rfl

/-- Defining translation formula for `planarBallUCS 1 1`. -/
theorem planarBallUCS_one_one_def :
    planarBallUCS 1 1 = Metric.closedBall (planarVec 0 (-1)) 1 + {planarVec 100 (-1)} := rfl

/-- Explicit closed-ball representation
`planarBallUCS 0 1 = Metric.closedBall (planarVec 100 2) 1`. -/
theorem planarBallUCS_zero_one :
    planarBallUCS 0 1 = Metric.closedBall (planarVec 100 2) 1 := by
  rw [planarBallUCS_zero_one_def, closedBall_add_singleton, planarVec_add]
  norm_num

/-- Explicit closed-ball representation
`planarBallUCS 0 2 = Metric.closedBall (planarVec 200 2) 1`. -/
theorem planarBallUCS_zero_two :
    planarBallUCS 0 2 = Metric.closedBall (planarVec 200 2) 1 := by
  rw [planarBallUCS_zero_two_def, closedBall_add_singleton, planarVec_add]
  norm_num

/-- Explicit closed-ball representation
`planarBallUCS 0 3 = Metric.closedBall (planarVec (-100) 2) 1`. -/
theorem planarBallUCS_zero_three :
    planarBallUCS 0 3 = Metric.closedBall (planarVec (-100) 2) 1 := by
  rw [planarBallUCS_zero_three_def, closedBall_add_singleton, planarVec_add]
  norm_num

/-- Explicit closed-ball representation
`planarBallUCS 1 1 = Metric.closedBall (planarVec 100 (-2)) 1`. -/
theorem planarBallUCS_one_one :
    planarBallUCS 1 1 = Metric.closedBall (planarVec 100 (-2)) 1 := by
  rw [planarBallUCS_one_one_def, closedBall_add_singleton, planarVec_add]
  norm_num

private lemma unitClosedBall_props (c : EuclideanSpace ℝ (Fin 2)) :
    (Metric.closedBall c 1).Nonempty ∧
      IsClosed (Metric.closedBall c 1) ∧
      Convex ℝ (Metric.closedBall c 1) :=
  ⟨Metric.nonempty_closedBall.mpr zero_le_one, Metric.isClosed_closedBall, convex_closedBall c 1⟩

@[elab_as_elim]
private lemma fin_two_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨_ | _ | n, hi⟩
  · exact h0
  · exact h1
  · omega

@[elab_as_elim]
private lemma fin_planarPieceCount_zero_cases {P : Fin (planarPieceCount 0) → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (j : Fin (planarPieceCount 0)) : P j := by
  rcases j with ⟨_ | _ | _ | _ | n, hj⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · have hj4 : n + 4 < 4 := hj
    omega

@[elab_as_elim]
private lemma fin_planarPieceCount_one_cases {P : Fin (planarPieceCount 1) → Prop}
    (h0 : P 0) (h1 : P 1) (j : Fin (planarPieceCount 1)) : P j := by
  rcases j with ⟨_ | _ | n, hj⟩
  · exact h0
  · exact h1
  · have hj2 : n + 2 < 2 := hj
    omega

/-- The planar closed-ball family `planarBallUCS` is a UCS family. -/
theorem isUCSFamily_planarBallUCS : IsUCSFamily planarBallUCS := by
  refine ⟨by positivity, fun i ↦ ?_⟩
  induction i using fin_two_cases
  · refine ⟨by decide, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · induction j using fin_planarPieceCount_zero_cases
      · rw [planarBallUCS_zero_zero]; exact unitClosedBall_props _
      · rw [planarBallUCS_zero_one]; exact unitClosedBall_props _
      · rw [planarBallUCS_zero_two]; exact unitClosedBall_props _
      · rw [planarBallUCS_zero_three]; exact unitClosedBall_props _
    · revert hjk
      induction j using fin_planarPieceCount_zero_cases <;>
        induction k using fin_planarPieceCount_zero_cases <;> intro hjk
      all_goals try exact (hjk rfl).elim
      all_goals
        try rw [planarBallUCS_zero_zero]
        try rw [planarBallUCS_zero_one]
        try rw [planarBallUCS_zero_two]
        try rw [planarBallUCS_zero_three]
        exact disjoint_closedBall_one_planarVec (by norm_num)
  · refine ⟨by decide, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · induction j using fin_planarPieceCount_one_cases
      · rw [planarBallUCS_one_zero]; exact unitClosedBall_props _
      · rw [planarBallUCS_one_one]; exact unitClosedBall_props _
    · revert hjk
      induction j using fin_planarPieceCount_one_cases <;>
        induction k using fin_planarPieceCount_one_cases <;> intro hjk
      · exact (hjk rfl).elim
      · rw [planarBallUCS_one_zero, planarBallUCS_one_one]
        exact disjoint_closedBall_one_planarVec (by norm_num)
      · rw [planarBallUCS_one_one, planarBallUCS_one_zero]
        exact disjoint_closedBall_one_planarVec (by norm_num)
      · exact (hjk rfl).elim

/-- The first retained convex subproblem `planarBallUCS 0 0 ∩ planarBallUCS 1 0` has the unique
solution `{0}` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarBallUCS_zero_zero_inter_one_zero :
    planarBallUCS 0 0 ∩ planarBallUCS 1 0 = {0} := by
  ext x
  rw [Set.mem_inter_iff, Set.mem_singleton_iff, planarBallUCS_zero_zero, planarBallUCS_one_zero,
    mem_closedBall_iff_norm, mem_closedBall_iff_norm]
  refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, ?_⟩
  · have hsq₁ : x 0 ^ 2 + (x 1 - 1) ^ 2 ≤ 1 := by
      have hn : ‖x - planarVec 0 1‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₁ 2
      have heq := norm_sq_eq_coords (x - planarVec 0 1)
      simp only [PiLp.sub_apply, planarVec_apply_zero, planarVec_apply_one, sub_zero] at heq
      linarith
    have hsq₂ : x 0 ^ 2 + (x 1 + 1) ^ 2 ≤ 1 := by
      have hn : ‖x - planarVec 0 (-1)‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₂ 2
      have heq := norm_sq_eq_coords (x - planarVec 0 (-1))
      simp only [PiLp.sub_apply, planarVec_apply_zero, planarVec_apply_one, sub_zero,
        sub_neg_eq_add] at heq
      linarith
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext k
    fin_cases k
    · exact hx0
    · exact hx1
  · rintro rfl
    rw [← planarVec_zero_zero]
    exact ⟨norm_planarVec_sub_le zero_le_one (by norm_num),
      norm_planarVec_sub_le zero_le_one (by norm_num)⟩

/-- The second retained convex subproblem `planarBallUCS 0 1 ∩ planarBallUCS 1 1` is inconsistent
(`∅`). -/
theorem planarBallUCS_zero_one_inter_one_one :
    planarBallUCS 0 1 ∩ planarBallUCS 1 1 = ∅ := by
  rw [planarBallUCS_zero_one, planarBallUCS_one_one]
  exact Set.disjoint_iff_inter_eq_empty.mp (disjoint_closedBall_one_planarVec (by norm_num))

/-- The full feasible intersection `ucsIntersection planarBallUCS` equals `{0}`. -/
theorem ucsIntersection_planarBallUCS :
    ucsIntersection planarBallUCS = {0} := by
  ext x
  rw [mem_ucsIntersection_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨j, hxj⟩ := mem_ucsLargeSet_iff.mp (hx 0)
    obtain ⟨k, hxk⟩ := mem_ucsLargeSet_iff.mp (hx 1)
    revert hxj hxk
    induction j using fin_planarPieceCount_zero_cases <;>
      induction k using fin_planarPieceCount_one_cases <;> intro hxj hxk
    · exact Set.mem_singleton_iff.mp (planarBallUCS_zero_zero_inter_one_zero ▸ ⟨hxj, hxk⟩)
    · rw [planarBallUCS_zero_zero] at hxj
      rw [planarBallUCS_one_one] at hxk
      exact (Set.disjoint_left.mp (disjoint_closedBall_one_planarVec (by norm_num)) hxj hxk).elim
    · rw [planarBallUCS_zero_one] at hxj
      rw [planarBallUCS_one_zero] at hxk
      exact (Set.disjoint_left.mp (disjoint_closedBall_one_planarVec (by norm_num)) hxj hxk).elim
    · exact (Set.notMem_empty x (planarBallUCS_zero_one_inter_one_one ▸ ⟨hxj, hxk⟩)).elim
    · rw [planarBallUCS_zero_two] at hxj
      rw [planarBallUCS_one_zero] at hxk
      exact (Set.disjoint_left.mp (disjoint_closedBall_one_planarVec (by norm_num)) hxj hxk).elim
    · rw [planarBallUCS_zero_two] at hxj
      rw [planarBallUCS_one_one] at hxk
      exact (Set.disjoint_left.mp (disjoint_closedBall_one_planarVec (by norm_num)) hxj hxk).elim
    · rw [planarBallUCS_zero_three] at hxj
      rw [planarBallUCS_one_zero] at hxk
      exact (Set.disjoint_left.mp (disjoint_closedBall_one_planarVec (by norm_num)) hxj hxk).elim
    · rw [planarBallUCS_zero_three] at hxj
      rw [planarBallUCS_one_one] at hxk
      exact (Set.disjoint_left.mp (disjoint_closedBall_one_planarVec (by norm_num)) hxj hxk).elim
  · subst hx
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarBallUCS 0 0 ∩ planarBallUCS 1 0 :=
      planarBallUCS_zero_zero_inter_one_zero.symm ▸ Set.mem_singleton 0
    intro i
    induction i using fin_two_cases
    · exact mem_ucsLargeSet_iff.mpr ⟨0, h0.1⟩
    · exact mem_ucsLargeSet_iff.mpr ⟨0, h0.2⟩

/-- Feasibility of the planar closed-ball UCS problem:
`(ucsIntersection planarBallUCS).Nonempty`. -/
theorem nonempty_ucsIntersection_planarBallUCS :
    (ucsIntersection planarBallUCS).Nonempty := by
  rw [ucsIntersection_planarBallUCS]
  exact Set.singleton_nonempty 0

/-- Feasibility of the first initial branch `ucsIntersection planarBallUCS ∩ planarBallUCS 0 0`. -/
theorem nonempty_ucsIntersection_inter_zero_planarBallUCS :
    (ucsIntersection planarBallUCS ∩ planarBallUCS 0 0).Nonempty := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarBallUCS 0 0 ∩ planarBallUCS 1 0 :=
    planarBallUCS_zero_zero_inter_one_zero.symm ▸ Set.mem_singleton 0
  refine ⟨0, ?_, h0.1⟩
  rw [ucsIntersection_planarBallUCS]
  exact Set.mem_singleton 0

/-! ### Uniform piece selectivity, piece transitions, and first-sweep pruning -/

private lemma forall_planarPiece_one_ne_zero {P : Fin (planarPieceCount 1) → Prop} (h1 : P 1) :
    ∀ ℓ : Fin (planarPieceCount 1), ℓ ≠ 0 → P ℓ := by
  intro ℓ hℓ
  induction ℓ using fin_planarPieceCount_one_cases
  · exact (hℓ rfl).elim
  · exact h1

private lemma forall_planarPiece_one_ne_one {P : Fin (planarPieceCount 1) → Prop} (h0 : P 0) :
    ∀ ℓ : Fin (planarPieceCount 1), ℓ ≠ 1 → P ℓ := by
  intro ℓ hℓ
  induction ℓ using fin_planarPieceCount_one_cases
  · exact h0
  · exact (hℓ rfl).elim

private lemma infDist_planarBallUCS_zero_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarBallUCS 0 0) :
    ∀ ℓ : Fin (planarPieceCount 1), ℓ ≠ 0 →
      Metric.infDist x (planarBallUCS 1 0) < Metric.infDist x (planarBallUCS 1 ℓ) := by
  refine forall_planarPiece_one_ne_zero ?_
  rw [planarBallUCS_zero_zero] at hx
  rw [planarBallUCS_one_zero, planarBallUCS_one_one]
  exact infDist_closedBall_one_planarVec_lt (u := 2) (by norm_num) (by norm_num) (by norm_num) hx

private lemma infDist_planarBallUCS_zero_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarBallUCS 0 1) :
    ∀ ℓ : Fin (planarPieceCount 1), ℓ ≠ 1 →
      Metric.infDist x (planarBallUCS 1 1) < Metric.infDist x (planarBallUCS 1 ℓ) := by
  refine forall_planarPiece_one_ne_one ?_
  rw [planarBallUCS_zero_one] at hx
  rw [planarBallUCS_one_one, planarBallUCS_one_zero]
  exact infDist_closedBall_one_planarVec_lt (u := 4) (by norm_num) (by norm_num) (by norm_num) hx

private lemma infDist_planarBallUCS_zero_two {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarBallUCS 0 2) :
    ∀ ℓ : Fin (planarPieceCount 1), ℓ ≠ 1 →
      Metric.infDist x (planarBallUCS 1 1) < Metric.infDist x (planarBallUCS 1 ℓ) := by
  refine forall_planarPiece_one_ne_one ?_
  rw [planarBallUCS_zero_two] at hx
  rw [planarBallUCS_one_one, planarBallUCS_one_zero]
  exact infDist_closedBall_one_planarVec_lt (u := 101) (by norm_num) (by norm_num) (by norm_num) hx

private lemma infDist_planarBallUCS_zero_three {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarBallUCS 0 3) :
    ∀ ℓ : Fin (planarPieceCount 1), ℓ ≠ 0 →
      Metric.infDist x (planarBallUCS 1 0) < Metric.infDist x (planarBallUCS 1 ℓ) := by
  refine forall_planarPiece_one_ne_zero ?_
  rw [planarBallUCS_zero_three] at hx
  rw [planarBallUCS_one_zero, planarBallUCS_one_one]
  exact infDist_closedBall_one_planarVec_lt (u := 101) (by norm_num) (by norm_num) (by norm_num) hx

private lemma infDist_planarBallUCS_one_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarBallUCS 1 0) :
    ∀ ℓ : Fin (planarPieceCount 0), ℓ ≠ 0 →
      Metric.infDist x (planarBallUCS 0 0) < Metric.infDist x (planarBallUCS 0 ℓ) := by
  rw [planarBallUCS_one_zero] at hx
  intro ℓ hℓ
  induction ℓ using fin_planarPieceCount_zero_cases
  · exact (hℓ rfl).elim
  · rw [planarBallUCS_zero_zero, planarBallUCS_zero_one]
    exact infDist_closedBall_one_planarVec_lt (u := 2) (by norm_num) (by norm_num) (by norm_num) hx
  · rw [planarBallUCS_zero_zero, planarBallUCS_zero_two]
    exact infDist_closedBall_one_planarVec_lt (u := 2) (by norm_num) (by norm_num) (by norm_num) hx
  · rw [planarBallUCS_zero_zero, planarBallUCS_zero_three]
    exact infDist_closedBall_one_planarVec_lt (u := 2) (by norm_num) (by norm_num) (by norm_num) hx

private lemma infDist_planarBallUCS_one_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarBallUCS 1 1) :
    ∀ ℓ : Fin (planarPieceCount 0), ℓ ≠ 1 →
      Metric.infDist x (planarBallUCS 0 1) < Metric.infDist x (planarBallUCS 0 ℓ) := by
  rw [planarBallUCS_one_one] at hx
  intro ℓ hℓ
  induction ℓ using fin_planarPieceCount_zero_cases
  · rw [planarBallUCS_zero_one, planarBallUCS_zero_zero]
    exact infDist_closedBall_one_planarVec_lt (u := 4) (by norm_num) (by norm_num) (by norm_num) hx
  · exact (hℓ rfl).elim
  · rw [planarBallUCS_zero_one, planarBallUCS_zero_two]
    exact infDist_closedBall_one_planarVec_lt (u := 4) (by norm_num) (by norm_num) (by norm_num) hx
  · rw [planarBallUCS_zero_one, planarBallUCS_zero_three]
    exact infDist_closedBall_one_planarVec_lt (u := 4) (by norm_num) (by norm_num) (by norm_num) hx

/-- The planar closed-ball UCS family `planarBallUCS` satisfies `IsPieceSelective`. -/
theorem isPieceSelective_planarBallUCS : IsPieceSelective planarBallUCS := by
  rw [isPieceSelective_iff_forall_infDist_lt isUCSFamily_planarBallUCS]
  intro i
  induction i using fin_two_cases <;> intro j
  · change ∃ θ : Fin (planarPieceCount 1), ∀ x ∈ planarBallUCS 0 j,
      ∀ ℓ : Fin (planarPieceCount 1), ℓ ≠ θ →
        Metric.infDist x (planarBallUCS 1 θ) < Metric.infDist x (planarBallUCS 1 ℓ)
    induction j using fin_planarPieceCount_zero_cases
    · exact ⟨0, fun _ hx ↦ infDist_planarBallUCS_zero_zero hx⟩
    · exact ⟨1, fun _ hx ↦ infDist_planarBallUCS_zero_one hx⟩
    · exact ⟨1, fun _ hx ↦ infDist_planarBallUCS_zero_two hx⟩
    · exact ⟨0, fun _ hx ↦ infDist_planarBallUCS_zero_three hx⟩
  · change ∃ θ : Fin (planarPieceCount 0), ∀ x ∈ planarBallUCS 1 j,
      ∀ ℓ : Fin (planarPieceCount 0), ℓ ≠ θ →
        Metric.infDist x (planarBallUCS 0 θ) < Metric.infDist x (planarBallUCS 0 ℓ)
    induction j using fin_planarPieceCount_one_cases
    · exact ⟨0, fun _ hx ↦ infDist_planarBallUCS_one_zero hx⟩
    · exact ⟨1, fun _ hx ↦ infDist_planarBallUCS_one_one hx⟩

/-- Piece transition `(0, 0) ↦ 0` for `planarBallUCS`. -/
theorem pieceTransition_planarBallUCS_zero_zero :
    pieceTransition isPieceSelective_planarBallUCS 0 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := (isUCSFamily_planarBallUCS.decomp 0).nonempty 0
  exact pieceTransition_eq_of_infDist_lt isPieceSelective_planarBallUCS hx₀
    (infDist_planarBallUCS_zero_zero hx₀)

/-- Piece transition `(0, 1) ↦ 1` for `planarBallUCS`. -/
theorem pieceTransition_planarBallUCS_zero_one :
    pieceTransition isPieceSelective_planarBallUCS 0 1 = 1 := by
  obtain ⟨x₀, hx₀⟩ := (isUCSFamily_planarBallUCS.decomp 0).nonempty 1
  exact pieceTransition_eq_of_infDist_lt isPieceSelective_planarBallUCS hx₀
    (infDist_planarBallUCS_zero_one hx₀)

/-- Piece transition `(0, 2) ↦ 1` for `planarBallUCS`. -/
theorem pieceTransition_planarBallUCS_zero_two :
    pieceTransition isPieceSelective_planarBallUCS 0 2 = 1 := by
  obtain ⟨x₀, hx₀⟩ := (isUCSFamily_planarBallUCS.decomp 0).nonempty 2
  exact pieceTransition_eq_of_infDist_lt isPieceSelective_planarBallUCS hx₀
    (infDist_planarBallUCS_zero_two hx₀)

/-- Piece transition `(0, 3) ↦ 0` for `planarBallUCS`. -/
theorem pieceTransition_planarBallUCS_zero_three :
    pieceTransition isPieceSelective_planarBallUCS 0 3 = 0 := by
  obtain ⟨x₀, hx₀⟩ := (isUCSFamily_planarBallUCS.decomp 0).nonempty 3
  exact pieceTransition_eq_of_infDist_lt isPieceSelective_planarBallUCS hx₀
    (infDist_planarBallUCS_zero_three hx₀)

/-- Piece transition `(1, 0) ↦ 0` for `planarBallUCS`. -/
theorem pieceTransition_planarBallUCS_one_zero :
    pieceTransition isPieceSelective_planarBallUCS 1 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := (isUCSFamily_planarBallUCS.decomp 1).nonempty 0
  exact pieceTransition_eq_of_infDist_lt isPieceSelective_planarBallUCS hx₀
    (infDist_planarBallUCS_one_zero hx₀)

/-- Piece transition `(1, 1) ↦ 1` for `planarBallUCS`. -/
theorem pieceTransition_planarBallUCS_one_one :
    pieceTransition isPieceSelective_planarBallUCS 1 1 = 1 := by
  obtain ⟨x₀, hx₀⟩ := (isUCSFamily_planarBallUCS.decomp 1).nonempty 1
  exact pieceTransition_eq_of_infDist_lt isPieceSelective_planarBallUCS hx₀
    (infDist_planarBallUCS_one_one hx₀)

/-- First-sweep end piece `0 ↦ 0` for `planarBallUCS`. -/
theorem pucsFirstSweepEndPiece_planarBallUCS_zero :
    pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 0 = 0 :=
  (congrArg (pieceTransition isPieceSelective_planarBallUCS 1)
    pieceTransition_planarBallUCS_zero_zero).trans pieceTransition_planarBallUCS_one_zero

/-- First-sweep end piece `1 ↦ 1` for `planarBallUCS`. -/
theorem pucsFirstSweepEndPiece_planarBallUCS_one :
    pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 1 = 1 :=
  (congrArg (pieceTransition isPieceSelective_planarBallUCS 1)
    pieceTransition_planarBallUCS_zero_one).trans pieceTransition_planarBallUCS_one_one

/-- First-sweep end piece `2 ↦ 1` for `planarBallUCS`. -/
theorem pucsFirstSweepEndPiece_planarBallUCS_two :
    pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 2 = 1 :=
  (congrArg (pieceTransition isPieceSelective_planarBallUCS 1)
    pieceTransition_planarBallUCS_zero_two).trans pieceTransition_planarBallUCS_one_one

/-- First-sweep end piece `3 ↦ 0` for `planarBallUCS`. -/
theorem pucsFirstSweepEndPiece_planarBallUCS_three :
    pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 3 = 0 :=
  (congrArg (pieceTransition isPieceSelective_planarBallUCS 1)
    pieceTransition_planarBallUCS_zero_three).trans pieceTransition_planarBallUCS_one_zero

/-- The first-sweep discarded index set `pucsDiscardedSet` for `planarBallUCS` equals `{2, 3}`
(corresponding to 1-indexed `{3, 4}`). -/
theorem pucsDiscardedSet_planarBallUCS :
    pucsDiscardedSet isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS = {2, 3} := by
  ext ⟨r, hr⟩
  rw [mem_pucsDiscardedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr4 : r < 4 := hr
  rcases r with _ | _ | _ | _ | r
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 0 ≠ 0 ↔
      (0 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 2 ∨
      (0 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 3
    rw [pucsFirstSweepEndPiece_planarBallUCS_zero]
    decide
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 1 ≠ 1 ↔
      (1 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 2 ∨
      (1 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 3
    rw [pucsFirstSweepEndPiece_planarBallUCS_one]
    decide
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 2 ≠ 2 ↔
      (2 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 2 ∨
      (2 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 3
    rw [pucsFirstSweepEndPiece_planarBallUCS_two]
    decide
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 3 ≠ 3 ↔
      (3 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 2 ∨
      (3 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 3
    rw [pucsFirstSweepEndPiece_planarBallUCS_three]
    decide
  · omega

/-- The discarded index set `pucsDiscardedSet` for `planarBallUCS` is not `{0, 1}` (`{0, 1}` is
the 0-indexed retained set rather than the discarded set). -/
theorem pucsDiscardedSet_planarBallUCS_ne :
    pucsDiscardedSet isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS ≠ {0, 1} := by
  intro h
  rw [pucsDiscardedSet_planarBallUCS] at h
  have hmem : (0 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) ∈
      ({0, 1} : Set (Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩))) :=
    Set.mem_insert 0 {1}
  rw [← h] at hmem
  rcases hmem with h02 | h03
  · exact absurd h02 (by decide)
  · exact absurd h03 (by decide)

/-- The first-sweep retained index set `pucsRetainedSet` for `planarBallUCS` equals `{0, 1}`
(corresponding to 1-indexed `{1, 2}`). -/
theorem pucsRetainedSet_planarBallUCS :
    pucsRetainedSet isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS = {0, 1} := by
  ext ⟨r, hr⟩
  rw [mem_pucsRetainedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr4 : r < 4 := hr
  rcases r with _ | _ | _ | _ | r
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 0 = 0 ↔
      (0 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 0 ∨
      (0 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 1
    rw [pucsFirstSweepEndPiece_planarBallUCS_zero]
    decide
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 1 = 1 ↔
      (1 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 0 ∨
      (1 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 1
    rw [pucsFirstSweepEndPiece_planarBallUCS_one]
    decide
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 2 = 2 ↔
      (2 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 0 ∨
      (2 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 1
    rw [pucsFirstSweepEndPiece_planarBallUCS_two]
    decide
  · change pucsFirstSweepEndPiece isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 3 = 3 ↔
      (3 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 0 ∨
      (3 : Fin (planarPieceCount ⟨0, isUCSFamily_planarBallUCS.pos⟩)) = 1
    rw [pucsFirstSweepEndPiece_planarBallUCS_three]
    decide
  · omega

/-! ### Instantiated PUCS convergence on `planarBallUCS` -/

/-- The ball center `planarVec 0 1` belongs to the initial piece `planarBallUCS 0 0`. -/
theorem planarVec_zero_one_mem_planarBallUCS_zero_zero :
    planarVec 0 1 ∈ planarBallUCS 0 0 := by
  rw [planarBallUCS_zero_zero]
  exact Metric.mem_closedBall_self zero_le_one

/-- Every PUCS orbit `y` initialized in `planarBallUCS 0 0` simultaneously satisfies asymptotic
regularity `‖y k - y (k + 1)‖ → 0`, vanishing distance `Metric.infDist (y k) (ucsLargeSet ...) → 0`
to both UCS sets, and norm convergence `y k → 0` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarBallUCS_tendsto_of_isPUCSOrbit {y : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsPUCSOrbit isUCSFamily_planarBallUCS.pos planarBallUCS 0 y) :
    Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun k ↦ Metric.infDist (y k) (ucsLargeSet planarBallUCS i))
        atTop (𝓝 0)) ∧
      Tendsto y atTop (𝓝 0) := by
  obtain ⟨hstep, hdist⟩ :=
    pucs_tendsto_norm_sub_succ_and_infDist isUCSFamily_planarBallUCS
      isPieceSelective_planarBallUCS nonempty_ucsIntersection_inter_zero_planarBallUCS hy
  obtain ⟨xStar, hxStar_mem, hxStar_lim⟩ :=
    exists_mem_and_tendsto_of_isPUCSOrbit_of_properSpace isUCSFamily_planarBallUCS
      isPieceSelective_planarBallUCS nonempty_ucsIntersection_inter_zero_planarBallUCS hy
  have hxStar_zero : xStar = 0 := by
    have hx := hxStar_mem.1
    rwa [ucsIntersection_planarBallUCS, Set.mem_singleton_iff] at hx
  subst hxStar_zero
  exact ⟨hstep, hdist, hxStar_lim⟩

/-- Explicit iterate convergence for `planarBallUCS`: for every `y₀ ∈ planarBallUCS 0 0`, the PUCS
sequence `pucsIter isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 0 y₀` satisfies
asymptotic regularity, vanishing distance to both UCS sets, and norm convergence to `0`. -/
theorem planarBallUCS_pucsIter_tendsto_zero {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ planarBallUCS 0 0) :
    let y := pucsIter isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 0 y₀
    Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun k ↦ Metric.infDist (y k) (ucsLargeSet planarBallUCS i))
        atTop (𝓝 0)) ∧
      Tendsto y atTop (𝓝 0) :=
  planarBallUCS_tendsto_of_isPUCSOrbit
    (isPUCSOrbit_pucsIter isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS hy₀)

/-- Unconditional ground-witness convergence for `planarBallUCS` initialized at the center
`planarVec 0 1 ∈ planarBallUCS 0 0`. -/
theorem planarBallUCS_pucsIter_center_tendsto_zero :
    let y := pucsIter isUCSFamily_planarBallUCS isPieceSelective_planarBallUCS 0 (planarVec 0 1)
    Tendsto (fun k ↦ ‖y k - y (k + 1)‖) atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun k ↦ Metric.infDist (y k) (ucsLargeSet planarBallUCS i))
        atTop (𝓝 0)) ∧
      Tendsto y atTop (𝓝 0) :=
  planarBallUCS_pucsIter_tendsto_zero planarVec_zero_one_mem_planarBallUCS_zero_zero

end Papers.arxiv_2504_04912
