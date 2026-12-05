module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnús M. Halldórsson, Nicolaos Matsakis,
   Pavel Veselý, "Streaming Diameter of High-Dimensional Points", arXiv:2505.16720,
   https://arxiv.org/abs/2505.16720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16720.MinEnclosingBall
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Guarded Ball Cover Data Structure (Section 3 of arXiv:2505.16720)

This module formalizes Algorithm 1 (`alg:ours`) and the analysis of the Guarded Ball Cover
from Section 3 of Halldórsson, Matsakis, and Veselý (`arXiv:2505.16720`):

* `GuardedBall`, `GBCState`, `GBCState.coreset`, `expandedUnion`: the data structure storing
  guarded balls `(center, radius, guard)` and the guard coreset `Q` containing `p₁`.
* `gbcInit`, `gbcStep`, `gbcRun`, `gbcStepOpt`: Algorithm 1 (`alg:ours`).
* **Lemma 2** (`lm:close`): `deleted_ball_subset_closedBall_first` — any ball deleted when a ball
  of radius `r` is added lies inside `Metric.closedBall p₁ (ε ^ 2 * r / 40)`.
* **Lemma 3** (`lm:expon`): `radius_step_ge_of_meb` and `GBCInv.history_expon` — consecutive added
  balls satisfy `r_{i+1} ≥ (1 + ε ^ 2 / 8) * r_i`.
* **Lemma 4** (`lm:small`): `deleted_expansion_subset_later_expansion` — the `(1 + ε)`-expansion
  of any deleted ball is contained in the `(1 + ε / 20)`-expansion (and hence `(1 + ε)`-expansion)
  of every ball created at or after its deletion.
* **Theorem 5** (`th:main`): `guardedBallCover_card_le`, `guardedBallCover_card_le_log`,
  `guardedBallCover_covers`, and `guardedBallCover_main` — after any nonempty stream, `ℬ` holds
  `O((1 / ε ^ 2) * log (1 / ε))` balls (explicitly at most `1 + (9 / ε ^ 2) * log (80 / ε ^ 2)`
  for all `ε ∈ (0, 1]`, and at most `(83 / ε ^ 2) * log (1 / ε)` for `ε ∈ (0, 1 / 2]`), the
  coreset `Q` holds at most `|ℬ| + 1` points, and `S ⊆ (1 + ε)ℬ`.
-/

public section

namespace Papers.arxiv_2505_16720

open scoped BigOperators

/-! ### 1. Data Structure and Algorithm 1 (`alg:ours`) -/

/-- A guarded ball `B = (center, radius, guard)` maintained by the Guarded Ball Cover, where
`guard` is an input point witnessing the creation of `B`. -/
@[ext]
structure GuardedBall (E : Type*) where
  /-- The center of the ball. -/
  center : E
  /-- The radius of the ball. -/
  radius : ℝ
  /-- The input point stored as the guard of the ball. -/
  guard : E

/-- The closed ball represented by a `GuardedBall`. -/
@[expose] def GuardedBall.ball {E : Type*} [PseudoMetricSpace E] (B : GuardedBall E) : Set E :=
  Metric.closedBall B.center B.radius

/-- Membership characterization for `GuardedBall.ball`. -/
theorem GuardedBall.mem_ball_iff {E : Type*} [PseudoMetricSpace E] {B : GuardedBall E} {x : E} :
    x ∈ B.ball ↔ dist x B.center ≤ B.radius :=
  Iff.rfl

/-- `B.ball` is the closed ball centered at `B.center` of radius `B.radius`. -/
theorem GuardedBall.ball_eq_closedBall {E : Type*} [PseudoMetricSpace E] (B : GuardedBall E) :
    B.ball = Metric.closedBall B.center B.radius :=
  rfl

/-- The `(1 + ε)`-expansion of a `GuardedBall`. -/
@[expose] def GuardedBall.expanded {E : Type*} [PseudoMetricSpace E]
    (B : GuardedBall E) (ε : ℝ) : Set E :=
  Metric.closedBall B.center ((1 + ε) * B.radius)

/-- The union of `(1 + ε)`-expansions of a collection of guarded balls, written `(1 + ε)ℬ`. -/
def expandedUnion {E : Type*} [PseudoMetricSpace E]
    (ε : ℝ) (balls : List (GuardedBall E)) : Set E :=
  ⋃ B ∈ balls, B.expanded ε

/-- Characterization of membership in `expandedUnion`. -/
theorem mem_expandedUnion_iff {E : Type*} [PseudoMetricSpace E]
    {ε : ℝ} {balls : List (GuardedBall E)} {p : E} :
    p ∈ expandedUnion ε balls ↔ ∃ B ∈ balls, p ∈ B.expanded ε := by
  simp [expandedUnion]

/-- Streaming state of the Guarded Ball Cover after observing at least one point: the special
first point `p₁` together with the list `balls` of surviving guarded balls (newest first). -/
@[ext]
structure GBCState (E : Type*) where
  /-- The first point `p₁` of the stream, kept permanently in the coreset. -/
  firstPoint : E
  /-- The surviving guarded balls `ℬ`, stored newest-first. -/
  balls : List (GuardedBall E)

/-- The guard coreset `Q = {p₁} ∪ {q | (c, r, q) ∈ ℬ}` stored in a `GBCState`. -/
noncomputable def GBCState.coreset {E : Type*} (st : GBCState E) : Finset E := by
  classical
  exact insert st.firstPoint (st.balls.map (·.guard)).toFinset

/-- `st.firstPoint` always belongs to `st.coreset`. -/
theorem GBCState.firstPoint_mem_coreset {E : Type*} (st : GBCState E) :
    st.firstPoint ∈ st.coreset := by
  classical
  simp [GBCState.coreset]

/-- `st.coreset` is always nonempty. -/
theorem GBCState.coreset_nonempty {E : Type*} (st : GBCState E) :
    st.coreset.Nonempty :=
  ⟨st.firstPoint, st.firstPoint_mem_coreset⟩

/-- Characterization of membership in `st.coreset`. -/
theorem GBCState.mem_coreset_iff {E : Type*} {st : GBCState E} {x : E} :
    x ∈ st.coreset ↔ x = st.firstPoint ∨ ∃ B ∈ st.balls, B.guard = x := by
  classical
  simp [GBCState.coreset]

/-- The number of points stored in `st.coreset` is at most `st.balls.length + 1`. -/
theorem GBCState.coreset_card_le {E : Type*} (st : GBCState E) :
    st.coreset.card ≤ st.balls.length + 1 := by
  classical
  have h1 : st.coreset.card ≤ (st.balls.map (·.guard)).toFinset.card + 1 := by
    simpa [GBCState.coreset] using
      Finset.card_insert_le st.firstPoint (st.balls.map (·.guard)).toFinset
  have h2 : (st.balls.map (·.guard)).toFinset.card ≤ (st.balls.map (·.guard)).length :=
    List.toFinset_card_le _
  simpa only [List.length_map] using h1.trans (Nat.add_le_add_right h2 1)

/-- Initial state after receiving the first point `p₁`: the degenerate ball `(p₁, 0, p₁)`
(equivalent to processing `p₁` starting from an empty collection). -/
@[expose] def gbcInit {E : Type*} (p₁ : E) : GBCState E :=
  ⟨p₁, [⟨p₁, 0, p₁⟩]⟩

/-- The only point in the coreset of `gbcInit p₁` is `p₁`. -/
theorem mem_coreset_gbcInit {E : Type*} (p₁ : E) :
    ∀ x ∈ (gbcInit p₁).coreset, x = p₁ := by
  intro x hx
  rw [GBCState.mem_coreset_iff] at hx
  rcases hx with rfl | ⟨B, hB, rfl⟩
  · rfl
  · simp only [gbcInit, List.mem_singleton] at hB
    rw [hB]

/-- One step of Algorithm 1 (`alg:ours`) on an arriving point `p`. -/
noncomputable def gbcStep {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (st : GBCState E) (p : E) : GBCState E := by
  classical
  by_cases hp : p ∈ expandedUnion ε st.balls
  · exact st
  · let S : Finset E := insert p st.coreset
    have hS : S.Nonempty := Finset.insert_nonempty p st.coreset
    let c : E := finsetMebCenter S hS
    let r : ℝ := finsetMebRadius S hS
    let surviving : List (GuardedBall E) :=
      st.balls.filter (fun B ↦ decide (ε ^ 2 * r / 80 ≤ B.radius))
    exact ⟨st.firstPoint, ⟨c, r, p⟩ :: surviving⟩

/-- One step of Algorithm 1 can only keep previously stored coreset points or add the arriving
point `p`. -/
theorem gbcStep_coreset_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (st : GBCState E) (p : E) :
    ∀ x ∈ (gbcStep ε st p).coreset, x = p ∨ x ∈ st.coreset := by
  intro x hx
  classical
  by_cases hp : p ∈ expandedUnion ε st.balls
  · have heq : gbcStep ε st p = st := by simp [gbcStep, hp]
    rw [heq] at hx
    exact Or.inr hx
  · have hnew : gbcStep ε st p =
        ⟨st.firstPoint,
          ⟨finsetMebCenter (insert p st.coreset) (Finset.insert_nonempty p st.coreset),
           finsetMebRadius (insert p st.coreset) (Finset.insert_nonempty p st.coreset), p⟩ ::
          st.balls.filter (fun B ↦ decide (ε ^ 2 *
            finsetMebRadius (insert p st.coreset) (Finset.insert_nonempty p st.coreset) / 80 ≤
              B.radius))⟩ := by
      simp [gbcStep, hp]
    rw [hnew, GBCState.mem_coreset_iff] at hx
    rcases hx with rfl | ⟨B, hB, rfl⟩
    · exact Or.inr st.firstPoint_mem_coreset
    · simp only [List.mem_cons, List.mem_filter] at hB
      rcases hB with rfl | ⟨hB_old, _⟩
      · exact Or.inl rfl
      · exact Or.inr (GBCState.mem_coreset_iff.mpr (Or.inr ⟨B, hB_old, rfl⟩))

/-- Running Algorithm 1 (`alg:ours`) on a nonempty stream `p₁ :: rest`. -/
@[expose] noncomputable def gbcRun {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (p₁ : E) (rest : List E) : GBCState E :=
  rest.foldl (gbcStep ε) (gbcInit p₁)

/-- Appending a point `p` to a stream applies `gbcStep` to the current state. -/
theorem gbcRun_append_singleton {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (p₁ : E) (xs : List E) (p : E) :
    gbcRun ε p₁ (xs ++ [p]) = gbcStep ε (gbcRun ε p₁ xs) p := by
  simp [gbcRun, List.foldl_append]

/-- Option-wrapped streaming transition starting from `none` before the first point arrives. -/
@[expose] noncomputable def gbcStepOpt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (ost : Option (GBCState E)) (p : E) : Option (GBCState E) :=
  match ost with
  | none => some (gbcInit p)
  | some st => some (gbcStep ε st p)

/-- Running `gbcStepOpt` on a nonempty stream `p₁ :: rest` produces `some (gbcRun ε p₁ rest)`. -/
theorem foldl_gbcStepOpt_cons {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (p₁ : E) (rest : List E) :
    (p₁ :: rest).foldl (gbcStepOpt ε) none = some (gbcRun ε p₁ rest) := by
  have hgen : ∀ (st : GBCState E) (xs : List E),
      xs.foldl (gbcStepOpt ε) (some st) = some (xs.foldl (gbcStep ε) st) := by
    intro st xs
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih => exact ih (gbcStep ε st x)
  exact hgen (gbcInit p₁) rest

/-! ### 2. Standalone Geometric Lemmas (Lemmas 2, 3, and 4) -/

/-- **Lemma 2** (`lm:close` in `arXiv:2505.16720`):
Suppose a ball `B` containing `p₁` is deleted when a ball of radius `r` is added to `ℬ`
(so `B.radius ≤ ε ^ 2 * r / 80`). Then `B` is contained in `Metric.closedBall p₁ (ε ^ 2 * r / 40)`.
-/
theorem deleted_ball_subset_closedBall_first {E : Type*} [PseudoMetricSpace E]
    {p₁ : E} {B : GuardedBall E} {ε r : ℝ}
    (hp₁ : p₁ ∈ B.ball) (hdel : B.radius ≤ ε ^ 2 * r / 80) :
    B.ball ⊆ Metric.closedBall p₁ (ε ^ 2 * r / 40) := by
  intro x hx
  rw [GuardedBall.ball, Metric.mem_closedBall] at hp₁ hx
  rw [Metric.mem_closedBall]
  calc dist x p₁ ≤ dist x B.center + dist B.center p₁ := dist_triangle x B.center p₁
    _ = dist x B.center + dist p₁ B.center := by rw [dist_comm B.center p₁]
    _ ≤ B.radius + B.radius := add_le_add hx hp₁
    _ ≤ ε ^ 2 * r / 40 := by linarith

/-- **Lemma 3** (`lm:expon` in `arXiv:2505.16720`, geometric core):
If `B_i = (c_i, r_i) = MEB(X_i)` and `B_{i+1} = (c_{i+1}, r_{i+1}) = MEB(Q ∪ {p})` where
`p ∉ (1 + ε)B_i` and every point `q' ∈ X_i` has a proxy `q ∈ Q` within distance `ε ^ 2 * r_i / 40`,
then `r_{i+1} ≥ (1 + ε ^ 2 / 8) * r_i` (indeed `≥ (1 + ε ^ 2 / 6) * r_i`). -/
theorem radius_step_ge_of_meb {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {X Q : Finset E} (hX : X.Nonempty) {p : E}
    {c₁ c₂ : E} {r₁ r₂ : ℝ}
    (hB₁ : IsMinEnclosingBall (X : Set E) c₁ r₁)
    (hB₂ : IsMinEnclosingBall (insert p (Q : Set E)) c₂ r₂)
    (hp_out : (1 + ε) * r₁ < dist p c₁)
    (hproxy : ∀ q' ∈ X, ∃ q ∈ Q, dist q q' ≤ ε ^ 2 * r₁ / 40) :
    (1 + ε ^ 2 / 8) * r₁ ≤ r₂ := by
  have hr₁ : 0 ≤ r₁ := hB₁.radius_nonneg
  have hr₂ : 0 ≤ r₂ := hB₂.radius_nonneg
  by_cases hclose : dist c₁ c₂ ≤ 5 * ε * r₁ / 6
  · -- Case 1: `‖c₁ - c₂‖ ≤ 5 ε r₁ / 6` (Figure 1, left).
    have hp_in : dist p c₂ ≤ r₂ := hB₂.dist_le (Set.mem_insert p _)
    have htri : dist p c₁ ≤ dist p c₂ + dist c₂ c₁ := dist_triangle p c₂ c₁
    rw [dist_comm c₂ c₁] at htri
    have hstep : (1 + ε / 6) * r₁ ≤ r₂ := by linarith
    have hεsq : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  · -- Case 2: `‖c₁ - c₂‖ > 5 ε r₁ / 6` (Figure 1, right).
    push Not at hclose
    obtain ⟨q', hq'X, _, hpyth⟩ :=
      exists_boundary_dist_sq_ge_of_isMinEnclosingBall
        (Finset.coe_nonempty.mpr hX) X.finite_toSet.isCompact hB₁ c₂
    have hq'X' : q' ∈ X := Finset.mem_coe.mp hq'X
    obtain ⟨q, hqQ, hqq'⟩ := hproxy q' hq'X'
    have hq_in : dist q c₂ ≤ r₂ :=
      hB₂.dist_le (Set.mem_insert_of_mem p (Finset.mem_coe.mpr hqQ))
    have hc_dist : dist c₂ c₁ > 5 * ε * r₁ / 6 := by rwa [dist_comm]
    have hsq_lb : ((1 + ε ^ 2 / 4) * r₁) ^ 2 ≤ dist c₂ q' ^ 2 := by
      have h1 : (5 * ε * r₁ / 6) ^ 2 + r₁ ^ 2 ≤ dist c₂ q' ^ 2 := by
        have hsqc : (5 * ε * r₁ / 6) ^ 2 ≤ dist c₂ c₁ ^ 2 := by
          have hnn : 0 ≤ 5 * ε * r₁ / 6 := by positivity
          nlinarith [dist_nonneg (x := c₂) (y := c₁)]
        linarith
      have h2 : ((1 + ε ^ 2 / 4) * r₁) ^ 2 ≤ (5 * ε * r₁ / 6) ^ 2 + r₁ ^ 2 := by
        have hε4 : ε ^ 4 ≤ ε ^ 2 := by
          have : ε ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ε]
        have hdiff : ((5 * ε / 6) ^ 2 + 1) - (1 + ε ^ 2 / 4) ^ 2 ≥ 0 := by nlinarith
        have hrew : (5 * ε * r₁ / 6) ^ 2 + r₁ ^ 2 - ((1 + ε ^ 2 / 4) * r₁) ^ 2 =
            (((5 * ε / 6) ^ 2 + 1) - (1 + ε ^ 2 / 4) ^ 2) * r₁ ^ 2 := by ring
        nlinarith [sq_nonneg r₁]
      linarith
    have hdist_q' : (1 + ε ^ 2 / 4) * r₁ ≤ dist c₂ q' := by
      have hnn : 0 ≤ (1 + ε ^ 2 / 4) * r₁ := by positivity
      nlinarith [dist_nonneg (x := c₂) (y := q')]
    have htri : dist c₂ q' ≤ dist c₂ q + dist q q' := dist_triangle c₂ q q'
    rw [dist_comm c₂ q] at htri
    nlinarith [sq_nonneg ε]

/-- **Lemma 4** (`lm:small` in `arXiv:2505.16720`, geometric core):
If a ball `Bhat` containing `p₁` was deleted when a ball of radius `r_k` was added
(`Bhat.radius ≤ ε ^ 2 * r_k / 80`), and `B_i` is any ball containing `p₁` with `r_k ≤ B_i.radius`,
then `(1 + ε)Bhat ⊆ (1 + ε / 20)B_i ⊆ (1 + ε)B_i`. -/
theorem deleted_expansion_subset_tight_later_expansion {E : Type*} [PseudoMetricSpace E]
    {ε r_k : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p₁ : E} {Bhat B_i : GuardedBall E}
    (hp₁_hat : p₁ ∈ Bhat.ball) (hp₁_i : p₁ ∈ B_i.ball)
    (hhat_nn : 0 ≤ Bhat.radius) (hdel : Bhat.radius ≤ ε ^ 2 * r_k / 80)
    (hmono : r_k ≤ B_i.radius) :
    Bhat.expanded ε ⊆ Metric.closedBall B_i.center ((1 + ε / 20) * B_i.radius) := by
  intro x hx
  rw [GuardedBall.expanded, Metric.mem_closedBall] at hx
  rw [GuardedBall.ball, Metric.mem_closedBall] at hp₁_hat hp₁_i
  rw [Metric.mem_closedBall]
  have hri_nn : 0 ≤ B_i.radius := dist_nonneg.trans hp₁_i
  have hrk_nn : 0 ≤ r_k := by
    have : 0 ≤ ε ^ 2 * r_k := by linarith
    exact nonneg_of_mul_nonneg_right this (sq_pos_of_pos hε0)
  have hxp₁ : dist x p₁ ≤ (2 + ε) * Bhat.radius := by
    calc dist x p₁ ≤ dist x Bhat.center + dist Bhat.center p₁ := dist_triangle _ _ _
      _ = dist x Bhat.center + dist p₁ Bhat.center := by rw [dist_comm Bhat.center p₁]
      _ ≤ (1 + ε) * Bhat.radius + Bhat.radius := add_le_add hx hp₁_hat
      _ = (2 + ε) * Bhat.radius := by ring
  have hxp₁_bound : dist x p₁ ≤ ε * B_i.radius / 20 := by
    have h1 : (2 + ε) * Bhat.radius ≤ 3 * (ε ^ 2 * r_k / 80) := by nlinarith
    have h2 : 3 * (ε ^ 2 * r_k / 80) ≤ 4 * (ε * B_i.radius / 80) := by
      have hεsq : ε ^ 2 ≤ ε := by nlinarith
      have hprod : ε ^ 2 * r_k ≤ ε * B_i.radius := by nlinarith
      linarith
    linarith
  calc dist x B_i.center ≤ dist x p₁ + dist p₁ B_i.center := dist_triangle _ _ _
    _ ≤ ε * B_i.radius / 20 + B_i.radius := add_le_add hxp₁_bound hp₁_i
    _ = (1 + ε / 20) * B_i.radius := by ring

/-- **Lemma 4** (`lm:small` in `arXiv:2505.16720`):
The `(1 + ε)`-expansion of a deleted ball `Bhat` is contained in the `(1 + ε)`-expansion of any
subsequent ball `B_i`. -/
theorem deleted_expansion_subset_later_expansion {E : Type*} [PseudoMetricSpace E]
    {ε r_k : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p₁ : E} {Bhat B_i : GuardedBall E}
    (hp₁_hat : p₁ ∈ Bhat.ball) (hp₁_i : p₁ ∈ B_i.ball)
    (hhat_nn : 0 ≤ Bhat.radius) (hdel : Bhat.radius ≤ ε ^ 2 * r_k / 80)
    (hmono : r_k ≤ B_i.radius) :
    Bhat.expanded ε ⊆ B_i.expanded ε := by
  refine (deleted_expansion_subset_tight_later_expansion hε0 hε1 hp₁_hat hp₁_i hhat_nn hdel
    hmono).trans ?_
  have hri_nn : 0 ≤ B_i.radius := dist_nonneg.trans (Metric.mem_closedBall.mp hp₁_i)
  exact Metric.closedBall_subset_closedBall (by nlinarith)

/-! ### 3. Proof-Level Execution Trace and Inductive Invariant -/

/-- A ball together with the exact finite point set `source = Q ∪ {p}` whose MEB created it. -/
@[ext]
structure GBCRecord (E : Type*) where
  /-- The guarded ball added to `ℬ`. -/
  ball : GuardedBall E
  /-- The finite input subset `Q ∪ {p}` whose MEB produced `ball`. -/
  source : Finset E

/-- Full invariant bundle capturing every structural property of `gbcRun ε p₁ rest`, including
the creation history (`history`) and surviving records (`surviving`) in newest-first order. -/
structure GBCTrace {E : Type*} [PseudoMetricSpace E]
    (ε : ℝ) (p₁ : E) (seen : Set E) (st : GBCState E) where
  /-- All ball records ever created during the stream, in newest-first order. -/
  history : List (GBCRecord E)
  /-- Surviving ball records corresponding 1-to-1 with `st.balls`, in newest-first order. -/
  surviving : List (GBCRecord E)
  /-- `st.firstPoint` remains `p₁`. -/
  first_eq : st.firstPoint = p₁
  /-- `p₁` belongs to `seen`. -/
  first_mem_seen : p₁ ∈ seen
  /-- `surviving` maps 1-to-1 onto `st.balls`. -/
  balls_eq : surviving.map (·.ball) = st.balls
  /-- `surviving` is a creation-order-preserving sublist of `history`. -/
  surviving_sublist : surviving.Sublist history
  /-- At least one ball (`(p₁, 0, p₁)`) was created. -/
  history_ne : history ≠ []
  /-- The most recently created ball is always the head of `surviving`. -/
  head_surviving : ∃ tail, surviving = history.head history_ne :: tail
  /-- Every created ball is the exact MEB of its `source ⊆ seen`, containing `p₁` and its guard. -/
  rec_meb : ∀ rec ∈ history,
    rec.source.Nonempty ∧
    IsMinEnclosingBall (rec.source : Set E) rec.ball.center rec.ball.radius ∧
    p₁ ∈ rec.source ∧
    rec.ball.guard ∈ rec.source ∧
    (rec.source : Set E) ⊆ seen
  /-- **Lemma 3** (`lm:expon`): radii grow by at least `1 + ε ^ 2 / 8` along the history. -/
  history_expon : history.Pairwise
    (fun bNew bOld ↦ (1 + ε ^ 2 / 8) * bOld.ball.radius ≤ bNew.ball.radius)
  /-- Every surviving ball satisfies the line-3 survival threshold relative to the latest radius. -/
  surviving_min_radius : ∀ rec ∈ surviving,
    ε ^ 2 * (history.head history_ne).ball.radius / 80 ≤ rec.ball.radius
  /-- Either all surviving balls have positive radius, or only the initial ball exists. -/
  surviving_pos_or_single : (∀ rec ∈ surviving, 0 < rec.ball.radius) ∨ surviving.length = 1
  /-- Every deleted ball has radius strictly below `ε ^ 2 * r_m / 80`. -/
  deleted_close : ∀ rec ∈ history, rec ∉ surviving →
    rec.ball.radius < ε ^ 2 * (history.head history_ne).ball.radius / 80
  /-- Every point from any historical MEB source is either in `Q` or within `ε ^ 2 * r_m / 40` of
  `p₁`. -/
  source_approx_coreset : ∀ rec ∈ history, ∀ x ∈ rec.source,
    x ∈ st.coreset ∨ dist x p₁ ≤ ε ^ 2 * (history.head history_ne).ball.radius / 40
  /-- Every earlier MEB source `K_i` lies in the `(1 + ε)`-expansion of every later ball `B_j`
  (hypothesis (ii) of Theorem `th:chanPathak`). -/
  source_subset_later_expanded : history.Pairwise
    (fun bNew bOld ↦ (bOld.source : Set E) ⊆ bNew.ball.expanded ε)
  /-- **Theorem 5** (`th:main`, coverage): every seen point lies in `(1 + ε)ℬ`. -/
  covers : seen ⊆ expandedUnion ε st.balls

/-- The initial trace on `[p₁]` satisfies `GBCTrace`. -/
private def gbcTraceInit {E : Type*} [NormedAddCommGroup E]
    (ε : ℝ) (p₁ : E) :
    GBCTrace ε p₁ ({p₁} : Set E) (gbcInit p₁) where
  history := [⟨⟨p₁, 0, p₁⟩, {p₁}⟩]
  surviving := [⟨⟨p₁, 0, p₁⟩, {p₁}⟩]
  first_eq := rfl
  first_mem_seen := Set.mem_singleton p₁
  balls_eq := rfl
  surviving_sublist := List.Sublist.refl _
  history_ne := List.cons_ne_nil _ _
  head_surviving := ⟨[], rfl⟩
  rec_meb := by
    intro rec hrec
    simp only [List.mem_singleton] at hrec
    subst hrec
    refine ⟨Finset.singleton_nonempty p₁, ?_, Finset.mem_singleton_self p₁,
      Finset.mem_singleton_self p₁, by simp⟩
    simpa [Finset.coe_singleton] using isMinEnclosingBall_singleton p₁
  history_expon := by simp
  surviving_min_radius := by
    intro rec hrec
    simp only [List.mem_singleton] at hrec
    subst hrec
    simp
  surviving_pos_or_single := Or.inr rfl
  deleted_close := by
    intro rec hrec hnot
    exact absurd hrec hnot
  source_approx_coreset := by
    intro rec hrec x hx
    simp only [List.mem_singleton] at hrec
    subst hrec
    simp only [Finset.mem_singleton] at hx
    rw [hx]
    exact Or.inl (GBCState.firstPoint_mem_coreset _)
  source_subset_later_expanded := by simp
  covers := by
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx, mem_expandedUnion_iff]
    exact ⟨⟨p₁, 0, p₁⟩, by simp [gbcInit], by simp [GuardedBall.expanded]⟩

/-- Helper: every element of `surviving` belongs to `history`. -/
theorem GBCTrace.mem_history_of_mem_surviving {E : Type*} [PseudoMetricSpace E]
    {ε : ℝ} {p₁ : E} {seen : Set E} {st : GBCState E}
    (tr : GBCTrace ε p₁ seen st) {rec : GBCRecord E} (h : rec ∈ tr.surviving) :
    rec ∈ tr.history :=
  tr.surviving_sublist.subset h

/-- Helper: `tr.history.head` has radius at least every historical ball's radius. -/
theorem GBCTrace.radius_le_head {E : Type*} [PseudoMetricSpace E]
    {ε : ℝ} {p₁ : E} {seen : Set E} {st : GBCState E}
    (tr : GBCTrace ε p₁ seen st) {rec : GBCRecord E} (h : rec ∈ tr.history) :
    rec.ball.radius ≤ (tr.history.head tr.history_ne).ball.radius := by
  obtain ⟨hd, tl, hh⟩ := List.exists_cons_of_ne_nil tr.history_ne
  have hhd : tr.history.head tr.history_ne = hd := by simp [hh]
  rw [hhd]
  have hmem : rec = hd ∨ rec ∈ tl := by simpa [hh] using h
  rcases hmem with rfl | htl
  · exact le_rfl
  · have hpw := tr.history_expon
    rw [hh, List.pairwise_cons] at hpw
    have hle := hpw.1 rec htl
    have hnn : 0 ≤ rec.ball.radius := (tr.rec_meb rec h).2.1.radius_nonneg
    nlinarith [sq_nonneg ε]

/-- Advancing a `GBCTrace` across a single call to `gbcStep ε`. -/
private noncomputable def gbcTraceStep {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p₁ : E} {seen : Set E} {st : GBCState E}
    (tr : GBCTrace ε p₁ seen st) (p : E) :
    GBCTrace ε p₁ (insert p seen) (gbcStep ε st p) := by
  classical
  by_cases hp : p ∈ expandedUnion ε st.balls
  · -- Point `p` is covered and discarded; `st` is unchanged.
    have hstep_eq : gbcStep ε st p = st := by simp [gbcStep, hp]
    rw [hstep_eq]
    exact
      { history := tr.history
        surviving := tr.surviving
        first_eq := tr.first_eq
        first_mem_seen := Set.mem_insert_of_mem p tr.first_mem_seen
        balls_eq := tr.balls_eq
        surviving_sublist := tr.surviving_sublist
        history_ne := tr.history_ne
        head_surviving := tr.head_surviving
        rec_meb := fun rec hrec ↦
          let ⟨hne, hmeb, hp1, hg, hsub⟩ := tr.rec_meb rec hrec
          ⟨hne, hmeb, hp1, hg, hsub.trans (Set.subset_insert p seen)⟩
        history_expon := tr.history_expon
        surviving_min_radius := tr.surviving_min_radius
        surviving_pos_or_single := tr.surviving_pos_or_single
        deleted_close := tr.deleted_close
        source_approx_coreset := tr.source_approx_coreset
        source_subset_later_expanded := tr.source_subset_later_expanded
        covers := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx_seen
          · exact hp
          · exact tr.covers hx_seen }
  · -- Point `p` is outside `(1 + ε)ℬ`, so a new ball `Bnew` is created and small balls deleted.
    let S : Finset E := insert p st.coreset
    have hS : S.Nonempty := Finset.insert_nonempty p st.coreset
    let cNew : E := finsetMebCenter S hS
    let rNew : ℝ := finsetMebRadius S hS
    let Bnew : GuardedBall E := ⟨cNew, rNew, p⟩
    let recNew : GBCRecord E := ⟨Bnew, S⟩
    let survNew : List (GBCRecord E) :=
      recNew :: tr.surviving.filter (fun rec ↦ decide (ε ^ 2 * rNew / 80 ≤ rec.ball.radius))
    let stNew : GBCState E :=
      ⟨st.firstPoint, Bnew :: st.balls.filter (fun B ↦ decide (ε ^ 2 * rNew / 80 ≤ B.radius))⟩
    have hstep_eq : gbcStep ε st p = stNew := by
      simp [gbcStep, hp, stNew, Bnew, cNew, rNew, S]
    rw [hstep_eq]
    have hBnew_meb : IsMinEnclosingBall (S : Set E) cNew rNew := isMinEnclosingBall_finsetMeb hS
    have hBnew_meb_ins : IsMinEnclosingBall (insert p (st.coreset : Set E)) cNew rNew := by
      simpa [S, Finset.coe_insert] using hBnew_meb
    have hrNew_nn : 0 ≤ rNew := hBnew_meb.radius_nonneg
    have hp₁_mem_S : p₁ ∈ S :=
      Finset.mem_insert_of_mem (tr.first_eq ▸ st.firstPoint_mem_coreset)
    have hS_sub : (S : Set E) ⊆ insert p seen := by
      intro x hx
      have hx' : x ∈ S := Finset.mem_coe.mp hx
      simp only [S, Finset.mem_insert] at hx'
      rcases hx' with hx_eq | hxQ
      · rw [hx_eq]
        exact Set.mem_insert p seen
      · rw [GBCState.mem_coreset_iff, tr.first_eq] at hxQ
        rcases hxQ with rfl | ⟨B, hB, rfl⟩
        · exact Set.mem_insert_of_mem p tr.first_mem_seen
        · rw [← tr.balls_eq, List.mem_map] at hB
          rcases hB with ⟨rec, hrec, rfl⟩
          have hrec_meb := tr.rec_meb rec (tr.mem_history_of_mem_surviving hrec)
          exact Set.mem_insert_of_mem p
            (hrec_meb.2.2.2.2 (Finset.mem_coe.mpr hrec_meb.2.2.2.1))
    -- Show `p` is outside the `(1 + ε)`-expansion of `hd = tr.history.head`.
    let hd : GBCRecord E := tr.history.head tr.history_ne
    have hhd_mem_hist : hd ∈ tr.history := List.head_mem tr.history_ne
    have hhd_mem_surv : hd ∈ tr.surviving := by
      rcases tr.head_surviving with ⟨tl, htl⟩
      simp [htl, hd]
    have hhd_mem_balls : hd.ball ∈ st.balls := by
      rw [← tr.balls_eq]
      exact List.mem_map_of_mem hhd_mem_surv
    have hp_out_hd : (1 + ε) * hd.ball.radius < dist p hd.ball.center := by
      by_contra hle
      push Not at hle
      exact hp (mem_expandedUnion_iff.mpr ⟨hd.ball, hhd_mem_balls,
        Metric.mem_closedBall.mpr hle⟩)
    -- Lemma 3 (`lm:expon`): `(1 + ε ^ 2 / 8) * hd.ball.radius ≤ rNew`.
    have hexpon_hd : (1 + ε ^ 2 / 8) * hd.ball.radius ≤ rNew := by
      have hhd_meb := tr.rec_meb hd hhd_mem_hist
      have hhd_nn : 0 ≤ hd.ball.radius := hhd_meb.2.1.radius_nonneg
      refine radius_step_ge_of_meb hε0 hε1 hhd_meb.1 hhd_meb.2.1 hBnew_meb_ins hp_out_hd ?_
      intro q' hq'
      rcases tr.source_approx_coreset hd hhd_mem_hist q' hq' with hq'Q | hq'p₁
      · exact ⟨q', hq'Q, by rw [dist_self]; positivity⟩
      · exact ⟨p₁, tr.first_eq ▸ st.firstPoint_mem_coreset, by rwa [dist_comm]⟩
    -- Also `rNew > 0` because `p ≠ p₁` and both lie in `S`.
    have hp_ne_p₁ : p ≠ p₁ := by
      intro heq
      rw [heq] at hp
      exact hp (tr.covers tr.first_mem_seen)
    have hrNew_pos : 0 < rNew := by
      have hd1 : dist p cNew ≤ rNew := hBnew_meb.dist_le (by simp [S])
      have hd2 : dist p₁ cNew ≤ rNew := hBnew_meb.dist_le (Finset.mem_coe.mpr hp₁_mem_S)
      have hdp : 0 < dist p p₁ := dist_pos.mpr hp_ne_p₁
      have htri : dist p p₁ ≤ dist p cNew + dist cNew p₁ := dist_triangle p cNew p₁
      rw [dist_comm cNew p₁] at htri
      linarith
    have hballs_eq_new : survNew.map (·.ball) = stNew.balls := by
      simp only [survNew, stNew, List.map_cons, Bnew, recNew, ← tr.balls_eq, List.filter_map]
      rfl
    have hcoreset_approx_from_old : ∀ x ∈ st.coreset,
        x ∈ stNew.coreset ∨ dist x p₁ ≤ ε ^ 2 * rNew / 40 := by
      intro x hxQ
      rw [GBCState.mem_coreset_iff, tr.first_eq] at hxQ
      rcases hxQ with rfl | ⟨B, hB, rfl⟩
      · exact Or.inl (tr.first_eq ▸ stNew.firstPoint_mem_coreset)
      · by_cases hkeep : ε ^ 2 * rNew / 80 ≤ B.radius
        · left
          rw [GBCState.mem_coreset_iff]
          right
          refine ⟨B, ?_, rfl⟩
          simp only [stNew, List.mem_cons, List.mem_filter, decide_eq_true_eq]
          exact Or.inr ⟨hB, hkeep⟩
        · right
          push Not at hkeep
          rw [← tr.balls_eq, List.mem_map] at hB
          rcases hB with ⟨rec, hrec, rfl⟩
          have hrec_meb := tr.rec_meb rec (tr.mem_history_of_mem_surviving hrec)
          have hp₁_in_B : p₁ ∈ rec.ball.ball :=
            hrec_meb.2.1.subset (Finset.mem_coe.mpr hrec_meb.2.2.1)
          have hg_in_B : rec.ball.guard ∈ rec.ball.ball :=
            hrec_meb.2.1.subset (Finset.mem_coe.mpr hrec_meb.2.2.2.1)
          have hsub := deleted_ball_subset_closedBall_first hp₁_in_B hkeep.le
          exact Metric.mem_closedBall.mp (hsub hg_in_B)
    exact
      { history := recNew :: tr.history
        surviving := survNew
        first_eq := tr.first_eq
        first_mem_seen := Set.mem_insert_of_mem p tr.first_mem_seen
        balls_eq := hballs_eq_new
        surviving_sublist :=
          List.Sublist.cons_cons recNew ((List.filter_sublist).trans tr.surviving_sublist)
        history_ne := List.cons_ne_nil _ _
        head_surviving := ⟨_, rfl⟩
        rec_meb := by
          intro rec hrec
          simp only [List.mem_cons] at hrec
          rcases hrec with rfl | hrec_old
          · exact ⟨hS, hBnew_meb, hp₁_mem_S, Finset.mem_insert_self p _, hS_sub⟩
          · let ⟨hne, hmeb, hp1, hg, hsub⟩ := tr.rec_meb rec hrec_old
            exact ⟨hne, hmeb, hp1, hg, hsub.trans (Set.subset_insert p seen)⟩
        history_expon := by
          rw [List.pairwise_cons]
          refine ⟨fun bOld hbOld ↦ ?_, tr.history_expon⟩
          have hle_hd : bOld.ball.radius ≤ hd.ball.radius := tr.radius_le_head hbOld
          have hfac : 0 ≤ 1 + ε ^ 2 / 8 := by positivity
          have hmul : (1 + ε ^ 2 / 8) * bOld.ball.radius ≤ (1 + ε ^ 2 / 8) * hd.ball.radius :=
            mul_le_mul_of_nonneg_left hle_hd hfac
          exact hmul.trans hexpon_hd
        surviving_min_radius := by
          intro rec hrec
          simp only [survNew, List.mem_cons, List.mem_filter, decide_eq_true_eq,
            List.head_cons] at hrec ⊢
          rcases hrec with rfl | ⟨_, hkeep⟩
          · change ε ^ 2 * rNew / 80 ≤ rNew
            have hεsq : ε ^ 2 ≤ 1 := by nlinarith
            nlinarith
          · exact hkeep
        surviving_pos_or_single := by
          left
          intro rec hrec
          simp only [survNew, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hrec
          rcases hrec with rfl | ⟨_, hkeep⟩
          · exact hrNew_pos
          · have hthr : 0 < ε ^ 2 * rNew / 80 := by positivity
            linarith
        deleted_close := by
          intro rec hrec hnot
          simp only [List.mem_cons, List.head_cons] at hrec ⊢
          rcases hrec with rfl | hrec_old
          · exfalso
            exact hnot (List.mem_cons_self ..)
          · by_cases hwas_surv : rec ∈ tr.surviving
            · by_contra hge
              push Not at hge
              apply hnot
              simp only [survNew, List.mem_cons, List.mem_filter, decide_eq_true_eq]
              exact Or.inr ⟨hwas_surv, hge⟩
            · have hlt_old := tr.deleted_close rec hrec_old hwas_surv
              have hhd_le : hd.ball.radius ≤ rNew := by
                have hhd_nn : 0 ≤ hd.ball.radius :=
                  (tr.rec_meb hd hhd_mem_hist).2.1.radius_nonneg
                nlinarith [sq_nonneg ε]
              have hmul : ε ^ 2 * hd.ball.radius / 80 ≤ ε ^ 2 * rNew / 80 := by
                nlinarith [sq_nonneg ε]
              exact lt_of_lt_of_le hlt_old hmul
        source_approx_coreset := by
          intro rec hrec x hx
          simp only [List.mem_cons, List.head_cons] at hrec ⊢
          rcases hrec with rfl | hrec_old
          · simp only [recNew, S, Finset.mem_insert] at hx
            rcases hx with rfl | hxQ
            · left
              rw [GBCState.mem_coreset_iff]
              exact Or.inr ⟨Bnew, by simp [stNew], rfl⟩
            · exact hcoreset_approx_from_old x hxQ
          · rcases tr.source_approx_coreset rec hrec_old x hx with hxQ | hxp₁
            · exact hcoreset_approx_from_old x hxQ
            · right
              have hhd_nn : 0 ≤ hd.ball.radius :=
                (tr.rec_meb hd hhd_mem_hist).2.1.radius_nonneg
              have hhd_le : hd.ball.radius ≤ rNew := by nlinarith [sq_nonneg ε]
              have hmul : ε ^ 2 * hd.ball.radius / 40 ≤ ε ^ 2 * rNew / 40 := by
                nlinarith [sq_nonneg ε]
              exact hxp₁.trans hmul
        source_subset_later_expanded := by
          rw [List.pairwise_cons]
          refine ⟨fun bOld hbOld ↦ ?_, tr.source_subset_later_expanded⟩
          intro x hx
          have hx' : x ∈ bOld.source := Finset.mem_coe.mp hx
          rcases tr.source_approx_coreset bOld hbOld x hx' with hxQ | hxp₁
          · have hxS : x ∈ S := Finset.mem_insert_of_mem hxQ
            have hdist : dist x cNew ≤ rNew := hBnew_meb.dist_le (Finset.mem_coe.mpr hxS)
            rw [GuardedBall.expanded, Metric.mem_closedBall]
            nlinarith
          · have hp₁_dist : dist p₁ cNew ≤ rNew := hBnew_meb.dist_le (Finset.mem_coe.mpr hp₁_mem_S)
            have hhd_nn : 0 ≤ hd.ball.radius :=
              (tr.rec_meb hd hhd_mem_hist).2.1.radius_nonneg
            have hhd_le : hd.ball.radius ≤ rNew := by nlinarith [sq_nonneg ε]
            have hεsq : ε ^ 2 ≤ ε := by nlinarith
            have hdist_p₁ : dist x p₁ ≤ ε * rNew := by
              have h1 : ε ^ 2 * hd.ball.radius / 40 ≤ ε ^ 2 * rNew / 40 := by
                nlinarith [sq_nonneg ε]
              have h2 : ε ^ 2 * rNew / 40 ≤ ε * rNew := by nlinarith
              linarith
            rw [GuardedBall.expanded, Metric.mem_closedBall]
            calc dist x cNew ≤ dist x p₁ + dist p₁ cNew := dist_triangle x p₁ cNew
              _ ≤ ε * rNew + rNew := add_le_add hdist_p₁ hp₁_dist
              _ = (1 + ε) * rNew := by ring
        covers := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with hx_eq | hx_seen
          · rw [hx_eq, mem_expandedUnion_iff]
            refine ⟨Bnew, by simp [stNew], ?_⟩
            rw [GuardedBall.expanded, Metric.mem_closedBall]
            have hdp : dist p cNew ≤ rNew := hBnew_meb.dist_le (by simp [S])
            nlinarith
          · obtain ⟨B, hB, hxB⟩ := mem_expandedUnion_iff.mp (tr.covers hx_seen)
            by_cases hkeep : ε ^ 2 * rNew / 80 ≤ B.radius
            · rw [mem_expandedUnion_iff]
              refine ⟨B, ?_, hxB⟩
              simp only [stNew, List.mem_cons, List.mem_filter, decide_eq_true_eq]
              exact Or.inr ⟨hB, hkeep⟩
            · push Not at hkeep
              rw [← tr.balls_eq, List.mem_map] at hB
              rcases hB with ⟨rec, hrec, rfl⟩
              have hrec_meb := tr.rec_meb rec (tr.mem_history_of_mem_surviving hrec)
              have hp₁_hat : p₁ ∈ rec.ball.ball :=
                hrec_meb.2.1.subset (Finset.mem_coe.mpr hrec_meb.2.2.1)
              have hp₁_new : p₁ ∈ Bnew.ball :=
                hBnew_meb.subset (Finset.mem_coe.mpr hp₁_mem_S)
              have hsub := deleted_expansion_subset_later_expansion hε0 hε1 hp₁_hat hp₁_new
                hrec_meb.2.1.radius_nonneg hkeep.le le_rfl
              rw [mem_expandedUnion_iff]
              exact ⟨Bnew, by simp [stNew], hsub hxB⟩ }

/-- Every execution `gbcRun ε p₁ rest` with `ε ∈ (0, 1]` admits a full `GBCTrace`. -/
noncomputable def gbcRunTrace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p₁ : E) (rest : List E) :
    GBCTrace ε p₁ {x | x ∈ p₁ :: rest} (gbcRun ε p₁ rest) := by
  have haux : ∀ (seen : Set E) (st : GBCState E) (tr : GBCTrace ε p₁ seen st) (xs : List E),
      GBCTrace ε p₁ (xs.foldl (fun s x ↦ insert x s) seen) (xs.foldl (gbcStep ε) st) := by
    intro seen st tr xs
    induction xs generalizing seen st with
    | nil => exact tr
    | cons x xs ih => exact ih (insert x seen) (gbcStep ε st x) (gbcTraceStep hε0 hε1 tr x)
  have hfold_eq : ∀ (seen : Set E) (xs : List E),
      xs.foldl (fun s x ↦ insert x s) seen = {y | y ∈ xs} ∪ seen := by
    intro seen xs
    induction xs generalizing seen with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (insert x seen)]
      ext y
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_cons]
      tauto
  have hset_eq : rest.foldl (fun s x ↦ insert x s) ({p₁} : Set E) = {x | x ∈ p₁ :: rest} := by
    rw [hfold_eq]
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons]
    tauto
  rw [← hset_eq]
  exact haux ({p₁} : Set E) (gbcInit p₁) (gbcTraceInit ε p₁) rest

/-! ### 4. Theorem 5 (`th:main`): Cardinality and Coverage Bounds -/

/-- Auxiliary geometric-growth lemma: along any list with pairwise ratio `≥ q` (`q ≥ 1`) and
nonnegative entries, the head is at least `q ^ (l.length - 1)` times the last element. -/
private theorem head_ge_pow_mul_last_of_pairwise {q : ℝ} (hq : 1 ≤ q) :
    ∀ (l : List ℝ) (hl : l ≠ []),
      (∀ x ∈ l, 0 ≤ x) →
      l.Pairwise (fun a b ↦ q * b ≤ a) →
      q ^ (l.length - 1) * l.getLast hl ≤ l.head hl := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl
  | cons a tl ih =>
    intro hl hnn hpw
    cases tl with
    | nil => simp
    | cons b tl' =>
      have htl_ne : b :: tl' ≠ [] := List.cons_ne_nil _ _
      rw [List.pairwise_cons] at hpw
      have hab : q * b ≤ a := hpw.1 b (List.mem_cons_self ..)
      have hsub := ih htl_ne (fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)) hpw.2
      simp only [List.length_cons, Nat.add_sub_cancel, List.head_cons,
        List.getLast_cons htl_ne] at hsub ⊢
      calc q ^ (tl'.length + 1) * (b :: tl').getLast htl_ne
          = q * (q ^ tl'.length * (b :: tl').getLast htl_ne) := by rw [pow_succ']; ring
        _ ≤ q * b := mul_le_mul_of_nonneg_left hsub (by linarith)
        _ ≤ a := hab

/-- **Theorem 5** (`th:main`, explicit ball-count bound for all `ε ∈ (0, 1]`):
The number of balls in `ℬ` after running Algorithm 1 on any nonempty stream `p₁ :: rest` is at
most `1 + (9 / ε ^ 2) * Real.log (80 / ε ^ 2)`. -/
theorem guardedBallCover_card_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p₁ : E) (rest : List E) :
    ((gbcRun ε p₁ rest).balls.length : ℝ) ≤ 1 + (9 / ε ^ 2) * Real.log (80 / ε ^ 2) := by
  let tr := gbcRunTrace hε0 hε1 p₁ rest
  have hlen_eq : (gbcRun ε p₁ rest).balls.length = tr.surviving.length := by
    rw [← tr.balls_eq, List.length_map]
  rw [hlen_eq]
  have h80_gt : (1 : ℝ) < 80 / ε ^ 2 := by
    rw [one_lt_div (sq_pos_of_pos hε0)]
    nlinarith
  have hlog_pos : 0 < Real.log (80 / ε ^ 2) := Real.log_pos h80_gt
  rcases tr.surviving_pos_or_single with hall_pos | hlen1
  · let radii : List ℝ := tr.surviving.map (fun rec ↦ rec.ball.radius)
    have hsurv_ne : tr.surviving ≠ [] := by
      rcases tr.head_surviving with ⟨tl, htl⟩
      simp [htl]
    have hradii_ne : radii ≠ [] := by simp [radii, hsurv_ne]
    have hq_ge1 : (1 : ℝ) ≤ 1 + ε ^ 2 / 8 := by nlinarith [sq_nonneg ε]
    have hradii_pw : radii.Pairwise (fun a b ↦ (1 + ε ^ 2 / 8) * b ≤ a) := by
      rw [List.pairwise_map]
      exact tr.history_expon.sublist tr.surviving_sublist
    have hradii_nn : ∀ x ∈ radii, 0 ≤ x := by
      intro x hx
      simp only [radii, List.mem_map] at hx
      rcases hx with ⟨rec, hrec, rfl⟩
      exact (hall_pos rec hrec).le
    have hpow := head_ge_pow_mul_last_of_pairwise hq_ge1 radii hradii_ne hradii_nn hradii_pw
    have hhd_eq : radii.head hradii_ne = (tr.history.head tr.history_ne).ball.radius := by
      rcases tr.head_surviving with ⟨tl, htl⟩
      simp [radii, htl]
    let lastRec : GBCRecord E := tr.surviving.getLast hsurv_ne
    have hlast_mem : lastRec ∈ tr.surviving := List.getLast_mem hsurv_ne
    have hlast_eq : radii.getLast hradii_ne = lastRec.ball.radius := by
      simp [radii, lastRec, List.getLast_map]
    have hlast_pos : 0 < lastRec.ball.radius := hall_pos lastRec hlast_mem
    have hlast_ge :
        ε ^ 2 * (tr.history.head tr.history_ne).ball.radius / 80 ≤ lastRec.ball.radius :=
      tr.surviving_min_radius lastRec hlast_mem
    have hlen_radii : radii.length = tr.surviving.length := List.length_map _
    rw [hhd_eq, hlast_eq, hlen_radii] at hpow
    have hratio : (1 + ε ^ 2 / 8) ^ (tr.surviving.length - 1) ≤ 80 / ε ^ 2 := by
      have h1 : (1 + ε ^ 2 / 8) ^ (tr.surviving.length - 1) * lastRec.ball.radius ≤
          (80 / ε ^ 2) * lastRec.ball.radius := by
        have hhd_le : (tr.history.head tr.history_ne).ball.radius ≤
            (80 / ε ^ 2) * lastRec.ball.radius := by
          have hmul : ε ^ 2 * (tr.history.head tr.history_ne).ball.radius ≤
              80 * lastRec.ball.radius := by linarith
          have hdiv := (le_div_iff₀' (sq_pos_of_pos hε0)).mpr hmul
          calc (tr.history.head tr.history_ne).ball.radius
              ≤ 80 * lastRec.ball.radius / ε ^ 2 := hdiv
            _ = 80 / ε ^ 2 * lastRec.ball.radius := by ring
        exact hpow.trans hhd_le
      exact le_of_mul_le_mul_right h1 hlast_pos
    have hlog_le :
        ((tr.surviving.length - 1 : ℕ) : ℝ) * Real.log (1 + ε ^ 2 / 8) ≤ Real.log (80 / ε ^ 2) := by
      have hpos_lhs : 0 < (1 + ε ^ 2 / 8) ^ (tr.surviving.length - 1) := by positivity
      have hml := Real.log_le_log hpos_lhs hratio
      rwa [Real.log_pow] at hml
    have hlog_lb : ε ^ 2 / 9 ≤ Real.log (1 + ε ^ 2 / 8) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + ε ^ 2 / 8 by positivity)
      have h2 : ε ^ 2 / 9 ≤ 1 - (1 + ε ^ 2 / 8)⁻¹ := by
        have hden : 0 < 1 + ε ^ 2 / 8 := by positivity
        have hden_le : 1 + ε ^ 2 / 8 ≤ 9 / 8 := by nlinarith
        have hrew : 1 - (1 + ε ^ 2 / 8)⁻¹ = (ε ^ 2 / 8) / (1 + ε ^ 2 / 8) := by
          field_simp [hden.ne']
          ring
        rw [hrew, le_div_iff₀ hden]
        nlinarith
      exact h2.trans h1
    have hm_bound : ((tr.surviving.length - 1 : ℕ) : ℝ) * (ε ^ 2 / 9) ≤ Real.log (80 / ε ^ 2) := by
      have hnn : (0 : ℝ) ≤ ((tr.surviving.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_left hlog_lb hnn).trans hlog_le
    have hm_le : ((tr.surviving.length - 1 : ℕ) : ℝ) ≤ (9 / ε ^ 2) * Real.log (80 / ε ^ 2) := by
      have hpos9 : 0 < ε ^ 2 / 9 := by positivity
      have hdiv := (le_div_iff₀ hpos9).mpr hm_bound
      calc ((tr.surviving.length - 1 : ℕ) : ℝ)
          ≤ Real.log (80 / ε ^ 2) / (ε ^ 2 / 9) := hdiv
        _ = (9 / ε ^ 2) * Real.log (80 / ε ^ 2) := by ring
    have h1_le : 1 ≤ tr.surviving.length := List.length_pos_of_ne_nil hsurv_ne
    have hcast : (tr.surviving.length : ℝ) = 1 + ((tr.surviving.length - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1_le, Nat.cast_one]
      ring
    linarith
  · rw [hlen1, Nat.cast_one]
    have : 0 ≤ (9 / ε ^ 2) * Real.log (80 / ε ^ 2) := by positivity
    linarith

/-- **Theorem 5** (`th:main`, asymptotic `O((1 / ε ^ 2) * log (1 / ε))` form for `ε ∈ (0, 1 / 2]`):
For `0 < ε ≤ 1 / 2`, the number of balls in `ℬ` is at most `83 * (1 / ε ^ 2) * Real.log (1 / ε)`
and the number of stored coreset points in `Q` is at most `85 * (1 / ε ^ 2) * Real.log (1 / ε)`. -/
theorem guardedBallCover_card_le_log {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (p₁ : E) (rest : List E) :
    ((gbcRun ε p₁ rest).balls.length : ℝ) ≤ 83 * (1 / ε ^ 2) * Real.log (1 / ε) ∧
    ((gbcRun ε p₁ rest).coreset.card : ℝ) ≤ 85 * (1 / ε ^ 2) * Real.log (1 / ε) := by
  have hε1 : ε ≤ 1 := by linarith
  have hbase := guardedBallCover_card_le hε0 hε1 p₁ rest
  have h2le : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hlog2_le : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log zero_lt_two h2le
  have hlog2_lb : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos zero_lt_two
    norm_num at h
    exact h
  have hlog_inv_pos : 0 < Real.log (1 / ε) := by linarith
  have hlog80_le : Real.log 80 ≤ 7 * Real.log (1 / ε) := by
    have h80 : (80 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have h1 : Real.log 80 ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) := Real.log_le_log (by norm_num) h80
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlog_split : Real.log (80 / ε ^ 2) ≤ 9 * Real.log (1 / ε) := by
    have hrew : 80 / ε ^ 2 = 80 * (1 / ε) ^ (2 : ℕ) := by field_simp [hε0.ne']
    rw [hrew, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith
  have h1_le : (1 : ℝ) ≤ 2 * (1 / ε ^ 2) * Real.log (1 / ε) := by
    have hinv2 : (4 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (1 / ε) := hlog2_lb.trans hlog2_le
    nlinarith
  have hballs : ((gbcRun ε p₁ rest).balls.length : ℝ) ≤
      83 * (1 / ε ^ 2) * Real.log (1 / ε) := by
    have hmul : (9 / ε ^ 2) * Real.log (80 / ε ^ 2) ≤
        81 * (1 / ε ^ 2) * Real.log (1 / ε) := by
      have hpos : 0 ≤ 9 / ε ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hlog_split hpos
      linarith [show (9 / ε ^ 2) * (9 * Real.log (1 / ε)) =
        81 * (1 / ε ^ 2) * Real.log (1 / ε) by ring]
    linarith
  have hcoreset : ((gbcRun ε p₁ rest).coreset.card : ℝ) ≤
      85 * (1 / ε ^ 2) * Real.log (1 / ε) := by
    have hc : ((gbcRun ε p₁ rest).coreset.card : ℝ) ≤
        ((gbcRun ε p₁ rest).balls.length : ℝ) + 1 := by
      exact_mod_cast (gbcRun ε p₁ rest).coreset_card_le
    linarith
  exact ⟨hballs, hcoreset⟩

/-- **Theorem 5** (`th:main`, coverage):
Every point in the stream `p₁ :: rest` lies in the `(1 + ε)`-expansion of `ℬ`. -/
theorem guardedBallCover_covers {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p₁ : E) (rest : List E) :
    ∀ p ∈ p₁ :: rest, p ∈ expandedUnion ε (gbcRun ε p₁ rest).balls := by
  have tr := gbcRunTrace hε0 hε1 p₁ rest
  intro p hp
  exact tr.covers hp

/-- **Theorem 5** (`th:main` in `arXiv:2505.16720`, combined statement):
For any `0 < ε ≤ 1 / 2` and any nonempty stream `p₁ :: rest` in `E`, the Guarded Ball Cover
maintains `ℬ` with at most `83 * (1 / ε ^ 2) * log (1 / ε)` balls (and coreset `Q` with at most
`85 * (1 / ε ^ 2) * log (1 / ε)` points) and satisfies `S ⊆ (1 + ε)ℬ`. -/
theorem guardedBallCover_main {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (p₁ : E) (rest : List E) :
    ((gbcRun ε p₁ rest).balls.length : ℝ) ≤ 83 * (1 / ε ^ 2) * Real.log (1 / ε) ∧
    ((gbcRun ε p₁ rest).coreset.card : ℝ) ≤ 85 * (1 / ε ^ 2) * Real.log (1 / ε) ∧
    ∀ p ∈ p₁ :: rest, p ∈ expandedUnion ε (gbcRun ε p₁ rest).balls :=
  let ⟨h1, h2⟩ := guardedBallCover_card_le_log hε0 hεhalf p₁ rest
  ⟨h1, h2, guardedBallCover_covers hε0 (by linarith) p₁ rest⟩

end Papers.arxiv_2505_16720
