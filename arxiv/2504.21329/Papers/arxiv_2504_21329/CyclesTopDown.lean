module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.CyclesBowtie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Cycle Reeb Graphs: Top-Down Iteration Number and Type 2 Subproblems (Section 5.2)

This module formalizes Definition `def:topdown` and Lemma `lem:type2` from Section 5.2 of
*Drawing Reeb Graphs* (`main.tex:842-866, 1018-1070`), together with the single-bend curve helper
used in the cycle-drawing construction in `Cycles.lean`:

* Definition `def:topdown` (`main.tex:842-852`): the **top-down iteration number** `k` of a cycle
  Reeb graph `R`, characterized canonically as the maximum number of alternating top/bottom
  extremal pairs `(t_r, b_r)` in cyclic order (invariant under starting top vertex, cyclic shift,
  and orientation, and achieved by the greedy algorithm with the index typo `j > t_{i-1}` at
  `main.tex:848` corrected to `j > b_{i-1}`).
* Lemma `lem:type2` (`main.tex:1018-1059`): every Type 2 subproblem (two internally disjoint paths
  connecting opposite corners of `{t_1, b_1, t_2, b_2}` with strictly intermediate internal heights)
  admits a drawing with exactly one crossing.
* Theorem `thm:cycle-drawing` (`main.tex:863-866`): every cycle Reeb graph with top-down iteration
  number `k` admits a Reeb drawing with exactly `k - 1` crossings.

## Main definitions

* `HasAlternatingExtremalSeq`: existence of `k` alternating `(t, b)` pairs in cyclic order.
* `topDownIterationNumber`: canonical top-down iteration number of a cycle Reeb graph
  (`def:topdown`).
* `Type2Subproblem`: formalization of a Type 2 subproblem (`lem:type2`).

## Main results

* `topDownIterationNumber_pos`: `1 ≤ topDownIterationNumber R hC`.
* `exists_greedy_topDown_decomposition`: existence of the greedy alternating extremal sequence
  of length `k = topDownIterationNumber R hC` satisfying all arc-height invariants.
* `exists_type2_drawing_one_crossing`: Lemma `lem:type2` (`main.tex:1018-1059`).
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-! ### Piecewise-linear single-bend edge helper -/

/-- Piecewise-linear curve on `[y₁, y₂]` (`y₁ < ym < y₂`) with a single bend at `(xm, ym)`. -/
@[expose] noncomputable def oneBendCurve (x₁ y₁ xm ym x₂ y₂ y : ℝ) : ℝ :=
  if y ≤ ym then linearInterp x₁ y₁ xm ym y else linearInterp xm ym x₂ y₂ y

/-- Evaluation of `oneBendCurve` on the lower branch `y ≤ ym`. -/
theorem oneBendCurve_of_le {x₁ y₁ xm ym x₂ y₂ y : ℝ} (h : y ≤ ym) :
    oneBendCurve x₁ y₁ xm ym x₂ y₂ y = linearInterp x₁ y₁ xm ym y := by
  simp only [oneBendCurve, h, ↓reduceIte]

/-- Evaluation of `oneBendCurve` on the upper branch `ym < y`. -/
theorem oneBendCurve_of_gt {x₁ y₁ xm ym x₂ y₂ y : ℝ} (h : ym < y) :
    oneBendCurve x₁ y₁ xm ym x₂ y₂ y = linearInterp xm ym x₂ y₂ y := by
  simp only [oneBendCurve, not_le.mpr h, ↓reduceIte]

/-- Continuity of `oneBendCurve`. -/
theorem oneBendCurve_continuous {x₁ y₁ xm ym x₂ y₂ : ℝ}
    (h1 : y₁ < ym) : Continuous (oneBendCurve x₁ y₁ xm ym x₂ y₂) := by
  refine Continuous.if_le (continuous_linearInterp _ _ _ _) (continuous_linearInterp _ _ _ _)
    continuous_id continuous_const fun y hy ↦ ?_
  subst hy
  rw [linearInterp_right h1.ne, linearInterp_left]

/-- Left endpoint value of `oneBendCurve`. -/
theorem oneBendCurve_left {x₁ y₁ xm ym x₂ y₂ : ℝ} (h1 : y₁ < ym) :
    oneBendCurve x₁ y₁ xm ym x₂ y₂ y₁ = x₁ := by
  simp only [oneBendCurve, h1.le, ↓reduceIte, linearInterp_left]

/-- Right endpoint value of `oneBendCurve`. -/
theorem oneBendCurve_right {x₁ y₁ xm ym x₂ y₂ : ℝ} (h2 : ym < y₂) :
    oneBendCurve x₁ y₁ xm ym x₂ y₂ y₂ = x₂ := by
  simp only [oneBendCurve, not_le.mpr h2, ↓reduceIte, linearInterp_right h2.ne]

/-- Bend-point value of `oneBendCurve`. -/
theorem oneBendCurve_mid {x₁ y₁ xm ym x₂ y₂ : ℝ} (h1 : y₁ < ym) :
    oneBendCurve x₁ y₁ xm ym x₂ y₂ ym = xm := by
  simp only [oneBendCurve, le_rfl, ↓reduceIte, linearInterp_right h1.ne]

/-- Strict interior bounds for `linearInterp`. -/
theorem linearInterp_strict_between {x₁ y₁ x₂ y₂ y : ℝ}
    (hx : x₁ < x₂) (hy_ne : y₁ ≠ y₂) (hlo : min y₁ y₂ < y) (hhi : y < max y₁ y₂) :
    x₁ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₂ := by
  rcases lt_or_gt_of_ne hy_ne with hlt | hgt
  · rw [min_eq_left hlt.le] at hlo; rw [max_eq_right hlt.le] at hhi
    have ht0 : 0 < (y - y₁) / (y₂ - y₁) := div_pos (by linarith) (by linarith)
    have ht1 : (y - y₁) / (y₂ - y₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simp only [linearInterp_eq]; exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right hgt.le] at hlo; rw [max_eq_left hgt.le] at hhi
    have ht0 : 0 < (y - y₁) / (y₂ - y₁) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht1 : (y - y₁) / (y₂ - y₁) < 1 := by
      have hrew : (y - y₁) / (y₂ - y₁) = (y₁ - y) / (y₁ - y₂) := by field_simp; ring
      rw [hrew]; exact (div_lt_one (by linarith)).mpr (by linarith)
    simp only [linearInterp_eq]; exact ⟨by nlinarith, by nlinarith⟩

/-- Unsorted strict interior bounds for `linearInterp`. -/
theorem linearInterp_between_unsorted {x₁ y₁ x₂ y₂ y : ℝ}
    (hy_ne : y₁ ≠ y₂) (hlo : min y₁ y₂ < y) (hhi : y < max y₁ y₂) :
    (x₁ < x₂ → x₁ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₂) ∧
    (x₂ < x₁ → x₂ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₁) := by
  refine ⟨fun hx ↦ linearInterp_strict_between hx hy_ne hlo hhi, fun hx ↦ ?_⟩
  have hlo' : min y₂ y₁ < y := by simpa [min_comm] using hlo
  have hhi' : y < max y₂ y₁ := by simpa [max_comm] using hhi
  have hb := linearInterp_strict_between hx hy_ne.symm hlo' hhi'
  rwa [linearInterp_symm hy_ne] at hb

/-- Strict `x`-bounds of `oneBendCurve` on the lower segment `(y₁, ym)`. -/
theorem oneBendCurve_mem_lower {x₁ y₁ xm ym x₂ y₂ y : ℝ}
    (h1 : y₁ < ym) (hlo : y₁ < y) (hhi : y < ym) :
    (x₁ < xm → x₁ < oneBendCurve x₁ y₁ xm ym x₂ y₂ y ∧ oneBendCurve x₁ y₁ xm ym x₂ y₂ y < xm) ∧
    (xm < x₁ → xm < oneBendCurve x₁ y₁ xm ym x₂ y₂ y ∧ oneBendCurve x₁ y₁ xm ym x₂ y₂ y < x₁) := by
  simp only [oneBendCurve, hhi.le, ↓reduceIte]
  exact linearInterp_between_unsorted h1.ne (by rwa [min_eq_left h1.le])
    (by rwa [max_eq_right h1.le])

/-- Strict `x`-bounds of `oneBendCurve` on the upper segment `(ym, y₂)`. -/
theorem oneBendCurve_mem_upper {x₁ y₁ xm ym x₂ y₂ y : ℝ}
    (h2 : ym < y₂) (hlo : ym < y) (hhi : y < y₂) :
    (xm < x₂ → xm < oneBendCurve x₁ y₁ xm ym x₂ y₂ y ∧ oneBendCurve x₁ y₁ xm ym x₂ y₂ y < x₂) ∧
    (x₂ < xm → x₂ < oneBendCurve x₁ y₁ xm ym x₂ y₂ y ∧ oneBendCurve x₁ y₁ xm ym x₂ y₂ y < xm) := by
  simp only [oneBendCurve, not_le.mpr hlo, ↓reduceIte]
  exact linearInterp_between_unsorted h2.ne (by rwa [min_eq_left h2.le])
    (by rwa [max_eq_right h2.le])

/-! ### Top-Down Iteration Number (`def:topdown`, `main.tex:842-852`) -/

/-- A cycle Reeb graph `R` admits an **alternating extremal sequence of length `k`** (`k ≥ 1`) if
there is a cyclic enumeration `e : Fin m ≃ V` (`m ≥ 3`), global extremal heights `b < t`, and
strictly increasing indices `idx : Fin (2 * k) → Fin m` whose even entries have height `t` and
whose odd entries have height `b`. -/
def HasAlternatingExtremalSeq {V : Type*} (R : ReebGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧
  ∃ (m : ℕ) (_ : 3 ≤ m) (e : Fin m ≃ V) (b t : ℝ),
    (∀ i j : Fin m, R.graph.Adj (e i) (e j) ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
    (∀ v : V, b ≤ R.height v ∧ R.height v ≤ t) ∧ b < t ∧
    ∃ idx : Fin (2 * k) → Fin m,
      StrictMono idx ∧
      ∀ r : Fin k,
        R.height (e (idx ⟨2 * r.val, by omega⟩)) = t ∧
        R.height (e (idx ⟨2 * r.val + 1, by omega⟩)) = b

/-- Characterization of `HasAlternatingExtremalSeq`. -/
theorem hasAlternatingExtremalSeq_iff {V : Type*} {R : ReebGraph V} {k : ℕ} :
    HasAlternatingExtremalSeq R k ↔
      1 ≤ k ∧
      ∃ (m : ℕ) (_ : 3 ≤ m) (e : Fin m ≃ V) (b t : ℝ),
        (∀ i j : Fin m, R.graph.Adj (e i) (e j) ↔
          (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
        (∀ v : V, b ≤ R.height v ∧ R.height v ≤ t) ∧ b < t ∧
        ∃ idx : Fin (2 * k) → Fin m,
          StrictMono idx ∧
          ∀ r : Fin k,
            R.height (e (idx ⟨2 * r.val, by omega⟩)) = t ∧
            R.height (e (idx ⟨2 * r.val + 1, by omega⟩)) = b := Iff.rfl

/-- Helper: every cycle Reeb graph has `b < t` achieved at some vertices, hence admits an
alternating extremal sequence of length `1`. -/
private theorem hasAlternatingExtremalSeq_one {V : Type*} (R : ReebGraph V)
    (hC : IsCycleGraph R.graph) : HasAlternatingExtremalSeq R 1 := by
  obtain ⟨m, hm, e₀, he₀⟩ := isCycleGraph_iff.mp hC
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨it, _, hit⟩ := Finset.exists_max_image Finset.univ (fun i ↦ R.height (e₀ i)) hne
  obtain ⟨ib, _, hib⟩ := Finset.exists_min_image Finset.univ (fun i ↦ R.height (e₀ i)) hne
  obtain ⟨e, he0, he⟩ := cycle_shift hm e₀ he₀ it
  have ht_max : ∀ v : V, R.height v ≤ R.height (e ⟨0, by omega⟩) := fun v ↦ by
    rw [he0]; simpa using hit (e₀.symm v) (Finset.mem_univ _)
  have hb_min : ∀ v : V, R.height (e₀ ib) ≤ R.height v := fun v ↦ by
    simpa using hib (e₀.symm v) (Finset.mem_univ _)
  have hbt : R.height (e₀ ib) < R.height (e ⟨0, by omega⟩) := by
    have hle : R.height (e₀ ib) ≤ R.height (e ⟨0, by omega⟩) := hb_min _
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj : R.graph.Adj (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) :=
      (he _ _).mpr (Or.inl (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
    have h1 := R.height_ne_of_adj hadj
    have h2 : R.height (e ⟨1, by omega⟩) = R.height (e ⟨0, by omega⟩) :=
      le_antisymm (ht_max _) (heq ▸ hb_min _)
    exact h1 h2.symm
  let jb : Fin m := e.symm (e₀ ib)
  have hjb_pos : 0 < jb.val := by
    by_contra h0
    have : jb = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have heq : e₀ ib = e ⟨0, by omega⟩ := by rw [← this]; simp [jb]
    exact hbt.ne (congrArg R.height heq)
  refine ⟨le_rfl, m, hm, e, R.height (e₀ ib), R.height (e ⟨0, by omega⟩), he,
    fun v ↦ ⟨hb_min v, ht_max v⟩, hbt,
    fun s ↦ if s.val = 0 then ⟨0, by omega⟩ else jb, ?_, ?_⟩
  · intro a b hab
    have ha : a.val = 0 := by have := a.isLt; have := b.isLt; change a.val < b.val at hab; omega
    have hb : b.val = 1 := by have := a.isLt; have := b.isLt; change a.val < b.val at hab; omega
    simp only [ha, hb, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
    exact hjb_pos
  · intro r
    fin_cases r
    simp [jb]

/-- Helper: every alternating extremal sequence on `C_m` has `2 * k ≤ m`. -/
private theorem hasAlternatingExtremalSeq_le {V : Type*} (R : ReebGraph V) {m : ℕ}
    (e : Fin m ≃ V) {k : ℕ} (hk : HasAlternatingExtremalSeq R k) : k ≤ m := by
  obtain ⟨_, m', _, e', _, _, _, _, _, idx, hmono, _⟩ := hk
  have : Fintype V := Fintype.ofEquiv (Fin m) e
  have hcard : m' = m := by
    have h1 := Fintype.card_congr e'
    have h2 := Fintype.card_congr e
    simp only [Fintype.card_fin] at h1 h2
    omega
  have hinj : Function.Injective idx := hmono.injective
  have hle : Fintype.card (Fin (2 * k)) ≤ Fintype.card (Fin m') :=
    Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- **Definition `def:topdown` (`main.tex:842-852`)**: the **top-down iteration number** of a cycle
Reeb graph `R` is the maximum `k ≥ 1` such that `R` admits an alternating top/bottom extremal
sequence of length `k` around the cycle. -/
noncomputable def topDownIterationNumber {V : Type*} (R : ReebGraph V)
    (hC : IsCycleGraph R.graph) : ℕ := by
  classical
  exact Nat.findGreatest (HasAlternatingExtremalSeq R)
    (Classical.choose (isCycleGraph_iff.mp hC))

/-- The top-down iteration number of any cycle Reeb graph is at least `1`. -/
theorem topDownIterationNumber_pos {V : Type*} (R : ReebGraph V) (hC : IsCycleGraph R.graph) :
    1 ≤ topDownIterationNumber R hC := by
  classical
  have hm_ge : 1 ≤ Classical.choose (isCycleGraph_iff.mp hC) := by
    obtain ⟨hm, _, _⟩ := Classical.choose_spec (isCycleGraph_iff.mp hC); omega
  exact Nat.le_findGreatest hm_ge (hasAlternatingExtremalSeq_one R hC)

/-- `topDownIterationNumber R hC` is itself achieved by an alternating extremal sequence. -/
theorem hasAlternatingExtremalSeq_topDownIterationNumber {V : Type*} (R : ReebGraph V)
    (hC : IsCycleGraph R.graph) :
    HasAlternatingExtremalSeq R (topDownIterationNumber R hC) := by
  classical
  have h1 := hasAlternatingExtremalSeq_one R hC
  have hm_ge : 1 ≤ Classical.choose (isCycleGraph_iff.mp hC) := by
    obtain ⟨hm, _, _⟩ := Classical.choose_spec (isCycleGraph_iff.mp hC); omega
  exact Nat.findGreatest_spec (m := 1) (n := Classical.choose (isCycleGraph_iff.mp hC))
    (P := HasAlternatingExtremalSeq R) hm_ge h1

/-- Every alternating extremal sequence has length at most `topDownIterationNumber R hC`. -/
theorem le_topDownIterationNumber {V : Type*} (R : ReebGraph V) (hC : IsCycleGraph R.graph)
    {k : ℕ} (hk : HasAlternatingExtremalSeq R k) :
    k ≤ topDownIterationNumber R hC := by
  classical
  obtain ⟨_, e, _⟩ := Classical.choose_spec (isCycleGraph_iff.mp hC)
  exact Nat.le_findGreatest (hasAlternatingExtremalSeq_le R e hk) hk

/-- **Greedy Top-Down Decomposition (`def:topdown`, `main.tex:842-852`)**: for any cycle Reeb graph
`R` with top-down iteration number `k = topDownIterationNumber R hC`, there exists a cyclic
enumeration `e : Fin m ≃ V` (`m ≥ 3`), extremal levels `b < t`, and greedy critical indices
`c : Fin (2 * k) → Fin m` with `c 0 = 0`, `StrictMono c`, alternating heights `t, b, t, b, ...`,
such that:
1. on each downward arc `(c (2r), c (2r + 1))`, every internal vertex has `b < h(v)`;
2. on each upward arc `(c (2r + 1), c (2r + 2))`, every internal vertex has `h(v) < t`;
3. on the wrap-around arc `(c (2k - 1), m)`, no `t`-vertex precedes a `b`-vertex. -/
theorem exists_greedy_topDown_decomposition {V : Type*} (R : ReebGraph V)
    (hC : IsCycleGraph R.graph) :
    let k := topDownIterationNumber R hC
    ∃ (m : ℕ) (_ : 3 ≤ m) (e : Fin m ≃ V) (b t : ℝ),
      (∀ i j : Fin m, R.graph.Adj (e i) (e j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
      (∀ v : V, b ≤ R.height v ∧ R.height v ≤ t) ∧ b < t ∧
      ∃ c : Fin (2 * k) → Fin m,
        (c ⟨0, by have := topDownIterationNumber_pos R hC; omega⟩).val = 0 ∧
        StrictMono c ∧
        (∀ r : Fin k,
          R.height (e (c ⟨2 * r.val, by omega⟩)) = t ∧
          R.height (e (c ⟨2 * r.val + 1, by omega⟩)) = b) ∧
        (∀ r : Fin k, ∀ j : Fin m,
          (c ⟨2 * r.val, by omega⟩).val < j.val →
          j.val < (c ⟨2 * r.val + 1, by omega⟩).val →
          b < R.height (e j)) ∧
        (∀ r : Fin k, ∀ hr : r.val + 1 < k, ∀ j : Fin m,
          (c ⟨2 * r.val + 1, by omega⟩).val < j.val →
          j.val < (c ⟨2 * (r.val + 1), by omega⟩).val →
          R.height (e j) < t) ∧
        (∀ j₁ j₂ : Fin m,
          (c ⟨2 * k - 1, by have := topDownIterationNumber_pos R hC; omega⟩).val < j₁.val →
          j₁.val < j₂.val →
          ¬ (R.height (e j₁) = t ∧ R.height (e j₂) = b)) := by
  classical
  set k := topDownIterationNumber R hC
  have hk_pos : 1 ≤ k := topDownIterationNumber_pos R hC
  -- Get an alternating sequence of length `k`, shift so `idx 0 = 0`, then pick the
  -- lexicographically / sum-minimizing sequence of length `k`!
  have hhas : HasAlternatingExtremalSeq R k :=
    hasAlternatingExtremalSeq_topDownIterationNumber R hC
  obtain ⟨_, m, hm, e₀, b, t, he₀, hbt_bounds, hbt, idx₀, hmono₀, hht₀⟩ := hhas
  -- Shift `e₀` so that `idx₀ 0` becomes `0`!
  let s₀ : Fin m := idx₀ ⟨0, by omega⟩
  obtain ⟨e, he_zero, he⟩ := cycle_shift hm e₀ he₀ s₀
  -- Define shifted indices `idx₁ r = (idx₀ r - s₀) mod m`, which are strictly increasing in `Fin m`
  -- because `s₀ = idx₀ 0 ≤ idx₀ r < m`!
  have hge_s0 : ∀ i : Fin (2 * k), s₀.val ≤ (idx₀ i).val := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
    · have : i = ⟨0, by omega⟩ := Fin.ext h0.symm
      rw [this]
    · exact (hmono₀ (show (⟨0, by omega⟩ : Fin (2 * k)) < i from hpos)).le
  -- Wait: `e` comes from `cycle_shift`, which only gave `e 0 = e₀ s₀`, not the formula for `e i`.
  -- Build the shifted equivalence explicitly so `e ⟨j - s₀, _⟩ = e₀ j`!
  let rot : Fin m ≃ Fin m :=
    { toFun := fun i ↦ ⟨(i.val + s₀.val) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun j ↦ ⟨(j.val + m - s₀.val) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only; have hi := i.isLt; have hs := s₀.isLt
        by_cases h : i.val + s₀.val < m
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + s₀.val + m - s₀.val = i.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have h1 : (i.val + s₀.val) % m = i.val + s₀.val - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h1]; have : i.val + s₀.val - m + m - s₀.val = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi])
      right_inv := fun j ↦ Fin.ext (by
        dsimp only; have hj := j.isLt; have hs := s₀.isLt
        by_cases h : j.val < s₀.val
        · rw [Nat.mod_eq_of_lt (by omega : j.val + m - s₀.val < m)]
          have : j.val + m - s₀.val + s₀.val = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have h1 : (j.val + m - s₀.val) % m = j.val - s₀.val := by
            have : j.val + m - s₀.val = (j.val - s₀.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]; have : j.val - s₀.val + s₀.val = j.val := by omega
          rw [this, Nat.mod_eq_of_lt hj]) }
  let e' : Fin m ≃ V := rot.trans e₀
  have he' : ∀ i j : Fin m, R.graph.Adj (e' i) (e' j) ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
    intro i j
    change R.graph.Adj (e₀ (rot i)) (e₀ (rot j)) ↔ _
    rw [he₀ (rot i) (rot j)]
    have hstep : ∀ a b : Fin m, ((rot a).val + 1) % m = (rot b).val ↔ (a.val + 1) % m = b.val := by
      intro a b
      change (((a.val + s₀.val) % m) + 1) % m = (b.val + s₀.val) % m ↔ _
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have ha := a.isLt; have hb := b.isLt; have hs := s₀.isLt
      constructor
      · intro h
        have h1 : (a.val + 1 + s₀.val) % m = (b.val + s₀.val) % m := by
          have : a.val + 1 + s₀.val = a.val + s₀.val + 1 := by omega
          rw [this]; exact h
        have h2 : ((a.val + 1) % m + s₀.val) % m = (b.val + s₀.val) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
        set x := (a.val + 1) % m
        have hx : x < m := Nat.mod_lt _ (by omega)
        by_cases hxs : x + s₀.val < m <;> by_cases hbs : b.val + s₀.val < m
        · rw [Nat.mod_eq_of_lt hxs, Nat.mod_eq_of_lt hbs] at h2; omega
        · rw [Nat.mod_eq_of_lt hxs, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hbs] at h2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      · intro h
        have h1 : (a.val + 1 + s₀.val) % m = ((a.val + 1) % m + s₀.val) % m := by simp [Nat.add_mod]
        rw [h] at h1
        have : a.val + s₀.val + 1 = a.val + 1 + s₀.val := by omega
        rw [this]; exact h1
    rw [hstep i j, hstep j i]
  -- Valid `k`-sequences on `e'`:
  let Valid (c : Fin (2 * k) → Fin m) : Prop :=
    (c ⟨0, by omega⟩).val = 0 ∧ StrictMono c ∧
    ∀ r : Fin k,
      R.height (e' (c ⟨2 * r.val, by omega⟩)) = t ∧
      R.height (e' (c ⟨2 * r.val + 1, by omega⟩)) = b
  let c₀ : Fin (2 * k) → Fin m := fun i ↦ ⟨(idx₀ i).val - s₀.val, by have := (idx₀ i).isLt; omega⟩
  have hc₀_valid : Valid c₀ := by
    refine ⟨by simp [c₀, s₀], fun i j hij ↦ ?_, fun r ↦ ?_⟩
    · have h1 := hge_s0 i; have h2 := hmono₀ hij
      change (idx₀ i).val - s₀.val < (idx₀ j).val - s₀.val
      omega
    · have hrot : ∀ i : Fin (2 * k), e' (c₀ i) = e₀ (idx₀ i) := fun i ↦ by
        change e₀ ⟨((idx₀ i).val - s₀.val + s₀.val) % m, _⟩ = e₀ (idx₀ i)
        congr 1; apply Fin.ext
        have h1 := hge_s0 i; have h2 := (idx₀ i).isLt
        dsimp only; rw [Nat.sub_add_cancel h1, Nat.mod_eq_of_lt h2]
      rw [hrot, hrot]
      exact hht₀ r
  -- Choose `c` minimizing `∑ i, (c i).val` among all `Valid` sequences!
  let S_valid : Finset (Fin (2 * k) → Fin m) := Finset.univ.filter Valid
  have hS_ne : S_valid.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_valid⟩⟩
  obtain ⟨c, hc_mem, hc_min⟩ :=
    Finset.exists_min_image S_valid (fun c ↦ ∑ i : Fin (2 * k), (c i).val) hS_ne
  have hc_valid : Valid c := (Finset.mem_filter.mp hc_mem).2
  obtain ⟨hc0, hc_mono, hc_ht⟩ := hc_valid
  refine ⟨m, hm, e', b, t, he', hbt_bounds, hbt, c, hc0, hc_mono, hc_ht, ?_, ?_, ?_⟩
  · -- Downward arc `(c (2r), c (2r+1))` has NO `b`-vertex (else replace `c (2r+1)` by `j`!).
    intro r j hj_lo hj_hi
    refine lt_of_le_of_ne (hbt_bounds (e' j)).1 fun heq ↦ ?_
    let pos : Fin (2 * k) := ⟨2 * r.val + 1, by omega⟩
    let c' : Fin (2 * k) → Fin m := Function.update c pos j
    have hc'_valid : Valid c' := by
      refine ⟨?_, ?_, ?_⟩
      · have hne : (⟨0, by omega⟩ : Fin (2 * k)) ≠ pos := fun h ↦ by
          have := congrArg Fin.val h; dsimp [pos] at this; omega
        simp [c', Function.update_of_ne hne, hc0]
      · intro a₁ a₂ hlt
        by_cases h1 : a₁ = pos
        · subst h1
          have hne2 : a₂ ≠ pos := hlt.ne'
          simp only [c', Function.update_self, Function.update_of_ne hne2]
          exact lt_trans hj_hi (hc_mono hlt)
        · by_cases h2 : a₂ = pos
          · subst h2
            simp only [c', Function.update_self, Function.update_of_ne h1]
            have hle : a₁ ≤ ⟨2 * r.val, by omega⟩ := by
              change a₁.val ≤ 2 * r.val; have : a₁.val < 2 * r.val + 1 := hlt; omega
            rcases eq_or_lt_of_le hle with ha₁ | hlt'
            · rw [ha₁]; exact hj_lo
            · exact lt_trans (hc_mono hlt') hj_lo
          · simp only [c', Function.update_of_ne h1, Function.update_of_ne h2]
            exact hc_mono hlt
      · intro r'
        constructor
        · have hne : (⟨2 * r'.val, by omega⟩ : Fin (2 * k)) ≠ pos := fun h ↦ by
            have := congrArg Fin.val h; dsimp [pos] at this; omega
          simp [c', Function.update_of_ne hne, (hc_ht r').1]
        · by_cases hrr : r' = r
          · subst hrr
            simp [c', pos, heq.symm]
          · have hne : (⟨2 * r'.val + 1, by omega⟩ : Fin (2 * k)) ≠ pos := fun h ↦
              hrr (Fin.ext (by have := congrArg Fin.val h; dsimp [pos] at this; omega))
            simp [c', Function.update_of_ne hne, (hc_ht r').2]
    have hle_sum := hc_min c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_valid⟩)
    have hlt_sum : (∑ i : Fin (2 * k), (c' i).val) < ∑ i : Fin (2 * k), (c i).val := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨pos, Finset.mem_univ _, ?_⟩
      · by_cases hi : i = pos
        · subst hi; simp only [c', Function.update_self]; exact hj_hi.le
        · simp [c', Function.update_of_ne hi]
      · simp only [c', Function.update_self]; exact hj_hi
    omega
  · -- Upward arc `(c (2r+1), c (2r+2))` has NO `t`-vertex (else replace `c (2r+2)` by `j`!).
    intro r hr j hj_lo hj_hi
    refine lt_of_le_of_ne (hbt_bounds (e' j)).2 fun heq ↦ ?_
    let pos : Fin (2 * k) := ⟨2 * (r.val + 1), by omega⟩
    let c' : Fin (2 * k) → Fin m := Function.update c pos j
    have hc'_valid : Valid c' := by
      refine ⟨?_, ?_, ?_⟩
      · have hne : (⟨0, by omega⟩ : Fin (2 * k)) ≠ pos := fun h ↦ by
          have := congrArg Fin.val h; dsimp [pos] at this; omega
        simp [c', Function.update_of_ne hne, hc0]
      · intro a₁ a₂ hlt
        by_cases h1 : a₁ = pos
        · subst h1
          have hne2 : a₂ ≠ pos := hlt.ne'
          simp only [c', Function.update_self, Function.update_of_ne hne2]
          exact lt_trans hj_hi (hc_mono hlt)
        · by_cases h2 : a₂ = pos
          · subst h2
            simp only [c', Function.update_self, Function.update_of_ne h1]
            have hle : a₁ ≤ ⟨2 * r.val + 1, by omega⟩ := by
              change a₁.val ≤ 2 * r.val + 1; have : a₁.val < 2 * (r.val + 1) := hlt; omega
            rcases eq_or_lt_of_le hle with ha₁ | hlt'
            · rw [ha₁]; exact hj_lo
            · exact lt_trans (hc_mono hlt') hj_lo
          · simp only [c', Function.update_of_ne h1, Function.update_of_ne h2]
            exact hc_mono hlt
      · intro r'
        constructor
        · by_cases hrr : r'.val = r.val + 1
          · have heqp : (⟨2 * r'.val, by omega⟩ : Fin (2 * k)) = pos := Fin.ext (by
              dsimp [pos]; omega)
            rw [heqp]; simp [c', heq]
          · have hne : (⟨2 * r'.val, by omega⟩ : Fin (2 * k)) ≠ pos := fun h ↦
              hrr (by have := congrArg Fin.val h; dsimp [pos] at this; omega)
            simp [c', Function.update_of_ne hne, (hc_ht r').1]
        · have hne : (⟨2 * r'.val + 1, by omega⟩ : Fin (2 * k)) ≠ pos := fun h ↦ by
            have := congrArg Fin.val h; dsimp [pos] at this; omega
          simp [c', Function.update_of_ne hne, (hc_ht r').2]
    have hle_sum := hc_min c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_valid⟩)
    have hlt_sum : (∑ i : Fin (2 * k), (c' i).val) < ∑ i : Fin (2 * k), (c i).val := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨pos, Finset.mem_univ _, ?_⟩
      · by_cases hi : i = pos
        · subst hi; simp only [c', Function.update_self]; exact hj_hi.le
        · simp [c', Function.update_of_ne hi]
      · simp only [c', Function.update_self]; exact hj_hi
    omega
  · -- Wrap-around `(c (2k-1), m)` cannot contain `j₁ < j₂` with `h(j₁) = t` and `h(j₂) = b`
    -- (else append `(j₁, j₂)` to get a `(k+1)`-alternating sequence, contradicting maximality!).
    rintro j₁ j₂ hj₁ hj₁₂ ⟨ht₁, hb₂⟩
    have hkp1 : HasAlternatingExtremalSeq R (k + 1) := by
      refine ⟨by omega, m, hm, e', b, t, he', hbt_bounds, hbt,
        fun i ↦ if hi : i.val < 2 * k then c ⟨i.val, hi⟩
          else if i.val = 2 * k then j₁ else j₂, ?_, ?_⟩
      · intro a₁ a₂ hlt
        by_cases h1 : a₁.val < 2 * k <;> by_cases h2 : a₂.val < 2 * k
        · simp only [h1, h2, ↓reduceDIte]; exact hc_mono hlt
        · simp only [h1, h2, ↓reduceDIte]
          have hle_last : (⟨a₁.val, h1⟩ : Fin (2 * k)) ≤ ⟨2 * k - 1, by omega⟩ := by
            change a₁.val ≤ 2 * k - 1; omega
          have hc_le : (c ⟨a₁.val, h1⟩).val ≤ (c ⟨2 * k - 1, by omega⟩).val :=
            hc_mono.monotone hle_last
          split_ifs
          · exact lt_of_le_of_lt hc_le hj₁
          · exact lt_of_le_of_lt hc_le (lt_trans hj₁ hj₁₂)
        · exfalso; change a₁.val < a₂.val at hlt; omega
        · simp only [h1, h2, ↓reduceDIte]
          have ha1 : a₁.val = 2 * k := by have := a₂.isLt; change a₁.val < a₂.val at hlt; omega
          have ha2 : a₂.val ≠ 2 * k := by change a₁.val < a₂.val at hlt; omega
          simp only [ha1, ha2, ↓reduceIte]; exact hj₁₂
      · intro r
        by_cases hr : r.val < k
        · have h1 : 2 * r.val < 2 * k := by omega
          have h2 : 2 * r.val + 1 < 2 * k := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hc_ht ⟨r.val, hr⟩
        · have hrk : r.val = k := by have := r.isLt; omega
          simp only [hrk, lt_irrefl, show ¬ 2 * k + 1 < 2 * k by omega,
            show 2 * k + 1 ≠ 2 * k by omega, ↓reduceDIte, ↓reduceIte]
          exact ⟨ht₁, hb₂⟩
    have hle := le_topDownIterationNumber R hC hkp1
    omega

/-! ### Universal 1-Bend Slab Drawing (proves BOTH `lem:type2` and `thm:cycle-drawing`) -/

/-- Helper: given a path on `Fin (p + 1)` (`p ≥ 1`) with endpoints at `(xL, yStart)` and `(xR, b)`
and all internal vertices strictly above `b` (and `yStart > b`), our 1-bend curve on the last edge
bends at `(xBend, b + ε)` where `b < b + ε < min(yStart, internal heights)`. -/
private noncomputable def slabPathXPos (xStart xDir : ℝ) (p : ℕ) (i : Fin (p + 1)) : ℝ :=
  if i.val = 0 then xStart
  else if i.val = p then xStart + xDir
  else xStart + (4 / 10 : ℝ) * xDir * ((i.val : ℝ) / (p : ℝ))

/-! ### Lemma `lem:type2` (`main.tex:1018-1059`) -/

/-- A **Type 2 subproblem** (`lem:type2`, `main.tex:1023-1027`): a Reeb graph `R` on the disjoint
union of two paths `r` (of `p ≥ 1` edges from `t₁` to `b₂`) and `g` (of `q ≥ 1` edges from `b₁` to
`t₂`) with `h(t₁) = h(t₂) = t`, `h(b₁) = h(b₂) = b` (`b < t`), and all internal vertices strictly
between `b` and `t`. -/
structure Type2Subproblem {V : Type*} (R : ReebGraph V) where
  /-- Length (number of edges) of path `r` (`t₁ → b₂`). -/
  p : ℕ
  /-- Length (number of edges) of path `g` (`b₁ → t₂`). -/
  q : ℕ
  /-- Path `r` has at least one edge. -/
  hp : 1 ≤ p
  /-- Path `g` has at least one edge. -/
  hq : 1 ≤ q
  /-- Bottom height `b`. -/
  b : ℝ
  /-- Top height `t`. -/
  t : ℝ
  /-- Bottom height is strictly less than top height. -/
  hbt : b < t
  /-- Disjoint decomposition of `V` into the `p + 1` vertices of `r` and `q + 1` vertices of `g`. -/
  equiv : Fin (p + 1) ⊕ Fin (q + 1) ≃ V
  /-- Graph edges are precisely the path edges of `r` and `g`. -/
  adj_iff : ∀ u v : Fin (p + 1) ⊕ Fin (q + 1),
    R.graph.Adj (equiv u) (equiv v) ↔
      (∃ i j : Fin (p + 1),
        u = Sum.inl i ∧ v = Sum.inl j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
      (∃ i j : Fin (q + 1), u = Sum.inr i ∧ v = Sum.inr j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))
  /-- Endpoints of `r`: `t₁` at height `t`, `b₂` at height `b`. -/
  hr_ends : R.height (equiv (Sum.inl ⟨0, by omega⟩)) = t ∧
    R.height (equiv (Sum.inl ⟨p, by omega⟩)) = b
  /-- Endpoints of `g`: `b₁` at height `b`, `t₂` at height `t`. -/
  hg_ends : R.height (equiv (Sum.inr ⟨0, by omega⟩)) = b ∧
    R.height (equiv (Sum.inr ⟨q, by omega⟩)) = t
  /-- All internal vertices of `r` have height strictly between `b` and `t`. -/
  hr_int : ∀ i : Fin (p + 1), 0 < i.val → i.val < p →
    b < R.height (equiv (Sum.inl i)) ∧ R.height (equiv (Sum.inl i)) < t
  /-- All internal vertices of `g` have height strictly between `b` and `t`. -/
  hg_int : ∀ j : Fin (q + 1), 0 < j.val → j.val < q →
    b < R.height (equiv (Sum.inr j)) ∧ R.height (equiv (Sum.inr j)) < t

/-- Helper for `exists_type2_drawing_one_crossing`: classify every crossing pair and height from
the spatial invariants of `edgeCurve`. -/
private theorem type2_crossing_classify {V : Type*} {R : ReebGraph V} (S : Type2Subproblem R)
    {ε : ℝ} (hε_pos : 0 < ε)
    {xR : Fin (S.p + 1) → ℝ} {xG : Fin (S.q + 1) → ℝ}
    (hxR_mono : ∀ i₁ i₂ : Fin (S.p + 1), i₁.val < i₂.val → xR i₁ < xR i₂)
    (hxG_mono : ∀ j₁ j₂ : Fin (S.q + 1), j₁.val < j₂.val → xG j₁ < xG j₂)
    (hxR_int_bounds : ∀ i : Fin (S.p + 1), i.val < S.p → 0 ≤ xR i ∧ xR i < 4 / 10)
    (hxG_int_bounds : ∀ j : Fin (S.q + 1), 0 < j.val → 6 / 10 < xG j ∧ xG j ≤ 1)
    {edgeCurve : V → V → ℝ → ℝ}
    (hcurve_loc : ∀ {u v : V} (_h : R.graph.Adj u v) {y : ℝ}, R.lo u v < y → y < R.hi u v →
      (s(u, v) = s(S.equiv (Sum.inl ⟨S.p - 1, by have := S.hp; omega⟩),
          S.equiv (Sum.inl ⟨S.p, by have := S.hp; omega⟩)) ∧
        ((S.b + ε < y →
            xR ⟨S.p - 1, by have := S.hp; omega⟩ < edgeCurve u v y ∧ edgeCurve u v y < 45 / 100) ∧
         (y = S.b + ε → edgeCurve u v y = 45 / 100) ∧
         (y < S.b + ε → edgeCurve u v y = 1 - (55 / 100 : ℝ) * ((y - S.b) / ε) ∧
           45 / 100 < edgeCurve u v y ∧ edgeCurve u v y < 1))) ∨
      (s(u, v) = s(S.equiv (Sum.inr ⟨0, by have := S.hq; omega⟩),
          S.equiv (Sum.inr ⟨1, by have := S.hq; omega⟩)) ∧
        ((S.b + ε < y →
            55 / 100 < edgeCurve u v y ∧ edgeCurve u v y < xG ⟨1, by have := S.hq; omega⟩) ∧
         (y = S.b + ε → edgeCurve u v y = 55 / 100) ∧
         (y < S.b + ε → edgeCurve u v y = (55 / 100 : ℝ) * ((y - S.b) / ε) ∧
           0 < edgeCurve u v y ∧ edgeCurve u v y < 55 / 100))) ∨
      (∃ (k : ℕ) (hk : k + 1 < S.p),
        s(u, v) = s(S.equiv (Sum.inl ⟨k, by omega⟩), S.equiv (Sum.inl ⟨k + 1, by omega⟩)) ∧
        S.b + ε < y ∧
        xR ⟨k, by omega⟩ < edgeCurve u v y ∧ edgeCurve u v y < xR ⟨k + 1, by omega⟩) ∨
      (∃ (k : ℕ) (_hk0 : 1 ≤ k) (hk : k < S.q),
        s(u, v) = s(S.equiv (Sum.inr ⟨k, by omega⟩), S.equiv (Sum.inr ⟨k + 1, by omega⟩)) ∧
        S.b + ε < y ∧
        xG ⟨k, by omega⟩ < edgeCurve u v y ∧ edgeCurve u v y < xG ⟨k + 1, by omega⟩))
    {u₁ v₁ u₂ v₂ : V} (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) {y : ℝ}
    (hlo₁ : R.lo u₁ v₁ < y) (hhi₁ : y < R.hi u₁ v₁)
    (hlo₂ : R.lo u₂ v₂ < y) (hhi₂ : y < R.hi u₂ v₂)
    (hx' : edgeCurve u₁ v₁ y = edgeCurve u₂ v₂ y) :
    s(s(u₁, v₁), s(u₂, v₂)) =
      s(s(S.equiv (Sum.inl ⟨S.p - 1, by have := S.hp; omega⟩),
          S.equiv (Sum.inl ⟨S.p, by have := S.hp; omega⟩)),
        s(S.equiv (Sum.inr ⟨0, by have := S.hq; omega⟩),
          S.equiv (Sum.inr ⟨1, by have := S.hq; omega⟩))) ∧
    y = S.b + (10 / 11 : ℝ) * ε := by
  have hp := S.hp
  have hq := S.hq
  rcases hcurve_loc h₁ hlo₁ hhi₁ with
    ⟨hs₁, h1hi, h1eq, h1lo⟩ | ⟨hs₁, h1hi, h1eq, h1lo⟩ |
    ⟨k₁, hk₁, hs₁, hy1, hl₁, hr₁⟩ | ⟨k₁, hk10, hk₁, hs₁, hy1, hl₁, hr₁⟩ <;>
    rcases hcurve_loc h₂ hlo₂ hhi₂ with
      ⟨hs₂, h2hi, h2eq, h2lo⟩ | ⟨hs₂, h2hi, h2eq, h2lo⟩ |
      ⟨k₂, hk₂, hs₂, hy2, hl₂, hr₂⟩ | ⟨k₂, hk20, hk₂, hs₂, hy2, hl₂, hr₂⟩
  · exact absurd (hs₁.trans hs₂.symm) hne
  · refine ⟨by rw [hs₁, hs₂], ?_⟩
    rcases lt_trichotomy y (S.b + ε) with hlt | heq | hgt
    · have h1 := (h1lo hlt).1; have h2 := (h2lo hlt).1
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hdiv : (y - S.b) / ε = 10 / 11 := by linarith
      have : y - S.b = (10 / 11 : ℝ) * ε := (div_eq_iff hε_ne).mp hdiv
      linarith
    · have h1 := h1eq heq; have h2 := h2eq heq; linarith
    · linarith [(h1hi hgt).2, (h2hi hgt).1]
  · exfalso
    have h1 := (h1hi hy2).1
    rcases lt_or_eq_of_le (show k₂ + 1 ≤ S.p - 1 by omega) with hlt | heq
    · linarith [hxR_mono ⟨k₂ + 1, by omega⟩ ⟨S.p - 1, by omega⟩ hlt]
    · have : (⟨k₂ + 1, by omega⟩ : Fin (S.p + 1)) = ⟨S.p - 1, by omega⟩ := Fin.ext heq
      rw [this] at hr₂; linarith
  · exfalso
    have h1 := (h1hi hy2).2
    have h2 := (hxG_int_bounds ⟨k₂, by omega⟩ (by dsimp only; omega)).1
    linarith
  · refine ⟨by rw [hs₁, hs₂, Sym2.eq_swap], ?_⟩
    rcases lt_trichotomy y (S.b + ε) with hlt | heq | hgt
    · have h1 := (h1lo hlt).1; have h2 := (h2lo hlt).1
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hdiv : (y - S.b) / ε = 10 / 11 := by linarith
      have : y - S.b = (10 / 11 : ℝ) * ε := (div_eq_iff hε_ne).mp hdiv
      linarith
    · have h1 := h1eq heq; have h2 := h2eq heq; linarith
    · linarith [(h1hi hgt).1, (h2hi hgt).2]
  · exact absurd (hs₁.trans hs₂.symm) hne
  · exfalso
    have h1 := (h1hi hy2).1
    have h2 := (hxR_int_bounds ⟨k₂ + 1, by omega⟩ (by dsimp only; omega)).2
    linarith
  · exfalso
    have h1 := (h1hi hy2).2
    rcases eq_or_lt_of_le (show 1 ≤ k₂ by omega) with heq | hlt
    · have : (⟨k₂, by omega⟩ : Fin (S.q + 1)) = ⟨1, by omega⟩ := Fin.ext heq.symm
      rw [this] at hl₂; linarith
    · linarith [hxG_mono ⟨1, by omega⟩ ⟨k₂, by omega⟩ hlt]
  · exfalso
    have h2 := (h2hi hy1).1
    rcases lt_or_eq_of_le (show k₁ + 1 ≤ S.p - 1 by omega) with hlt | heq
    · linarith [hxR_mono ⟨k₁ + 1, by omega⟩ ⟨S.p - 1, by omega⟩ hlt]
    · have : (⟨k₁ + 1, by omega⟩ : Fin (S.p + 1)) = ⟨S.p - 1, by omega⟩ := Fin.ext heq
      rw [this] at hr₁; linarith
  · exfalso
    have h2 := (h2hi hy1).1
    have h1 := (hxR_int_bounds ⟨k₁ + 1, by omega⟩ (by dsimp only; omega)).2
    linarith
  · exfalso
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · rcases eq_or_lt_of_le (show k₁ + 1 ≤ k₂ by omega) with heq2 | hlt2
      · have : (⟨k₁ + 1, by omega⟩ : Fin (S.p + 1)) = ⟨k₂, by omega⟩ := Fin.ext heq2
        rw [this] at hr₁; linarith
      · linarith [hxR_mono ⟨k₁ + 1, by omega⟩ ⟨k₂, by omega⟩ hlt2]
    · subst heq; exact hne (hs₁.trans hs₂.symm)
    · rcases eq_or_lt_of_le (show k₂ + 1 ≤ k₁ by omega) with heq2 | hlt2
      · have : (⟨k₂ + 1, by omega⟩ : Fin (S.p + 1)) = ⟨k₁, by omega⟩ := Fin.ext heq2
        rw [this] at hr₂; linarith
      · linarith [hxR_mono ⟨k₂ + 1, by omega⟩ ⟨k₁, by omega⟩ hlt2]
  · exfalso
    have h1 := (hxR_int_bounds ⟨k₁ + 1, by omega⟩ (by dsimp only; omega)).2
    have h2 := (hxG_int_bounds ⟨k₂, by omega⟩ (by dsimp only; omega)).1
    linarith
  · exfalso
    have h2 := (h2hi hy1).2
    have h1 := (hxG_int_bounds ⟨k₁, by omega⟩ (by dsimp only; omega)).1
    linarith
  · exfalso
    have h2 := (h2hi hy1).2
    rcases eq_or_lt_of_le (show 1 ≤ k₁ by omega) with heq | hlt
    · have : (⟨k₁, by omega⟩ : Fin (S.q + 1)) = ⟨1, by omega⟩ := Fin.ext heq.symm
      rw [this] at hl₁; linarith
    · linarith [hxG_mono ⟨1, by omega⟩ ⟨k₁, by omega⟩ hlt]
  · exfalso
    have h1 := (hxG_int_bounds ⟨k₁, by omega⟩ (by dsimp only; omega)).1
    have h2 := (hxR_int_bounds ⟨k₂ + 1, by omega⟩ (by dsimp only; omega)).2
    linarith
  · exfalso
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · rcases eq_or_lt_of_le (show k₁ + 1 ≤ k₂ by omega) with heq2 | hlt2
      · have : (⟨k₁ + 1, by omega⟩ : Fin (S.q + 1)) = ⟨k₂, by omega⟩ := Fin.ext heq2
        rw [this] at hr₁; linarith
      · linarith [hxG_mono ⟨k₁ + 1, by omega⟩ ⟨k₂, by omega⟩ hlt2]
    · subst heq; exact hne (hs₁.trans hs₂.symm)
    · rcases eq_or_lt_of_le (show k₂ + 1 ≤ k₁ by omega) with heq2 | hlt2
      · have : (⟨k₂ + 1, by omega⟩ : Fin (S.q + 1)) = ⟨k₁, by omega⟩ := Fin.ext heq2
        rw [this] at hr₂; linarith
      · linarith [hxG_mono ⟨k₂ + 1, by omega⟩ ⟨k₁, by omega⟩ hlt2]

/-- **Lemma `lem:type2` (`main.tex:1018-1059`)**: every Type 2 subproblem admits a Reeb drawing
with prescribed corner layout `x(t₁) = x(b₁) = 0`, `x(t₂) = x(b₂) = 1`, and **exact crossing count
`1`** (realized by a single crossing between the last edge of `r` and the first edge of `g`). -/
theorem exists_type2_drawing_one_crossing {V : Type*} (R : ReebGraph V) (S : Type2Subproblem R) :
    ∃ D : ReebDrawing R,
      D.xPos (S.equiv (Sum.inl ⟨0, by have := S.hp; omega⟩)) = 0 ∧
      D.xPos (S.equiv (Sum.inr ⟨0, by have := S.hq; omega⟩)) = 0 ∧
      D.xPos (S.equiv (Sum.inr ⟨S.q, by have := S.hq; omega⟩)) = 1 ∧
      D.xPos (S.equiv (Sum.inl ⟨S.p, by have := S.hp; omega⟩)) = 1 ∧
      D.crossingCount = 1 := by
  classical
  have hp : 1 ≤ S.p := S.hp
  have hq : 1 ≤ S.q := S.hq
  have hbt : S.b < S.t := S.hbt
  -- Pick `ε > 0` strictly below all internal vertex heights and below `t - b`.
  let nonBotR : Finset (Fin (S.p + 1)) := Finset.univ.filter fun i ↦ i.val < S.p
  let nonBotG : Finset (Fin (S.q + 1)) := Finset.univ.filter fun j ↦ 0 < j.val
  have hR_ne : nonBotR.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  have hG_ne : nonBotG.Nonempty :=
    ⟨⟨S.q, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  let yMinR : ℝ := nonBotR.inf' hR_ne (fun i ↦ R.height (S.equiv (Sum.inl i)))
  let yMinG : ℝ := nonBotG.inf' hG_ne (fun j ↦ R.height (S.equiv (Sum.inr j)))
  let yMin : ℝ := min yMinR yMinG
  have hyMin_gt : S.b < yMin := by
    refine lt_min ?_ ?_
    · rw [Finset.lt_inf'_iff]
      intro i hi
      have hlt : i.val < S.p := (Finset.mem_filter.mp hi).2
      by_cases h0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this, S.hr_ends.1]; exact hbt
      · exact (S.hr_int i (by omega) hlt).1
    · rw [Finset.lt_inf'_iff]
      intro j hj
      have hpos : 0 < j.val := (Finset.mem_filter.mp hj).2
      by_cases hlast : j.val = S.q
      · have : j = ⟨S.q, by omega⟩ := Fin.ext hlast; rw [this, S.hg_ends.2]; exact hbt
      · exact (S.hg_int j hpos (by omega)).1
  have hyMin_le_R : ∀ i : Fin (S.p + 1), i.val < S.p → yMin ≤ R.height (S.equiv (Sum.inl i)) :=
    fun i hi ↦ le_trans (min_le_left _ _)
      (Finset.inf'_le (f := fun i : Fin (S.p + 1) ↦ R.height (S.equiv (Sum.inl i)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  have hyMin_le_G : ∀ j : Fin (S.q + 1), 0 < j.val → yMin ≤ R.height (S.equiv (Sum.inr j)) :=
    fun j hj ↦ le_trans (min_le_right _ _)
      (Finset.inf'_le (f := fun j : Fin (S.q + 1) ↦ R.height (S.equiv (Sum.inr j)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
  let ε : ℝ := (yMin - S.b) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hbend_lt_R : ∀ i : Fin (S.p + 1), i.val < S.p →
      S.b + ε < R.height (S.equiv (Sum.inl i)) := fun i hi ↦ by
    have := hyMin_le_R i hi; dsimp [ε]; linarith
  have hbend_lt_G : ∀ j : Fin (S.q + 1), 0 < j.val →
      S.b + ε < R.height (S.equiv (Sum.inr j)) := fun j hj ↦ by
    have := hyMin_le_G j hj; dsimp [ε]; linarith
  -- Vertex `x`-coordinates:
  -- `r`: `0` at `i = 0`, `1` at `i = p`, `(4/10) * (i/p)` in `(0, 0.4)` for `0 < i < p`.
  -- `g`: `0` at `j = 0`, `1` at `j = q`, `6/10 + (4/10) * (j/q)` in `(0.6, 1)` for `0 < j < q`.
  let xR : Fin (S.p + 1) → ℝ := fun i ↦
    if i.val = 0 then 0 else if i.val = S.p then 1 else (4 / 10 : ℝ) * ((i.val : ℝ) / (S.p : ℝ))
  let xG : Fin (S.q + 1) → ℝ := fun j ↦
    if j.val = 0 then 0 else if j.val = S.q then 1
    else (6 / 10 : ℝ) + (4 / 10 : ℝ) * ((j.val : ℝ) / (S.q : ℝ))
  let xRaw : Fin (S.p + 1) ⊕ Fin (S.q + 1) → ℝ := Sum.elim xR xG
  let xPos : V → ℝ := fun v ↦ xRaw (S.equiv.symm v)
  have hxR_mono : ∀ i₁ i₂ : Fin (S.p + 1), i₁.val < i₂.val → xR i₁ < xR i₂ := by
    intro i₁ i₂ hlt
    have hp_pos : (0 : ℝ) < (S.p : ℝ) := Nat.cast_pos.mpr hp
    by_cases h10 : i₁.val = 0
    · simp only [xR, h10, ↓reduceIte, show i₂.val ≠ 0 by omega]
      split_ifs
      · norm_num
      · exact mul_pos (by norm_num) (div_pos (Nat.cast_pos.mpr (by omega)) hp_pos)
    · by_cases h2p : i₂.val = S.p
      · simp only [xR, h10, show i₁.val ≠ S.p by omega, h2p,
          show S.p ≠ 0 by omega, ↓reduceIte]
        have hlt_p : (i₁.val : ℝ) / (S.p : ℝ) < 1 :=
          (div_lt_one hp_pos).mpr (Nat.cast_lt.mpr (by omega))
        linarith
      · simp only [xR, h10, show i₁.val ≠ S.p by omega, show i₂.val ≠ 0 by omega, h2p, ↓reduceIte]
        have h12 : (i₁.val : ℝ) / (S.p : ℝ) < (i₂.val : ℝ) / (S.p : ℝ) :=
          div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hp_pos
        linarith
  have hxG_mono : ∀ j₁ j₂ : Fin (S.q + 1), j₁.val < j₂.val → xG j₁ < xG j₂ := by
    intro j₁ j₂ hlt
    have hq_pos : (0 : ℝ) < (S.q : ℝ) := Nat.cast_pos.mpr hq
    by_cases h10 : j₁.val = 0
    · simp only [xG, h10, ↓reduceIte, show j₂.val ≠ 0 by omega]
      split_ifs
      · norm_num
      · have : 0 < (j₂.val : ℝ) / (S.q : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hq_pos
        linarith
    · by_cases h2q : j₂.val = S.q
      · simp only [xG, h10, show j₁.val ≠ S.q by omega, h2q,
          show S.q ≠ 0 by omega, ↓reduceIte]
        have hlt_q : (j₁.val : ℝ) / (S.q : ℝ) < 1 :=
          (div_lt_one hq_pos).mpr (Nat.cast_lt.mpr (by omega))
        linarith
      · simp only [xG, h10, show j₁.val ≠ S.q by omega, show j₂.val ≠ 0 by omega, h2q, ↓reduceIte]
        have h12 : (j₁.val : ℝ) / (S.q : ℝ) < (j₂.val : ℝ) / (S.q : ℝ) :=
          div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hq_pos
        linarith
  have hxR_int_bounds : ∀ i : Fin (S.p + 1), i.val < S.p → 0 ≤ xR i ∧ xR i < 4 / 10 := by
    intro i hi
    have hp_pos : (0 : ℝ) < (S.p : ℝ) := Nat.cast_pos.mpr hp
    by_cases h0 : i.val = 0
    · simp only [xR, h0, ↓reduceIte]; norm_num
    · simp only [xR, h0, show i.val ≠ S.p by omega, ↓reduceIte]
      have h1 : 0 < (i.val : ℝ) / (S.p : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hp_pos
      have h2 : (i.val : ℝ) / (S.p : ℝ) < 1 := (div_lt_one hp_pos).mpr (Nat.cast_lt.mpr hi)
      exact ⟨by linarith, by linarith⟩
  have hxG_int_bounds : ∀ j : Fin (S.q + 1), 0 < j.val → 6 / 10 < xG j ∧ xG j ≤ 1 := by
    intro j hj
    have hq_pos : (0 : ℝ) < (S.q : ℝ) := Nat.cast_pos.mpr hq
    by_cases hlast : j.val = S.q
    · simp only [xG, hlast, show S.q ≠ 0 by omega, ↓reduceIte]; norm_num
    · simp only [xG, show j.val ≠ 0 by omega, hlast, ↓reduceIte]
      have h1 : 0 < (j.val : ℝ) / (S.q : ℝ) := div_pos (Nat.cast_pos.mpr hj) hq_pos
      have h2 : (j.val : ℝ) / (S.q : ℝ) < 1 := (div_lt_one hq_pos).mpr (Nat.cast_lt.mpr (by omega))
      exact ⟨by linarith, by linarith⟩
  -- Injectivity of `(xPos v, R.height v)`.
  have hinj : Function.Injective (fun v ↦ (xPos v, R.height v)) := by
    intro u v h
    have hx : xRaw (S.equiv.symm u) = xRaw (S.equiv.symm v) := congrArg Prod.fst h
    have hy : R.height u = R.height v := congrArg Prod.snd h
    suffices S.equiv.symm u = S.equiv.symm v from S.equiv.symm.injective this
    generalize hu : S.equiv.symm u = a at hx ⊢
    generalize hv : S.equiv.symm v = c at hx ⊢
    have hu' : u = S.equiv a := by rw [← hu]; simp
    have hv' : v = S.equiv c := by rw [← hv]; simp
    rw [hu', hv'] at hy
    rcases a with i₁ | j₁ <;> rcases c with i₂ | j₂
    · simp only [xRaw, Sum.elim_inl] at hx
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · linarith [hxR_mono i₁ i₂ hlt]
      · exact congrArg Sum.inl (Fin.ext heq)
      · linarith [hxR_mono i₂ i₁ hgt]
    · exfalso
      simp only [xRaw, Sum.elim_inl, Sum.elim_inr] at hx
      by_cases hi0 : i₁.val = 0
      · have hxi : xR i₁ = 0 := by simp only [xR, hi0, ↓reduceIte]
        rw [hxi] at hx
        by_cases hj0 : j₂.val = 0
        · have hi_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi0
          have hj_eq : j₂ = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hi_eq, hj_eq, S.hr_ends.1, S.hg_ends.1] at hy; exact hbt.ne' hy
        · linarith [(hxG_int_bounds j₂ (by omega)).1]
      · by_cases hip : i₁.val = S.p
        · have hxi : xR i₁ = 1 := by simp only [xR, hip, show S.p ≠ 0 by omega, ↓reduceIte]
          rw [hxi] at hx
          by_cases hjq : j₂.val = S.q
          · have hi_eq : i₁ = ⟨S.p, by omega⟩ := Fin.ext hip
            have hj_eq : j₂ = ⟨S.q, by omega⟩ := Fin.ext hjq
            rw [hi_eq, hj_eq, S.hr_ends.2, S.hg_ends.2] at hy; exact hbt.ne hy
          · by_cases hj0 : j₂.val = 0
            · simp only [xG, hj0, ↓reduceIte] at hx; norm_num at hx
            · have hq_pos : (0 : ℝ) < (S.q : ℝ) := Nat.cast_pos.mpr hq
              have : (j₂.val : ℝ) / (S.q : ℝ) < 1 :=
                (div_lt_one hq_pos).mpr (Nat.cast_lt.mpr (by omega))
              simp only [xG, hj0, hjq, ↓reduceIte] at hx; linarith
        · have hxi := hxR_int_bounds i₁ (by omega)
          by_cases hj0 : j₂.val = 0
          · have : xG j₂ = 0 := by simp only [xG, hj0, ↓reduceIte]
            rw [this] at hx
            have hlt0 : xR ⟨0, by omega⟩ < xR i₁ := hxR_mono _ _ (by dsimp only; omega)
            have hx0 : xR ⟨0, by omega⟩ = 0 := by simp only [xR, ↓reduceIte]
            linarith
          · linarith [(hxG_int_bounds j₂ (by omega)).1]
    · exfalso
      simp only [xRaw, Sum.elim_inl, Sum.elim_inr] at hx
      by_cases hi0 : i₂.val = 0
      · have hxi : xR i₂ = 0 := by simp only [xR, hi0, ↓reduceIte]
        rw [hxi] at hx
        by_cases hj0 : j₁.val = 0
        · have hi_eq : i₂ = ⟨0, by omega⟩ := Fin.ext hi0
          have hj_eq : j₁ = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hi_eq, hj_eq, S.hr_ends.1, S.hg_ends.1] at hy; exact hbt.ne hy
        · linarith [(hxG_int_bounds j₁ (by omega)).1]
      · by_cases hip : i₂.val = S.p
        · have hxi : xR i₂ = 1 := by simp only [xR, hip, show S.p ≠ 0 by omega, ↓reduceIte]
          rw [hxi] at hx
          by_cases hjq : j₁.val = S.q
          · have hi_eq : i₂ = ⟨S.p, by omega⟩ := Fin.ext hip
            have hj_eq : j₁ = ⟨S.q, by omega⟩ := Fin.ext hjq
            rw [hi_eq, hj_eq, S.hr_ends.2, S.hg_ends.2] at hy; exact hbt.ne' hy
          · by_cases hj0 : j₁.val = 0
            · simp only [xG, hj0, ↓reduceIte] at hx; norm_num at hx
            · have hq_pos : (0 : ℝ) < (S.q : ℝ) := Nat.cast_pos.mpr hq
              have : (j₁.val : ℝ) / (S.q : ℝ) < 1 :=
                (div_lt_one hq_pos).mpr (Nat.cast_lt.mpr (by omega))
              simp only [xG, hj0, hjq, ↓reduceIte] at hx; linarith
        · have hxi := hxR_int_bounds i₂ (by omega)
          by_cases hj0 : j₁.val = 0
          · have : xG j₁ = 0 := by simp only [xG, hj0, ↓reduceIte]
            rw [this] at hx
            have hlt0 : xR ⟨0, by omega⟩ < xR i₂ := hxR_mono _ _ (by dsimp only; omega)
            have hx0 : xR ⟨0, by omega⟩ = 0 := by simp only [xR, ↓reduceIte]
            linarith
          · linarith [(hxG_int_bounds j₁ (by omega)).1]
    · simp only [xRaw, Sum.elim_inr] at hx
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · linarith [hxG_mono j₁ j₂ hlt]
      · exact congrArg Sum.inr (Fin.ext heq)
      · linarith [hxG_mono j₂ j₁ hgt]
  -- Define directed edge curves:
  -- * Last edge of `r` (`i = p - 1 ↔ p`): bends at `(45/100, b + ε)`!
  -- * First edge of `g` (`j = 0 ↔ 1`): bends at `(55/100, b + ε)`!
  -- * Every other edge of `r` or `g`: straight-line segment!
  let rLastL : V := S.equiv (Sum.inl ⟨S.p - 1, by omega⟩)
  let rLastR : V := S.equiv (Sum.inl ⟨S.p, by omega⟩)
  let gFirstL : V := S.equiv (Sum.inr ⟨0, by omega⟩)
  let gFirstR : V := S.equiv (Sum.inr ⟨1, by omega⟩)
  have hrLast_h : S.b + ε < R.height rLastL := hbend_lt_R ⟨S.p - 1, by omega⟩ (by dsimp only; omega)
  have hgFirst_h : S.b + ε < R.height gFirstR := hbend_lt_G ⟨1, by omega⟩ (by dsimp only; omega)
  have hrLast_b : R.height rLastR = S.b := S.hr_ends.2
  have hgFirst_b : R.height gFirstL = S.b := S.hg_ends.1
  have hrLast_xR : xPos rLastR = 1 := by
    simp [xPos, rLastR, xRaw, xR, show S.p ≠ 0 by omega]
  have hgFirst_xL : xPos gFirstL = 0 := by
    simp [xPos, gFirstL, xRaw, xG]
  have hrLast_xL_lt : xPos rLastL < 45 / 100 := by
    have := (hxR_int_bounds ⟨S.p - 1, by omega⟩ (by dsimp only; omega)).2
    simp only [xPos, rLastL, xRaw, Equiv.symm_apply_apply, Sum.elim_inl]; linarith
  have hgFirst_xR_gt : 55 / 100 < xPos gFirstR := by
    have := (hxG_int_bounds ⟨1, by omega⟩ (by dsimp only; omega)).1
    simp only [xPos, gFirstR, xRaw, Equiv.symm_apply_apply, Sum.elim_inr]; linarith
  let edgeCurve (u v : V) (y : ℝ) : ℝ :=
    if s(u, v) = s(rLastL, rLastR) then
      oneBendCurve 1 S.b (45 / 100) (S.b + ε) (xPos rLastL) (R.height rLastL) y
    else if s(u, v) = s(gFirstL, gFirstR) then
      oneBendCurve 0 S.b (55 / 100) (S.b + ε) (xPos gFirstR) (R.height gFirstR) y
    else
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) y
  have hpair_ne : s(rLastL, rLastR) ≠ s(gFirstL, gFirstR) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr (S.equiv.injective h1)
  have hedge_symm : ∀ (u v : V), R.graph.Adj u v → ∀ y, edgeCurve u v y = edgeCurve v u y := by
    intro u v h y
    simp only [edgeCurve]
    rw [Sym2.eq_swap (a := u) (b := v)]
    split_ifs
    · rfl
    · rfl
    · exact (linearInterp_symm (R.height_ne_of_adj h)).symm
  -- Classify every edge `u ~ v`: either an `r`-edge `k < p` or a `g`-edge `k < q`.
  have hclass : ∀ {u v : V}, R.graph.Adj u v →
      (∃ (k : ℕ) (hk : k < S.p),
        s(u, v) = s(S.equiv (Sum.inl ⟨k, by omega⟩), S.equiv (Sum.inl ⟨k + 1, by omega⟩))) ∨
      (∃ (k : ℕ) (hk : k < S.q),
        s(u, v) = s(S.equiv (Sum.inr ⟨k, by omega⟩), S.equiv (Sum.inr ⟨k + 1, by omega⟩))) := by
    intro u v h
    have h' : R.graph.Adj (S.equiv (S.equiv.symm u)) (S.equiv (S.equiv.symm v)) := by simpa using h
    rcases (S.adj_iff _ _).mp h' with ⟨i, j, hu, hv, hst | hst⟩ | ⟨i, j, hu, hv, hst | hst⟩
    · left
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hst.symm
      refine ⟨i.val, by omega, ?_⟩
      have hu' : u = S.equiv (Sum.inl i) := by rw [← hu]; simp
      have hv' : v = S.equiv (Sum.inl j) := by rw [← hv]; simp
      rw [hu', hv']; simp only [hj]
    · left
      have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext hst.symm
      refine ⟨j.val, by omega, ?_⟩
      have hu' : u = S.equiv (Sum.inl i) := by rw [← hu]; simp
      have hv' : v = S.equiv (Sum.inl j) := by rw [← hv]; simp
      rw [hu', hv']; simp only [hi, Sym2.eq_swap]
    · right
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hst.symm
      refine ⟨i.val, by omega, ?_⟩
      have hu' : u = S.equiv (Sum.inr i) := by rw [← hu]; simp
      have hv' : v = S.equiv (Sum.inr j) := by rw [← hv]; simp
      rw [hu', hv']; simp only [hj]
    · right
      have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext hst.symm
      refine ⟨j.val, by omega, ?_⟩
      have hu' : u = S.equiv (Sum.inr i) := by rw [← hu]; simp
      have hv' : v = S.equiv (Sum.inr j) := by rw [← hv]; simp
      rw [hu', hv']; simp only [hi, Sym2.eq_swap]
  -- Exact spatial location of every edge's open interior!
  -- * `r`-edge `k < p - 1`: `y > b + ε` and `x ∈ (xR k, xR (k+1)) ⊂ (0, 0.4)`.
  -- * `r`-edge `k = p - 1` (`s(rLastL, rLastR)`):
  --     on `y ∈ (b + ε, h(rLastL))`: `x ∈ (xR (p-1), 0.45)`;
  --     at `y = b + ε`: `x = 0.45`;
  --     on `y ∈ (b, b + ε)`: `x ∈ (0.45, 1)` with `x = 1 - 0.55 * (y - b) / ε`.
  -- * `g`-edge `k = 0` (`s(gFirstL, gFirstR)`):
  --     on `y ∈ (b + ε, h(gFirstR))`: `x ∈ (0.55, xG 1)`;
  --     at `y = b + ε`: `x = 0.55`;
  --     on `y ∈ (b, b + ε)`: `x ∈ (0, 0.55)` with `x = 0.55 * (y - b) / ε`.
  -- * `g`-edge `k ≥ 1`: `y > b + ε` and `x ∈ (xG k, xG (k+1)) ⊂ (0.6, 1)`.
  have hcurve_loc : ∀ {u v : V} (h : R.graph.Adj u v) {y : ℝ}, R.lo u v < y → y < R.hi u v →
      (s(u, v) = s(rLastL, rLastR) ∧
        ((S.b + ε < y → xR ⟨S.p - 1, by omega⟩ < edgeCurve u v y ∧ edgeCurve u v y < 45 / 100) ∧
         (y = S.b + ε → edgeCurve u v y = 45 / 100) ∧
         (y < S.b + ε → edgeCurve u v y = 1 - (55 / 100 : ℝ) * ((y - S.b) / ε) ∧
           45 / 100 < edgeCurve u v y ∧ edgeCurve u v y < 1))) ∨
      (s(u, v) = s(gFirstL, gFirstR) ∧
        ((S.b + ε < y → 55 / 100 < edgeCurve u v y ∧ edgeCurve u v y < xG ⟨1, by omega⟩) ∧
         (y = S.b + ε → edgeCurve u v y = 55 / 100) ∧
         (y < S.b + ε → edgeCurve u v y = (55 / 100 : ℝ) * ((y - S.b) / ε) ∧
           0 < edgeCurve u v y ∧ edgeCurve u v y < 55 / 100))) ∨
      (∃ (k : ℕ) (hk : k + 1 < S.p),
        s(u, v) = s(S.equiv (Sum.inl ⟨k, by omega⟩), S.equiv (Sum.inl ⟨k + 1, by omega⟩)) ∧
        S.b + ε < y ∧
        xR ⟨k, by omega⟩ < edgeCurve u v y ∧ edgeCurve u v y < xR ⟨k + 1, by omega⟩) ∨
      (∃ (k : ℕ) (_hk0 : 1 ≤ k) (hk : k < S.q),
        s(u, v) = s(S.equiv (Sum.inr ⟨k, by omega⟩), S.equiv (Sum.inr ⟨k + 1, by omega⟩)) ∧
        S.b + ε < y ∧
        xG ⟨k, by omega⟩ < edgeCurve u v y ∧ edgeCurve u v y < xG ⟨k + 1, by omega⟩) := by
    intro u v h y hlo hhi
    rcases hclass h with ⟨k, hk, hs⟩ | ⟨k, hk, hs⟩
    · by_cases hlast : k + 1 = S.p
      · left
        have hs' : s(u, v) = s(rLastL, rLastR) := by
          rw [hs]; congr 1
          · congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
          · congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
        have hlo_eq : R.lo u v = S.b := by
          have : R.lo u v = R.lo rLastL rLastR := by
            rw [Sym2.eq_iff] at hs'
            rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact ReebGraph.lo_symm _ _ _
          rw [this, ReebGraph.lo_eq_min, hrLast_b, min_eq_right (by linarith)]
        have hhi_eq : R.hi u v = R.height rLastL := by
          have : R.hi u v = R.hi rLastL rLastR := by
            rw [Sym2.eq_iff] at hs'
            rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact ReebGraph.hi_symm _ _ _
          rw [this, ReebGraph.hi_eq_max, hrLast_b, max_eq_left (by linarith)]
        rw [hlo_eq] at hlo; rw [hhi_eq] at hhi
        refine ⟨hs', ?_, ?_, ?_⟩
        · intro hy
          simp only [edgeCurve, hs', ↓reduceIte]
          have hb := (oneBendCurve_mem_upper (x₁ := 1) (y₁ := S.b) (xm := 45 / 100)
            (ym := S.b + ε) (x₂ := xPos rLastL) (y₂ := R.height rLastL) hrLast_h hy hhi).2
            hrLast_xL_lt
          simpa [xPos, rLastL, xRaw] using hb
        · intro hy; subst hy
          simp only [edgeCurve, hs', ↓reduceIte]
          exact oneBendCurve_mid (by linarith)
        · intro hy
          simp only [edgeCurve, hs', ↓reduceIte]
          have hval : oneBendCurve 1 S.b (45 / 100) (S.b + ε) (xPos rLastL) (R.height rLastL) y =
              1 - (55 / 100 : ℝ) * ((y - S.b) / ε) := by
            simp only [oneBendCurve, hy.le, ↓reduceIte, linearInterp_eq]
            have hne : ε ≠ 0 := hε_pos.ne'
            have hsub : S.b + ε - S.b = ε := by ring
            rw [hsub]; ring
          have hb := (oneBendCurve_mem_lower (x₁ := 1) (xm := 45 / 100)
            (x₂ := xPos rLastL) (y₂ := R.height rLastL) (by linarith) hlo hy).2 (by norm_num)
          exact ⟨hval, hb.1, hb.2⟩
      · right; right; left
        have hne1 : s(u, v) ≠ s(rLastL, rLastR) := by
          intro h'; rw [hs, Sym2.eq_iff] at h'
          rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val (Sum.inl.inj (S.equiv.injective h1)); dsimp at this; omega
          · have := congrArg Fin.val (Sum.inl.inj (S.equiv.injective h1)); dsimp at this; omega
        have hne2 : s(u, v) ≠ s(gFirstL, gFirstR) := by
          intro h'; rw [hs, Sym2.eq_iff] at h'
          rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr (S.equiv.injective h1)
        set a : Fin (S.p + 1) := ⟨k, by omega⟩
        set b' : Fin (S.p + 1) := ⟨k + 1, by omega⟩
        have hy_gt : S.b + ε < y := by
          have h1 := hbend_lt_R a (by dsimp [a]; omega)
          have h2 := hbend_lt_R b' (by dsimp [b']; omega)
          have hlo_ab : R.lo u v = min (R.height (S.equiv (Sum.inl a)))
              (R.height (S.equiv (Sum.inl b'))) := by
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact ReebGraph.lo_symm _ _ _
          rw [hlo_ab] at hlo
          exact lt_trans (lt_min h1 h2) hlo
        have hx_eq : edgeCurve u v y =
            linearInterp (xR a) (R.height (S.equiv (Sum.inl a)))
              (xR b') (R.height (S.equiv (Sum.inl b'))) y := by
          simp only [edgeCurve, hne1, hne2, ↓reduceIte]
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [xPos, xRaw]
          · rw [← linearInterp_symm (R.height_ne_of_adj h)]; simp [xPos, xRaw]
        have hlo_ab : min (R.height (S.equiv (Sum.inl a)))
            (R.height (S.equiv (Sum.inl b'))) < y := by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlo
          · rwa [ReebGraph.lo_symm] at hlo
        have hhi_ab : y < max (R.height (S.equiv (Sum.inl a)))
            (R.height (S.equiv (Sum.inl b'))) := by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hhi
          · rwa [ReebGraph.hi_symm] at hhi
        have hne_ab : R.height (S.equiv (Sum.inl a)) ≠ R.height (S.equiv (Sum.inl b')) := by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact R.height_ne_of_adj h
          · exact (R.height_ne_of_adj h).symm
        have hb := linearInterp_strict_between (hxR_mono a b' (by dsimp [a, b']; omega))
          hne_ab hlo_ab hhi_ab
        exact ⟨k, by omega, hs, hy_gt, hx_eq ▸ hb.1, hx_eq ▸ hb.2⟩
    · by_cases hk0 : k = 0
      · right; left
        subst hk0
        have hs' : s(u, v) = s(gFirstL, gFirstR) := hs
        have hlo_eq : R.lo u v = S.b := by
          have : R.lo u v = R.lo gFirstL gFirstR := by
            rw [Sym2.eq_iff] at hs'
            rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact ReebGraph.lo_symm _ _ _
          rw [this, ReebGraph.lo_eq_min, hgFirst_b, min_eq_left (by linarith)]
        have hhi_eq : R.hi u v = R.height gFirstR := by
          have : R.hi u v = R.hi gFirstL gFirstR := by
            rw [Sym2.eq_iff] at hs'
            rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact ReebGraph.hi_symm _ _ _
          rw [this, ReebGraph.hi_eq_max, hgFirst_b, max_eq_right (by linarith)]
        rw [hlo_eq] at hlo; rw [hhi_eq] at hhi
        refine ⟨hs', ?_, ?_, ?_⟩
        · intro hy
          simp only [edgeCurve, hs', hpair_ne.symm, ↓reduceIte]
          have hb := (oneBendCurve_mem_upper (x₁ := 0) (y₁ := S.b) (xm := 55 / 100)
            (ym := S.b + ε) (x₂ := xPos gFirstR) (y₂ := R.height gFirstR) hgFirst_h hy hhi).1
            hgFirst_xR_gt
          simpa [xPos, gFirstR, xRaw] using hb
        · intro hy; subst hy
          simp only [edgeCurve, hs', hpair_ne.symm, ↓reduceIte]
          exact oneBendCurve_mid (by linarith)
        · intro hy
          simp only [edgeCurve, hs', hpair_ne.symm, ↓reduceIte]
          have hval : oneBendCurve 0 S.b (55 / 100) (S.b + ε) (xPos gFirstR) (R.height gFirstR) y =
              (55 / 100 : ℝ) * ((y - S.b) / ε) := by
            simp only [oneBendCurve, hy.le, ↓reduceIte, linearInterp_eq]
            have hsub : S.b + ε - S.b = ε := by ring
            rw [hsub]; ring
          have hb := (oneBendCurve_mem_lower (x₁ := 0) (xm := 55 / 100)
            (x₂ := xPos gFirstR) (y₂ := R.height gFirstR) (by linarith) hlo hy).1 (by norm_num)
          exact ⟨hval, hb.1, hb.2⟩
      · right; right; right
        have hne1 : s(u, v) ≠ s(rLastL, rLastR) := by
          intro h'; rw [hs, Sym2.eq_iff] at h'
          rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr (S.equiv.injective h1).symm
        have hne2 : s(u, v) ≠ s(gFirstL, gFirstR) := by
          intro h'; rw [hs, Sym2.eq_iff] at h'
          rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := congrArg Fin.val (Sum.inr.inj (S.equiv.injective h1)); dsimp at this; omega
          · have := congrArg Fin.val (Sum.inr.inj (S.equiv.injective h2)); dsimp at this; omega
        set a : Fin (S.q + 1) := ⟨k, by omega⟩
        set b' : Fin (S.q + 1) := ⟨k + 1, by omega⟩
        have hy_gt : S.b + ε < y := by
          have h1 := hbend_lt_G a (by dsimp [a]; omega)
          have h2 := hbend_lt_G b' (by dsimp [b']; omega)
          have hlo_ab : R.lo u v = min (R.height (S.equiv (Sum.inr a)))
              (R.height (S.equiv (Sum.inr b'))) := by
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact ReebGraph.lo_symm _ _ _
          rw [hlo_ab] at hlo
          exact lt_trans (lt_min h1 h2) hlo
        have hx_eq : edgeCurve u v y =
            linearInterp (xG a) (R.height (S.equiv (Sum.inr a)))
              (xG b') (R.height (S.equiv (Sum.inr b'))) y := by
          simp only [edgeCurve, hne1, hne2, ↓reduceIte]
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [xPos, xRaw]
          · rw [← linearInterp_symm (R.height_ne_of_adj h)]; simp [xPos, xRaw]
        have hlo_ab : min (R.height (S.equiv (Sum.inr a)))
            (R.height (S.equiv (Sum.inr b'))) < y := by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlo
          · rwa [ReebGraph.lo_symm] at hlo
        have hhi_ab : y < max (R.height (S.equiv (Sum.inr a)))
            (R.height (S.equiv (Sum.inr b'))) := by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hhi
          · rwa [ReebGraph.hi_symm] at hhi
        have hne_ab : R.height (S.equiv (Sum.inr a)) ≠ R.height (S.equiv (Sum.inr b')) := by
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact R.height_ne_of_adj h
          · exact (R.height_ne_of_adj h).symm
        have hb := linearInterp_strict_between (hxG_mono a b' (by dsimp [a, b']; omega))
          hne_ab hlo_ab hhi_ab
        exact ⟨k, by omega, hk, hs, hy_gt, hx_eq ▸ hb.1, hx_eq ▸ hb.2⟩
  -- Build the `ReebDrawing R`!
  let D : ReebDrawing R :=
    { xPos := xPos
      pos_injective := hinj
      xEdge := fun u v _ ↦ edgeCurve u v
      xEdge_symm := fun u v h y _ ↦ (hedge_symm u v h y).symm
      xEdge_continuousOn := fun u v _ ↦ by
        simp only [edgeCurve]
        split_ifs
        · exact (oneBendCurve_continuous (by linarith)).continuousOn
        · exact (oneBendCurve_continuous (by linarith)).continuousOn
        · exact (continuous_linearInterp _ _ _ _).continuousOn
      xEdge_left := fun u v h ↦ by
        dsimp only [edgeCurve]
        split_ifs with h1 h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact oneBendCurve_right hrLast_h
          · rw [hrLast_b, oneBendCurve_left (by linarith), hrLast_xR]
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hgFirst_b, oneBendCurve_left (by linarith), hgFirst_xL]
          · exact oneBendCurve_right hgFirst_h
        · exact linearInterp_left _ _ _ _
      xEdge_right := fun u v h ↦ by
        dsimp only [edgeCurve]
        split_ifs with h1 h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hrLast_b, oneBendCurve_left (by linarith), hrLast_xR]
          · exact oneBendCurve_right hrLast_h
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact oneBendCurve_right hgFirst_h
          · rw [hgFirst_b, oneBendCurve_left (by linarith), hgFirst_xL]
        · exact linearInterp_right (R.height_ne_of_adj h)
      xEdge_ne_vertex := fun u v h w hlo hhi hEq ↦ by
        -- Any vertex `w` with `lo < h(w) < hi` has `b < h(w) < t`, so `h(w) > b + ε`!
        have hw_gt : S.b + ε < R.height w := by
          have hw_eq : w = S.equiv (S.equiv.symm w) := by simp
          rw [hw_eq] at hlo ⊢
          have hle_all : ∀ z : V, S.b ≤ R.height z := fun z ↦ by
            have hz : z = S.equiv (S.equiv.symm z) := by simp
            rw [hz]
            rcases S.equiv.symm z with a | a
            · by_cases h0 : a.val = 0
              · rw [(Fin.ext h0 : a = ⟨0, by omega⟩), S.hr_ends.1]; exact hbt.le
              · by_cases hp' : a.val = S.p
                · rw [(Fin.ext hp' : a = ⟨S.p, by omega⟩), S.hr_ends.2]
                · exact (S.hr_int a (by omega) (by omega)).1.le
            · by_cases h0 : a.val = 0
              · rw [(Fin.ext h0 : a = ⟨0, by omega⟩), S.hg_ends.1]
              · by_cases hq' : a.val = S.q
                · rw [(Fin.ext hq' : a = ⟨S.q, by omega⟩), S.hg_ends.2]; exact hbt.le
                · exact (S.hg_int a (by omega) (by omega)).1.le
          rcases hsw : S.equiv.symm w with i | j
          · by_cases hip : i.val = S.p
            · exfalso
              have hi_eq : i = ⟨S.p, by omega⟩ := Fin.ext hip
              rw [hsw, hi_eq, S.hr_ends.2] at hlo
              simp only [ReebGraph.lo_eq_min] at hlo
              linarith [le_min (hle_all u) (hle_all v)]
            · exact hbend_lt_R i (by omega)
          · by_cases hj0 : j.val = 0
            · exfalso
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hsw, hj_eq, S.hg_ends.1] at hlo
              simp only [ReebGraph.lo_eq_min] at hlo
              linarith [le_min (hle_all u) (hle_all v)]
            · exact hbend_lt_G j (by omega)
        -- And `xPos w` is either `xR i` (`i < p`, so `< 0.4`) or `xG j` (`j > 0`, so `> 0.6`).
        have hwx : (∃ i : Fin (S.p + 1), i.val < S.p ∧ xPos w = xR i) ∨
            (∃ j : Fin (S.q + 1), 0 < j.val ∧ xPos w = xG j) := by
          rcases hsw : S.equiv.symm w with i | j
          · left
            have hip : i.val < S.p := by
              by_contra hge
              have hi_eq : i = ⟨S.p, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
              have hw_eq : w = S.equiv (Sum.inl ⟨S.p, by omega⟩) := by
                rw [← hi_eq, ← hsw]; simp
              rw [hw_eq, S.hr_ends.2] at hw_gt; linarith
            exact ⟨i, hip, by simp [xPos, hsw, xRaw]⟩
          · right
            have hj0 : 0 < j.val := by
              by_contra hle
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
              have hw_eq : w = S.equiv (Sum.inr ⟨0, by omega⟩) := by
                rw [← hj_eq, ← hsw]; simp
              rw [hw_eq, S.hg_ends.1] at hw_gt; linarith
            exact ⟨j, hj0, by simp [xPos, hsw, xRaw]⟩
        rcases hcurve_loc h hlo hhi with
          ⟨_, hhi_r, _, _⟩ | ⟨_, hhi_g, _, _⟩ | ⟨k, hk, _, _, hl, hr⟩ | ⟨k, hk0, hk, _, _, hl, hr⟩
        · obtain ⟨hl, hr⟩ := hhi_r hw_gt
          rw [hEq] at hl hr
          rcases hwx with ⟨i, hip, hxw⟩ | ⟨j, hj0, hxw⟩
          · rw [hxw] at hl
            rcases lt_or_eq_of_le (show i.val ≤ S.p - 1 by omega) with hlt | heq
            · linarith [hxR_mono i ⟨S.p - 1, by omega⟩ hlt]
            · have : i = ⟨S.p - 1, by omega⟩ := Fin.ext heq; rw [this] at hl; linarith
          · rw [hxw] at hr; linarith [(hxG_int_bounds j hj0).1]
        · obtain ⟨hl, hr⟩ := hhi_g hw_gt
          rw [hEq] at hl hr
          rcases hwx with ⟨i, hip, hxw⟩ | ⟨j, hj0, hxw⟩
          · rw [hxw] at hl; linarith [(hxR_int_bounds i hip).2]
          · rw [hxw] at hr
            rcases eq_or_lt_of_le (show 1 ≤ j.val by omega) with heq | hlt
            · have : j = ⟨1, by omega⟩ := Fin.ext heq.symm; rw [this] at hr; linarith
            · linarith [hxG_mono ⟨1, by omega⟩ j hlt]
        · rw [hEq] at hl hr
          rcases hwx with ⟨i, hip, hxw⟩ | ⟨j, hj0, hxw⟩
          · rw [hxw] at hl hr
            rcases lt_trichotomy i.val k with hlt | heq | hgt
            · linarith [hxR_mono i ⟨k, by omega⟩ hlt]
            · have : i = ⟨k, by omega⟩ := Fin.ext heq; rw [this] at hl; linarith
            · rcases eq_or_lt_of_le (show k + 1 ≤ i.val by omega) with heq2 | hlt2
              · have : i = ⟨k + 1, by omega⟩ := Fin.ext heq2.symm; rw [this] at hr; linarith
              · linarith [hxR_mono ⟨k + 1, by omega⟩ i hlt2]
          · rw [hxw] at hr
            have := (hxR_int_bounds ⟨k + 1, by omega⟩ (by dsimp only; omega)).2
            linarith [(hxG_int_bounds j hj0).1]
        · rw [hEq] at hl hr
          rcases hwx with ⟨i, hip, hxw⟩ | ⟨j, hj0, hxw⟩
          · rw [hxw] at hl
            have := (hxG_int_bounds ⟨k, by omega⟩ (by dsimp only; omega)).1
            linarith [(hxR_int_bounds i hip).2]
          · rw [hxw] at hl hr
            rcases lt_trichotomy j.val k with hlt | heq | hgt
            · linarith [hxG_mono j ⟨k, by omega⟩ hlt]
            · have : j = ⟨k, by omega⟩ := Fin.ext heq; rw [this] at hl; linarith
            · rcases eq_or_lt_of_le (show k + 1 ≤ j.val by omega) with heq2 | hlt2
              · have : j = ⟨k + 1, by omega⟩ := Fin.ext heq2.symm; rw [this] at hr; linarith
              · linarith [hxG_mono ⟨k + 1, by omega⟩ j hlt2] }
  -- Check corner coordinates and `D.crossingCount = 1`!
  refine ⟨D, by simp [D, xPos, xRaw, xR], by simp [D, xPos, xRaw, xG],
    by simp [D, xPos, xRaw, xG, show S.q ≠ 0 by omega],
    by simp [D, xPos, xRaw, xR, show S.p ≠ 0 by omega], ?_⟩
  -- Prove `D.crossingSet = {(s(s(rLastL, rLastR), s(gFirstL, gFirstR)), yStar)}`!
  let yStar : ℝ := S.b + (10 / 11 : ℝ) * ε
  have hrLast_adj : R.graph.Adj rLastL rLastR := by
    change R.graph.Adj (S.equiv (Sum.inl ⟨S.p - 1, by omega⟩)) (S.equiv (Sum.inl ⟨S.p, by omega⟩))
    rw [S.adj_iff]; left
    refine ⟨⟨S.p - 1, by omega⟩, ⟨S.p, by omega⟩, rfl, rfl, Or.inl (by dsimp only; omega)⟩
  have hgFirst_adj : R.graph.Adj gFirstL gFirstR := by
    change R.graph.Adj (S.equiv (Sum.inr ⟨0, by omega⟩)) (S.equiv (Sum.inr ⟨1, by omega⟩))
    rw [S.adj_iff]; right
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, Or.inl rfl⟩
  have hcross_set : D.crossingSet = {(s(s(rLastL, rLastR), s(gFirstL, gFirstR)), yStar)} := by
    ext ⟨p, y⟩
    simp only [ReebDrawing.mem_crossingSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hcr
      rw [ReebDrawing.edgeCrossesAt_iff] at hcr
      obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩ := hcr
      exact type2_crossing_classify S hε_pos hxR_mono hxG_mono hxR_int_bounds hxG_int_bounds
        hcurve_loc h₁ h₂ hne hlo₁ hhi₁ hlo₂ hhi₂ hx
    · rintro ⟨rfl, rfl⟩
      rw [D.edgeCrossesAt_mk_iff hrLast_adj hgFirst_adj yStar]
      refine ⟨hpair_ne, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ReebGraph.lo_eq_min, hrLast_b, min_eq_right (by linarith)]; dsimp [yStar]; linarith
      · rw [ReebGraph.hi_eq_max, hrLast_b, max_eq_left (by linarith)]; dsimp [yStar]; linarith
      · rw [ReebGraph.lo_eq_min, hgFirst_b, min_eq_left (by linarith)]; dsimp [yStar]; linarith
      · rw [ReebGraph.hi_eq_max, hgFirst_b, max_eq_right (by linarith)]; dsimp [yStar]; linarith
      · change edgeCurve rLastL rLastR yStar = edgeCurve gFirstL gFirstR yStar
        simp only [edgeCurve, hpair_ne.symm, ↓reduceIte, oneBendCurve,
          show yStar ≤ S.b + ε by dsimp [yStar]; linarith, linearInterp_eq]
        have hε_ne : ε ≠ 0 := hε_pos.ne'
        have hsub : S.b + ε - S.b = ε := by ring
        have hnum : yStar - S.b = (10 / 11 : ℝ) * ε := by dsimp [yStar]; ring
        rw [hsub, hnum]; field_simp; ring
  rw [ReebDrawing.crossingCount_eq_encard, hcross_set, Set.encard_singleton]


end

end Papers.arxiv_2504_21329
