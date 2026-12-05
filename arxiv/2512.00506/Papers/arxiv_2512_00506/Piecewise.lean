module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Expected Cost of Greedy Online Facility Assignment on Regular Polygons
   (v3)", arXiv:2512.00506, https://arxiv.org/abs/2512.00506. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_00506.Model
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Distance Structure, Measure-Zero Ties, and Exact Integration

This module formalizes the piecewise-linear analysis of Section 6.1 (`sec:alg_small`) of
Riad, Rahat, and Hasan, *Expected Cost of Greedy Online Facility Assignment on Regular Polygons*
(`arXiv:2512.00506`).

On any edge `e = (i, j)` of the regular `n`-gon (`3 ≤ n`), the adjacent cycle distances
`δ(i, v)` and `δ(j, v)` differ by at most `1`, so every vertex distance `t ↦ dist(e, t, v)` is
affine on `[0, 1/2]` and affine on `[1/2, 1]`. Moreover, the induced orderings `leftKey e` and
`rightKey e` are injective on `Fin n`, so no two distinct vertices can tie on `(0, 1/2)` or on
`(1/2, 1)`. Consequently:

- all tie points in `[0, 1]` lie in `{0, 1/2, 1}` and therefore have Lebesgue measure zero;
- each nonempty free set `V \ S` admits unique nearest vertices `leftWinner` on `(0, 1/2)` and
  `rightWinner` on `(1/2, 1)`;
- the recurrence integrand is `IntervalIntegrable` on `[0, 1]` and integrates exactly via the
  two half-interval midpoints `t = 1/4` and `t = 3/4`.

## Main definitions

- `leftKey`, `rightKey`: strict integer ordering keys for vertices on `(0, 1/2)` and `(1/2, 1)`.
- `leftWinner`, `rightWinner`: the unique nearest free vertices on `(0, 1/2)` and `(1/2, 1)`.

## Main results

- `tiePoints_subset`, `volume_tiePoints_eq_zero`: tie points in `[0, 1]` are contained in
  `{0, 1/2, 1}` and have Lebesgue measure zero.
- `argminVertices_eq_singleton_left`, `argminVertices_eq_singleton_right`: uniqueness of the
  nearest free facility on `(0, 1/2)` and `(1/2, 1)`.
- `intervalIntegrable_recurrenceIntegrand`, `intervalIntegral_recurrenceIntegrand`: exact
  deterministic integration of the recurrence integrand over `[0, 1]`.
-/

public section

namespace Papers.arxiv_2512_00506

open Finset MeasureTheory

/-! ### Cycle distance pairs along an edge -/

/-- For any edge `e` and vertex `v` on the regular `n`-gon (`3 ≤ n`), the distances from `v` to
the two endpoints of `e` differ by at most `1`. -/
theorem cycleDist_edgeEndpoints_diff_le_one {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) :
    cycleDist (edgeStart e) v ≤ cycleDist (edgeEnd e) v + 1 ∧
    cycleDist (edgeEnd e) v ≤ cycleDist (edgeStart e) v + 1 := by
  have hadj : (SimpleGraph.cycleGraph n).Adj (edgeStart e) (edgeEnd e) := by
    rw [← cycleDist_eq_one_iff_adj hn]
    exact cycleDist_edgeStart_edgeEnd (by omega) e
  constructor
  · rw [cycleDist_comm (edgeStart e), cycleDist_comm (edgeEnd e)]
    exact cycleDist_le_add_one_of_adj hn (SimpleGraph.adj_symm _ hadj)
  · rw [cycleDist_comm (edgeEnd e), cycleDist_comm (edgeStart e)]
    exact cycleDist_le_add_one_of_adj hn hadj

/-- Exact affine formula for `edgeWalkDist e t v` on `[0, 1/2]`. -/
theorem edgeWalkDist_eq_on_left {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    edgeWalkDist e t v =
      if cycleDist (edgeStart e) v ≤ cycleDist (edgeEnd e) v
      then t + (cycleDist (edgeStart e) v : ℝ)
      else (1 - t) + (cycleDist (edgeEnd e) v : ℝ) := by
  have ⟨h01, h10⟩ := cycleDist_edgeEndpoints_diff_le_one hn e v
  rw [edgeWalkDist_eq_min]
  split_ifs with hle
  · have hcast : (cycleDist (edgeStart e) v : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
      exact_mod_cast hle
    exact min_eq_left (by linarith)
  · have hge : cycleDist (edgeEnd e) v + 1 ≤ cycleDist (edgeStart e) v := by omega
    have hcast : (cycleDist (edgeEnd e) v : ℝ) + 1 ≤ (cycleDist (edgeStart e) v : ℝ) := by
      exact_mod_cast hge
    exact min_eq_right (by linarith)

/-- Exact affine formula for `edgeWalkDist e t v` on `[1/2, 1]`. -/
theorem edgeWalkDist_eq_on_right {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    edgeWalkDist e t v =
      if cycleDist (edgeEnd e) v ≤ cycleDist (edgeStart e) v
      then (1 - t) + (cycleDist (edgeEnd e) v : ℝ)
      else t + (cycleDist (edgeStart e) v : ℝ) := by
  have ⟨h01, h10⟩ := cycleDist_edgeEndpoints_diff_le_one hn e v
  rw [edgeWalkDist_eq_min]
  split_ifs with hle
  · have hcast : (cycleDist (edgeEnd e) v : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
      exact_mod_cast hle
    exact min_eq_right (by linarith)
  · have hge : cycleDist (edgeStart e) v + 1 ≤ cycleDist (edgeEnd e) v := by omega
    have hcast : (cycleDist (edgeStart e) v : ℝ) + 1 ≤ (cycleDist (edgeEnd e) v : ℝ) := by
      exact_mod_cast hge
    exact min_eq_left (by linarith)

/-! ### Strict vertex ordering keys on `(0, 1/2)` and `(1/2, 1)` -/

/-- Integer ordering key ranking all vertices `v` by their distance `edgeWalkDist e t v` on
`t ∈ (0, 1/2)`. -/
def leftKey {n : ℕ} (e v : Fin n) : ℕ :=
  if cycleDist (edgeStart e) v ≤ cycleDist (edgeEnd e) v
  then 2 * cycleDist (edgeStart e) v
  else 2 * cycleDist (edgeEnd e) v + 1

/-- Explicit `if`-branch characterization of `leftKey e v`. -/
theorem leftKey_eq_ite {n : ℕ} (e v : Fin n) :
    leftKey e v =
      if cycleDist (edgeStart e) v ≤ cycleDist (edgeEnd e) v
      then 2 * cycleDist (edgeStart e) v
      else 2 * cycleDist (edgeEnd e) v + 1 := by
  unfold leftKey; rfl

/-- Integer ordering key ranking all vertices `v` by their distance `edgeWalkDist e t v` on
`t ∈ (1/2, 1)`. -/
def rightKey {n : ℕ} (e v : Fin n) : ℕ :=
  if cycleDist (edgeEnd e) v ≤ cycleDist (edgeStart e) v
  then 2 * cycleDist (edgeEnd e) v
  else 2 * cycleDist (edgeStart e) v + 1

/-- Explicit `if`-branch characterization of `rightKey e v`. -/
theorem rightKey_eq_ite {n : ℕ} (e v : Fin n) :
    rightKey e v =
      if cycleDist (edgeEnd e) v ≤ cycleDist (edgeStart e) v
      then 2 * cycleDist (edgeEnd e) v
      else 2 * cycleDist (edgeStart e) v + 1 := by
  unfold rightKey; rfl

private lemma cycleDist_eq_rel {n : ℕ} (a b : Fin n) :
    let x := (b.val + n - a.val) % n
    cycleDist a b = min x (n - x) := by
  intro x
  have ha := a.isLt; have hb := b.isLt
  have hx : x = if a.val ≤ b.val then b.val - a.val else b.val + n - a.val := by
    dsimp [x]
    split_ifs with hab
    · have : b.val + n - a.val = n + (b.val - a.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hx, cycleDist_eq_min, Nat.dist_eq_max_sub_min]
  split_ifs <;> omega

private lemma rel_edgeEnd {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) :
    (v.val + n - (edgeEnd e).val) % n =
      if (v.val + n - e.val) % n = 0 then n - 1 else (v.val + n - e.val) % n - 1 := by
  have he := e.isLt; have hv := v.isLt
  have hxdef : (v.val + n - e.val) % n =
      if e.val ≤ v.val then v.val - e.val else v.val + n - e.val := by
    split_ifs with h
    · have : v.val + n - e.val = n + (v.val - e.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [val_edgeEnd, hxdef]
  by_cases hlast : e.val + 1 = n
  · rw [hlast, Nat.mod_self]
    have h0 : (v.val + n - 0) % n = v.val := by
      have : v.val + n - 0 = n + v.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
    rw [h0]
    split_ifs <;> omega
  · have he1 : (e.val + 1) % n = e.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [he1]
    by_cases hge : e.val + 1 ≤ v.val
    · have h1 : (v.val + n - (e.val + 1)) % n = v.val - (e.val + 1) := by
        have : v.val + n - (e.val + 1) = n + (v.val - (e.val + 1)) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      split_ifs <;> omega
    · have h2 : (v.val + n - (e.val + 1)) % n = v.val + n - (e.val + 1) :=
        Nat.mod_eq_of_lt (by omega)
      rw [h2]
      split_ifs <;> omega

private lemma leftKey_formula {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) :
    let x := (v.val + n - e.val) % n
    leftKey e v = if x = 0 then 0 else if x ≤ n / 2 then 2 * x - 1 else 2 * (n - x) := by
  intro x
  have hxlt : x < n := Nat.mod_lt _ (by omega)
  have hd0 : cycleDist (edgeStart e) v = min x (n - x) := by
    simpa [edgeStart_eq] using cycleDist_eq_rel e v
  have hd1 : cycleDist (edgeEnd e) v =
      min (if x = 0 then n - 1 else x - 1) (n - if x = 0 then n - 1 else x - 1) := by
    have h := cycleDist_eq_rel (edgeEnd e) v
    dsimp only at h
    rw [rel_edgeEnd hn e v] at h
    exact h
  unfold leftKey
  rw [hd0, hd1]
  split_ifs <;> omega

private lemma rightKey_formula {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) :
    let x := (v.val + n - e.val) % n
    rightKey e v = if x = 0 then 1 else if x ≤ (n + 1) / 2 then 2 * (x - 1)
      else 2 * (n - x) + 1 := by
  intro x
  have hxlt : x < n := Nat.mod_lt _ (by omega)
  have hd0 : cycleDist (edgeStart e) v = min x (n - x) := by
    simpa [edgeStart_eq] using cycleDist_eq_rel e v
  have hd1 : cycleDist (edgeEnd e) v =
      min (if x = 0 then n - 1 else x - 1) (n - if x = 0 then n - 1 else x - 1) := by
    have h := cycleDist_eq_rel (edgeEnd e) v
    dsimp only at h
    rw [rel_edgeEnd hn e v] at h
    exact h
  unfold rightKey
  rw [hd0, hd1]
  split_ifs <;> omega

private lemma eq_of_rel_eq {n : ℕ} (e u v : Fin n)
    (h : (u.val + n - e.val) % n = (v.val + n - e.val) % n) : u = v := by
  have he := e.isLt; have hu := u.isLt; have hv := v.isLt
  have hrewrite : ∀ w : Fin n, (w.val + n - e.val) % n =
      if e.val ≤ w.val then w.val - e.val else w.val + n - e.val := by
    intro w
    have hw := w.isLt
    split_ifs with hle
    · have : w.val + n - e.val = n + (w.val - e.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hrewrite u, hrewrite v] at h
  ext
  split_ifs at h <;> omega

/-- `leftKey e` is injective on `Fin n` for `3 ≤ n`. -/
theorem leftKey_injective {n : ℕ} (hn : 3 ≤ n) (e : Fin n) : Function.Injective (leftKey e) := by
  intro u v huv
  have hu := leftKey_formula hn e u
  have hv := leftKey_formula hn e v
  dsimp only at hu hv
  rw [hu, hv] at huv
  set xu := (u.val + n - e.val) % n
  set xv := (v.val + n - e.val) % n
  have hxu : xu < n := Nat.mod_lt _ (by omega)
  have hxv : xv < n := Nat.mod_lt _ (by omega)
  have hxeq : xu = xv := by
    split_ifs at huv <;> omega
  exact eq_of_rel_eq e u v hxeq

/-- `rightKey e` is injective on `Fin n` for `3 ≤ n`. -/
theorem rightKey_injective {n : ℕ} (hn : 3 ≤ n) (e : Fin n) : Function.Injective (rightKey e) := by
  intro u v huv
  have hu := rightKey_formula hn e u
  have hv := rightKey_formula hn e v
  dsimp only at hu hv
  rw [hu, hv] at huv
  set xu := (u.val + n - e.val) % n
  set xv := (v.val + n - e.val) % n
  have hxu : xu < n := Nat.mod_lt _ (by omega)
  have hxv : xv < n := Nat.mod_lt _ (by omega)
  have hxeq : xu = xv := by
    split_ifs at huv <;> omega
  exact eq_of_rel_eq e u v hxeq

/-- For every `t ∈ (0, 1/2)`, `edgeWalkDist e t` is strictly order-isomorphic to `leftKey e`. -/
theorem edgeWalkDist_lt_iff_leftKey_lt {n : ℕ} (hn : 3 ≤ n) (e : Fin n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1 / 2) (u v : Fin n) :
    edgeWalkDist e t u < edgeWalkDist e t v ↔ leftKey e u < leftKey e v := by
  rw [edgeWalkDist_eq_on_left hn e u ht0.le ht1.le,
    edgeWalkDist_eq_on_left hn e v ht0.le ht1.le]
  unfold leftKey
  split_ifs with hu hv hv
  · constructor
    · intro h
      have h' : (cycleDist (edgeStart e) u : ℝ) < (cycleDist (edgeStart e) v : ℝ) := by linarith
      have hnat : cycleDist (edgeStart e) u < cycleDist (edgeStart e) v := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeStart e) u : ℝ) + 1 ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeStart e) u + 1 ≤ cycleDist (edgeStart e) v by omega)
      linarith
  · constructor
    · intro h
      have h' : (cycleDist (edgeStart e) u : ℝ) < (cycleDist (edgeEnd e) v : ℝ) + 1 := by linarith
      have hnat : cycleDist (edgeStart e) u < cycleDist (edgeEnd e) v + 1 := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeStart e) u : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeStart e) u ≤ cycleDist (edgeEnd e) v by omega)
      linarith
  · constructor
    · intro h
      have h' : (cycleDist (edgeEnd e) u : ℝ) < (cycleDist (edgeStart e) v : ℝ) := by linarith
      have hnat : cycleDist (edgeEnd e) u < cycleDist (edgeStart e) v := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeEnd e) u : ℝ) + 1 ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeEnd e) u + 1 ≤ cycleDist (edgeStart e) v by omega)
      linarith
  · constructor
    · intro h
      have h' : (cycleDist (edgeEnd e) u : ℝ) < (cycleDist (edgeEnd e) v : ℝ) := by linarith
      have hnat : cycleDist (edgeEnd e) u < cycleDist (edgeEnd e) v := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeEnd e) u : ℝ) + 1 ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeEnd e) u + 1 ≤ cycleDist (edgeEnd e) v by omega)
      linarith

/-- For every `t ∈ (1/2, 1)`, `edgeWalkDist e t` is strictly order-isomorphic to `rightKey e`. -/
theorem edgeWalkDist_lt_iff_rightKey_lt {n : ℕ} (hn : 3 ≤ n) (e : Fin n) {t : ℝ}
    (ht0 : 1 / 2 < t) (ht1 : t < 1) (u v : Fin n) :
    edgeWalkDist e t u < edgeWalkDist e t v ↔ rightKey e u < rightKey e v := by
  rw [edgeWalkDist_eq_on_right hn e u ht0.le ht1.le,
    edgeWalkDist_eq_on_right hn e v ht0.le ht1.le]
  unfold rightKey
  split_ifs with hu hv hv
  · constructor
    · intro h
      have h' : (cycleDist (edgeEnd e) u : ℝ) < (cycleDist (edgeEnd e) v : ℝ) := by linarith
      have hnat : cycleDist (edgeEnd e) u < cycleDist (edgeEnd e) v := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeEnd e) u : ℝ) + 1 ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeEnd e) u + 1 ≤ cycleDist (edgeEnd e) v by omega)
      linarith
  · constructor
    · intro h
      have h' : (cycleDist (edgeEnd e) u : ℝ) < (cycleDist (edgeStart e) v : ℝ) + 1 := by linarith
      have hnat : cycleDist (edgeEnd e) u < cycleDist (edgeStart e) v + 1 := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeEnd e) u : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeEnd e) u ≤ cycleDist (edgeStart e) v by omega)
      linarith
  · constructor
    · intro h
      have h' : (cycleDist (edgeStart e) u : ℝ) < (cycleDist (edgeEnd e) v : ℝ) := by linarith
      have hnat : cycleDist (edgeStart e) u < cycleDist (edgeEnd e) v := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeStart e) u : ℝ) + 1 ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeStart e) u + 1 ≤ cycleDist (edgeEnd e) v by omega)
      linarith
  · constructor
    · intro h
      have h' : (cycleDist (edgeStart e) u : ℝ) < (cycleDist (edgeStart e) v : ℝ) := by linarith
      have hnat : cycleDist (edgeStart e) u < cycleDist (edgeStart e) v := by exact_mod_cast h'
      omega
    · intro h
      have hcast : (cycleDist (edgeStart e) u : ℝ) + 1 ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast (show cycleDist (edgeStart e) u + 1 ≤ cycleDist (edgeStart e) v by omega)
      linarith

/-- Non-strict comparison on the closed left half `[0, 1/2]`. -/
theorem edgeWalkDist_le_of_leftKey_le {n : ℕ} (hn : 3 ≤ n) (e : Fin n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) {u v : Fin n} (h : leftKey e u ≤ leftKey e v) :
    edgeWalkDist e t u ≤ edgeWalkDist e t v := by
  rw [edgeWalkDist_eq_on_left hn e u ht0 ht1, edgeWalkDist_eq_on_left hn e v ht0 ht1]
  unfold leftKey at h
  split_ifs at h ⊢
  · have : (cycleDist (edgeStart e) u : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeStart e) u ≤ cycleDist (edgeStart e) v by omega)
    linarith
  · have : (cycleDist (edgeStart e) u : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeStart e) u ≤ cycleDist (edgeEnd e) v by omega)
    linarith
  · have : (cycleDist (edgeEnd e) u : ℝ) + 1 ≤ (cycleDist (edgeStart e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeEnd e) u + 1 ≤ cycleDist (edgeStart e) v by omega)
    linarith
  · have : (cycleDist (edgeEnd e) u : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeEnd e) u ≤ cycleDist (edgeEnd e) v by omega)
    linarith

/-- Non-strict comparison on the closed right half `[1/2, 1]`. -/
theorem edgeWalkDist_le_of_rightKey_le {n : ℕ} (hn : 3 ≤ n) (e : Fin n) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) {u v : Fin n} (h : rightKey e u ≤ rightKey e v) :
    edgeWalkDist e t u ≤ edgeWalkDist e t v := by
  rw [edgeWalkDist_eq_on_right hn e u ht0 ht1, edgeWalkDist_eq_on_right hn e v ht0 ht1]
  unfold rightKey at h
  split_ifs at h ⊢
  · have : (cycleDist (edgeEnd e) u : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeEnd e) u ≤ cycleDist (edgeEnd e) v by omega)
    linarith
  · have : (cycleDist (edgeEnd e) u : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeEnd e) u ≤ cycleDist (edgeStart e) v by omega)
    linarith
  · have : (cycleDist (edgeStart e) u : ℝ) + 1 ≤ (cycleDist (edgeEnd e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeStart e) u + 1 ≤ cycleDist (edgeEnd e) v by omega)
    linarith
  · have : (cycleDist (edgeStart e) u : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
      exact_mod_cast (show cycleDist (edgeStart e) u ≤ cycleDist (edgeStart e) v by omega)
    linarith

/-! ### Unique left and right minimizers and measure-zero ties -/

private lemma compl_nonempty_of_card_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n) :
    Sᶜ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hemp, Finset.card_empty] at hcard
  omega

/-- The free vertex minimizing `leftKey e` over `Sᶜ`, which is the unique nearest free facility
for all `t ∈ (0, 1/2)`. -/
noncomputable def leftWinner {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n) :
    Fin n :=
  Classical.choose (Finset.exists_min_image Sᶜ (leftKey e) (compl_nonempty_of_card_lt hS))

/-- The free vertex minimizing `rightKey e` over `Sᶜ`, which is the unique nearest free facility
for all `t ∈ (1/2, 1)`. -/
noncomputable def rightWinner {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n) :
    Fin n :=
  Classical.choose (Finset.exists_min_image Sᶜ (rightKey e) (compl_nonempty_of_card_lt hS))

/-- `leftWinner S e hS` belongs to `Sᶜ`. -/
theorem leftWinner_mem_compl {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n) :
    leftWinner S e hS ∈ Sᶜ :=
  (Classical.choose_spec
    (Finset.exists_min_image Sᶜ (leftKey e) (compl_nonempty_of_card_lt hS))).1

/-- `leftWinner S e hS` minimizes `leftKey e` over `Sᶜ`. -/
theorem leftKey_leftWinner_le {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n)
    {u : Fin n} (hu : u ∈ Sᶜ) : leftKey e (leftWinner S e hS) ≤ leftKey e u :=
  (Classical.choose_spec
    (Finset.exists_min_image Sᶜ (leftKey e) (compl_nonempty_of_card_lt hS))).2 u hu

/-- `rightWinner S e hS` belongs to `Sᶜ`. -/
theorem rightWinner_mem_compl {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n) :
    rightWinner S e hS ∈ Sᶜ :=
  (Classical.choose_spec
    (Finset.exists_min_image Sᶜ (rightKey e) (compl_nonempty_of_card_lt hS))).1

/-- `rightWinner S e hS` minimizes `rightKey e` over `Sᶜ`. -/
theorem rightKey_rightWinner_le {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n)
    {u : Fin n} (hu : u ∈ Sᶜ) : rightKey e (rightWinner S e hS) ≤ rightKey e u :=
  (Classical.choose_spec
    (Finset.exists_min_image Sᶜ (rightKey e) (compl_nonempty_of_card_lt hS))).2 u hu

/-- Characterization of `leftWinner` by minimality of `leftKey e` (unique when `3 ≤ n`). -/
theorem leftWinner_eq_iff {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n)
    (v : Fin n) : leftWinner S e hS = v ↔ v ∈ Sᶜ ∧ ∀ u ∈ Sᶜ, leftKey e v ≤ leftKey e u := by
  constructor
  · rintro rfl
    exact ⟨leftWinner_mem_compl S e hS, fun u hu ↦ leftKey_leftWinner_le S e hS hu⟩
  · rintro ⟨hv, hmin⟩
    apply leftKey_injective hn e
    exact le_antisymm (leftKey_leftWinner_le S e hS hv)
      (hmin _ (leftWinner_mem_compl S e hS))

/-- Characterization of `rightWinner` by minimality of `rightKey e` (unique when `3 ≤ n`). -/
theorem rightWinner_eq_iff {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n) (hS : S.card < n)
    (v : Fin n) : rightWinner S e hS = v ↔ v ∈ Sᶜ ∧ ∀ u ∈ Sᶜ, rightKey e v ≤ rightKey e u := by
  constructor
  · rintro rfl
    exact ⟨rightWinner_mem_compl S e hS, fun u hu ↦ rightKey_rightWinner_le S e hS hu⟩
  · rintro ⟨hv, hmin⟩
    apply rightKey_injective hn e
    exact le_antisymm (rightKey_rightWinner_le S e hS hv)
      (hmin _ (rightWinner_mem_compl S e hS))

/-- For all `t ∈ [0, 1/2]`, `immediateCost S e t = edgeWalkDist e t (leftWinner S e hS)`. -/
theorem immediateCost_eq_leftWinner {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    immediateCost S e t = edgeWalkDist e t (leftWinner S e hS) := by
  apply le_antisymm
  · exact immediateCost_le (leftWinner_mem_compl S e hS) e t
  · rw [le_immediateCost_iff hS]
    intro u hu
    exact edgeWalkDist_le_of_leftKey_le hn e ht0 ht1 (leftKey_leftWinner_le S e hS hu)

/-- For all `t ∈ [1/2, 1]`, `immediateCost S e t = edgeWalkDist e t (rightWinner S e hS)`. -/
theorem immediateCost_eq_rightWinner {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    immediateCost S e t = edgeWalkDist e t (rightWinner S e hS) := by
  apply le_antisymm
  · exact immediateCost_le (rightWinner_mem_compl S e hS) e t
  · rw [le_immediateCost_iff hS]
    intro u hu
    exact edgeWalkDist_le_of_rightKey_le hn e ht0 ht1 (rightKey_rightWinner_le S e hS hu)

/-- On the open interval `(0, 1/2)`, `leftWinner S e hS` is the unique minimizer. -/
theorem argminVertices_eq_singleton_left {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    argminVertices S e t = {leftWinner S e hS} := by
  ext v
  rw [mem_argminVertices_iff, Finset.mem_singleton,
    immediateCost_eq_leftWinner hn S e hS ht0.le ht1.le]
  constructor
  · rintro ⟨hv, hveq⟩
    by_contra hne
    have hlt : leftKey e (leftWinner S e hS) < leftKey e v :=
      lt_of_le_of_ne (leftKey_leftWinner_le S e hS hv)
        (fun h ↦ hne (leftKey_injective hn e h).symm)
    have hdist := (edgeWalkDist_lt_iff_leftKey_lt hn e ht0 ht1 _ _).mpr hlt
    linarith
  · rintro rfl
    exact ⟨leftWinner_mem_compl S e hS, rfl⟩

/-- On the open interval `(1/2, 1)`, `rightWinner S e hS` is the unique minimizer. -/
theorem argminVertices_eq_singleton_right {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t < 1) :
    argminVertices S e t = {rightWinner S e hS} := by
  ext v
  rw [mem_argminVertices_iff, Finset.mem_singleton,
    immediateCost_eq_rightWinner hn S e hS ht0.le ht1.le]
  constructor
  · rintro ⟨hv, hveq⟩
    by_contra hne
    have hlt : rightKey e (rightWinner S e hS) < rightKey e v :=
      lt_of_le_of_ne (rightKey_rightWinner_le S e hS hv)
        (fun h ↦ hne (rightKey_injective hn e h).symm)
    have hdist := (edgeWalkDist_lt_iff_rightKey_lt hn e ht0 ht1 _ _).mpr hlt
    linarith
  · rintro rfl
    exact ⟨rightWinner_mem_compl S e hS, rfl⟩

/-- Every tie point in `[0, 1]` lies in `{0, 1/2, 1}` (`sec:alg_small`). -/
theorem tiePoints_subset {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : S.card < n) (e : Fin n) :
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 < (argminVertices S e t).card} ⊆
      ({0, (1 / 2 : ℝ), 1} : Set ℝ) := by
  intro t ⟨⟨ht0, ht1⟩, hcard⟩
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨hne0, hneh, hne1⟩
  have hlt : t < 1 / 2 ∨ 1 / 2 < t := lt_or_gt_of_ne hneh
  rcases hlt with hL | hR
  · have hsing := argminVertices_eq_singleton_left hn S e hS
      (lt_of_le_of_ne ht0 (Ne.symm hne0)) hL
    rw [hsing, Finset.card_singleton] at hcard
    omega
  · have hsing := argminVertices_eq_singleton_right hn S e hS hR
      (lt_of_le_of_ne ht1 hne1)
    rw [hsing, Finset.card_singleton] at hcard
    omega

/-- The set of tie points in `[0, 1]` has Lebesgue measure zero (`sec:alg_small`). -/
theorem volume_tiePoints_eq_zero {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : S.card < n)
    (e : Fin n) :
    volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 < (argminVertices S e t).card} = 0 := by
  refine measure_mono_null (tiePoints_subset hn S hS e) ?_
  exact Set.Finite.measure_zero (Set.toFinite _) volume

/-! ### Exact half-interval integration of the recurrence integrand -/

private lemma integral_affine_add (a b c : ℝ) :
    ∫ t in a..b, (t + c) = (b - a) * ((a + b) / 2 + c) := by
  have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume a b := continuous_id'.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hid intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_affine_sub (a b c : ℝ) :
    ∫ t in a..b, ((1 - t) + c) = (b - a) * ((1 - (a + b) / 2) + c) := by
  have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume a b := continuous_id'.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hid) intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Exact integral of `edgeWalkDist e · v` on `[0, 1/2]` via its midpoint `t = 1/4`. -/
theorem intervalIntegral_edgeWalkDist_left {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) :
    ∫ t in (0 : ℝ)..(1 / 2), edgeWalkDist e t v = (1 / 2 : ℝ) * edgeWalkDist e (1 / 4) v := by
  have hcongr : Set.EqOn (fun t ↦ edgeWalkDist e t v)
      (fun t ↦ if cycleDist (edgeStart e) v ≤ cycleDist (edgeEnd e) v
        then t + (cycleDist (edgeStart e) v : ℝ)
        else (1 - t) + (cycleDist (edgeEnd e) v : ℝ))
      (Set.uIcc (0 : ℝ) (1 / 2)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    exact edgeWalkDist_eq_on_left hn e v ht.1 ht.2
  rw [intervalIntegral.integral_congr hcongr,
    edgeWalkDist_eq_on_left hn e v (by norm_num) (by norm_num)]
  split_ifs
  · rw [integral_affine_add]; ring
  · rw [integral_affine_sub]; ring

/-- Exact integral of `edgeWalkDist e · v` on `[1/2, 1]` via its midpoint `t = 3/4`. -/
theorem intervalIntegral_edgeWalkDist_right {n : ℕ} (hn : 3 ≤ n) (e v : Fin n) :
    ∫ t in (1 / 2 : ℝ)..1, edgeWalkDist e t v = (1 / 2 : ℝ) * edgeWalkDist e (3 / 4) v := by
  have hcongr : Set.EqOn (fun t ↦ edgeWalkDist e t v)
      (fun t ↦ if cycleDist (edgeEnd e) v ≤ cycleDist (edgeStart e) v
        then (1 - t) + (cycleDist (edgeEnd e) v : ℝ)
        else t + (cycleDist (edgeStart e) v : ℝ))
      (Set.uIcc (1 / 2 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    exact edgeWalkDist_eq_on_right hn e v ht.1 ht.2
  rw [intervalIntegral.integral_congr hcongr,
    edgeWalkDist_eq_on_right hn e v (by norm_num) (by norm_num)]
  split_ifs
  · rw [integral_affine_sub]; ring
  · rw [integral_affine_add]; ring

private lemma assignProb_sum_eq_left {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) (f : Finset (Fin n) → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S) = f (insert (leftWinner S e hS) S) := by
  have hsing := argminVertices_eq_singleton_left hn S e hS ht0 ht1
  have hmem := leftWinner_mem_compl S e hS
  calc
    ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)
      = ∑ v ∈ Sᶜ, (if v = leftWinner S e hS then 1 else 0) * f (insert v S) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [assignProb_of_argminVertices_eq_singleton hsing v]
    _ = ∑ v ∈ Sᶜ, if v = leftWinner S e hS then f (insert v S) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    _ = f (insert (leftWinner S e hS) S) := by
          rw [Finset.sum_ite_eq' Sᶜ (leftWinner S e hS)]
          simp [hmem]

private lemma assignProb_sum_eq_right {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) (f : Finset (Fin n) → ℝ) {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t < 1) :
    ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S) = f (insert (rightWinner S e hS) S) := by
  have hsing := argminVertices_eq_singleton_right hn S e hS ht0 ht1
  have hmem := rightWinner_mem_compl S e hS
  calc
    ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)
      = ∑ v ∈ Sᶜ, (if v = rightWinner S e hS then 1 else 0) * f (insert v S) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [assignProb_of_argminVertices_eq_singleton hsing v]
    _ = ∑ v ∈ Sᶜ, if v = rightWinner S e hS then f (insert v S) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    _ = f (insert (rightWinner S e hS) S) := by
          rw [Finset.sum_ite_eq' Sᶜ (rightWinner S e hS)]
          simp [hmem]

private lemma intervalIntegrable_assignProb_sum_left {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (e : Fin n) (hS : S.card < n) (f : Finset (Fin n) → ℝ) :
    IntervalIntegrable
      (fun t ↦ ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) volume 0 (1 / 2) := by
  refine (intervalIntegrable_const (c := f (insert (leftWinner S e hS) S))).congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := by
    rw [MeasureTheory.ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
  exact (assignProb_sum_eq_left hn S e hS f hmem.1 (lt_of_le_of_ne hmem.2 ht)).symm

private lemma intervalIntegrable_assignProb_sum_right {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (e : Fin n) (hS : S.card < n) (f : Finset (Fin n) → ℝ) :
    IntervalIntegrable
      (fun t ↦ ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) volume (1 / 2) 1 := by
  refine (intervalIntegrable_const (c := f (insert (rightWinner S e hS) S))).congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [MeasureTheory.ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
  rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hmem
  exact (assignProb_sum_eq_right hn S e hS f hmem.1 (lt_of_le_of_ne hmem.2 ht)).symm

/-- For any `f : Finset (Fin n) → ℝ`, the tie-breaking continuation integrand is
`IntervalIntegrable` on `[0, 1]`. -/
theorem intervalIntegrable_assignProb_sum {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) (f : Finset (Fin n) → ℝ) :
    IntervalIntegrable (fun t ↦ ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) volume 0 1 :=
  (intervalIntegrable_assignProb_sum_left hn S e hS f).trans
    (intervalIntegrable_assignProb_sum_right hn S e hS f)

/-- For any `f : Finset (Fin n) → ℝ`, the full recurrence integrand is `IntervalIntegrable` on
`[0, 1]`. -/
theorem intervalIntegrable_recurrenceIntegrand {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (e : Fin n) (hS : S.card < n) (f : Finset (Fin n) → ℝ) :
    IntervalIntegrable
      (fun t ↦ immediateCost S e t + ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) volume 0 1 :=
  ((continuous_immediateCost S e).intervalIntegrable 0 1).add
    (intervalIntegrable_assignProb_sum hn S e hS f)

/-- Exact integral of `immediateCost S e` on `[0, 1]`. -/
theorem intervalIntegral_immediateCost {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) :
    ∫ t in (0 : ℝ)..1, immediateCost S e t =
      (1 / 2 : ℝ) * edgeWalkDist e (1 / 4) (leftWinner S e hS) +
      (1 / 2 : ℝ) * edgeWalkDist e (3 / 4) (rightWinner S e hS) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_immediateCost S e).intervalIntegrable 0 (1 / 2))
    ((continuous_immediateCost S e).intervalIntegrable (1 / 2) 1)]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), immediateCost S e t =
      ∫ t in (0 : ℝ)..(1 / 2), edgeWalkDist e t (leftWinner S e hS) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    exact immediateCost_eq_leftWinner hn S e hS ht.1 ht.2
  have hR : ∫ t in (1 / 2 : ℝ)..1, immediateCost S e t =
      ∫ t in (1 / 2 : ℝ)..1, edgeWalkDist e t (rightWinner S e hS) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    exact immediateCost_eq_rightWinner hn S e hS ht.1 ht.2
  rw [hL, hR, intervalIntegral_edgeWalkDist_left hn, intervalIntegral_edgeWalkDist_right hn]

/-- Exact integral of the tie-breaking continuation sum on `[0, 1]`. -/
theorem intervalIntegral_assignProb_sum {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) (f : Finset (Fin n) → ℝ) :
    ∫ t in (0 : ℝ)..1, (∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) =
      (1 / 2 : ℝ) * f (insert (leftWinner S e hS) S) +
      (1 / 2 : ℝ) * f (insert (rightWinner S e hS) S) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_assignProb_sum_left hn S e hS f)
    (intervalIntegrable_assignProb_sum_right hn S e hS f)]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), (∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) =
      ∫ _t in (0 : ℝ)..(1 / 2), f (insert (leftWinner S e hS) S) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
    exact assignProb_sum_eq_left hn S e hS f hmem.1 (lt_of_le_of_ne hmem.2 ht)
  have hR : ∫ t in (1 / 2 : ℝ)..1, (∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) =
      ∫ _t in (1 / 2 : ℝ)..1, f (insert (rightWinner S e hS) S) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hmem
    exact assignProb_sum_eq_right hn S e hS f hmem.1 (lt_of_le_of_ne hmem.2 ht)
  rw [hL, hR, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Exact integral of `t ↦ assignProb S e t w` over `[0, 1]` for a single free vertex `w ∈ Sᶜ`. -/
theorem intervalIntegral_assignProb {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) {w : Fin n} (hw : w ∈ Sᶜ) :
    ∫ t in (0 : ℝ)..1, assignProb S e t w =
      (if leftWinner S e hS = w then (1 / 2 : ℝ) else 0) +
      (if rightWinner S e hS = w then (1 / 2 : ℝ) else 0) := by
  let f : Finset (Fin n) → ℝ := fun T ↦ if w ∈ T then 1 else 0
  have hfn : ∀ t : ℝ, ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S) = assignProb S e t w := by
    intro t
    have hwnot : w ∉ S := Finset.mem_compl.mp hw
    have hterm : ∀ v ∈ Sᶜ, assignProb S e t v * f (insert v S) =
        if v = w then assignProb S e t v else 0 := by
      intro v _
      dsimp [f]
      by_cases hvw : v = w
      · subst hvw; simp
      · have hne : w ≠ v := Ne.symm hvw
        simp [Finset.mem_insert, hne, hwnot, hvw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Sᶜ w]
    simp [hw]
  have hEq := intervalIntegral_assignProb_sum hn S e hS f
  simp_rw [hfn] at hEq
  rw [hEq]
  have hwnot : w ∉ S := Finset.mem_compl.mp hw
  dsimp [f]
  simp only [Finset.mem_insert, hwnot, or_false]
  by_cases hL : leftWinner S e hS = w <;> by_cases hR : rightWinner S e hS = w
  · simp [hL, hR]
  · have hR' : w ≠ rightWinner S e hS := fun h ↦ hR h.symm
    simp [hL, hR, hR']
  · have hL' : w ≠ leftWinner S e hS := fun h ↦ hL h.symm
    simp [hL, hR, hL']
  · have hL' : w ≠ leftWinner S e hS := fun h ↦ hL h.symm
    have hR' : w ≠ rightWinner S e hS := fun h ↦ hR h.symm
    simp [hL, hR, hL', hR']

/-- Exact deterministic integration of the full recurrence integrand over `[0, 1]`
(`sec:alg_small`). -/
theorem intervalIntegral_recurrenceIntegrand {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (e : Fin n)
    (hS : S.card < n) (f : Finset (Fin n) → ℝ) :
    ∫ t in (0 : ℝ)..1,
      (immediateCost S e t + ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S)) =
      (1 / 2 : ℝ) *
        (edgeWalkDist e (1 / 4) (leftWinner S e hS) + f (insert (leftWinner S e hS) S)) +
      (1 / 2 : ℝ) *
        (edgeWalkDist e (3 / 4) (rightWinner S e hS) + f (insert (rightWinner S e hS) S)) := by
  rw [intervalIntegral.integral_add ((continuous_immediateCost S e).intervalIntegrable 0 1)
    (intervalIntegrable_assignProb_sum hn S e hS f),
    intervalIntegral_immediateCost hn S e hS,
    intervalIntegral_assignProb_sum hn S e hS f]
  ring

end Papers.arxiv_2512_00506
