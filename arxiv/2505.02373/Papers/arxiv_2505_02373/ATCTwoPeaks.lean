module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.ATCOptBasic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First Binary Search and Visibility Peaks for Two-Guard ATC (Lemma 10)

This file formalizes **Lemma 10** (`lem:ATC.first_binary_search`, `main.tex:600-611`) and the
exact visibility peak and edge-classification sets $\mathsf{peak}(e, q)$, $U(h)$, $\overline{U}(h)$,
$V(h)$, $\overline{V}(h)$ (`main.tex:613-630`) together with their exact slope-maximizer
characterizations.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.FirstInterval`: bracket `(lo, hi]` with active affine pieces
  `lineF` and `lineG` of $f(h)$ and $g(h)$.
- `Papers.arxiv_2505_02373.Terrain.computeFirstIntervalM`: **Lemma 10** — $O(n \log n)$
  algorithm narrowing the search space for $h^*$ to `(y₀, y₀']` where both $f$ and $g$ are affine.
- `Papers.arxiv_2505_02373.Terrain.peak`: $\mathsf{peak}(e, q)$ — vertices on the segment $pq$
  where $p$ is the interior endpoint of the maximal visible sub-segment of $e$ from $q$.
- `Papers.arxiv_2505_02373.Terrain.fullVisEdges`, `partialVisEdges`: $U, \overline{U}, V,
  \overline{V}$ edge-visibility sets for a guard $q$.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeFirstIntervalM_spec`, `computeFirstIntervalM_time`:
  exactness and $O(n \log n)$ tick bound (**Lemma 10**).
- `Papers.arxiv_2505_02373.Terrain.peak_left_eq_argmax`, `peak_right_eq_argmax`: exact
  slope-maximizer characterizations of $\mathsf{peak}(e, q)$ for left and right guards.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Lemma 10: First binary search interval `(y₀, y₀']` -/

/-- Output of the first binary search (**Lemma 10**): the bracket `(lo, hi]` together with the
active affine lines `lineF` (positive slope) and `lineG` (negative slope) representing $f(h)$ and
$g(h)$ on `[lo, hi]`. -/
structure FirstInterval where
  /-- Lower endpoint $y_0 \ge y(T)$. -/
  lo : ℝ
  /-- Upper endpoint $y'_0 \in \mathbb{R} \cup \{\infty\}$. -/
  hi : WithTop ℝ
  /-- Active affine piece of $f(h)$ on `[lo, hi]`. -/
  lineF : AffineLine
  /-- Active affine piece of $g(h)$ on `[lo, hi]`. -/
  lineG : AffineLine

/-- Extract breakpoints `startH` from a list of `PLPiece`s in $O(m)$ ticks. -/
def extractBreakpointsM : List PLPiece → TimeM ℕ (List ℝ) :=
  listMapM (·.startH)

/-- Append two lists in `TimeM ℕ`, charging `xs.length` ticks. -/
def listAppendTimeM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], ys => pure ys
  | x :: xs, ys => do
    ✓
    let rest ← listAppendTimeM xs ys
    pure (x :: rest)

/-- `listAppendTimeM` computes `xs ++ ys`. -/
theorem listAppendTimeM_ret {α : Type*} (xs ys : List α) :
    ⟪listAppendTimeM xs ys⟫ = xs ++ ys := by
  induction xs with
  | nil => simp [listAppendTimeM]
  | cons x xs ih => simp [listAppendTimeM, ih]

/-- `listAppendTimeM` takes `xs.length` ticks. -/
theorem listAppendTimeM_time {α : Type*} (xs ys : List α) :
    (listAppendTimeM xs ys).time = xs.length := by
  induction xs with
  | nil => simp [listAppendTimeM]
  | cons x xs ih => simp [listAppendTimeM, ih]; omega

/-- **Lemma 10** (`lem:ATC.first_binary_search`, `main.tex:600-611`): computes the maximal
subinterval `(y₀, y₀']` (with `y₀ < h* ≤ y₀'` when `¬ T.ATCFeasible k T.maxY`) on which both
$f(h)$ and $g(h)$ are linear functions, in $O(n \log n)$ time. Parameterized by `k` so it is
directly reused for $k = 2$ (**Lemma 10**) and general $k \ge 2$ (**Lemma 15**). -/
noncomputable def computeFirstIntervalM (k : ℕ) : TimeM ℕ FirstInterval := do
  let yT ← T.computeMaxYM
  let envF ← T.computeFFuncM
  let envG ← T.computeGFuncM
  let bpF ← extractBreakpointsM envF
  let bpG ← extractBreakpointsM envG
  let allBp ← listAppendTimeM bpF bpG
  let (y0, y0') ← T.searchSortedEventsM k yT ⊤ allBp
  let lineF ← match envF with
    | [] => pure (⟨1, 0⟩ : AffineLine)
    | p :: rest => activeLineAuxM p.line y0 rest
  let lineG ← match envG with
    | [] => pure (⟨-1, 0⟩ : AffineLine)
    | p :: rest => activeLineAuxM p.line y0 rest
  pure ⟨y0, y0', lineF, lineG⟩

/-- Running time of `computeFirstIntervalM`: $O(n \log n)$ ticks (specifically at most
`120 * T.n * (Nat.clog 2 (2 * T.n) + 1)`). -/
theorem computeFirstIntervalM_time (k : ℕ) :
    (T.computeFirstIntervalM k).time ≤ 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  unfold computeFirstIntervalM extractBreakpointsM
  simp only [time_bind]
  have h1 := T.computeMaxYM_time
  have h2 := T.computeFFuncM_time
  have h3 := T.computeGFuncM_time
  set envF := ⟪T.computeFFuncM⟫
  set envG := ⟪T.computeGFuncM⟫
  have hlenF : envF.length ≤ T.n := T.computeFFuncM_length_le
  have hlenG : envG.length ≤ T.n := T.computeGFuncM_length_le
  have h4 : (listMapM (·.startH) envF).time = envF.length := listMapM_time _ _
  have h5 : (listMapM (·.startH) envG).time = envG.length := listMapM_time _ _
  have h6 : (listAppendTimeM ⟪listMapM (·.startH) envF⟫ ⟪listMapM (·.startH) envG⟫).time =
      envF.length := by
    rw [listAppendTimeM_time, listMapM_ret, List.length_map]
  set allBp := ⟪listAppendTimeM ⟪listMapM (·.startH) envF⟫ ⟪listMapM (·.startH) envG⟫⟫
  have hall_len : allBp.length ≤ 2 * T.n := by
    rw [show allBp = envF.map (·.startH) ++ envG.map (·.startH) by
      simp [allBp, listAppendTimeM_ret, listMapM_ret]]
    simp only [List.length_append, List.length_map]
    omega
  have h7 := T.searchSortedEventsM_time k ⟪T.computeMaxYM⟫ ⊤ allBp
  set y0 := ⟪T.searchSortedEventsM k ⟪T.computeMaxYM⟫ ⊤ allBp⟫.1
  have hclog : Nat.clog 2 allBp.length ≤ Nat.clog 2 (2 * T.n) := Nat.clog_mono_right 2 hall_len
  have hlog : Nat.log 2 allBp.length ≤ Nat.clog 2 (2 * T.n) :=
    (Nat.log_le_clog 2 allBp.length).trans hclog
  have hmul1 : allBp.length * Nat.clog 2 allBp.length ≤ 2 * T.n * (Nat.clog 2 (2 * T.n) + 1) :=
    (Nat.mul_le_mul hall_len hclog).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hmul2 : 92 * T.n * (Nat.log 2 allBp.length + 1) ≤
      92 * T.n * (Nat.clog 2 (2 * T.n) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1)
  have hn2 : 2 ≤ T.n := T.hn
  have hclog_pos : 1 ≤ Nat.clog 2 (2 * T.n) := Nat.clog_pos one_lt_two (by omega)
  have h28 : 28 * T.n ≤ 14 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
    calc 28 * T.n = 14 * T.n * 2 := by ring
      _ ≤ 14 * T.n * (Nat.clog 2 (2 * T.n) + 1) := Nat.mul_le_mul_left _ (by omega)
  have hsum : 14 * T.n * (Nat.clog 2 (2 * T.n) + 1) + 2 * T.n * (Nat.clog 2 (2 * T.n) + 1) +
      92 * T.n * (Nat.clog 2 (2 * T.n) + 1) ≤ 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
    have : 14 + 2 + 92 ≤ 120 := by omega
    calc 14 * T.n * (Nat.clog 2 (2 * T.n) + 1) + 2 * T.n * (Nat.clog 2 (2 * T.n) + 1) +
          92 * T.n * (Nat.clog 2 (2 * T.n) + 1)
        = (14 + 2 + 92) * (T.n * (Nat.clog 2 (2 * T.n) + 1)) := by ring
      _ ≤ 120 * (T.n * (Nat.clog 2 (2 * T.n) + 1)) := Nat.mul_le_mul_right _ this
      _ = 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by ring
  rw [h4, h5, h6]
  cases hF : envF with
  | nil =>
    cases hG : envG with
    | nil => simp only [time_bind, time_pure, List.length_nil]; omega
    | cons pG restG =>
      simp only [time_bind, time_pure, List.length_nil, List.length_cons]
      have hg := activeLineAuxM_time pG.line y0 restG
      rw [hG] at hlenG; simp only [List.length_cons] at hlenG; omega
  | cons pF restF =>
    cases hG : envG with
    | nil =>
      simp only [time_bind, time_pure, List.length_nil, List.length_cons]
      have hf := activeLineAuxM_time pF.line y0 restF
      rw [hF] at hlenF; simp only [List.length_cons] at hlenF; omega
    | cons pG restG =>
      simp only [time_bind, time_pure, List.length_cons]
      have hf := activeLineAuxM_time pF.line y0 restF
      have hg := activeLineAuxM_time pG.line y0 restG
      rw [hF] at hlenF; rw [hG] at hlenG; simp only [List.length_cons] at hlenF hlenG; omega

/-- Exact correctness of `computeFirstIntervalM` (**Lemma 10**, `lem:ATC.first_binary_search`,
`main.tex:600-611`): whenever `1 ≤ k` and `¬ T.ATCFeasible k T.maxY`, the returned interval
`I = (y₀, y₀']` brackets $h^* = T.\text{optAltitude } k$ (`T.maxY ≤ y₀ < h* ≤ y₀'`), `lineF` has
positive slope, `lineG` has negative slope, and for all $h \in [y_0, y'_0]$,
$f(h) = \text{lineF}(h)$ and $g(h) = \text{lineG}(h)$. -/
theorem computeFirstIntervalM_spec {k : ℕ} (hk : 1 ≤ k) (hnot : ¬ T.ATCFeasible k T.maxY) :
    let res := ⟪T.computeFirstIntervalM k⟫
    T.maxY ≤ res.lo ∧ (res.lo : WithTop ℝ) < res.hi ∧
    res.lo < T.optAltitude k ∧ (T.optAltitude k : WithTop ℝ) ≤ res.hi ∧
    0 < res.lineF.a ∧ res.lineG.a < 0 ∧
    (∀ h : ℝ, res.lo ≤ h → (h : WithTop ℝ) ≤ res.hi →
      T.fFunc h = (res.lineF.eval h : WithTop ℝ) ∧
      T.gFunc h = (res.lineG.eval h : WithBot ℝ)) := by
  unfold computeFirstIntervalM extractBreakpointsM
  simp only [ret_bind, T.computeMaxYM_ret, listMapM_ret, listAppendTimeM_ret]
  have hmax_lt : T.maxY < T.optAltitude k := lt_of_not_ge fun hle =>
    hnot ((T.atcFeasible_iff_optAltitude_le hk T.maxY).mpr hle)
  obtain ⟨hvalF, hposF, hevalF⟩ := T.computeFFuncM_correct
  obtain ⟨hvalG, hnegG, hevalG⟩ := T.computeGFuncM_correct
  have hneF : ⟪T.computeFFuncM⟫ ≠ [] := by
    intro h0
    have htop : T.fFunc T.maxY = ⊤ := by
      rw [← hevalF T.maxY le_rfl, h0, evalLowerEnv_nil]
    exact hnot (T.atcFeasible_mono_k (T.atcFeasible_one_of_fFunc_eq_top le_rfl htop) hk)
  have hneG : ⟪T.computeGFuncM⟫ ≠ [] := by
    intro h0
    have hbot : T.gFunc T.maxY = ⊥ := by
      rw [← hevalG T.maxY le_rfl, h0, evalUpperEnv_nil]
    exact hnot (T.atcFeasible_mono_k (T.atcFeasible_one_of_gFunc_eq_bot le_rfl hbot) hk)
  set allBp := ⟪T.computeFFuncM⟫.map (·.startH) ++ ⟪T.computeGFuncM⟫.map (·.startH)
  obtain ⟨hlo_ge, hlo_hi, _, hlo_star, hstar_hi, hno_bp⟩ :=
    T.searchSortedEventsM_spec hk le_rfl hmax_lt le_top allBp
  set y0 := ⟪T.searchSortedEventsM k T.maxY ⊤ allBp⟫.1
  set y0' := ⟪T.searchSortedEventsM k T.maxY ⊤ allBp⟫.2
  have hno_F : ∀ q ∈ ⟪T.computeFFuncM⟫, q.startH ≤ y0 ∨ y0' ≤ (q.startH : WithTop ℝ) := fun q hq =>
    hno_bp q.startH (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have hno_G : ∀ q ∈ ⟪T.computeGFuncM⟫, q.startH ≤ y0 ∨ y0' ≤ (q.startH : WithTop ℝ) := fun q hq =>
    hno_bp q.startH (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  cases hF : ⟪T.computeFFuncM⟫ with
  | nil => exact (hneF hF).elim
  | cons pF restF =>
    cases hG : ⟪T.computeGFuncM⟫ with
    | nil => exact (hneG hG).elim
    | cons pG restG =>
      simp only [ret_bind, ret_pure]
      have hvalF' : IsValidLowerEnv T.maxY (pF :: restF) := hF ▸ hvalF
      have hvalG' : IsValidLowerEnv T.maxY ((pG :: restG).map PLPiece.negLine) :=
        (isValidUpperEnv_iff T.maxY (pG :: restG)).mp (hG ▸ hvalG)
      have haF_pos : 0 < ⟪activeLineAuxM pF.line y0 restF⟫.a := by
        rcases activeLineAuxM_mem pF.line y0 restF with heq | ⟨q, hq, heq⟩
        · rw [heq]; exact hposF pF (hF ▸ List.mem_cons_self)
        · rw [heq]; exact hposF q (hF ▸ List.mem_cons_of_mem pF hq)
      have haG_neg : ⟪activeLineAuxM pG.line y0 restG⟫.a < 0 := by
        rcases activeLineAuxM_mem pG.line y0 restG with heq | ⟨q, hq, heq⟩
        · rw [heq]; exact hnegG pG (hG ▸ List.mem_cons_self)
        · rw [heq]; exact hnegG q (hG ▸ List.mem_cons_of_mem pG hq)
      refine ⟨hlo_ge, hlo_hi, hlo_star, hstar_hi, haF_pos, haG_neg, fun h hhlo hhhi => ?_⟩
      have hhmax : T.maxY ≤ h := hlo_ge.trans hhlo
      constructor
      · rw [← hevalF h hhmax, hF]
        exact evalLowerEnv_eq_activeLine hvalF' (fun q hq => hno_F q (hF ▸ hq)) hhlo hhhi
      · rw [← hevalG h hhmax, hG]
        exact evalUpperEnv_eq_activeLine hvalG' (fun q hq => hno_G q (hG ▸ hq)) hhlo hhhi

/-! ### Visibility peak $\mathsf{peak}(e, q)$ and sets $U, \overline{U}, V, \overline{V}$ -/

/-- Exact geometric definition of the visibility peak $\mathsf{peak}(e, q)$ (`main.tex:613-621`):
for an edge `e` that is not fully visible from `q`, if the visible subset of `e` from `q` is a
non-degenerate sub-segment with an interior endpoint `p` strictly between `T.leftVert e` and
`T.rightVert e` (splitting `e` into visible and invisible portions), then `T.peak e q` is the set
of vertices `v : Fin T.n` lying on the closed segment `segment ℝ p q`. Otherwise (including when
`e` is fully visible from `q` or no interior transition endpoint exists), `T.peak e q = ∅`. -/
def peak (e : Fin T.numEdges) (q : ℝ × ℝ) : Set (Fin T.n) :=
  {v : Fin T.n | ¬ T.FullyVisible (T.edgeSeg e) q ∧
    ∃ p ∈ T.edgeSeg e, (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 ∧
      ((∀ r ∈ T.edgeSeg e, T.Visible q r ↔ p.1 ≤ r.1) ∨
       (∀ r ∈ T.edgeSeg e, T.Visible q r ↔ r.1 ≤ p.1)) ∧
      T.verts v ∈ segment ℝ p q}

/-- Set of edges fully visible from guard `q` ($U(h)$ when $q = (f(h), h)$ and $\overline{U}(h)$
when $q = (g(h), h)$, `main.tex:624-627`). -/
def fullVisEdges (q : ℝ × ℝ) : Set (Fin T.numEdges) :=
  {e | T.FullyVisible (T.edgeSeg e) q}

/-- Set of pairs `(e, T.peak e q)` for edges `e` not fully visible from `q` with nonempty peak
($V(h)$ when $q = (f(h), h)$ and $\overline{V}(h)$ when $q = (g(h), h)$, `main.tex:625-627`). -/
def partialVisEdges (q : ℝ × ℝ) : Set (Fin T.numEdges × Set (Fin T.n)) :=
  {ep | ¬ T.FullyVisible (T.edgeSeg ep.1) q ∧ ep.2 = T.peak ep.1 q ∧ ep.2.Nonempty}

/-- Unfolding characterization of `fullVisEdges`. -/
theorem mem_fullVisEdges_iff (q : ℝ × ℝ) (e : Fin T.numEdges) :
    e ∈ T.fullVisEdges q ↔ T.FullyVisible (T.edgeSeg e) q := Iff.rfl

/-- Unfolding characterization of `partialVisEdges`. -/
theorem mem_partialVisEdges_iff (q : ℝ × ℝ) (ep : Fin T.numEdges × Set (Fin T.n)) :
    ep ∈ T.partialVisEdges q ↔
      ¬ T.FullyVisible (T.edgeSeg ep.1) q ∧ ep.2 = T.peak ep.1 q ∧ ep.2.Nonempty := Iff.rfl

/-- Helper: collinearity of `v` on `segment ℝ p (x, h)` when `x < v.1 < p.1`. -/
private lemma mem_segment_iff_segSlope_left {x h : ℝ} {p v : ℝ × ℝ}
    (hxv : x < v.1) (hvp : v.1 < p.1) :
    v ∈ segment ℝ p (x, h) ↔ segSlope (x, h) v = segSlope (x, h) p := by
  have hdx_xp : 0 < p.1 - x := sub_pos.mpr (hxv.trans hvp)
  have hdx_xv : 0 < v.1 - x := sub_pos.mpr hxv
  constructor
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    have h1 : a * p.1 + b * x = v.1 := by simpa using congrArg Prod.fst heq
    have h2 : a * p.2 + b * h = v.2 := by simpa using congrArg Prod.snd heq
    have ha_x : a * (p.1 - x) = v.1 - x := by linear_combination h1 - x * hab
    have ha_y : a * (p.2 - h) = v.2 - h := by linear_combination h2 - h * hab
    rw [segSlope_eq, segSlope_eq, div_eq_div_iff hdx_xv.ne' hdx_xp.ne']
    linear_combination -(p.1 - x) * ha_y + (p.2 - h) * ha_x
  · intro hsl
    rw [segSlope_eq, segSlope_eq, div_eq_div_iff hdx_xv.ne' hdx_xp.ne'] at hsl
    refine ⟨(v.1 - x) / (p.1 - x), (p.1 - v.1) / (p.1 - x),
      div_nonneg hdx_xv.le hdx_xp.le, div_nonneg (sub_pos.mpr hvp).le hdx_xp.le, ?_, ?_⟩
    · field_simp [hdx_xp.ne']; ring
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hdx_xp.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hdx_xp.ne']; linarith

/-- Symmetric collinearity of `v` on `segment ℝ p (x, h)` when `p.1 < v.1 < x`. -/
private lemma mem_segment_iff_revSlope_right {x h : ℝ} {p v : ℝ × ℝ}
    (hpv : p.1 < v.1) (hvx : v.1 < x) :
    v ∈ segment ℝ p (x, h) ↔ revSlope (x, h) v = revSlope (x, h) p := by
  have hdx_px : 0 < x - p.1 := sub_pos.mpr (hpv.trans hvx)
  have hdx_vx : 0 < x - v.1 := sub_pos.mpr hvx
  constructor
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    have h1 : a * p.1 + b * x = v.1 := by simpa using congrArg Prod.fst heq
    have h2 : a * p.2 + b * h = v.2 := by simpa using congrArg Prod.snd heq
    have ha_x : a * (x - p.1) = x - v.1 := by linear_combination x * hab - h1
    have ha_y : a * (p.2 - h) = v.2 - h := by linear_combination h2 - h * hab
    rw [revSlope_eq, revSlope_eq, div_eq_div_iff hdx_vx.ne' hdx_px.ne']
    linear_combination -(x - p.1) * ha_y + (p.2 - h) * ha_x
  · intro hsl
    rw [revSlope_eq, revSlope_eq, div_eq_div_iff hdx_vx.ne' hdx_px.ne'] at hsl
    refine ⟨(x - v.1) / (x - p.1), (v.1 - p.1) / (x - p.1),
      div_nonneg hdx_vx.le hdx_px.le, div_nonneg (sub_pos.mpr hpv).le hdx_px.le, ?_, ?_⟩
    · field_simp [hdx_px.ne']; ring
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hdx_px.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hdx_px.ne']; linarith

/-- Leftward visibility from `(g, h)` of `p ∈ T.graph` with `p.1 < g` in terms of `revSlope`. -/
theorem visible_left_of_guard_iff_revSlope {h g : ℝ} {p : ℝ × ℝ} (hh : T.maxY ≤ h)
    (hp : p ∈ T.graph) (hpg : p.1 < g) :
    T.Visible (g, h) p ↔
      ∀ j : Fin T.n, p.1 < (T.verts j).1 → (T.verts j).1 < g →
        revSlope (g, h) (T.verts j) ≤ revSlope (g, h) p := by
  rw [T.visible_altitude_iff_right hh hp hpg]
  constructor
  · intro hall j hpj hjg
    have hv := hall j hpj hjg.le
    have d1 : 0 < g - (T.verts j).1 := sub_pos.mpr hjg
    have d2 : 0 < g - p.1 := sub_pos.mpr hpg
    rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ d1 d2]
    linarith
  · intro hall j hpj hjg
    rcases hjg.eq_or_lt with heq | hlt
    · have hjh : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh
      rw [heq]
      nlinarith [sub_pos.mpr hpg]
    · have hs := hall j hpj hlt
      have d1 : 0 < g - (T.verts j).1 := sub_pos.mpr hlt
      have d2 : 0 < g - p.1 := sub_pos.mpr hpg
      rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ d1 d2] at hs
      linarith

/-- General slope-maximizer characterization of `T.peak e (fx, h)` for any left guard `(fx, h)`
strictly left of edge `e` (`fx < (T.leftVert e).1`, `T.maxY < h`) not seeing `e` completely:
- If `T.gPoint (T.rightVert e) h < (fx : WithBot ℝ)` strictly, then `T.peak e (fx, h)` is
  precisely the set of vertices `v ≤ T.leftIdx e` with `fx < (T.verts v).1` maximizing
  `segSlope (fx, h) (T.verts v)`.
- Otherwise (`(fx : WithBot ℝ) ≤ T.gPoint (T.rightVert e) h`), `T.peak e (fx, h) = ∅`. -/
theorem peak_left_eq_argmax_of_lt {e : Fin T.numEdges} {h fx : ℝ} (hh : T.maxY < h)
    (hfx_lt_L : fx < (T.leftVert e).1) (hnot : ¬ T.FullyVisible (T.edgeSeg e) (fx, h)) :
    (T.gPoint (T.rightVert e) h < (fx : WithBot ℝ) →
      ∀ v : Fin T.n, v ∈ T.peak e (fx, h) ↔
        fx < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
        ∀ w : Fin T.n, fx < (T.verts w).1 → w ≤ T.leftIdx e →
          segSlope (fx, h) (T.verts w) ≤ segSlope (fx, h) (T.verts v)) ∧
    ((fx : WithBot ℝ) ≤ T.gPoint (T.rightVert e) h → T.peak e (fx, h) = ∅) := by
  have hh_le : T.maxY ≤ h := hh.le
  have hfx_lt_R : fx < (T.rightVert e).1 := hfx_lt_L.trans (T.leftVert_x_lt_rightVert_x e)
  set S : Finset (Fin T.n) := Finset.univ.filter (fun w => fx < (T.verts w).1 ∧ w ≤ T.leftIdx e)
  have hL_mem : T.leftIdx e ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rwa [← T.leftVert_eq], le_rfl⟩
  have hS_ne : S.Nonempty := ⟨T.leftIdx e, hL_mem⟩
  set M := S.sup' hS_ne (fun w => segSlope (fx, h) (T.verts w))
  have hvis_edge_iff : ∀ r ∈ T.edgeSeg e, T.Visible (fx, h) r ↔
      h + M * (r.1 - fx) ≤ r.2 := by
    intro r hr
    have hr' := (T.mem_edgeSeg_iff e r).mp hr
    have hfx_r : fx < r.1 := hfx_lt_L.trans_le hr'.1
    rw [T.visible_right_of_guard_iff_slope hh_le (T.edgeSeg_subset_graph e hr) hfx_r]
    have hsub_M : (∀ w : Fin T.n, fx < (T.verts w).1 → (T.verts w).1 < r.1 →
        segSlope (fx, h) (T.verts w) ≤ segSlope (fx, h) r) ↔
        M ≤ segSlope (fx, h) r := by
      constructor
      · intro hall
        rw [Finset.sup'_le_iff]
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw_le_L : (T.verts w).1 ≤ (T.leftVert e).1 := by
          rw [T.leftVert_eq]; exact T.strictMono_x.monotone hw.2
        rcases (hw_le_L.trans hr'.1).eq_or_lt with heq | hlt
        · have hw_eq : T.verts w = r :=
            T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph w) (T.edgeSeg_subset_graph e hr) heq
          rw [hw_eq]
        · exact hall w hw.1 hlt
      · intro hMle w hxw hwr
        have hw_le : w ≤ T.leftIdx e := by
          by_contra hgt
          have hR_le : T.rightIdx e ≤ w := by
            change (T.rightIdx e).val ≤ w.val
            have : (T.leftIdx e).val < w.val := not_le.mp hgt
            rw [T.leftIdx_val] at this; rw [T.rightIdx_val]; omega
          have hR_x : (T.rightVert e).1 ≤ (T.verts w).1 := by
            rw [T.rightVert_eq]; exact T.strictMono_x.monotone hR_le
          linarith [hr'.2.1]
        have hwS : w ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hxw, hw_le⟩
        exact (Finset.le_sup' (fun w => segSlope (fx, h) (T.verts w)) hwS).trans hMle
    rw [hsub_M, segSlope_eq, le_div_iff₀ (sub_pos.mpr hfx_r)]
    constructor <;> intro h1 <;> linarith
  constructor
  · intro hvisR v
    have hR_strict : h + M * ((T.rightVert e).1 - fx) < (T.rightVert e).2 := by
      have hM_lt : M < segSlope (fx, h) (T.rightVert e) := by
        rw [Finset.sup'_lt_iff]
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw_lt_R : (T.verts w).1 < (T.rightVert e).1 :=
          (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hw.2 :
            (T.verts w).1 ≤ (T.leftVert e).1).trans_lt (T.leftVert_x_lt_rightVert_x e)
        have d1 : 0 < (T.verts w).1 - fx := sub_pos.mpr hw.1
        have d2 : 0 < (T.rightVert e).1 - fx := sub_pos.mpr hfx_lt_R
        rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d1 d2]
        by_cases hy : (T.rightVert e).2 < (T.verts w).2
        · have hray_lt : rayHitX (T.rightVert e) (T.verts w) h < fx :=
            WithBot.coe_lt_coe.mp ((T.rayHitX_le_gPoint hw_lt_R hy).trans_lt hvisR)
          rw [rayHitX_eq] at hray_lt
          have hdy : 0 < (T.verts w).2 - (T.rightVert e).2 := sub_pos.mpr hy
          have h1 : (h - (T.rightVert e).2) * ((T.verts w).1 - (T.rightVert e).1) <
              (fx - (T.rightVert e).1) * ((T.verts w).2 - (T.rightVert e).2) := by
            have := (div_lt_iff₀ hdy).mp (by linarith :
              (h - (T.rightVert e).2) * ((T.verts w).1 - (T.rightVert e).1) /
                ((T.verts w).2 - (T.rightVert e).2) < fx - (T.rightVert e).1)
            linarith
          nlinarith
        · have hy' : (T.verts w).2 ≤ (T.rightVert e).2 := not_lt.mp hy
          have hRh : (T.rightVert e).2 < h :=
            (T.point_y_le_maxY (T.rightVert_mem_graph e)).trans_lt hh
          nlinarith
      rw [segSlope_eq, lt_div_iff₀ (sub_pos.mpr hfx_lt_R)] at hM_lt
      linarith
    have hL_lt : (T.leftVert e).2 < h + M * ((T.leftVert e).1 - fx) := by
      by_contra hge
      have hL_vis : T.Visible (fx, h) (T.leftVert e) :=
        (hvis_edge_iff _ (T.leftVert_mem_edgeSeg e)).mpr (not_lt.mp hge)
      have hR_vis : T.Visible (fx, h) (T.rightVert e) :=
        (hvis_edge_iff _ (T.rightVert_mem_edgeSeg e)).mpr hR_strict.le
      exact hnot ((T.fullyVisible_edge_iff_endpoints hh_le).mpr ⟨hL_vis, hR_vis⟩)
    set p₀ := shadowHitPoint fx h M (T.leftVert e) (T.rightVert e)
    have ⟨hp₀_mem, hp₀_gt, hp₀_le, hp₀_ray, hp₀_un, hp₀_vis⟩ :=
      T.shadowHitPoint_spec (e := e) hL_lt hR_strict.le
    have hp₀_lt_R : p₀.1 < (T.rightVert e).1 := by
      rcases hp₀_le.eq_or_lt with heq | hlt
      · exfalso
        have hpR : p₀ = T.rightVert e :=
          T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp₀_mem)
            (T.rightVert_mem_graph e) heq
        have hp₀_ray' : p₀.2 = h + M * (p₀.1 - fx) := hp₀_ray
        rw [hpR] at hp₀_ray'
        linarith
      · exact hlt
    have hp₀_split : ∀ r ∈ T.edgeSeg e, T.Visible (fx, h) r ↔ p₀.1 ≤ r.1 := by
      intro r hr
      rw [hvis_edge_iff r hr]
      constructor
      · intro hge; exact not_lt.mp fun hlt => (hp₀_un r hr hlt).not_ge hge
      · exact hp₀_vis r hr
    have hp₀_slope : segSlope (fx, h) p₀ = M := by
      have hdx : 0 < p₀.1 - fx := sub_pos.mpr (hfx_lt_L.trans hp₀_gt)
      rw [segSlope_eq, hp₀_ray]
      field_simp [hdx.ne']; ring
    constructor
    · rintro ⟨_, p, hp_mem, hp_gtL, hp_ltR, hsplit, hseg⟩
      have hp_eq : p = p₀ := by
        rcases hsplit with hR_dir | hL_dir
        · have hpeq1 : p.1 = p₀.1 := by
            apply le_antisymm
            · exact (hR_dir p₀ hp₀_mem).mp ((hp₀_split p₀ hp₀_mem).mpr le_rfl)
            · exact (hp₀_split p hp_mem).mp ((hR_dir p hp_mem).mpr le_rfl)
          exact T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp_mem)
            (T.edgeSeg_subset_graph e hp₀_mem) hpeq1
        · exfalso
          have hL_vis : T.Visible (fx, h) (T.leftVert e) :=
            (hL_dir _ (T.leftVert_mem_edgeSeg e)).mpr hp_gtL.le
          exact hL_lt.not_ge ((hvis_edge_iff _ (T.leftVert_mem_edgeSeg e)).mp hL_vis)
      rw [hp_eq] at hseg
      have hv_bounds : fx < (T.verts v).1 ∧ (T.verts v).1 < p₀.1 := by
        obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
        have h1 : a * p₀.1 + b * fx = (T.verts v).1 := by simpa using congrArg Prod.fst heq
        have h2 : a * p₀.2 + b * h = (T.verts v).2 := by simpa using congrArg Prod.snd heq
        have hv_lt_h : (T.verts v).2 < h := (T.vert_y_le_maxY v).trans_lt hh
        have ha_pos : 0 < a := by
          rcases ha.eq_or_lt with rfl | hpos
          · have hb1 : b = 1 := by linarith
            rw [hb1] at h2; linarith
          · exact hpos
        have hdx_p : 0 < p₀.1 - fx := sub_pos.mpr (hfx_lt_L.trans hp₀_gt)
        have hfx_v : fx < (T.verts v).1 := by
          have : (T.verts v).1 - fx = a * (p₀.1 - fx) := by linear_combination -h1 + fx * hab
          have := mul_pos ha_pos hdx_p
          linarith
        have hv_le_p₀ : (T.verts v).1 ≤ p₀.1 := by
          have : p₀.1 - (T.verts v).1 = b * (p₀.1 - fx) := by linear_combination h1 - p₀.1 * hab
          have := mul_nonneg hb hdx_p.le
          linarith
        have hv_lt_p₀ : (T.verts v).1 < p₀.1 := by
          rcases hv_le_p₀.eq_or_lt with heq' | hlt'
          · exfalso
            have hv_gtL : (T.leftVert e).1 < (T.verts v).1 := heq'.symm ▸ hp₀_gt
            have hv_ltR : (T.verts v).1 < (T.rightVert e).1 := heq'.symm ▸ hp₀_lt_R
            have h1' : T.leftIdx e < v :=
              T.strictMono_x.lt_iff_lt.mp (by rwa [← T.leftVert_eq])
            have h2' : v < T.rightIdx e :=
              T.strictMono_x.lt_iff_lt.mp (by rwa [← T.rightVert_eq])
            change (T.leftIdx e).val < v.val at h1'
            change v.val < (T.rightIdx e).val at h2'
            rw [T.leftIdx_val] at h1'; rw [T.rightIdx_val] at h2'; omega
          · exact hlt'
        exact ⟨hfx_v, hv_lt_p₀⟩
      have hv_le_L : v ≤ T.leftIdx e := by
        by_contra hgt
        have hR_le : T.rightIdx e ≤ v := by
          change (T.rightIdx e).val ≤ v.val
          have : (T.leftIdx e).val < v.val := not_le.mp hgt
          rw [T.leftIdx_val] at this; rw [T.rightIdx_val]; omega
        have hR_x : (T.rightVert e).1 ≤ (T.verts v).1 := by
          rw [T.rightVert_eq]; exact T.strictMono_x.monotone hR_le
        linarith [hv_bounds.2, hp₀_lt_R]
      have hsl : segSlope (fx, h) (T.verts v) = M := by
        rw [← hp₀_slope]
        exact (mem_segment_iff_segSlope_left hv_bounds.1 hv_bounds.2).mp hseg
      refine ⟨hv_bounds.1, hv_le_L, fun w hxw hwL => ?_⟩
      rw [hsl]
      exact Finset.le_sup' (fun w => segSlope (fx, h) (T.verts w))
        (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hxw, hwL⟩)
    · rintro ⟨hfx_v, hvL, hmax⟩
      refine ⟨hnot, p₀, hp₀_mem, hp₀_gt, hp₀_lt_R, Or.inl hp₀_split, ?_⟩
      have hv_lt_p₀ : (T.verts v).1 < p₀.1 :=
        (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hvL :
          (T.verts v).1 ≤ (T.leftVert e).1).trans_lt hp₀_gt
      rw [mem_segment_iff_segSlope_left hfx_v hv_lt_p₀, hp₀_slope]
      apply le_antisymm
      · exact Finset.le_sup' (fun w => segSlope (fx, h) (T.verts w))
          (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hfx_v, hvL⟩)
      · rw [Finset.sup'_le_iff]
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hmax w hw.1 hw.2
  · intro hgeR
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, p, hp_mem, hp_gtL, hp_ltR, hsplit, _⟩
    rcases hsplit with hR_dir | hL_dir
    · have hR_vis : T.Visible (fx, h) (T.rightVert e) :=
        (hR_dir _ (T.rightVert_mem_edgeSeg e)).mpr hp_ltR.le
      have hR_le : T.gPoint (T.rightVert e) h ≤ (fx : WithBot ℝ) :=
        (T.visible_left_iff_gPoint_le hh_le (T.rightVert_mem_graph e) hfx_lt_R.le).mp hR_vis
      have hR_eq : T.gPoint (T.rightVert e) h = (fx : WithBot ℝ) := le_antisymm hR_le hgeR
      have hR_idx_pos : 0 < (T.rightIdx e).val := by rw [T.rightIdx_val]; omega
      have hpar_gt :
          (T.verts (T.rightIdx e)).2 < (T.verts (T.sptLeftParent (T.rightIdx e) hR_idx_pos)).2 := by
        by_contra hle
        have hbot := T.gPoint_vert_eq_bot_of_sptLeft_le hR_idx_pos (not_lt.mp hle) (h := h)
        rw [← T.rightVert_eq] at hbot
        rw [hbot] at hR_eq
        cases hR_eq
      have hR_ray := T.gPoint_vert_eq_rayHitX_sptLeft hR_idx_pos hh_le hpar_gt
      rw [← T.rightVert_eq] at hR_ray hpar_gt
      rw [hR_ray, WithBot.coe_eq_coe] at hR_eq
      set w := T.sptLeftParent (T.rightIdx e) hR_idx_pos
      have hw_lt : w < T.rightIdx e := T.sptLeftParent_lt (T.rightIdx e) hR_idx_pos
      have hw_le_L : w ≤ T.leftIdx e := by
        change w.val ≤ (T.leftIdx e).val
        have : w.val < (T.rightIdx e).val := hw_lt
        rw [T.rightIdx_val] at this; rw [T.leftIdx_val]; omega
      have hw_gt_fx : fx < (T.verts w).1 := by
        have hwh : (T.verts w).2 < h := (T.vert_y_le_maxY w).trans_lt hh
        have hw_x_lt : (T.verts w).1 < (T.rightVert e).1 := by
          rw [T.rightVert_eq]; exact T.strictMono_x hw_lt
        rw [← hR_eq, rayHitX_eq]
        have hdy : 0 < (T.verts w).2 - (T.rightVert e).2 := sub_pos.mpr hpar_gt
        have h1 : (h - (T.rightVert e).2) * ((T.verts w).1 - (T.rightVert e).1) /
            ((T.verts w).2 - (T.rightVert e).2) < (T.verts w).1 - (T.rightVert e).1 := by
          rw [div_lt_iff₀ hdy]
          nlinarith
        linarith
      have hsl_eq : segSlope (fx, h) (T.verts w) = segSlope (fx, h) (T.rightVert e) := by
        have hdx1 : 0 < (T.verts w).1 - fx := sub_pos.mpr hw_gt_fx
        have hdx2 : 0 < (T.rightVert e).1 - fx := sub_pos.mpr hfx_lt_R
        have hdy : 0 < (T.verts w).2 - (T.rightVert e).2 := sub_pos.mpr hpar_gt
        rw [rayHitX_eq] at hR_eq
        have hmul : (h - (T.rightVert e).2) * ((T.verts w).1 - (T.rightVert e).1) =
            (fx - (T.rightVert e).1) * ((T.verts w).2 - (T.rightVert e).2) := by
          have := (div_eq_iff hdy.ne').mp (show (h - (T.rightVert e).2) *
              ((T.verts w).1 - (T.rightVert e).1) / ((T.verts w).2 - (T.rightVert e).2) =
              fx - (T.rightVert e).1 by linarith)
          linarith
        rw [segSlope_eq, segSlope_eq, div_eq_div_iff hdx1.ne' hdx2.ne']
        nlinarith
      have hM_ge : segSlope (fx, h) (T.rightVert e) ≤ M :=
        hsl_eq ▸ Finset.le_sup' (fun u => segSlope (fx, h) (T.verts u))
          (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw_gt_fx,
            hw_le_L⟩)
      have hp_vis : T.Visible (fx, h) p := (hR_dir p hp_mem).mpr le_rfl
      have hL_not : ¬ T.Visible (fx, h) (T.leftVert e) := by
        intro hLv; exact hnot ((T.fullyVisible_edge_iff_endpoints hh_le).mpr ⟨hLv, hR_vis⟩)
      have hL_lt' : (T.leftVert e).2 < h + M * ((T.leftVert e).1 - fx) :=
        lt_of_not_ge fun hle => hL_not ((hvis_edge_iff _ (T.leftVert_mem_edgeSeg e)).mpr hle)
      have hR_le' : (T.rightVert e).2 ≤ h + M * ((T.rightVert e).1 - fx) := by
        rw [segSlope_eq, div_le_iff₀ (sub_pos.mpr hfx_lt_R)] at hM_ge; linarith
      have hp_ge' : h + M * (p.1 - fx) ≤ p.2 := (hvis_edge_iff p hp_mem).mp hp_vis
      have hp' := (T.mem_edgeSeg_iff e p).mp hp_mem
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hp2 : p.2 = (T.leftVert e).2 + ((T.rightVert e).2 - (T.leftVert e).2) *
          (p.1 - (T.leftVert e).1) / ((T.rightVert e).1 - (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx_e.ne']
      have hmul : ((T.rightVert e).1 - (T.leftVert e).1) * (p.2 - (h + M * (p.1 - fx))) =
          ((T.rightVert e).1 - p.1) * ((T.leftVert e).2 - (h + M * ((T.leftVert e).1 - fx))) +
          (p.1 - (T.leftVert e).1) * ((T.rightVert e).2 - (h + M * ((T.rightVert e).1 - fx))) := by
        rw [hp2]; field_simp [hdx_e.ne']; ring
      nlinarith
    · have hL_vis : T.Visible (fx, h) (T.leftVert e) :=
        (hL_dir _ (T.leftVert_mem_edgeSeg e)).mpr hp_gtL.le
      have hp_vis : T.Visible (fx, h) p := (hL_dir p hp_mem).mpr le_rfl
      have hR_not : ¬ T.Visible (fx, h) (T.rightVert e) :=
        fun hRv => (hL_dir _ (T.rightVert_mem_edgeSeg e)).mp hRv |>.not_gt hp_ltR
      have hL_ge' : h + M * ((T.leftVert e).1 - fx) ≤ (T.leftVert e).2 :=
        (hvis_edge_iff _ (T.leftVert_mem_edgeSeg e)).mp hL_vis
      have hL_le' : (T.leftVert e).2 ≤ h + M * ((T.leftVert e).1 - fx) := by
        have hM_ge := Finset.le_sup' (fun u => segSlope (fx, h) (T.verts u)) hL_mem
        rw [← T.leftVert_eq, segSlope_eq, div_le_iff₀ (sub_pos.mpr hfx_lt_L)] at hM_ge
        linarith
      have hL_eq' : (T.leftVert e).2 = h + M * ((T.leftVert e).1 - fx) := le_antisymm hL_le' hL_ge'
      have hp_ge' : h + M * (p.1 - fx) ≤ p.2 := (hvis_edge_iff p hp_mem).mp hp_vis
      have hR_lt' : (T.rightVert e).2 < h + M * ((T.rightVert e).1 - fx) :=
        lt_of_not_ge fun hge => hR_not ((hvis_edge_iff _ (T.rightVert_mem_edgeSeg e)).mpr hge)
      have hp' := (T.mem_edgeSeg_iff e p).mp hp_mem
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hp2 : p.2 = (T.leftVert e).2 + ((T.rightVert e).2 - (T.leftVert e).2) *
          (p.1 - (T.leftVert e).1) / ((T.rightVert e).1 - (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx_e.ne']
      have hmul : ((T.rightVert e).1 - (T.leftVert e).1) * (p.2 - (h + M * (p.1 - fx))) =
          ((T.rightVert e).1 - p.1) * ((T.leftVert e).2 - (h + M * ((T.leftVert e).1 - fx))) +
          (p.1 - (T.leftVert e).1) * ((T.rightVert e).2 - (h + M * ((T.rightVert e).1 - fx))) := by
        rw [hp2]; field_simp [hdx_e.ne']; ring
      nlinarith

/-- Exact slope-maximizer characterization of `T.peak e (fx, h)` for a left guard `(fx, h)`
with `T.maxY < h` and `(fx : WithTop ℝ) ≤ T.fFunc h` when `e` is not fully visible. -/
theorem peak_left_eq_argmax {e : Fin T.numEdges} {h fx : ℝ} (hh : T.maxY < h)
    (hfx : (fx : WithTop ℝ) ≤ T.fFunc h) (hnot : ¬ T.FullyVisible (T.edgeSeg e) (fx, h)) :
    fx < (T.leftVert e).1 ∧
    (T.gPoint (T.rightVert e) h < (fx : WithBot ℝ) →
      ∀ v : Fin T.n, v ∈ T.peak e (fx, h) ↔
        fx < (T.verts v).1 ∧ v ≤ T.leftIdx e ∧
        ∀ w : Fin T.n, fx < (T.verts w).1 → w ≤ T.leftIdx e →
          segSlope (fx, h) (T.verts w) ≤ segSlope (fx, h) (T.verts v)) ∧
    ((fx : WithBot ℝ) ≤ T.gPoint (T.rightVert e) h → T.peak e (fx, h) = ∅) := by
  have hh_le : T.maxY ≤ h := hh.le
  have hfx_lt_L : fx < (T.leftVert e).1 := by
    by_contra hge
    have hL_le : (T.leftVert e).1 ≤ fx := not_lt.mp hge
    apply hnot
    rcases le_or_gt fx (T.rightVert e).1 with hleR | hgtR
    · exact T.fullyVisible_edge_of_x_mem hh_le hL_le hleR
    · rw [T.fullyVisible_iff]
      intro p hp
      have hp' := (T.mem_edgeSeg_iff e p).mp hp
      exact T.visible_of_le_fFunc hh_le hfx (T.edgeSeg_subset_graph e hp) (hp'.2.1.trans hgtR.le)
  exact ⟨hfx_lt_L, T.peak_left_eq_argmax_of_lt hh hfx_lt_L hnot⟩

/-- General slope-maximizer characterization of `T.peak e (gx, h)` for any right guard `(gx, h)`
strictly right of edge `e` (`(T.rightVert e).1 < gx`, `T.maxY < h`) not seeing `e` completely. -/
theorem peak_right_eq_argmax_of_gt {e : Fin T.numEdges} {h gx : ℝ} (hh : T.maxY < h)
    (hR_lt_gx : (T.rightVert e).1 < gx) (hnot : ¬ T.FullyVisible (T.edgeSeg e) (gx, h)) :
    ((gx : WithTop ℝ) < T.fPoint (T.leftVert e) h →
      ∀ v : Fin T.n, v ∈ T.peak e (gx, h) ↔
        (T.verts v).1 < gx ∧ T.rightIdx e ≤ v ∧
        ∀ w : Fin T.n, (T.verts w).1 < gx → T.rightIdx e ≤ w →
          revSlope (gx, h) (T.verts w) ≤ revSlope (gx, h) (T.verts v)) ∧
    (T.fPoint (T.leftVert e) h ≤ (gx : WithTop ℝ) → T.peak e (gx, h) = ∅) := by
  have hh_le : T.maxY ≤ h := hh.le
  have hL_lt_gx : (T.leftVert e).1 < gx := (T.leftVert_x_lt_rightVert_x e).trans hR_lt_gx
  set S : Finset (Fin T.n) := Finset.univ.filter (fun w => (T.verts w).1 < gx ∧ T.rightIdx e ≤ w)
  have hR_mem : T.rightIdx e ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rwa [← T.rightVert_eq], le_rfl⟩
  have hS_ne : S.Nonempty := ⟨T.rightIdx e, hR_mem⟩
  set M := S.sup' hS_ne (fun w => revSlope (gx, h) (T.verts w))
  have hvis_edge_iff : ∀ r ∈ T.edgeSeg e, T.Visible (gx, h) r ↔
      h + M * (gx - r.1) ≤ r.2 := by
    intro r hr
    have hr' := (T.mem_edgeSeg_iff e r).mp hr
    have hr_gx : r.1 < gx := hr'.2.1.trans_lt hR_lt_gx
    rw [T.visible_left_of_guard_iff_revSlope hh_le (T.edgeSeg_subset_graph e hr) hr_gx]
    have hsub_M : (∀ w : Fin T.n, r.1 < (T.verts w).1 → (T.verts w).1 < gx →
        revSlope (gx, h) (T.verts w) ≤ revSlope (gx, h) r) ↔
        M ≤ revSlope (gx, h) r := by
      constructor
      · intro hall
        rw [Finset.sup'_le_iff]
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hR_le_w : (T.rightVert e).1 ≤ (T.verts w).1 := by
          rw [T.rightVert_eq]; exact T.strictMono_x.monotone hw.2
        rcases (hr'.2.1.trans hR_le_w).eq_or_lt with heq | hlt
        · have hw_eq : T.verts w = r :=
            T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph w) (T.edgeSeg_subset_graph e hr) heq.symm
          rw [hw_eq]
        · exact hall w hlt hw.1
      · intro hMle w hrw hwg
        have hR_le : T.rightIdx e ≤ w := by
          by_contra hlt
          have hw_le_L : w ≤ T.leftIdx e := by
            change w.val ≤ (T.leftIdx e).val
            have : w.val < (T.rightIdx e).val := not_le.mp hlt
            rw [T.rightIdx_val] at this; rw [T.leftIdx_val]; omega
          have hw_x : (T.verts w).1 ≤ (T.leftVert e).1 := by
            rw [T.leftVert_eq]; exact T.strictMono_x.monotone hw_le_L
          linarith [hr'.1]
        have hwS : w ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hwg, hR_le⟩
        exact (Finset.le_sup' (fun w => revSlope (gx, h) (T.verts w)) hwS).trans hMle
    rw [hsub_M, revSlope_eq, le_div_iff₀ (sub_pos.mpr hr_gx)]
    constructor <;> intro h1 <;> linarith
  constructor
  · intro hvisL v
    have hL_strict : h + M * (gx - (T.leftVert e).1) < (T.leftVert e).2 := by
      have hM_lt : M < revSlope (gx, h) (T.leftVert e) := by
        rw [Finset.sup'_lt_iff]
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hL_lt_w : (T.leftVert e).1 < (T.verts w).1 :=
          (T.leftVert_x_lt_rightVert_x e).trans_le
            (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hw.2)
        have d1 : 0 < gx - (T.verts w).1 := sub_pos.mpr hw.1
        have d2 : 0 < gx - (T.leftVert e).1 := sub_pos.mpr hL_lt_gx
        rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d1 d2]
        by_cases hy : (T.leftVert e).2 < (T.verts w).2
        · have hray_gt : gx < rayHitX (T.leftVert e) (T.verts w) h :=
            WithTop.coe_lt_coe.mp (hvisL.trans_le (T.fPoint_le_rayHitX hL_lt_w hy))
          rw [rayHitX_eq] at hray_gt
          have hdy : 0 < (T.verts w).2 - (T.leftVert e).2 := sub_pos.mpr hy
          have h1 : (gx - (T.leftVert e).1) * ((T.verts w).2 - (T.leftVert e).2) <
              (h - (T.leftVert e).2) * ((T.verts w).1 - (T.leftVert e).1) := by
            have := (lt_div_iff₀ hdy).mp (by linarith :
              gx - (T.leftVert e).1 < (h - (T.leftVert e).2) *
                ((T.verts w).1 - (T.leftVert e).1) / ((T.verts w).2 - (T.leftVert e).2))
            linarith
          nlinarith
        · have hy' : (T.verts w).2 ≤ (T.leftVert e).2 := not_lt.mp hy
          have hLh : (T.leftVert e).2 < h :=
            (T.point_y_le_maxY (T.leftVert_mem_graph e)).trans_lt hh
          nlinarith
      rw [revSlope_eq, lt_div_iff₀ (sub_pos.mpr hL_lt_gx)] at hM_lt
      linarith
    have hR_lt : (T.rightVert e).2 < h + M * (gx - (T.rightVert e).1) := by
      by_contra hge
      have hL_vis : T.Visible (gx, h) (T.leftVert e) :=
        (hvis_edge_iff _ (T.leftVert_mem_edgeSeg e)).mpr hL_strict.le
      have hR_vis : T.Visible (gx, h) (T.rightVert e) :=
        (hvis_edge_iff _ (T.rightVert_mem_edgeSeg e)).mpr (not_lt.mp hge)
      exact hnot ((T.fullyVisible_edge_iff_endpoints hh_le).mpr ⟨hL_vis, hR_vis⟩)
    set da := (T.leftVert e).2 - (h + M * (gx - (T.leftVert e).1))
    set db := (h + M * (gx - (T.rightVert e).1)) - (T.rightVert e).2
    set t := da / (da + db)
    set p₀ : ℝ × ℝ := ((T.leftVert e).1 + t * ((T.rightVert e).1 - (T.leftVert e).1),
      (T.leftVert e).2 + t * ((T.rightVert e).2 - (T.leftVert e).2))
    have hda : 0 < da := sub_pos.mpr hL_strict
    have hdb : 0 < db := sub_pos.mpr hR_lt
    have hsum : 0 < da + db := by linarith
    have ht0 : 0 < t := div_pos hda hsum
    have ht1 : t < 1 := (div_lt_one hsum).mpr (by linarith)
    have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
    have hp₀_gtL : (T.leftVert e).1 < p₀.1 := by dsimp only [p₀]; nlinarith
    have hp₀_ltR : p₀.1 < (T.rightVert e).1 := by dsimp only [p₀]; nlinarith
    have hp₀_line : p₀.2 = T.edgeLine e p₀.1 := by
      dsimp only [p₀]; rw [T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx_e.ne']; ring
    have hp₀_mem : p₀ ∈ T.edgeSeg e :=
      (T.mem_edgeSeg_iff e p₀).mpr ⟨hp₀_gtL.le, hp₀_ltR.le, hp₀_line⟩
    have hp₀_ray : p₀.2 = h + M * (gx - p₀.1) := by
      dsimp only [p₀, t, da, db]; field_simp [hsum.ne']; ring
    have hslope_lt : T.edgeSlope e < -M := by
      rw [T.edgeSlope_eq, div_lt_iff₀ hdx_e]; nlinarith
    have hp₀_split : ∀ r ∈ T.edgeSeg e, T.Visible (gx, h) r ↔ r.1 ≤ p₀.1 := by
      intro r hr
      rw [hvis_edge_iff r hr]
      have hr' := (T.mem_edgeSeg_iff e r).mp hr
      have hdiff : r.2 - (h + M * (gx - r.1)) = (T.edgeSlope e + M) * (r.1 - p₀.1) := by
        rw [hr'.2.2, T.edgeLine_eq]
        have : (T.leftVert e).2 + T.edgeSlope e * (p₀.1 - (T.leftVert e).1) =
          h + M * (gx - p₀.1) := by
          rw [← T.edgeLine_eq, ← hp₀_line, hp₀_ray]
        linarith
      constructor
      · intro hge; nlinarith
      · intro hle; nlinarith
    have hp₀_slope : revSlope (gx, h) p₀ = M := by
      have hdx : 0 < gx - p₀.1 := sub_pos.mpr (hp₀_ltR.trans hR_lt_gx)
      rw [revSlope_eq, hp₀_ray]; field_simp [hdx.ne']; ring
    constructor
    · rintro ⟨_, p, hp_mem, hp_gtL, hp_ltR, hsplit, hseg⟩
      have hp_eq : p = p₀ := by
        rcases hsplit with hR_dir | hL_dir
        · exfalso
          have hR_vis : T.Visible (gx, h) (T.rightVert e) :=
            (hR_dir _ (T.rightVert_mem_edgeSeg e)).mpr hp_ltR.le
          exact hR_lt.not_ge ((hvis_edge_iff _ (T.rightVert_mem_edgeSeg e)).mp hR_vis)
        · have hpeq1 : p.1 = p₀.1 := by
            apply le_antisymm
            · exact (hp₀_split p hp_mem).mp ((hL_dir p hp_mem).mpr le_rfl)
            · exact (hL_dir p₀ hp₀_mem).mp ((hp₀_split p₀ hp₀_mem).mpr le_rfl)
          exact T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp_mem)
            (T.edgeSeg_subset_graph e hp₀_mem) hpeq1
      rw [hp_eq] at hseg
      have hv_bounds : p₀.1 < (T.verts v).1 ∧ (T.verts v).1 < gx := by
        obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
        have h1 : a * p₀.1 + b * gx = (T.verts v).1 := by simpa using congrArg Prod.fst heq
        have h2 : a * p₀.2 + b * h = (T.verts v).2 := by simpa using congrArg Prod.snd heq
        have hv_lt_h : (T.verts v).2 < h := (T.vert_y_le_maxY v).trans_lt hh
        have ha_pos : 0 < a := by
          rcases ha.eq_or_lt with rfl | hpos
          · have hb1 : b = 1 := by linarith
            rw [hb1] at h2; linarith
          · exact hpos
        have hdx_p : 0 < gx - p₀.1 := sub_pos.mpr (hp₀_ltR.trans hR_lt_gx)
        have hv_lt_gx : (T.verts v).1 < gx := by
          have : gx - (T.verts v).1 = a * (gx - p₀.1) := by linear_combination h1 - gx * hab
          have := mul_pos ha_pos hdx_p
          linarith
        have hp₀_le_v : p₀.1 ≤ (T.verts v).1 := by
          have : (T.verts v).1 - p₀.1 = b * (gx - p₀.1) := by linear_combination -h1 + p₀.1 * hab
          have := mul_nonneg hb hdx_p.le
          linarith
        have hp₀_lt_v : p₀.1 < (T.verts v).1 := by
          rcases hp₀_le_v.eq_or_lt with heq' | hlt'
          · exfalso
            have hv_gtL : (T.leftVert e).1 < (T.verts v).1 := heq' ▸ hp₀_gtL
            have hv_ltR : (T.verts v).1 < (T.rightVert e).1 := heq' ▸ hp₀_ltR
            have h1' : T.leftIdx e < v :=
              T.strictMono_x.lt_iff_lt.mp (by rwa [← T.leftVert_eq])
            have h2' : v < T.rightIdx e :=
              T.strictMono_x.lt_iff_lt.mp (by rwa [← T.rightVert_eq])
            change (T.leftIdx e).val < v.val at h1'
            change v.val < (T.rightIdx e).val at h2'
            rw [T.leftIdx_val] at h1'; rw [T.rightIdx_val] at h2'; omega
          · exact hlt'
        exact ⟨hp₀_lt_v, hv_lt_gx⟩
      have hR_le_v : T.rightIdx e ≤ v := by
        by_contra hlt
        have hv_le_L : v ≤ T.leftIdx e := by
          change v.val ≤ (T.leftIdx e).val
          have : v.val < (T.rightIdx e).val := not_le.mp hlt
          rw [T.rightIdx_val] at this; rw [T.leftIdx_val]; omega
        have hv_x : (T.verts v).1 ≤ (T.leftVert e).1 := by
          rw [T.leftVert_eq]; exact T.strictMono_x.monotone hv_le_L
        linarith [hv_bounds.1, hp₀_gtL]
      have hsl : revSlope (gx, h) (T.verts v) = M := by
        rw [← hp₀_slope]
        exact (mem_segment_iff_revSlope_right hv_bounds.1 hv_bounds.2).mp hseg
      refine ⟨hv_bounds.2, hR_le_v, fun w hwg hRw => ?_⟩
      rw [hsl]
      exact Finset.le_sup' (fun u => revSlope (gx, h) (T.verts u))
        (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hwg, hRw⟩)
    · rintro ⟨hv_lt_gx, hRv, hmax⟩
      refine ⟨hnot, p₀, hp₀_mem, hp₀_gtL, hp₀_ltR, Or.inr hp₀_split, ?_⟩
      have hp₀_lt_v : p₀.1 < (T.verts v).1 :=
        hp₀_ltR.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hRv)
      rw [mem_segment_iff_revSlope_right hp₀_lt_v hv_lt_gx, hp₀_slope]
      apply le_antisymm
      · exact Finset.le_sup' (fun u => revSlope (gx, h) (T.verts u))
          (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hv_lt_gx, hRv⟩)
      · rw [Finset.sup'_le_iff]
        intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hmax w hw.1 hw.2
  · intro hleL
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, p, hp_mem, hp_gtL, hp_ltR, hsplit, _⟩
    rcases hsplit with hR_dir | hL_dir
    · have hR_vis : T.Visible (gx, h) (T.rightVert e) :=
        (hR_dir _ (T.rightVert_mem_edgeSeg e)).mpr hp_ltR.le
      have hp_vis : T.Visible (gx, h) p := (hR_dir p hp_mem).mpr le_rfl
      have hL_not : ¬ T.Visible (gx, h) (T.leftVert e) :=
        fun hLv => (hR_dir _ (T.leftVert_mem_edgeSeg e)).mp hLv |>.not_gt hp_gtL
      have hR_ge' : h + M * (gx - (T.rightVert e).1) ≤ (T.rightVert e).2 :=
        (hvis_edge_iff _ (T.rightVert_mem_edgeSeg e)).mp hR_vis
      have hR_le' : (T.rightVert e).2 ≤ h + M * (gx - (T.rightVert e).1) := by
        have hM_ge := Finset.le_sup' (fun u => revSlope (gx, h) (T.verts u)) hR_mem
        rw [← T.rightVert_eq, revSlope_eq, div_le_iff₀ (sub_pos.mpr hR_lt_gx)] at hM_ge
        linarith
      have hR_eq' : (T.rightVert e).2 = h + M * (gx - (T.rightVert e).1) :=
        le_antisymm hR_le' hR_ge'
      have hp_ge' : h + M * (gx - p.1) ≤ p.2 := (hvis_edge_iff p hp_mem).mp hp_vis
      have hL_lt' : (T.leftVert e).2 < h + M * (gx - (T.leftVert e).1) :=
        lt_of_not_ge fun hge => hL_not ((hvis_edge_iff _ (T.leftVert_mem_edgeSeg e)).mpr hge)
      have hp' := (T.mem_edgeSeg_iff e p).mp hp_mem
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hp2 : p.2 = (T.leftVert e).2 + ((T.rightVert e).2 - (T.leftVert e).2) *
          (p.1 - (T.leftVert e).1) / ((T.rightVert e).1 - (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx_e.ne']
      have hmul : ((T.rightVert e).1 - (T.leftVert e).1) * (p.2 - (h + M * (gx - p.1))) =
          ((T.rightVert e).1 - p.1) * ((T.leftVert e).2 - (h + M * (gx - (T.leftVert e).1))) +
          (p.1 - (T.leftVert e).1) * ((T.rightVert e).2 - (h + M * (gx - (T.rightVert e).1))) := by
        rw [hp2]; field_simp [hdx_e.ne']; ring
      nlinarith
    · have hL_vis : T.Visible (gx, h) (T.leftVert e) :=
        (hL_dir _ (T.leftVert_mem_edgeSeg e)).mpr hp_gtL.le
      have hL_ge : (gx : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h :=
        (T.visible_right_iff_le_fPoint hh_le (T.leftVert_mem_graph e) hL_lt_gx.le).mp hL_vis
      have hL_eq : T.fPoint (T.leftVert e) h = (gx : WithTop ℝ) := le_antisymm hleL hL_ge
      have hL_idx_lt : (T.leftIdx e).val + 1 < T.n := by
        have := e.isLt; have := T.numEdges_eq; rw [T.leftIdx_val]; omega
      have hpar_gt :
          (T.verts (T.leftIdx e)).2 < (T.verts (T.sptRightParent (T.leftIdx e) hL_idx_lt)).2 := by
        by_contra hle
        have htop := T.fPoint_vert_eq_top_of_sptRight_le hL_idx_lt (not_lt.mp hle) (h := h)
        rw [← T.leftVert_eq] at htop
        rw [htop] at hL_eq
        cases hL_eq
      have hL_ray := T.fPoint_vert_eq_rayHitX_sptRight hL_idx_lt hh_le hpar_gt
      rw [← T.leftVert_eq] at hL_ray hpar_gt
      rw [hL_ray, WithTop.coe_eq_coe] at hL_eq
      set w := T.sptRightParent (T.leftIdx e) hL_idx_lt
      have hw_gt : T.leftIdx e < w := T.sptRightParent_gt (T.leftIdx e) hL_idx_lt
      have hR_le_w : T.rightIdx e ≤ w := by
        change (T.rightIdx e).val ≤ w.val
        have : (T.leftIdx e).val < w.val := hw_gt
        rw [T.leftIdx_val] at this; rw [T.rightIdx_val]; omega
      have hw_lt_gx : (T.verts w).1 < gx := by
        have hwh : (T.verts w).2 < h := (T.vert_y_le_maxY w).trans_lt hh
        have hL_x_lt : (T.leftVert e).1 < (T.verts w).1 := by
          rw [T.leftVert_eq]; exact T.strictMono_x hw_gt
        rw [← hL_eq]
        exact rayHitX_gt_right_x hL_x_lt hpar_gt hwh
      have hsl_eq : revSlope (gx, h) (T.verts w) = revSlope (gx, h) (T.leftVert e) := by
        have hdx1 : 0 < gx - (T.verts w).1 := sub_pos.mpr hw_lt_gx
        have hdx2 : 0 < gx - (T.leftVert e).1 := sub_pos.mpr hL_lt_gx
        have hdy : 0 < (T.verts w).2 - (T.leftVert e).2 := sub_pos.mpr hpar_gt
        rw [rayHitX_eq] at hL_eq
        have hmul : (h - (T.leftVert e).2) * ((T.verts w).1 - (T.leftVert e).1) =
            (gx - (T.leftVert e).1) * ((T.verts w).2 - (T.leftVert e).2) := by
          have := (div_eq_iff hdy.ne').mp (show (h - (T.leftVert e).2) *
              ((T.verts w).1 - (T.leftVert e).1) / ((T.verts w).2 - (T.leftVert e).2) =
              gx - (T.leftVert e).1 by linarith)
          linarith
        rw [revSlope_eq, revSlope_eq, div_eq_div_iff hdx1.ne' hdx2.ne']
        nlinarith
      have hM_ge : revSlope (gx, h) (T.leftVert e) ≤ M :=
        hsl_eq ▸ Finset.le_sup' (fun u => revSlope (gx, h) (T.verts u))
          (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw_lt_gx,
            hR_le_w⟩)
      have hp_vis : T.Visible (gx, h) p := (hL_dir p hp_mem).mpr le_rfl
      have hR_not : ¬ T.Visible (gx, h) (T.rightVert e) :=
        fun hRv => hnot ((T.fullyVisible_edge_iff_endpoints hh_le).mpr ⟨hL_vis, hRv⟩)
      have hR_lt' : (T.rightVert e).2 < h + M * (gx - (T.rightVert e).1) :=
        lt_of_not_ge fun hge => hR_not ((hvis_edge_iff _ (T.rightVert_mem_edgeSeg e)).mpr hge)
      have hL_le' : (T.leftVert e).2 ≤ h + M * (gx - (T.leftVert e).1) := by
        rw [revSlope_eq, div_le_iff₀ (sub_pos.mpr hL_lt_gx)] at hM_ge; linarith
      have hp_ge' : h + M * (gx - p.1) ≤ p.2 := (hvis_edge_iff p hp_mem).mp hp_vis
      have hp' := (T.mem_edgeSeg_iff e p).mp hp_mem
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hp2 : p.2 = (T.leftVert e).2 + ((T.rightVert e).2 - (T.leftVert e).2) *
          (p.1 - (T.leftVert e).1) / ((T.rightVert e).1 - (T.leftVert e).1) := by
        rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx_e.ne']
      have hmul : ((T.rightVert e).1 - (T.leftVert e).1) * (p.2 - (h + M * (gx - p.1))) =
          ((T.rightVert e).1 - p.1) * ((T.leftVert e).2 - (h + M * (gx - (T.leftVert e).1))) +
          (p.1 - (T.leftVert e).1) * ((T.rightVert e).2 - (h + M * (gx - (T.rightVert e).1))) := by
        rw [hp2]; field_simp [hdx_e.ne']; ring
      nlinarith

/-- Symmetric exact slope-maximizer characterization of `T.peak e (gx, h)` for a right guard
`(gx, h)` with `T.maxY < h` and `T.gFunc h ≤ (gx : WithBot ℝ)` when `e` is not fully visible. -/
theorem peak_right_eq_argmax {e : Fin T.numEdges} {h gx : ℝ} (hh : T.maxY < h)
    (hgx : T.gFunc h ≤ (gx : WithBot ℝ)) (hnot : ¬ T.FullyVisible (T.edgeSeg e) (gx, h)) :
    (T.rightVert e).1 < gx ∧
    ((gx : WithTop ℝ) < T.fPoint (T.leftVert e) h →
      ∀ v : Fin T.n, v ∈ T.peak e (gx, h) ↔
        (T.verts v).1 < gx ∧ T.rightIdx e ≤ v ∧
        ∀ w : Fin T.n, (T.verts w).1 < gx → T.rightIdx e ≤ w →
          revSlope (gx, h) (T.verts w) ≤ revSlope (gx, h) (T.verts v)) ∧
    (T.fPoint (T.leftVert e) h ≤ (gx : WithTop ℝ) → T.peak e (gx, h) = ∅) := by
  have hh_le : T.maxY ≤ h := hh.le
  have hR_lt_gx : (T.rightVert e).1 < gx := by
    by_contra hge
    have hgx_le : gx ≤ (T.rightVert e).1 := not_lt.mp hge
    apply hnot
    rcases le_or_gt (T.leftVert e).1 gx with hL_le | hL_gt
    · exact T.fullyVisible_edge_of_x_mem hh_le hL_le hgx_le
    · rw [T.fullyVisible_iff]
      intro p hp
      have hp' := (T.mem_edgeSeg_iff e p).mp hp
      exact T.visible_of_gFunc_le hh_le hgx (T.edgeSeg_subset_graph e hp) (hL_gt.le.trans hp'.1)
  exact ⟨hR_lt_gx, T.peak_right_eq_argmax_of_gt hh hR_lt_gx hnot⟩

end Terrain

end Papers.arxiv_2505_02373
