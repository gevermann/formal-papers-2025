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
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2505_02373.ATCTwoPeaks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Second Binary Search Interval for Two-Guard ATC (Lemma 11)

This file formalizes **Lemma 11** (`lem:ATC.second_binary_search`, `main.tex:646-685`): given the
first affine interval `(y₀, y₀']` from Lemma 10 (`ATCTwoPeaks.lean`), intersect the active lines
$f(h)$ and $g(h)$ with the negative-slope edges of the left shortest-path tree $\mathsf{S}_1$ and
positive-slope edges of the right shortest-path tree $\mathsf{S}_n$, and narrow to `(y₁, y₁']` in
$O(n \log n)$ time so that $U(h)$, $\overline{U}(h)$, $V(h)$, and $\overline{V}(h)$ are constant
on the open interior `(y₁, y₁')`.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.collectSptLeftEventsM`, `collectSptRightEventsM`: $O(n)$
  collectors of SPT-edge crossing altitudes with `lineF` and `lineG`.
- `Papers.arxiv_2505_02373.Terrain.computeSecondIntervalM`: **Lemma 11** — $O(n \log n)$
  algorithm narrowing `(y₀, y₀']` to `(y₁, y₁']`.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeSecondIntervalM_spec`, `computeSecondIntervalM_time`:
  exact invariance of $U, \overline{U}, V, \overline{V}$ on `(y₁, y₁')` and $O(n \log n)$ tick
  bound (**Lemma 11**).
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Filter Topology

namespace Terrain

variable (T : Terrain)

/-! ### Lemma 11: Second binary search interval `(y₁, y₁']` -/

/-- Collect intersection $y$-coordinates between `lineF` and negative-slope edges of $\mathsf{S}_1$
(`m = 1, ..., T.n - 1` with `v_m.2 < (parL m).2`) in `O(n)` ticks. -/
noncomputable def collectSptLeftEventsM (lineF : AffineLine) (parL : Fin T.n → Fin T.n)
    (k : ℕ) (acc : List ℝ) : TimeM ℕ (List ℝ) :=
  if hk : k < T.n then do
    ✓
    let m : Fin T.n := ⟨k, hk⟩
    let p := parL m
    let acc' :=
      if (T.verts m).2 < (T.verts p).2 then
        AffineLine.interH lineF (T.negGVertLine m p).neg :: acc
      else acc
    collectSptLeftEventsM lineF parL (k + 1) acc'
  else
    pure acc
termination_by T.n - k

private lemma collectSptLeftEventsM_time_len (lineF : AffineLine) (parL : Fin T.n → Fin T.n)
    (k : ℕ) (acc : List ℝ) :
    (T.collectSptLeftEventsM lineF parL k acc).time ≤ T.n - k ∧
    ⟪T.collectSptLeftEventsM lineF parL k acc⟫.length ≤ acc.length + (T.n - k) := by
  induction hrem : T.n - k generalizing k acc with
  | zero =>
    rw [collectSptLeftEventsM]; simp [show ¬ k < T.n by omega]
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [collectSptLeftEventsM]
    simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
    set acc' := if (T.verts ⟨k, hk⟩).2 < (T.verts (parL ⟨k, hk⟩)).2 then
        AffineLine.interH lineF (T.negGVertLine ⟨k, hk⟩ (parL ⟨k, hk⟩)).neg :: acc
      else acc
    have ⟨h1, h2⟩ := ih (k + 1) acc' (by omega)
    have hlen : acc'.length ≤ acc.length + 1 := by
      dsimp only [acc']
      split_ifs <;> simp
    exact ⟨by omega, by omega⟩

private lemma collectSptLeftEventsM_mem (lineF : AffineLine) (parL : Fin T.n → Fin T.n)
    (k : ℕ) (acc : List ℝ) (m : Fin T.n) (hmk : k ≤ m.val)
    (hpos : (T.verts m).2 < (T.verts (parL m)).2) :
    AffineLine.interH lineF (T.negGVertLine m (parL m)).neg ∈
      ⟪T.collectSptLeftEventsM lineF parL k acc⟫ := by
  induction hrem : T.n - k generalizing k acc with
  | zero => omega
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [collectSptLeftEventsM]
    simp only [hk, ↓reduceDIte, ret_bind]
    rcases hmk.eq_or_lt with heq | hlt
    · have hm : m = ⟨k, hk⟩ := Fin.ext heq.symm
      rw [hm] at hpos ⊢
      have hsub : ∀ (j : ℕ) (a : List ℝ) (x : ℝ), x ∈ a →
          x ∈ ⟪T.collectSptLeftEventsM lineF parL j a⟫ := by
        intro j
        induction hr' : T.n - j generalizing j with
        | zero => intro a x hx; rw [collectSptLeftEventsM]; simpa [show ¬ j < T.n by omega]
        | succ r' ih' =>
          intro a x hx
          have hj : j < T.n := by omega
          rw [collectSptLeftEventsM]; simp only [hj, ↓reduceDIte, ret_bind]
          apply ih' (j + 1) (by omega)
          split_ifs
          · exact List.mem_cons_of_mem _ hx
          · exact hx
      apply hsub (k + 1)
      simp [hpos]
    · exact ih (k + 1) _ (by omega) (by omega)

/-- Collect intersection $y$-coordinates between `lineG` and positive-slope edges of $\mathsf{S}_n$
(`m = 0, ..., T.n - 2` with `v_m.2 < (parR m).2`) in `O(n)` ticks. -/
noncomputable def collectSptRightEventsM (lineG : AffineLine) (parR : Fin T.n → Fin T.n)
    (k : ℕ) (acc : List ℝ) : TimeM ℕ (List ℝ) :=
  if hk : k + 1 < T.n then do
    ✓
    let m : Fin T.n := ⟨k, by omega⟩
    let p := parR m
    let acc' :=
      if (T.verts m).2 < (T.verts p).2 then
        AffineLine.interH (T.fVertLine m p) lineG :: acc
      else acc
    collectSptRightEventsM lineG parR (k + 1) acc'
  else
    pure acc
termination_by T.n - k

private lemma collectSptRightEventsM_time_len (lineG : AffineLine) (parR : Fin T.n → Fin T.n)
    (k : ℕ) (acc : List ℝ) :
    (T.collectSptRightEventsM lineG parR k acc).time ≤ T.n - k ∧
    ⟪T.collectSptRightEventsM lineG parR k acc⟫.length ≤ acc.length + (T.n - k) := by
  induction hrem : T.n - k generalizing k acc with
  | zero =>
    rw [collectSptRightEventsM]; simp [show ¬ k + 1 < T.n by omega]
  | succ r ih =>
    by_cases hk : k + 1 < T.n
    · rw [collectSptRightEventsM]
      simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
      set acc' := if (T.verts ⟨k, by omega⟩).2 < (T.verts (parR ⟨k, by omega⟩)).2 then
          AffineLine.interH (T.fVertLine ⟨k, by omega⟩ (parR ⟨k, by omega⟩)) lineG :: acc
        else acc
      have ⟨h1, h2⟩ := ih (k + 1) acc' (by omega)
      have hlen : acc'.length ≤ acc.length + 1 := by
        dsimp only [acc']
        split_ifs <;> simp
      exact ⟨by omega, by omega⟩
    · rw [collectSptRightEventsM]; simp [hk]

private lemma collectSptRightEventsM_mem (lineG : AffineLine) (parR : Fin T.n → Fin T.n)
    (k : ℕ) (acc : List ℝ) (m : Fin T.n) (hmk : k ≤ m.val) (hm_lt : m.val + 1 < T.n)
    (hpos : (T.verts m).2 < (T.verts (parR m)).2) :
    AffineLine.interH (T.fVertLine m (parR m)) lineG ∈
      ⟪T.collectSptRightEventsM lineG parR k acc⟫ := by
  induction hrem : T.n - k generalizing k acc with
  | zero => omega
  | succ r ih =>
    have hk : k + 1 < T.n := by omega
    rw [collectSptRightEventsM]
    simp only [hk, ↓reduceDIte, ret_bind]
    rcases hmk.eq_or_lt with heq | hlt
    · have hm : m = ⟨k, by omega⟩ := Fin.ext heq.symm
      rw [hm] at hpos ⊢
      have hsub : ∀ (j : ℕ) (a : List ℝ) (x : ℝ), x ∈ a →
          x ∈ ⟪T.collectSptRightEventsM lineG parR j a⟫ := by
        intro j
        induction hr' : T.n - j generalizing j with
        | zero => intro a x hx; rw [collectSptRightEventsM]; simpa [show ¬ j + 1 < T.n by omega]
        | succ r' ih' =>
          intro a x hx
          by_cases hj : j + 1 < T.n
          · rw [collectSptRightEventsM]; simp only [hj, ↓reduceDIte, ret_bind]
            apply ih' (j + 1) (by omega)
            split_ifs
            · exact List.mem_cons_of_mem _ hx
            · exact hx
          · rw [collectSptRightEventsM]; simpa [hj]
      apply hsub (k + 1)
      simp [hpos]
    · exact ih (k + 1) _ (by omega) (by omega)

/-- **Lemma 11** (`lem:ATC.second_binary_search`, `main.tex:646-685`): given the first interval
`I₀ = (y₀, y₀']` and active lines `lineF`, `lineG` from Lemma 10, computes `(y₁, y₁'] ⊆ (y₀, y₀']`
in $O(n \log n)$ time such that $U(h)$, $\overline{U}(h)$, $V(h)$, $\overline{V}(h)$ remain
constant for all $h \in (y_1, y'_1)$. -/
noncomputable def computeSecondIntervalM (k : ℕ) (I0 : FirstInterval) : TimeM ℕ FirstInterval := do
  let parL ← T.computeSptLeftM
  let parR ← T.computeSptRightM
  let evL ← T.collectSptLeftEventsM I0.lineF parL 1 []
  let evR ← T.collectSptRightEventsM I0.lineG parR 0 evL
  let (y1, y1') ← T.searchSortedEventsM k I0.lo I0.hi evR
  pure ⟨y1, y1', I0.lineF, I0.lineG⟩

/-- Running time of `computeSecondIntervalM`: $O(n \log n)$ ticks (specifically at most
`120 * T.n * (Nat.clog 2 (2 * T.n) + 1)`). -/
theorem computeSecondIntervalM_time (k : ℕ) (I0 : FirstInterval) :
    (T.computeSecondIntervalM k I0).time ≤ 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  unfold computeSecondIntervalM
  simp only [time_bind, time_pure]
  have h1 := T.computeSptLeftM_time
  have h2 := T.computeSptRightM_time
  have ⟨h3t, h3l⟩ := T.collectSptLeftEventsM_time_len I0.lineF ⟪T.computeSptLeftM⟫ 1 []
  set evL := ⟪T.collectSptLeftEventsM I0.lineF ⟪T.computeSptLeftM⟫ 1 []⟫
  have ⟨h4t, h4l⟩ := T.collectSptRightEventsM_time_len I0.lineG ⟪T.computeSptRightM⟫ 0 evL
  set evR := ⟪T.collectSptRightEventsM I0.lineG ⟪T.computeSptRightM⟫ 0 evL⟫
  have h3t' : (T.collectSptLeftEventsM I0.lineF ⟪T.computeSptLeftM⟫ 1 []).time ≤ T.n :=
    h3t.trans (Nat.sub_le _ _)
  have h4t' : (T.collectSptRightEventsM I0.lineG ⟪T.computeSptRightM⟫ 0 evL).time ≤ T.n :=
    h4t.trans (Nat.sub_le _ _)
  have hlenR : evR.length ≤ 2 * T.n := by simp at h3l; omega
  have h5 := T.searchSortedEventsM_time k I0.lo I0.hi evR
  have hclog : Nat.clog 2 evR.length ≤ Nat.clog 2 (2 * T.n) := Nat.clog_mono_right 2 hlenR
  have hlog : Nat.log 2 evR.length ≤ Nat.clog 2 (2 * T.n) :=
    (Nat.log_le_clog 2 evR.length).trans hclog
  have hmul1 : evR.length * Nat.clog 2 evR.length ≤ 2 * T.n * (Nat.clog 2 (2 * T.n) + 1) :=
    (Nat.mul_le_mul hlenR hclog).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hmul2 : 92 * T.n * (Nat.log 2 evR.length + 1) ≤
      92 * T.n * (Nat.clog 2 (2 * T.n) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1)
  have hn2 : 2 ≤ T.n := T.hn
  have hclog_pos : 1 ≤ Nat.clog 2 (2 * T.n) := Nat.clog_pos one_lt_two (by omega)
  have h14 : 14 * T.n ≤ 7 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
    calc 14 * T.n = 7 * T.n * 2 := by ring
      _ ≤ 7 * T.n * (Nat.clog 2 (2 * T.n) + 1) := Nat.mul_le_mul_left _ (by omega)
  have hsum : 7 * T.n * (Nat.clog 2 (2 * T.n) + 1) + 2 * T.n * (Nat.clog 2 (2 * T.n) + 1) +
      92 * T.n * (Nat.clog 2 (2 * T.n) + 1) ≤ 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
    calc 7 * T.n * (Nat.clog 2 (2 * T.n) + 1) + 2 * T.n * (Nat.clog 2 (2 * T.n) + 1) +
          92 * T.n * (Nat.clog 2 (2 * T.n) + 1)
        = (7 + 2 + 92) * (T.n * (Nat.clog 2 (2 * T.n) + 1)) := by ring
      _ ≤ 120 * (T.n * (Nat.clog 2 (2 * T.n) + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = 120 * T.n * (Nat.clog 2 (2 * T.n) + 1) := by ring
  omega

/-- Key SPT tie-breaking lemma (left guard): if `fx = ℓf.eval h` with `h > T.maxY` and two distinct
vertices `v_a < v_m ≤ v_j` (with `fx < v_a.1`) both achieve the maximum of `segSlope (fx, h) w`
over `{w ≤ j | fx < w.1}`, then letting `a*` be the largest maximizer `< m`, we have
`a* = T.sptLeftParent m`, `v_m.2 < v_{a*}.2`, and `fx = rayHitX v_m v_{a*} h`. -/
theorem tie_implies_sptLeft_event {h fx : ℝ} (hh : T.maxY < h) {j m : Fin T.n}
    (hm_le : m ≤ j) (hfx_m : fx < (T.verts m).1)
    (hm_max : ∀ w : Fin T.n, fx < (T.verts w).1 → w ≤ j →
      segSlope (fx, h) (T.verts w) ≤ segSlope (fx, h) (T.verts m))
    (hother : ∃ a : Fin T.n, a < m ∧ fx < (T.verts a).1 ∧
      segSlope (fx, h) (T.verts a) = segSlope (fx, h) (T.verts m)) :
    ∃ (hm_pos : 0 < m.val),
      (T.verts m).2 < (T.verts (T.sptLeftParent m hm_pos)).2 ∧
      fx = rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm_pos)) h := by
  obtain ⟨a₀, ha₀_lt, ha₀_fx, ha₀_sl⟩ := hother
  have hm_pos : 0 < m.val := by have : a₀.val < m.val := ha₀_lt; omega
  set Tset : Finset (Fin T.n) := Finset.univ.filter
    (fun a => a < m ∧ fx < (T.verts a).1 ∧
      segSlope (fx, h) (T.verts a) = segSlope (fx, h) (T.verts m))
  have hT_ne : Tset.Nonempty := ⟨a₀, by
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha₀_lt, ha₀_fx, ha₀_sl⟩⟩
  have hmax_spec : ∃ aStar : Fin T.n, aStar ∈ Tset ∧ ∀ w ∈ Tset, w ≤ aStar :=
    ⟨Tset.max' hT_ne, Finset.max'_mem Tset hT_ne, fun w hw => Finset.le_max' Tset w hw⟩
  obtain ⟨aStar, haS_mem, haS_max⟩ := hmax_spec
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at haS_mem
  obtain ⟨haS_lt, haS_fx, haS_sl⟩ := haS_mem
  have haS_x_lt : (T.verts aStar).1 < (T.verts m).1 := T.strictMono_x haS_lt
  have hm_lt_h : (T.verts m).2 < h := (T.vert_y_le_maxY m).trans_lt hh
  have hdx_m : 0 < (T.verts m).1 - fx := sub_pos.mpr hfx_m
  have hdx_a : 0 < (T.verts aStar).1 - fx := sub_pos.mpr haS_fx
  have hdx_am : 0 < (T.verts m).1 - (T.verts aStar).1 := sub_pos.mpr haS_x_lt
  have hcol : ((T.verts aStar).2 - h) * ((T.verts m).1 - fx) =
      ((T.verts m).2 - h) * ((T.verts aStar).1 - fx) := by
    rw [segSlope_eq, segSlope_eq, div_eq_div_iff hdx_a.ne' hdx_m.ne'] at haS_sl
    exact haS_sl
  have hvm_lt_va : (T.verts m).2 < (T.verts aStar).2 := by nlinarith
  have hrev_eq : revSlope (T.verts m) (T.verts aStar) = -segSlope (fx, h) (T.verts m) := by
    rw [revSlope_eq, segSlope_eq]
    field_simp [hdx_am.ne', hdx_m.ne']; linarith
  have hpar_eq : aStar = T.sptLeftParent m hm_pos := by
    rw [T.eq_sptLeftParent_iff m hm_pos aStar]
    refine ⟨haS_lt, fun w hwm => ?_, fun w haw hwm => ?_⟩
    · have hdx_wm : 0 < (T.verts m).1 - (T.verts w).1 := sub_pos.mpr (T.strictMono_x hwm)
      rw [hrev_eq, revSlope_eq, segSlope_eq, div_le_iff₀ hdx_wm]
      by_cases hfx_w : fx < (T.verts w).1
      · have hw_le := hm_max w hfx_w (hwm.le.trans hm_le)
        rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ (sub_pos.mpr hfx_w) hdx_m] at hw_le
        have h1 : ((T.verts w).2 - (T.verts m).2) * ((T.verts m).1 - fx) ≤
            (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) := by nlinarith
        have h2 : (T.verts w).2 - (T.verts m).2 ≤
            (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) / ((T.verts m).1 - fx) :=
          (le_div_iff₀ hdx_m).mpr h1
        have hneg : -(((T.verts m).2 - h) / ((T.verts m).1 - fx)) *
            ((T.verts m).1 - (T.verts w).1) =
            (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) / ((T.verts m).1 - fx) := by ring
        linarith
      · have hw_le_fx : (T.verts w).1 ≤ fx := not_lt.mp hfx_w
        have hw_le_h : (T.verts w).2 ≤ h := (T.vert_y_le_maxY w).trans hh.le
        have h1 : ((T.verts w).2 - (T.verts m).2) * ((T.verts m).1 - fx) ≤
            (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) := by nlinarith
        have h2 : (T.verts w).2 - (T.verts m).2 ≤
            (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) / ((T.verts m).1 - fx) :=
          (le_div_iff₀ hdx_m).mpr h1
        have hneg : -(((T.verts m).2 - h) / ((T.verts m).1 - fx)) *
            ((T.verts m).1 - (T.verts w).1) =
            (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) / ((T.verts m).1 - fx) := by ring
        linarith
    · have hdx_wm : 0 < (T.verts m).1 - (T.verts w).1 := sub_pos.mpr (T.strictMono_x hwm)
      have hfx_w : fx < (T.verts w).1 := haS_fx.trans (T.strictMono_x haw)
      have hw_lt_sl : segSlope (fx, h) (T.verts w) < segSlope (fx, h) (T.verts m) := by
        rcases (hm_max w hfx_w (hwm.le.trans hm_le)).eq_or_lt with heq | hlt
        · exfalso
          have hwT : w ∈ Tset := by
            simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hwm, hfx_w, heq⟩
          exact (haS_max w hwT).not_gt haw
        · exact hlt
      rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ (sub_pos.mpr hfx_w) hdx_m] at hw_lt_sl
      rw [hrev_eq, revSlope_eq, segSlope_eq, div_lt_iff₀ hdx_wm]
      have h1 : ((T.verts w).2 - (T.verts m).2) * ((T.verts m).1 - fx) <
          (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) := by nlinarith
      have h2 : (T.verts w).2 - (T.verts m).2 <
          (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) / ((T.verts m).1 - fx) :=
        (lt_div_iff₀ hdx_m).mpr h1
      have hneg : -(((T.verts m).2 - h) / ((T.verts m).1 - fx)) *
          ((T.verts m).1 - (T.verts w).1) =
          (h - (T.verts m).2) * ((T.verts m).1 - (T.verts w).1) / ((T.verts m).1 - fx) := by ring
      linarith
  refine ⟨hm_pos, hpar_eq ▸ hvm_lt_va, ?_⟩
  rw [← hpar_eq, rayHitX_eq]
  have hdy : 0 < (T.verts aStar).2 - (T.verts m).2 := sub_pos.mpr hvm_lt_va
  field_simp [hdy.ne']
  linarith

/-- Symmetric SPT tie-breaking lemma (right guard): two tied maximizers of `revSlope (gx, h) w`
over `{w ≥ j | w.1 < gx}` yield a positive-slope edge of $\mathsf{S}_n$ passing through `(gx, h)`.
-/
theorem tie_implies_sptRight_event {h gx : ℝ} (hh : T.maxY < h) {j m : Fin T.n}
    (hjm : j ≤ m) (hm_gx : (T.verts m).1 < gx)
    (hm_max : ∀ w : Fin T.n, (T.verts w).1 < gx → j ≤ w →
      revSlope (gx, h) (T.verts w) ≤ revSlope (gx, h) (T.verts m))
    (hother : ∃ a : Fin T.n, m < a ∧ (T.verts a).1 < gx ∧
      revSlope (gx, h) (T.verts a) = revSlope (gx, h) (T.verts m)) :
    ∃ (hm_lt : m.val + 1 < T.n),
      (T.verts m).2 < (T.verts (T.sptRightParent m hm_lt)).2 ∧
      gx = rayHitX (T.verts m) (T.verts (T.sptRightParent m hm_lt)) h := by
  obtain ⟨a₀, ha₀_gt, ha₀_gx, ha₀_sl⟩ := hother
  have hm_lt : m.val + 1 < T.n := by have : m.val < a₀.val := ha₀_gt; have := a₀.isLt; omega
  set Tset : Finset (Fin T.n) := Finset.univ.filter
    (fun a => m < a ∧ (T.verts a).1 < gx ∧
      revSlope (gx, h) (T.verts a) = revSlope (gx, h) (T.verts m))
  have hT_ne : Tset.Nonempty := ⟨a₀, by
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha₀_gt, ha₀_gx, ha₀_sl⟩⟩
  have hmin_spec : ∃ aStar : Fin T.n, aStar ∈ Tset ∧ ∀ w ∈ Tset, aStar ≤ w :=
    ⟨Tset.min' hT_ne, Finset.min'_mem Tset hT_ne, fun w hw => Finset.min'_le Tset w hw⟩
  obtain ⟨aStar, haS_mem, haS_min⟩ := hmin_spec
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at haS_mem
  obtain ⟨haS_gt, haS_gx, haS_sl⟩ := haS_mem
  have hm_x_lt : (T.verts m).1 < (T.verts aStar).1 := T.strictMono_x haS_gt
  have hm_lt_h : (T.verts m).2 < h := (T.vert_y_le_maxY m).trans_lt hh
  have hdx_m : 0 < gx - (T.verts m).1 := sub_pos.mpr hm_gx
  have hdx_a : 0 < gx - (T.verts aStar).1 := sub_pos.mpr haS_gx
  have hdx_ma : 0 < (T.verts aStar).1 - (T.verts m).1 := sub_pos.mpr hm_x_lt
  have hcol : ((T.verts aStar).2 - h) * (gx - (T.verts m).1) =
      ((T.verts m).2 - h) * (gx - (T.verts aStar).1) := by
    rw [revSlope_eq, revSlope_eq, div_eq_div_iff hdx_a.ne' hdx_m.ne'] at haS_sl
    exact haS_sl
  have hvm_lt_va : (T.verts m).2 < (T.verts aStar).2 := by nlinarith
  have hseg_eq : segSlope (T.verts m) (T.verts aStar) = -revSlope (gx, h) (T.verts m) := by
    rw [segSlope_eq, revSlope_eq]; field_simp [hdx_ma.ne', hdx_m.ne']; linarith
  have hpar_eq : aStar = T.sptRightParent m hm_lt := by
    rw [T.eq_sptRightParent_iff m hm_lt aStar]
    refine ⟨haS_gt, fun w hmw => ?_, fun w hmw hwa => ?_⟩
    · have hdx_mw : 0 < (T.verts w).1 - (T.verts m).1 := sub_pos.mpr (T.strictMono_x hmw)
      rw [hseg_eq, segSlope_eq, revSlope_eq, div_le_iff₀ hdx_mw]
      by_cases hw_gx : (T.verts w).1 < gx
      · have hw_le := hm_max w hw_gx (hjm.trans hmw.le)
        rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ (sub_pos.mpr hw_gx) hdx_m] at hw_le
        have h1 : ((T.verts w).2 - (T.verts m).2) * (gx - (T.verts m).1) ≤
            (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) := by nlinarith
        have h2 : (T.verts w).2 - (T.verts m).2 ≤
            (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) / (gx - (T.verts m).1) :=
          (le_div_iff₀ hdx_m).mpr h1
        have hneg : -(((T.verts m).2 - h) / (gx - (T.verts m).1)) *
            ((T.verts w).1 - (T.verts m).1) =
            (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) / (gx - (T.verts m).1) := by ring
        linarith
      · have hgx_le_w : gx ≤ (T.verts w).1 := not_lt.mp hw_gx
        have hw_le_h : (T.verts w).2 ≤ h := (T.vert_y_le_maxY w).trans hh.le
        have h1 : ((T.verts w).2 - (T.verts m).2) * (gx - (T.verts m).1) ≤
            (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) := by nlinarith
        have h2 : (T.verts w).2 - (T.verts m).2 ≤
            (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) / (gx - (T.verts m).1) :=
          (le_div_iff₀ hdx_m).mpr h1
        have hneg : -(((T.verts m).2 - h) / (gx - (T.verts m).1)) *
            ((T.verts w).1 - (T.verts m).1) =
            (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) / (gx - (T.verts m).1) := by ring
        linarith
    · have hdx_mw : 0 < (T.verts w).1 - (T.verts m).1 := sub_pos.mpr (T.strictMono_x hmw)
      have hw_gx : (T.verts w).1 < gx := (T.strictMono_x hwa).trans haS_gx
      have hw_lt_sl : revSlope (gx, h) (T.verts w) < revSlope (gx, h) (T.verts m) := by
        rcases (hm_max w hw_gx (hjm.trans hmw.le)).eq_or_lt with heq | hlt
        · exfalso
          have hwT : w ∈ Tset := by
            simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hmw, hw_gx, heq⟩
          exact (haS_min w hwT).not_gt hwa
        · exact hlt
      rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ (sub_pos.mpr hw_gx) hdx_m] at hw_lt_sl
      rw [hseg_eq, segSlope_eq, revSlope_eq, div_lt_iff₀ hdx_mw]
      have h1 : ((T.verts w).2 - (T.verts m).2) * (gx - (T.verts m).1) <
          (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) := by nlinarith
      have h2 : (T.verts w).2 - (T.verts m).2 <
          (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) / (gx - (T.verts m).1) :=
        (lt_div_iff₀ hdx_m).mpr h1
      have hneg : -(((T.verts m).2 - h) / (gx - (T.verts m).1)) *
          ((T.verts w).1 - (T.verts m).1) =
          (h - (T.verts m).2) * ((T.verts w).1 - (T.verts m).1) / (gx - (T.verts m).1) := by ring
      linarith
  refine ⟨hm_lt, hpar_eq ▸ hvm_lt_va, ?_⟩
  rw [← hpar_eq, rayHitX_eq]
  have hdy : 0 < (T.verts aStar).2 - (T.verts m).2 := sub_pos.mpr hvm_lt_va
  field_simp [hdy.ne']
  linarith

/-- Helper: connectedness argument showing a continuous function `ψ : Fin T.n → ℝ → ℝ` (here
`segSlope` or `revSlope`) has a constant unique maximizer on an open interval `I = (y₁, y₁')`
whenever no tie occurs in `I` and the candidate domain stays nonempty. -/
theorem unique_max_const_on_Ioo {y1 : ℝ} {y1' : WithTop ℝ} {S : Set (Fin T.n)}
    {dom : Fin T.n → ℝ → Prop} {val : Fin T.n → ℝ → ℝ}
    (hdom_open : ∀ m ∈ S, ∀ h0, y1 < h0 → (h0 : WithTop ℝ) < y1' → dom m h0 →
      ∀ᶠ h in 𝓝 h0, dom m h)
    (hval_cont : ∀ m ∈ S, ∀ h0, y1 < h0 → (h0 : WithTop ℝ) < y1' → dom m h0 →
      ContinuousAt (val m) h0)
    (hdom_closed : ∀ m ∈ S, ∀ h0, y1 < h0 → (h0 : WithTop ℝ) < y1' →
      (∃ s : ℕ → ℝ, (∀ n, y1 < s n ∧ (s n : WithTop ℝ) < y1' ∧ dom m (s n) ∧
          ∀ w ∈ S, dom w (s n) → val w (s n) ≤ val m (s n)) ∧ Tendsto s atTop (𝓝 h0)) →
      dom m h0)
    (hcov : ∀ h, y1 < h → (h : WithTop ℝ) < y1' →
      ∃ m ∈ S, dom m h ∧ ∀ w ∈ S, dom w h → val w h ≤ val m h)
    (hunique : ∀ h, y1 < h → (h : WithTop ℝ) < y1' →
      ∀ m₁ ∈ S, ∀ m₂ ∈ S, dom m₁ h → dom m₂ h →
      (∀ w ∈ S, dom w h → val w h ≤ val m₁ h) →
      (∀ w ∈ S, dom w h → val w h ≤ val m₂ h) → m₁ = m₂) :
    ∀ h₁ h₂ : ℝ, y1 < h₁ → (h₁ : WithTop ℝ) < y1' → y1 < h₂ → (h₂ : WithTop ℝ) < y1' →
      ∀ m ∈ S, (dom m h₁ ∧ ∀ w ∈ S, dom w h₁ → val w h₁ ≤ val m h₁) ↔
        (dom m h₂ ∧ ∀ w ∈ S, dom w h₂ → val w h₂ ≤ val m h₂) := by
  let I : Set ℝ := {h : ℝ | y1 < h ∧ (h : WithTop ℝ) < y1'}
  have hI_conn : IsPreconnected I := by
    cases y1' with
    | top =>
      have : I = Set.Ioi y1 := by ext h; simp [I]
      rw [this]; exact isPreconnected_Ioi
    | coe b =>
      have : I = Set.Ioo y1 b := by ext h; simp [I, Set.mem_Ioo]
      rw [this]; exact isPreconnected_Ioo
  let A : Fin T.n → Set ℝ := fun m =>
    {h ∈ I | dom m h ∧ ∀ w ∈ S, dom w h → val w h ≤ val m h}
  have hA_cl_inter : ∀ m ∈ S, I ∩ closure (A m) ⊆ A m := by
    intro m hm h0 ⟨hh0I, hh0cl⟩
    obtain ⟨s, hsA, hstend⟩ := mem_closure_iff_seq_limit.mp hh0cl
    have hdom0 : dom m h0 := hdom_closed m hm h0 hh0I.1 hh0I.2
      ⟨s, fun n => ⟨(hsA n).1.1, (hsA n).1.2, (hsA n).2.1, (hsA n).2.2⟩, hstend⟩
    refine ⟨hh0I, hdom0, fun w hw hdomw0 => ?_⟩
    have hev : ∀ᶠ n in atTop, dom w (s n) :=
      hstend.eventually (hdom_open w hw h0 hh0I.1 hh0I.2 hdomw0)
    have hle_ev : ∀ᶠ n in atTop, val w (s n) ≤ val m (s n) :=
      hev.mono fun n hn => (hsA n).2.2 w hw hn
    exact le_of_tendsto_of_tendsto ((hval_cont w hw h0 hh0I.1 hh0I.2 hdomw0).tendsto.comp hstend)
      ((hval_cont m hm h0 hh0I.1 hh0I.2 hdom0).tendsto.comp hstend) hle_ev
  intro h₁ h₂ hh1a hh1b hh2a hh2b m hm
  have hdisj : ∀ m₀ ∈ S, I ∩ (closure (A m₀) ∩ ⋃ w ∈ S \ {m₀}, closure (A w)) = ∅ := by
    intro m₀ hm₀
    ext h0
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hh0I hcl1 w ⟨hwS, hwne⟩ hcl2
    have h1 := hA_cl_inter m₀ hm₀ ⟨hh0I, hcl1⟩
    have h2 := hA_cl_inter w hwS ⟨hh0I, hcl2⟩
    exact hwne (hunique h0 hh0I.1 hh0I.2 m₀ hm₀ w hwS h1.2.1 h2.2.1 h1.2.2 h2.2.2).symm
  have hsub_union : ∀ m₀ ∈ S, I ⊆ closure (A m₀) ∪ ⋃ w ∈ S \ {m₀}, closure (A w) := by
    intro m₀ hm₀ h0 hh0I
    obtain ⟨w, hwS, hdw, hmw⟩ := hcov h0 hh0I.1 hh0I.2
    by_cases hw : w = m₀
    · left; exact subset_closure (hw ▸ ⟨hh0I, hdw, hmw⟩)
    · right
      exact Set.mem_iUnion₂.mpr ⟨w, ⟨hwS, hw⟩, subset_closure ⟨hh0I, hdw, hmw⟩⟩
  have hclosed_other : ∀ m₀ ∈ S, IsClosed (⋃ w ∈ S \ {m₀}, closure (A w)) := by
    intro m₀ _
    exact (Set.toFinite (S \ {m₀})).isClosed_biUnion (fun _ _ => isClosed_closure)
  have hconst : ∀ h₀ h₀', h₀ ∈ I → h₀' ∈ I →
      (dom m h₀ ∧ ∀ w ∈ S, dom w h₀ → val w h₀ ≤ val m h₀) →
      (dom m h₀' ∧ ∀ w ∈ S, dom w h₀' → val w h₀' ≤ val m h₀') := by
    intro h₀ h₀' hh0 hh0' hm0
    have hcases := (isPreconnected_iff_subset_of_disjoint_closed.mp hI_conn)
      (closure (A m)) (⋃ w ∈ S \ {m}, closure (A w)) isClosed_closure (hclosed_other m hm)
      (hsub_union m hm) (hdisj m hm)
    rcases hcases with hleft | hright
    · exact (hA_cl_inter m hm ⟨hh0', hleft hh0'⟩).2
    · exfalso
      have hmem1 : h₀ ∈ closure (A m) := subset_closure ⟨hh0, hm0⟩
      have hmem2 : h₀ ∈ ⋃ w ∈ S \ {m}, closure (A w) := hright hh0
      have hemp := hdisj m hm
      have : h₀ ∈ (∅ : Set ℝ) := hemp ▸ ⟨hh0, hmem1, hmem2⟩
      exact this
  exact ⟨hconst h₁ h₂ ⟨hh1a, hh1b⟩ ⟨hh2a, hh2b⟩, hconst h₂ h₁ ⟨hh2a, hh2b⟩ ⟨hh1a, hh1b⟩⟩

/-- Exact correctness of `computeSecondIntervalM` (**Lemma 11**, `lem:ATC.second_binary_search`,
`main.tex:646-685`): given a valid first interval `I0` for $k \ge 1$ (from Lemma 10), returns a
subinterval `I1 = (y₁, y₁'] ⊆ (y₀, y₀']` bracketing $h^*$ such that on the open interior
`(y₁, y₁')`:
1. `T.fFunc h = I1.lineF.eval h` and `T.gFunc h = I1.lineG.eval h` (for all $h \in [y_1, y'_1]$);
2. the fully visible edge sets $U(h)$ and $\overline{U}(h)$ are constant on `(y₁, y₁')`;
3. the partial visibility peak sets $V(h)$ and $\overline{V}(h)$ are constant on `(y₁, y₁')`;
4. for every vertex `m`, visibility from `(f(h), h)` and from `(g(h), h)` is constant on
   `(y₁, y₁')`, and no strict boundary equality `gPoint v h = f(h)` or `fPoint v h = g(h)` occurs
   on `(y₁, y₁')`. -/
theorem computeSecondIntervalM_spec {k : ℕ} (hk : 1 ≤ k) {I0 : FirstInterval}
    (hlo_max : T.maxY ≤ I0.lo) (hlo_star : I0.lo < T.optAltitude k)
    (hstar_hi : (T.optAltitude k : WithTop ℝ) ≤ I0.hi)
    (haF : 0 < I0.lineF.a) (haG : I0.lineG.a < 0)
    (hFG : ∀ h : ℝ, I0.lo ≤ h → (h : WithTop ℝ) ≤ I0.hi →
      T.fFunc h = (I0.lineF.eval h : WithTop ℝ) ∧ T.gFunc h = (I0.lineG.eval h : WithBot ℝ)) :
    let I1 := ⟪T.computeSecondIntervalM k I0⟫
    T.maxY ≤ I1.lo ∧ I0.lo ≤ I1.lo ∧ (I1.lo : WithTop ℝ) < I1.hi ∧ I1.hi ≤ I0.hi ∧
    I1.lo < T.optAltitude k ∧ (T.optAltitude k : WithTop ℝ) ≤ I1.hi ∧
    I1.lineF = I0.lineF ∧ I1.lineG = I0.lineG ∧
    (∀ h : ℝ, I1.lo ≤ h → (h : WithTop ℝ) ≤ I1.hi →
      T.fFunc h = (I1.lineF.eval h : WithTop ℝ) ∧ T.gFunc h = (I1.lineG.eval h : WithBot ℝ)) ∧
    (∀ h : ℝ, I1.lo < h → (h : WithTop ℝ) < I1.hi →
      ∀ m : Fin T.n, T.gPoint (T.verts m) h ≠ (I1.lineF.eval h : WithBot ℝ) ∧
        T.fPoint (T.verts m) h ≠ (I1.lineG.eval h : WithTop ℝ)) ∧
    (∀ h₁ h₂ : ℝ, I1.lo < h₁ → (h₁ : WithTop ℝ) < I1.hi →
      I1.lo < h₂ → (h₂ : WithTop ℝ) < I1.hi →
      T.fullVisEdges (I1.lineF.eval h₁, h₁) = T.fullVisEdges (I1.lineF.eval h₂, h₂) ∧
      T.fullVisEdges (I1.lineG.eval h₁, h₁) = T.fullVisEdges (I1.lineG.eval h₂, h₂) ∧
      T.partialVisEdges (I1.lineF.eval h₁, h₁) = T.partialVisEdges (I1.lineF.eval h₂, h₂) ∧
      T.partialVisEdges (I1.lineG.eval h₁, h₁) = T.partialVisEdges (I1.lineG.eval h₂, h₂)) := by
  unfold computeSecondIntervalM
  simp only [ret_bind, ret_pure]
  set parL := ⟪T.computeSptLeftM⟫
  set parR := ⟪T.computeSptRightM⟫
  set evL := ⟪T.collectSptLeftEventsM I0.lineF parL 1 []⟫
  set evR := ⟪T.collectSptRightEventsM I0.lineG parR 0 evL⟫
  obtain ⟨hlo_ge, hlo_hi, hhi_le, hlo_star', hstar_hi', hno_ev⟩ :=
    T.searchSortedEventsM_spec hk hlo_max hlo_star hstar_hi evR
  set y1 := ⟪T.searchSortedEventsM k I0.lo I0.hi evR⟫.1
  set y1' := ⟪T.searchSortedEventsM k I0.lo I0.hi evR⟫.2
  have hFG1 : ∀ h : ℝ, y1 ≤ h → (h : WithTop ℝ) ≤ y1' →
      T.fFunc h = (I0.lineF.eval h : WithTop ℝ) ∧ T.gFunc h = (I0.lineG.eval h : WithBot ℝ) :=
    fun h h1 h2 => hFG h (hlo_ge.trans h1) (h2.trans hhi_le)
  have hno_left_cross : ∀ (m : Fin T.n) (hm : 0 < m.val),
      (T.verts m).2 < (T.verts (T.sptLeftParent m hm)).2 →
      ∀ h : ℝ, y1 < h → (h : WithTop ℝ) < y1' →
        I0.lineF.eval h ≠ rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) h := by
    intro m hm hpos h hy1 hy1' heq
    have hpar : parL m = T.sptLeftParent m hm := T.computeSptLeftM_correct m hm
    set ℓS := (T.negGVertLine m (T.sptLeftParent m hm)).neg
    have hmem_L : AffineLine.interH I0.lineF ℓS ∈ evL := by
      rw [show ℓS = (T.negGVertLine m (parL m)).neg by rw [hpar]]
      exact T.collectSptLeftEventsM_mem I0.lineF parL 1 [] m hm (hpar.symm ▸ hpos)
    have hmem_R : AffineLine.interH I0.lineF ℓS ∈ evR := by
      have hsub : ∀ (j : ℕ) (a : List ℝ) (x : ℝ), x ∈ a →
          x ∈ ⟪T.collectSptRightEventsM I0.lineG parR j a⟫ := by
        intro j
        induction hr' : T.n - j generalizing j with
        | zero => intro a x hx; rw [collectSptRightEventsM]; simpa [show ¬ j + 1 < T.n by omega]
        | succ r' ih' =>
          intro a x hx
          by_cases hj : j + 1 < T.n
          · rw [collectSptRightEventsM]; simp only [hj, ↓reduceDIte, ret_bind]
            apply ih' (j + 1) (by omega)
            split_ifs
            · exact List.mem_cons_of_mem _ hx
            · exact hx
          · rw [collectSptRightEventsM]; simpa [hj]
      exact hsub 0 evL _ hmem_L
    have hℓS_eval : ℓS.eval h = rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) h := by
      rw [show ℓS = (T.negGVertLine m (T.sptLeftParent m hm)).neg from rfl,
        AffineLine.eval_neg, T.negGVertLine_eval_eq_neg_rayHitX (T.sptLeftParent_lt m hm) hpos]
      ring
    have hℓS_a_neg : ℓS.a < 0 := by
      have he1 : ℓS.eval 1 - ℓS.eval 0 = ℓS.a := by
        rw [AffineLine.eval_eq, AffineLine.eval_eq]; ring
      rw [← he1]
      have ev1 : ℓS.eval 1 = rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) 1 := by
        rw [show ℓS = (T.negGVertLine m (T.sptLeftParent m hm)).neg from rfl, AffineLine.eval_neg,
          T.negGVertLine_eval_eq_neg_rayHitX (T.sptLeftParent_lt m hm) hpos]; ring
      have ev0 : ℓS.eval 0 = rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) 0 := by
        rw [show ℓS = (T.negGVertLine m (T.sptLeftParent m hm)).neg from rfl, AffineLine.eval_neg,
          T.negGVertLine_eval_eq_neg_rayHitX (T.sptLeftParent_lt m hm) hpos]; ring
      rw [ev1, ev0, rayHitX_eq, rayHitX_eq]
      have hdx : (T.verts (T.sptLeftParent m hm)).1 - (T.verts m).1 < 0 :=
        sub_neg.mpr (T.strictMono_x (T.sptLeftParent_lt m hm))
      have hdy : 0 < (T.verts (T.sptLeftParent m hm)).2 - (T.verts m).2 := sub_pos.mpr hpos
      have hdiff : ((1 : ℝ) - (T.verts m).2) * ((T.verts (T.sptLeftParent m hm)).1 -
        (T.verts m).1) /
          ((T.verts (T.sptLeftParent m hm)).2 - (T.verts m).2) -
          (0 - (T.verts m).2) * ((T.verts (T.sptLeftParent m hm)).1 - (T.verts m).1) /
          ((T.verts (T.sptLeftParent m hm)).2 - (T.verts m).2) =
          ((T.verts (T.sptLeftParent m hm)).1 - (T.verts m).1) /
          ((T.verts (T.sptLeftParent m hm)).2 - (T.verts m).2) := by
        field_simp [hdy.ne']; ring
      have hneg := div_neg_of_neg_of_pos hdx hdy
      linarith
    have hlt_a : ℓS.a < I0.lineF.a := hℓS_a_neg.trans haF
    have hh_eq : h = AffineLine.interH I0.lineF ℓS := by
      have h1 := (AffineLine.eval_le_iff_le_interH hlt_a h).mp (by rw [hℓS_eval, heq])
      have h2 := (AffineLine.eval_ge_iff_interH_le hlt_a h).mp (by rw [hℓS_eval, heq])
      exact le_antisymm h1 h2
    rcases hno_ev _ hmem_R with hle | hge
    · linarith
    · exact hy1'.not_ge (hh_eq ▸ hge)
  have hno_right_cross : ∀ (m : Fin T.n) (hm : m.val + 1 < T.n),
      (T.verts m).2 < (T.verts (T.sptRightParent m hm)).2 →
      ∀ h : ℝ, y1 < h → (h : WithTop ℝ) < y1' →
        I0.lineG.eval h ≠ rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) h := by
    intro m hm hpos h hy1 hy1' heq
    have hpar : parR m = T.sptRightParent m hm := T.computeSptRightM_correct m hm
    set ℓS := T.fVertLine m (T.sptRightParent m hm)
    have hmem_R : AffineLine.interH ℓS I0.lineG ∈ evR := by
      rw [show ℓS = T.fVertLine m (parR m) by rw [hpar]]
      exact T.collectSptRightEventsM_mem I0.lineG parR 0 evL m (Nat.zero_le _) hm (hpar.symm ▸ hpos)
    have hℓS_eval : ℓS.eval h = rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) h :=
      T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt m hm) hpos h
    have hℓS_a_pos : 0 < ℓS.a := by
      have he1 : ℓS.eval 1 - ℓS.eval 0 = ℓS.a := by
        rw [AffineLine.eval_eq, AffineLine.eval_eq]; ring
      rw [← he1, T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt m hm) hpos 1,
        T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt m hm) hpos 0, rayHitX_eq, rayHitX_eq]
      have hdx : 0 < (T.verts (T.sptRightParent m hm)).1 - (T.verts m).1 :=
        sub_pos.mpr (T.strictMono_x (T.sptRightParent_gt m hm))
      have hdy : 0 < (T.verts (T.sptRightParent m hm)).2 - (T.verts m).2 := sub_pos.mpr hpos
      have hdiff : ((1 : ℝ) - (T.verts m).2) * ((T.verts (T.sptRightParent m hm)).1 -
        (T.verts m).1) /
          ((T.verts (T.sptRightParent m hm)).2 - (T.verts m).2) -
          (0 - (T.verts m).2) * ((T.verts (T.sptRightParent m hm)).1 - (T.verts m).1) /
          ((T.verts (T.sptRightParent m hm)).2 - (T.verts m).2) =
          ((T.verts (T.sptRightParent m hm)).1 - (T.verts m).1) /
          ((T.verts (T.sptRightParent m hm)).2 - (T.verts m).2) := by
        field_simp [hdy.ne']; ring
      linarith [div_pos hdx hdy]
    have hlt_a : I0.lineG.a < ℓS.a := haG.trans hℓS_a_pos
    have hh_eq : h = AffineLine.interH ℓS I0.lineG := by
      have h1 := (AffineLine.eval_le_iff_le_interH hlt_a h).mp (by rw [hℓS_eval, heq])
      have h2 := (AffineLine.eval_ge_iff_interH_le hlt_a h).mp (by rw [hℓS_eval, heq])
      exact le_antisymm h1 h2
    rcases hno_ev _ hmem_R with hle | hge
    · linarith
    · exact hy1'.not_ge (hh_eq ▸ hge)
  have hno_vert_eq : ∀ h : ℝ, y1 < h → (h : WithTop ℝ) < y1' →
      ∀ m : Fin T.n, T.gPoint (T.verts m) h ≠ (I0.lineF.eval h : WithBot ℝ) ∧
        T.fPoint (T.verts m) h ≠ (I0.lineG.eval h : WithTop ℝ) := by
    intro h hy1 hy1' m
    have hh_le : T.maxY ≤ h := (hlo_max.trans hlo_ge).trans hy1.le
    constructor
    · by_cases hm : 0 < m.val
      · by_cases hpos : (T.verts m).2 < (T.verts (T.sptLeftParent m hm)).2
        · rw [T.gPoint_vert_eq_rayHitX_sptLeft hm hh_le hpos]
          intro heq
          exact hno_left_cross m hm hpos h hy1 hy1' (WithBot.coe_inj.mp heq).symm
        · rw [T.gPoint_vert_eq_bot_of_sptLeft_le hm (not_lt.mp hpos)]
          exact WithBot.bot_ne_coe
      · have hm0 : T.verts m = T.firstVert := by
          rw [T.firstVert_eq]; congr 1; exact Fin.ext (by simp; omega)
        rw [hm0, T.gPoint_firstVert_eq_bot]
        exact WithBot.bot_ne_coe
    · by_cases hm : m.val + 1 < T.n
      · by_cases hpos : (T.verts m).2 < (T.verts (T.sptRightParent m hm)).2
        · rw [T.fPoint_vert_eq_rayHitX_sptRight hm hh_le hpos]
          intro heq
          exact hno_right_cross m hm hpos h hy1 hy1' (WithTop.coe_inj.mp heq).symm
        · rw [T.fPoint_vert_eq_top_of_sptRight_le hm (not_lt.mp hpos)]
          exact WithTop.top_ne_coe
      · have hmN : T.verts m = T.lastVert := by
          rw [T.lastVert_eq]; congr 1; exact Fin.ext (by have := m.isLt; simp; omega)
        rw [hmN, T.fPoint_lastVert_eq_top]
        exact WithTop.top_ne_coe
  have hcontF : Continuous I0.lineF.eval := by
    have : I0.lineF.eval = fun x => I0.lineF.a * x + I0.lineF.b := by
      ext x; exact AffineLine.eval_eq _ _
    rw [this]; exact (continuous_const.mul continuous_id).add continuous_const
  have hcontG : Continuous I0.lineG.eval := by
    have : I0.lineG.eval = fun x => I0.lineG.a * x + I0.lineG.b := by
      ext x; exact AffineLine.eval_eq _ _
    rw [this]; exact (continuous_const.mul continuous_id).add continuous_const
  have hvert_left_const : ∀ (m : Fin T.n) (h₁ h₂ : ℝ),
      y1 < h₁ → (h₁ : WithTop ℝ) < y1' → y1 < h₂ → (h₂ : WithTop ℝ) < y1' →
      (T.gPoint (T.verts m) h₁ ≤ (I0.lineF.eval h₁ : WithBot ℝ) ↔
        T.gPoint (T.verts m) h₂ ≤ (I0.lineF.eval h₂ : WithBot ℝ)) := by
    intro m h₁ h₂ h1a h1b h2a h2b
    have hh1 : T.maxY ≤ h₁ := (hlo_max.trans hlo_ge).trans h1a.le
    have hh2 : T.maxY ≤ h₂ := (hlo_max.trans hlo_ge).trans h2a.le
    by_cases hm : 0 < m.val
    · by_cases hpos : (T.verts m).2 < (T.verts (T.sptLeftParent m hm)).2
      · rw [T.gPoint_vert_eq_rayHitX_sptLeft hm hh1 hpos,
          T.gPoint_vert_eq_rayHitX_sptLeft hm hh2 hpos,
          WithBot.coe_le_coe, WithBot.coe_le_coe]
        have hdiff_mono : ∀ a b : ℝ, y1 < a → (a : WithTop ℝ) < y1' → y1 < b →
            (b : WithTop ℝ) < y1' →
            rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) a ≤ I0.lineF.eval a →
            rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) b ≤ I0.lineF.eval b := by
          intro a b ha1 ha2 hb1 hb2 hle
          by_contra hgt
          have hlt_b : I0.lineF.eval b < rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) b :=
            not_le.mp hgt
          have hlt_a : rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) a < I0.lineF.eval a :=
            lt_of_le_of_ne hle (hno_left_cross m hm hpos a ha1 ha2).symm
          set ℓS := (T.negGVertLine m (T.sptLeftParent m hm)).neg
          have hevS : ∀ x, ℓS.eval x = rayHitX (T.verts m) (T.verts (T.sptLeftParent m hm)) x :=
            fun x => by
            rw [show ℓS = (T.negGVertLine m (T.sptLeftParent m hm)).neg from rfl,
              AffineLine.eval_neg,
              T.negGVertLine_eval_eq_neg_rayHitX (T.sptLeftParent_lt m hm) hpos]
            ring
          have hcont : Continuous (fun x => I0.lineF.eval x - ℓS.eval x) := by
            have : (fun x => I0.lineF.eval x - ℓS.eval x) =
                fun x => (I0.lineF.a - ℓS.a) * x + (I0.lineF.b - ℓS.b) := by
              ext x; rw [AffineLine.eval_eq, AffineLine.eval_eq]; ring
            rw [this]; exact (continuous_const.mul continuous_id).add continuous_const
          rcases le_or_gt a b with hab | hba
          · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab hcont.continuousOn
              (show (0 : ℝ) ∈ Set.Icc (I0.lineF.eval b - ℓS.eval b) (I0.lineF.eval a - ℓS.eval a)
                from ⟨by rw [hevS]; linarith, by rw [hevS]; linarith⟩)
            exact hno_left_cross m hm hpos c (ha1.trans_le hc.1)
              ((WithTop.coe_le_coe.mpr hc.2).trans_lt hb2) (by rw [← hevS]; linarith)
          · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hba.le hcont.continuousOn
              (show (0 : ℝ) ∈ Set.Icc (I0.lineF.eval b - ℓS.eval b) (I0.lineF.eval a - ℓS.eval a)
                from ⟨by rw [hevS]; linarith, by rw [hevS]; linarith⟩)
            exact hno_left_cross m hm hpos c (hb1.trans_le hc.1)
              ((WithTop.coe_le_coe.mpr hc.2).trans_lt ha2) (by rw [← hevS]; linarith)
        exact ⟨hdiff_mono h₁ h₂ h1a h1b h2a h2b, hdiff_mono h₂ h₁ h2a h2b h1a h1b⟩
      · rw [T.gPoint_vert_eq_bot_of_sptLeft_le hm (not_lt.mp hpos),
          T.gPoint_vert_eq_bot_of_sptLeft_le hm (not_lt.mp hpos)]
        simp
    · have hm0 : T.verts m = T.firstVert := by
        rw [T.firstVert_eq]; congr 1; exact Fin.ext (by simp; omega)
      rw [hm0, T.gPoint_firstVert_eq_bot, T.gPoint_firstVert_eq_bot]; simp
  have hvert_right_const : ∀ (m : Fin T.n) (h₁ h₂ : ℝ),
      y1 < h₁ → (h₁ : WithTop ℝ) < y1' → y1 < h₂ → (h₂ : WithTop ℝ) < y1' →
      ((I0.lineG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₁ ↔
        (I0.lineG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₂) := by
    intro m h₁ h₂ h1a h1b h2a h2b
    have hh1 : T.maxY ≤ h₁ := (hlo_max.trans hlo_ge).trans h1a.le
    have hh2 : T.maxY ≤ h₂ := (hlo_max.trans hlo_ge).trans h2a.le
    by_cases hm : m.val + 1 < T.n
    · by_cases hpos : (T.verts m).2 < (T.verts (T.sptRightParent m hm)).2
      · rw [T.fPoint_vert_eq_rayHitX_sptRight hm hh1 hpos,
          T.fPoint_vert_eq_rayHitX_sptRight hm hh2 hpos,
          WithTop.coe_le_coe, WithTop.coe_le_coe]
        have hdiff_mono : ∀ a b : ℝ, y1 < a → (a : WithTop ℝ) < y1' → y1 < b →
            (b : WithTop ℝ) < y1' →
            I0.lineG.eval a ≤ rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) a →
            I0.lineG.eval b ≤ rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) b := by
          intro a b ha1 ha2 hb1 hb2 hle
          by_contra hgt
          have hlt_b : rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) b < I0.lineG.eval b :=
            not_le.mp hgt
          have hlt_a : I0.lineG.eval a < rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) a :=
            lt_of_le_of_ne hle (hno_right_cross m hm hpos a ha1 ha2)
          set ℓS := T.fVertLine m (T.sptRightParent m hm)
          have hevS : ∀ x, ℓS.eval x = rayHitX (T.verts m) (T.verts (T.sptRightParent m hm)) x :=
            T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt m hm) hpos
          have hcont : Continuous (fun x => ℓS.eval x - I0.lineG.eval x) := by
            have : (fun x => ℓS.eval x - I0.lineG.eval x) =
                fun x => (ℓS.a - I0.lineG.a) * x + (ℓS.b - I0.lineG.b) := by
              ext x; rw [AffineLine.eval_eq, AffineLine.eval_eq]; ring
            rw [this]; exact (continuous_const.mul continuous_id).add continuous_const
          rcases le_or_gt a b with hab | hba
          · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab hcont.continuousOn
              (show (0 : ℝ) ∈ Set.Icc (ℓS.eval b - I0.lineG.eval b) (ℓS.eval a - I0.lineG.eval a)
                from ⟨by rw [hevS]; linarith, by rw [hevS]; linarith⟩)
            exact hno_right_cross m hm hpos c (ha1.trans_le hc.1)
              ((WithTop.coe_le_coe.mpr hc.2).trans_lt hb2) (by rw [← hevS]; linarith)
          · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hba.le hcont.continuousOn
              (show (0 : ℝ) ∈ Set.Icc (ℓS.eval b - I0.lineG.eval b) (ℓS.eval a - I0.lineG.eval a)
                from ⟨by rw [hevS]; linarith, by rw [hevS]; linarith⟩)
            exact hno_right_cross m hm hpos c (hb1.trans_le hc.1)
              ((WithTop.coe_le_coe.mpr hc.2).trans_lt ha2) (by rw [← hevS]; linarith)
        exact ⟨hdiff_mono h₁ h₂ h1a h1b h2a h2b, hdiff_mono h₂ h₁ h2a h2b h1a h1b⟩
      · rw [T.fPoint_vert_eq_top_of_sptRight_le hm (not_lt.mp hpos),
          T.fPoint_vert_eq_top_of_sptRight_le hm (not_lt.mp hpos)]
        simp
    · have hmN : T.verts m = T.lastVert := by
        rw [T.lastVert_eq]; congr 1; exact Fin.ext (by have := m.isLt; simp; omega)
      rw [hmN, T.fPoint_lastVert_eq_top, T.fPoint_lastVert_eq_top]; simp
  have hfull_L_gen : ∀ h₁ h₂ : ℝ, y1 < h₁ → (h₁ : WithTop ℝ) < y1' →
      y1 < h₂ → (h₂ : WithTop ℝ) < y1' →
      T.fullVisEdges (I0.lineF.eval h₁, h₁) = T.fullVisEdges (I0.lineF.eval h₂, h₂) := by
    intro h₁ h₂ h1a h1b h2a h2b
    have hh1 : T.maxY ≤ h₁ := (hlo_max.trans hlo_ge).trans h1a.le
    have hh2 : T.maxY ≤ h₂ := (hlo_max.trans hlo_ge).trans h2a.le
    ext e
    simp only [mem_fullVisEdges_iff]
    rw [T.fullyVisible_edge_iff_endpoints hh1, T.fullyVisible_edge_iff_endpoints hh2,
      T.leftVert_eq, T.rightVert_eq,
      T.visible_iff_mem_gPoint_fPoint hh1 (T.vert_mem_graph (T.leftIdx e)),
      T.visible_iff_mem_gPoint_fPoint hh1 (T.vert_mem_graph (T.rightIdx e)),
      T.visible_iff_mem_gPoint_fPoint hh2 (T.vert_mem_graph (T.leftIdx e)),
      T.visible_iff_mem_gPoint_fPoint hh2 (T.vert_mem_graph (T.rightIdx e))]
    have h1L : (I0.lineF.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts (T.leftIdx e)) h₁ :=
      (hFG1 h₁ h1a.le h1b.le).1 ▸ T.fFunc_le_fPoint_vert (T.leftIdx e) h₁
    have h1R : (I0.lineF.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts (T.rightIdx e)) h₁ :=
      (hFG1 h₁ h1a.le h1b.le).1 ▸ T.fFunc_le_fPoint_vert (T.rightIdx e) h₁
    have h2L : (I0.lineF.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts (T.leftIdx e)) h₂ :=
      (hFG1 h₂ h2a.le h2b.le).1 ▸ T.fFunc_le_fPoint_vert (T.leftIdx e) h₂
    have h2R : (I0.lineF.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts (T.rightIdx e)) h₂ :=
      (hFG1 h₂ h2a.le h2b.le).1 ▸ T.fFunc_le_fPoint_vert (T.rightIdx e) h₂
    simp only [h1L, h1R, h2L, h2R, and_true]
    rw [hvert_left_const (T.leftIdx e) h₁ h₂ h1a h1b h2a h2b,
      hvert_left_const (T.rightIdx e) h₁ h₂ h1a h1b h2a h2b]
  have hfull_R_gen : ∀ h₁ h₂ : ℝ, y1 < h₁ → (h₁ : WithTop ℝ) < y1' →
      y1 < h₂ → (h₂ : WithTop ℝ) < y1' →
      T.fullVisEdges (I0.lineG.eval h₁, h₁) = T.fullVisEdges (I0.lineG.eval h₂, h₂) := by
    intro h₁ h₂ h1a h1b h2a h2b
    have hh1 : T.maxY ≤ h₁ := (hlo_max.trans hlo_ge).trans h1a.le
    have hh2 : T.maxY ≤ h₂ := (hlo_max.trans hlo_ge).trans h2a.le
    ext e
    simp only [mem_fullVisEdges_iff]
    rw [T.fullyVisible_edge_iff_endpoints hh1, T.fullyVisible_edge_iff_endpoints hh2,
      T.leftVert_eq, T.rightVert_eq,
      T.visible_iff_mem_gPoint_fPoint hh1 (T.vert_mem_graph (T.leftIdx e)),
      T.visible_iff_mem_gPoint_fPoint hh1 (T.vert_mem_graph (T.rightIdx e)),
      T.visible_iff_mem_gPoint_fPoint hh2 (T.vert_mem_graph (T.leftIdx e)),
      T.visible_iff_mem_gPoint_fPoint hh2 (T.vert_mem_graph (T.rightIdx e))]
    have h1L : T.gPoint (T.verts (T.leftIdx e)) h₁ ≤ (I0.lineG.eval h₁ : WithBot ℝ) :=
      (hFG1 h₁ h1a.le h1b.le).2 ▸ T.gPoint_vert_le_gFunc (T.leftIdx e) h₁
    have h1R : T.gPoint (T.verts (T.rightIdx e)) h₁ ≤ (I0.lineG.eval h₁ : WithBot ℝ) :=
      (hFG1 h₁ h1a.le h1b.le).2 ▸ T.gPoint_vert_le_gFunc (T.rightIdx e) h₁
    have h2L : T.gPoint (T.verts (T.leftIdx e)) h₂ ≤ (I0.lineG.eval h₂ : WithBot ℝ) :=
      (hFG1 h₂ h2a.le h2b.le).2 ▸ T.gPoint_vert_le_gFunc (T.leftIdx e) h₂
    have h2R : T.gPoint (T.verts (T.rightIdx e)) h₂ ≤ (I0.lineG.eval h₂ : WithBot ℝ) :=
      (hFG1 h₂ h2a.le h2b.le).2 ▸ T.gPoint_vert_le_gFunc (T.rightIdx e) h₂
    simp only [h1L, h1R, h2L, h2R, true_and]
    rw [hvert_right_const (T.leftIdx e) h₁ h₂ h1a h1b h2a h2b,
      hvert_right_const (T.rightIdx e) h₁ h₂ h1a h1b h2a h2b]
  refine ⟨hlo_max.trans hlo_ge, hlo_ge, hlo_hi, hhi_le, hlo_star', hstar_hi', trivial, trivial,
    hFG1, hno_vert_eq, fun h₁ h₂ h1a h1b h2a h2b => ?_⟩
  have hh1_gt : T.maxY < h₁ := (hlo_max.trans hlo_ge).trans_lt h1a
  have hh2_gt : T.maxY < h₂ := (hlo_max.trans hlo_ge).trans_lt h2a
  have hfull_L := hfull_L_gen h₁ h₂ h1a h1b h2a h2b
  have hfull_R := hfull_R_gen h₁ h₂ h1a h1b h2a h2b
  have hpart_L : T.partialVisEdges (I0.lineF.eval h₁, h₁) =
      T.partialVisEdges (I0.lineF.eval h₂, h₂) := by
    have hpeak_eq : ∀ e : Fin T.numEdges, ¬ T.FullyVisible (T.edgeSeg e) (I0.lineF.eval h₁, h₁) →
        T.peak e (I0.lineF.eval h₁, h₁) = T.peak e (I0.lineF.eval h₂, h₂) := by
      intro e hnot1
      have hnot2 : ¬ T.FullyVisible (T.edgeSeg e) (I0.lineF.eval h₂, h₂) := by
        intro hv2
        exact hnot1 ((T.mem_fullVisEdges_iff _ _).mp
          ((Set.ext_iff.mp hfull_L e).mpr ((T.mem_fullVisEdges_iff _ _).mpr hv2)))
      have hnot_all : ∀ h : ℝ, y1 < h → (h : WithTop ℝ) < y1' →
          ¬ T.FullyVisible (T.edgeSeg e) (I0.lineF.eval h, h) := fun h ha hb hv =>
        hnot1 ((T.mem_fullVisEdges_iff _ _).mp
          ((Set.ext_iff.mp (hfull_L_gen h₁ h h1a h1b ha hb) e).mpr
            ((T.mem_fullVisEdges_iff _ _).mpr hv)))
      obtain ⟨_, hpk1, hemp1⟩ :=
        T.peak_left_eq_argmax hh1_gt (by rw [(hFG1 h₁ h1a.le h1b.le).1]) hnot1
      obtain ⟨_, hpk2, hemp2⟩ :=
        T.peak_left_eq_argmax hh2_gt (by rw [(hFG1 h₂ h2a.le h2b.le).1]) hnot2
      by_cases hvisR1 : T.gPoint (T.rightVert e) h₁ ≤ (I0.lineF.eval h₁ : WithBot ℝ)
      · have hvisR2 : T.gPoint (T.rightVert e) h₂ ≤ (I0.lineF.eval h₂ : WithBot ℝ) := by
          rw [T.rightVert_eq] at hvisR1 ⊢
          exact (hvert_left_const (T.rightIdx e) h₁ h₂ h1a h1b h2a h2b).mp hvisR1
        have hltR1 : T.gPoint (T.rightVert e) h₁ < (I0.lineF.eval h₁ : WithBot ℝ) :=
          lt_of_le_of_ne hvisR1 (T.rightVert_eq e ▸ (hno_vert_eq h₁ h1a h1b (T.rightIdx e)).1)
        have hltR2 : T.gPoint (T.rightVert e) h₂ < (I0.lineF.eval h₂ : WithBot ℝ) :=
          lt_of_le_of_ne hvisR2 (T.rightVert_eq e ▸ (hno_vert_eq h₂ h2a h2b (T.rightIdx e)).1)
        ext v
        rw [hpk1 hltR1 v, hpk2 hltR2 v]
        by_cases hvL : v ≤ T.leftIdx e
        · simp only [hvL, true_and]
          have hconn := T.unique_max_const_on_Ioo (y1 := y1) (y1' := y1')
            (S := {w : Fin T.n | w ≤ T.leftIdx e})
            (dom := fun w h => I0.lineF.eval h < (T.verts w).1)
            (val := fun w h => segSlope (I0.lineF.eval h, h) (T.verts w))
            (fun w _ h0 _ _ hdom => hcontF.continuousAt.eventually (Iio_mem_nhds hdom))
            (fun w _ h0 _ _ hdom => by
              have : (fun x => segSlope (I0.lineF.eval x, x) (T.verts w)) =
                  fun x => ((T.verts w).2 - x) / ((T.verts w).1 - I0.lineF.eval x) := by
                ext x; rw [segSlope_eq]
              rw [this]
              exact (continuousAt_const.sub continuousAt_id).div
                (continuousAt_const.sub hcontF.continuousAt) (sub_pos.mpr hdom).ne')
            (fun w _ h0 ha hb ⟨s, hs, htend⟩ => by
              have hle0 : I0.lineF.eval h0 ≤ (T.verts w).1 :=
                le_of_tendsto (hcontF.continuousAt.tendsto.comp htend)
                  (Eventually.of_forall fun n => (hs n).2.2.1.le)
              rcases hle0.lt_or_eq with hlt | heq
              · exact hlt
              · exfalso
                have hhh0 : T.maxY < h0 := (hlo_max.trans hlo_ge).trans_lt ha
                have hfx0_lt_L : I0.lineF.eval h0 < (T.leftVert e).1 :=
                  (T.peak_left_eq_argmax hhh0 (by rw [(hFG1 h0 ha.le hb.le).1])
                    (hnot_all h0 ha hb)).1
                have hnum_neg : (T.verts w).2 - h0 < 0 :=
                  sub_neg.mpr ((T.vert_y_le_maxY w).trans_lt hhh0)
                set cL := segSlope (I0.lineF.eval h0, h0) (T.leftVert e) - 1
                have hcontL : ContinuousAt (fun x => segSlope (I0.lineF.eval x,
                  x) (T.leftVert e)) h0 := by
                  have : (fun x => segSlope (I0.lineF.eval x, x) (T.leftVert e)) =
                      fun x => ((T.leftVert e).2 - x) / ((T.leftVert e).1 - I0.lineF.eval x) := by
                    ext x; rw [segSlope_eq]
                  rw [this]
                  exact (continuousAt_const.sub continuousAt_id).div
                    (continuousAt_const.sub hcontF.continuousAt) (sub_pos.mpr hfx0_lt_L).ne'
                have hevL : ∀ᶠ n in atTop, cL < segSlope (I0.lineF.eval (s n),
                  s n) (T.leftVert e) :=
                  (hcontL.tendsto.comp htend).eventually
                    (Ioi_mem_nhds (by dsimp only [cL]; linarith))
                have hevDomL : ∀ᶠ n in atTop, I0.lineF.eval (s n) < (T.leftVert e).1 :=
                  (hcontF.continuousAt.tendsto.comp htend).eventually (Iio_mem_nhds hfx0_lt_L)
                set eps := ((h0 - (T.verts w).2) / 2) / (|cL| + 1)
                have heps : 0 < eps := div_pos (by linarith) (by positivity)
                have hev_dx : ∀ᶠ n in atTop, (T.verts w).1 - I0.lineF.eval (s n) < eps := by
                  have h1 : Tendsto (fun n => (T.verts w).1 - I0.lineF.eval (s n)) atTop (𝓝 0) := by
                    have := (tendsto_const_nhds (x := (T.verts w).1)).sub
                      (hcontF.continuousAt.tendsto.comp htend)
                    simpa [heq] using this
                  exact h1.eventually (Iio_mem_nhds heps)
                have hev_dy : ∀ᶠ n in atTop, (T.verts w).2 - s n < -(h0 - (T.verts w).2) / 2 := by
                  have h1 : Tendsto (fun n => (T.verts w).2 - s n) atTop (𝓝 ((T.verts w).2 - h0)) :=
                    tendsto_const_nhds.sub htend
                  exact h1.eventually (Iio_mem_nhds (by linarith))
                obtain ⟨n, h1, h2, h3, h4⟩ := (hevL.and (hevDomL.and (hev_dx.and hev_dy))).exists
                have hdx_pos : 0 < (T.verts w).1 - I0.lineF.eval (s n) := sub_pos.mpr (hs n).2.2.1
                have hw_ge_L := (hs n).2.2.2 (T.leftIdx e) (Set.mem_ofPred.mpr le_rfl)
                  (by rwa [← T.leftVert_eq])
                rw [← T.leftVert_eq] at hw_ge_L
                have hcw : cL < segSlope (I0.lineF.eval (s n), s n) (T.verts w) :=
                  h1.trans_le hw_ge_L
                rw [segSlope_eq, lt_div_iff₀ hdx_pos] at hcw
                have hneg_c : -(|cL| + 1) ≤ cL := by linarith [neg_abs_le cL]
                have hprod : -((h0 - (T.verts w).2) / 2) < cL * ((T.verts w).1 -
                  I0.lineF.eval (s n)) := by
                  have hbound : (|cL| + 1) * ((T.verts w).1 - I0.lineF.eval (s n)) <
                      (h0 - (T.verts w).2) / 2 := by
                    have := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < |cL| + 1 by positivity)
                    have heq' : (|cL| + 1) * eps = (h0 - (T.verts w).2) / 2 := by
                      dsimp only [eps]; field_simp [(show (0 : ℝ) < |cL| + 1 by positivity).ne']
                    linarith
                  nlinarith
                linarith)
            (fun h ha hb => by
              have hhh : T.maxY < h := (hlo_max.trans hlo_ge).trans_lt ha
              have hfx_L := (T.peak_left_eq_argmax hhh (by rw [(hFG1 h ha.le hb.le).1])
                (hnot_all h ha hb)).1
              set Sf : Finset (Fin T.n) := Finset.univ.filter
                (fun w => w ≤ T.leftIdx e ∧ I0.lineF.eval h < (T.verts w).1)
              have hSf_ne : Sf.Nonempty := ⟨T.leftIdx e, by
                simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨le_rfl, by rwa [← T.leftVert_eq]⟩⟩
              obtain ⟨m, hmSf, hmmax⟩ :=
                Sf.exists_max_image (fun w => segSlope (I0.lineF.eval h, h) (T.verts w)) hSf_ne
              simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at hmSf
              exact ⟨m, hmSf.1, hmSf.2, fun w hwL hdw => hmmax w (by
                simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hwL, hdw⟩)⟩)
            (fun h ha hb m₁ hm₁ m₂ hm₂ hd1 hd2 hmax1 hmax2 => by
              by_contra hne
              have hhh : T.maxY < h := (hlo_max.trans hlo_ge).trans_lt ha
              have htie : segSlope (I0.lineF.eval h, h) (T.verts m₁) =
                  segSlope (I0.lineF.eval h, h) (T.verts m₂) :=
                le_antisymm (hmax2 m₁ hm₁ hd1) (hmax1 m₂ hm₂ hd2)
              rcases lt_or_gt_of_ne hne with h12 | h21
              · obtain ⟨hm₂_pos, hpos, heq⟩ := T.tie_implies_sptLeft_event hhh hm₂ hd2
                  (fun w hdw hwL => hmax2 w hwL hdw) ⟨m₁, h12, hd1, htie⟩
                exact hno_left_cross m₂ hm₂_pos hpos h ha hb heq
              · obtain ⟨hm₁_pos, hpos, heq⟩ := T.tie_implies_sptLeft_event hhh hm₁ hd1
                  (fun w hdw hwL => hmax1 w hwL hdw) ⟨m₂, h21, hd2, htie.symm⟩
                exact hno_left_cross m₁ hm₁_pos hpos h ha hb heq)
            h₁ h₂ h1a h1b h2a h2b v hvL
          constructor
          · rintro ⟨h1, h2⟩
            have h' := hconn.mp ⟨h1, fun w hwL hdw => h2 w hdw hwL⟩
            exact ⟨h'.1, fun w hdw hwL => h'.2 w hwL hdw⟩
          · rintro ⟨h1, h2⟩
            have h' := hconn.mpr ⟨h1, fun w hwL hdw => h2 w hdw hwL⟩
            exact ⟨h'.1, fun w hdw hwL => h'.2 w hwL hdw⟩
        · simp [hvL]
      · have hnotR2 : ¬ T.gPoint (T.rightVert e) h₂ ≤ (I0.lineF.eval h₂ : WithBot ℝ) := by
          intro h2; rw [T.rightVert_eq] at h2 hvisR1
          exact hvisR1 ((hvert_left_const (T.rightIdx e) h₁ h₂ h1a h1b h2a h2b).mpr h2)
        rw [hemp1 (le_of_not_ge hvisR1), hemp2 (le_of_not_ge hnotR2)]
    ext ⟨e, S⟩
    simp only [mem_partialVisEdges_iff]
    have hfv_iff : T.FullyVisible (T.edgeSeg e) (I0.lineF.eval h₁, h₁) ↔
        T.FullyVisible (T.edgeSeg e) (I0.lineF.eval h₂, h₂) := by
      rw [← T.mem_fullVisEdges_iff, ← T.mem_fullVisEdges_iff]
      exact Set.ext_iff.mp hfull_L e
    constructor
    · rintro ⟨hnot1, rfl, hne⟩
      refine ⟨mt hfv_iff.mpr hnot1, hpeak_eq e hnot1, hne⟩
    · rintro ⟨hnot2, rfl, hne⟩
      have hnot1 : ¬ T.FullyVisible (T.edgeSeg e) (I0.lineF.eval h₁, h₁) := mt hfv_iff.mp hnot2
      exact ⟨hnot1, (hpeak_eq e hnot1).symm, hne⟩
  have hpart_R : T.partialVisEdges (I0.lineG.eval h₁, h₁) =
      T.partialVisEdges (I0.lineG.eval h₂, h₂) := by
    have hpeak_eq : ∀ e : Fin T.numEdges, ¬ T.FullyVisible (T.edgeSeg e) (I0.lineG.eval h₁, h₁) →
        T.peak e (I0.lineG.eval h₁, h₁) = T.peak e (I0.lineG.eval h₂, h₂) := by
      intro e hnot1
      have hnot2 : ¬ T.FullyVisible (T.edgeSeg e) (I0.lineG.eval h₂, h₂) := by
        intro hv2
        exact hnot1 ((T.mem_fullVisEdges_iff _ _).mp
          ((Set.ext_iff.mp hfull_R e).mpr ((T.mem_fullVisEdges_iff _ _).mpr hv2)))
      have hnot_all : ∀ h : ℝ, y1 < h → (h : WithTop ℝ) < y1' →
          ¬ T.FullyVisible (T.edgeSeg e) (I0.lineG.eval h, h) := fun h ha hb hv =>
        hnot1 ((T.mem_fullVisEdges_iff _ _).mp
          ((Set.ext_iff.mp (hfull_R_gen h₁ h h1a h1b ha hb) e).mpr
            ((T.mem_fullVisEdges_iff _ _).mpr hv)))
      obtain ⟨_, hpk1, hemp1⟩ :=
        T.peak_right_eq_argmax hh1_gt (by rw [(hFG1 h₁ h1a.le h1b.le).2]) hnot1
      obtain ⟨_, hpk2, hemp2⟩ :=
        T.peak_right_eq_argmax hh2_gt (by rw [(hFG1 h₂ h2a.le h2b.le).2]) hnot2
      by_cases hvisL1 : (I0.lineG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h₁
      · have hvisL2 : (I0.lineG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h₂ := by
          rw [T.leftVert_eq] at hvisL1 ⊢
          exact (hvert_right_const (T.leftIdx e) h₁ h₂ h1a h1b h2a h2b).mp hvisL1
        have hltL1 : (I0.lineG.eval h₁ : WithTop ℝ) < T.fPoint (T.leftVert e) h₁ :=
          lt_of_le_of_ne hvisL1 (T.leftVert_eq e ▸ (hno_vert_eq h₁ h1a h1b (T.leftIdx e)).2.symm)
        have hltL2 : (I0.lineG.eval h₂ : WithTop ℝ) < T.fPoint (T.leftVert e) h₂ :=
          lt_of_le_of_ne hvisL2 (T.leftVert_eq e ▸ (hno_vert_eq h₂ h2a h2b (T.leftIdx e)).2.symm)
        ext v
        rw [hpk1 hltL1 v, hpk2 hltL2 v]
        by_cases hvR : T.rightIdx e ≤ v
        · simp only [hvR, true_and]
          have hconn := T.unique_max_const_on_Ioo (y1 := y1) (y1' := y1')
            (S := {w : Fin T.n | T.rightIdx e ≤ w})
            (dom := fun w h => (T.verts w).1 < I0.lineG.eval h)
            (val := fun w h => revSlope (I0.lineG.eval h, h) (T.verts w))
            (fun w _ h0 _ _ hdom => hcontG.continuousAt.eventually (Ioi_mem_nhds hdom))
            (fun w _ h0 _ _ hdom => by
              have : (fun x => revSlope (I0.lineG.eval x, x) (T.verts w)) =
                  fun x => ((T.verts w).2 - x) / (I0.lineG.eval x - (T.verts w).1) := by
                ext x; rw [revSlope_eq]
              rw [this]
              exact (continuousAt_const.sub continuousAt_id).div
                (hcontG.continuousAt.sub continuousAt_const) (sub_pos.mpr hdom).ne')
            (fun w _ h0 ha hb ⟨s, hs, htend⟩ => by
              have hle0 : (T.verts w).1 ≤ I0.lineG.eval h0 :=
                ge_of_tendsto (hcontG.continuousAt.tendsto.comp htend)
                  (Eventually.of_forall fun n => (hs n).2.2.1.le)
              rcases hle0.lt_or_eq with hlt | heq
              · exact hlt
              · exfalso
                have hhh0 : T.maxY < h0 := (hlo_max.trans hlo_ge).trans_lt ha
                have hR0_lt_gx : (T.rightVert e).1 < I0.lineG.eval h0 :=
                  (T.peak_right_eq_argmax hhh0 (by rw [(hFG1 h0 ha.le hb.le).2])
                    (hnot_all h0 ha hb)).1
                set cR := revSlope (I0.lineG.eval h0, h0) (T.rightVert e) - 1
                have hcontR : ContinuousAt (fun x => revSlope (I0.lineG.eval x,
                  x) (T.rightVert e)) h0 := by
                  have : (fun x => revSlope (I0.lineG.eval x, x) (T.rightVert e)) =
                      fun x => ((T.rightVert e).2 - x) / (I0.lineG.eval x - (T.rightVert e).1) := by
                    ext x; rw [revSlope_eq]
                  rw [this]
                  exact (continuousAt_const.sub continuousAt_id).div
                    (hcontG.continuousAt.sub continuousAt_const) (sub_pos.mpr hR0_lt_gx).ne'
                have hevR : ∀ᶠ n in atTop, cR < revSlope (I0.lineG.eval (s n),
                  s n) (T.rightVert e) :=
                  (hcontR.tendsto.comp htend).eventually
                    (Ioi_mem_nhds (by dsimp only [cR]; linarith))
                have hevDomR : ∀ᶠ n in atTop, (T.rightVert e).1 < I0.lineG.eval (s n) :=
                  (hcontG.continuousAt.tendsto.comp htend).eventually (Ioi_mem_nhds hR0_lt_gx)
                set eps := ((h0 - (T.verts w).2) / 2) / (|cR| + 1)
                have heps : 0 < eps :=
                  div_pos (by linarith [(T.vert_y_le_maxY w).trans_lt hhh0]) (by positivity)
                have hev_dx : ∀ᶠ n in atTop, I0.lineG.eval (s n) - (T.verts w).1 < eps := by
                  have h1 : Tendsto (fun n => I0.lineG.eval (s n) - (T.verts w).1) atTop (𝓝 0) := by
                    have := (hcontG.continuousAt.tendsto.comp htend).sub
                      (tendsto_const_nhds (x := (T.verts w).1))
                    simpa [heq] using this
                  exact h1.eventually (Iio_mem_nhds heps)
                have hev_dy : ∀ᶠ n in atTop, (T.verts w).2 - s n < -(h0 - (T.verts w).2) / 2 := by
                  have h1 : Tendsto (fun n => (T.verts w).2 - s n) atTop (𝓝 ((T.verts w).2 - h0)) :=
                    tendsto_const_nhds.sub htend
                  exact h1.eventually
                    (Iio_mem_nhds (by linarith [(T.vert_y_le_maxY w).trans_lt hhh0]))
                obtain ⟨n, h1, h2, h3, h4⟩ := (hevR.and (hevDomR.and (hev_dx.and hev_dy))).exists
                have hdx_pos : 0 < I0.lineG.eval (s n) - (T.verts w).1 := sub_pos.mpr (hs n).2.2.1
                have hw_ge_R := (hs n).2.2.2 (T.rightIdx e) (Set.mem_ofPred.mpr le_rfl)
                  (by rwa [← T.rightVert_eq])
                rw [← T.rightVert_eq] at hw_ge_R
                have hcw : cR < revSlope (I0.lineG.eval (s n), s n) (T.verts w) :=
                  h1.trans_le hw_ge_R
                rw [revSlope_eq, lt_div_iff₀ hdx_pos] at hcw
                have hneg_c : -(|cR| + 1) ≤ cR := by linarith [neg_abs_le cR]
                have hprod : -((h0 - (T.verts w).2) / 2) < cR * (I0.lineG.eval (s n) -
                  (T.verts w).1) := by
                  have hbound : (|cR| + 1) * (I0.lineG.eval (s n) - (T.verts w).1) <
                      (h0 - (T.verts w).2) / 2 := by
                    have := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < |cR| + 1 by positivity)
                    have heq' : (|cR| + 1) * eps = (h0 - (T.verts w).2) / 2 := by
                      dsimp only [eps]; field_simp [(show (0 : ℝ) < |cR| + 1 by positivity).ne']
                    linarith
                  nlinarith
                linarith)
            (fun h ha hb => by
              have hhh : T.maxY < h := (hlo_max.trans hlo_ge).trans_lt ha
              have hR_gx := (T.peak_right_eq_argmax hhh (by rw [(hFG1 h ha.le hb.le).2])
                (hnot_all h ha hb)).1
              set Sf : Finset (Fin T.n) := Finset.univ.filter
                (fun w => T.rightIdx e ≤ w ∧ (T.verts w).1 < I0.lineG.eval h)
              have hSf_ne : Sf.Nonempty := ⟨T.rightIdx e, by
                simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨le_rfl, by rwa [← T.rightVert_eq]⟩⟩
              obtain ⟨m, hmSf, hmmax⟩ :=
                Sf.exists_max_image (fun w => revSlope (I0.lineG.eval h, h) (T.verts w)) hSf_ne
              simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at hmSf
              exact ⟨m, hmSf.1, hmSf.2, fun w hwR hdw => hmmax w (by
                simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hwR, hdw⟩)⟩)
            (fun h ha hb m₁ hm₁ m₂ hm₂ hd1 hd2 hmax1 hmax2 => by
              by_contra hne
              have hhh : T.maxY < h := (hlo_max.trans hlo_ge).trans_lt ha
              have htie : revSlope (I0.lineG.eval h, h) (T.verts m₁) =
                  revSlope (I0.lineG.eval h, h) (T.verts m₂) :=
                le_antisymm (hmax2 m₁ hm₁ hd1) (hmax1 m₂ hm₂ hd2)
              rcases lt_or_gt_of_ne hne with h12 | h21
              · obtain ⟨hm₁_lt, hpos, heq⟩ := T.tie_implies_sptRight_event hhh hm₁ hd1
                  (fun w hdw hwR => hmax1 w hwR hdw) ⟨m₂, h12, hd2, htie.symm⟩
                exact hno_right_cross m₁ hm₁_lt hpos h ha hb heq
              · obtain ⟨hm₂_lt, hpos, heq⟩ := T.tie_implies_sptRight_event hhh hm₂ hd2
                  (fun w hdw hwR => hmax2 w hwR hdw) ⟨m₁, h21, hd1, htie⟩
                exact hno_right_cross m₂ hm₂_lt hpos h ha hb heq)
            h₁ h₂ h1a h1b h2a h2b v hvR
          constructor
          · rintro ⟨h1, h2⟩
            have h' := hconn.mp ⟨h1, fun w hwR hdw => h2 w hdw hwR⟩
            exact ⟨h'.1, fun w hdw hwR => h'.2 w hwR hdw⟩
          · rintro ⟨h1, h2⟩
            have h' := hconn.mpr ⟨h1, fun w hwR hdw => h2 w hdw hwR⟩
            exact ⟨h'.1, fun w hdw hwR => h'.2 w hwR hdw⟩
        · simp [hvR]
      · have hnotL2 : ¬ (I0.lineG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h₂ := by
          intro h2; rw [T.leftVert_eq] at h2 hvisL1
          exact hvisL1 ((hvert_right_const (T.leftIdx e) h₁ h₂ h1a h1b h2a h2b).mpr h2)
        rw [hemp1 (le_of_not_ge hvisL1), hemp2 (le_of_not_ge hnotL2)]
    ext ⟨e, S⟩
    simp only [mem_partialVisEdges_iff]
    have hfv_iff : T.FullyVisible (T.edgeSeg e) (I0.lineG.eval h₁, h₁) ↔
        T.FullyVisible (T.edgeSeg e) (I0.lineG.eval h₂, h₂) := by
      rw [← T.mem_fullVisEdges_iff, ← T.mem_fullVisEdges_iff]
      exact Set.ext_iff.mp hfull_R e
    constructor
    · rintro ⟨hnot1, rfl, hne⟩
      refine ⟨mt hfv_iff.mpr hnot1, hpeak_eq e hnot1, hne⟩
    · rintro ⟨hnot2, rfl, hne⟩
      have hnot1 : ¬ T.FullyVisible (T.edgeSeg e) (I0.lineG.eval h₁, h₁) := mt hfv_iff.mp hnot2
      exact ⟨hnot1, (hpeak_eq e hnot1).symm, hne⟩
  exact ⟨hfull_L, hfull_R, hpart_L, hpart_R⟩

end Terrain

end Papers.arxiv_2505_02373
