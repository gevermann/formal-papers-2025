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
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.ATCFixedAltitude
public import Papers.arxiv_2505_02373.EnvelopeFG

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

/-!
# Optimal Altitude Existence, Single-Guard Characterization, and Event Binary Search

This file establishes foundational properties shared across the two-guard, multi-guard, and
bijective altitude terrain cover algorithms:

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.optAltitude`: exact infimum altitude
  $h^* = \inf \{ h \mid \text{ATCFeasible } k\, h \}$.
- `Papers.arxiv_2505_02373.binSearchM`: $O(\log m)$-query binary search in `TimeM ℕ` matching
  `Cslib.Algorithms.Lean.lowerBound`.
- `Papers.arxiv_2505_02373.Terrain.searchSortedEventsM`: reusable $O((m + n) \log m)$ event
  sorting and binary-search engine using `Cslib`'s `mergeSort` and Lemma 9's `checkATCFeasibleM`.

## Main results

- `Papers.arxiv_2505_02373.Terrain.covers_singleton_iff_mem_all_edgeUpperHalfPlane`: a single
  guard `(x, h)` with `h ≥ T.maxY` covers `T` iff it lies in every edge upper half-plane $e^+$.
- `Papers.arxiv_2505_02373.Terrain.optAltitude_feasible`,
  `atcFeasible_iff_optAltitude_le`: existence, attainment, and monotonicity of $h^*$.
- `Papers.arxiv_2505_02373.Terrain.atcFeasible_two_iff_covers_fg`: exact characterization of
  2-guard feasibility at altitude $h$ via the greedy extremal guards $(f(h), h)$ and $(g(h), h)$.
- `Papers.arxiv_2505_02373.Terrain.searchSortedEventsM_spec`, `searchSortedEventsM_time`:
  exactness and complexity bound for event-interval refinement.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Filter Topology

namespace Terrain

variable (T : Terrain)

/-! ### Single-guard visibility characterization via edge upper half-planes -/

/-- Helper: if a piecewise-linear terrain strictly rises above an affine line $L(t)$ between
`p ∈ T.graph` (`L(p.1) = p.2`) and `v_j` (`p.1 < v_j.1`, `L(v_j.1) < v_j.2`), then some edge `e`
with `(T.rightVert e).1 ≤ v_j.1` has `L(x) < T.edgeLine e x` for every `x ≥ v_j.1`. -/
private lemma exists_edge_above_line_right {p : ℝ × ℝ} {j : Fin T.n} {m_L b_L : ℝ}
    (hp : p ∈ T.graph) (hjp : p.1 < (T.verts j).1)
    (hLp : m_L * p.1 + b_L = p.2) (hLj : m_L * (T.verts j).1 + b_L < (T.verts j).2) :
    ∃ e : Fin T.numEdges, (T.rightVert e).1 ≤ (T.verts j).1 ∧
      ∀ x, (T.verts j).1 ≤ x → m_L * x + b_L < T.edgeLine e x := by
  -- Induction on vertex index `j.val`: check whether the edge ending at `v_j` already witnesses it
  suffices ∀ (k : ℕ) (hk : k < T.n), p.1 < (T.verts ⟨k, hk⟩).1 →
      m_L * (T.verts ⟨k, hk⟩).1 + b_L < (T.verts ⟨k, hk⟩).2 →
      ∃ e : Fin T.numEdges, (T.rightVert e).1 ≤ (T.verts ⟨k, hk⟩).1 ∧
        ∀ x, (T.verts ⟨k, hk⟩).1 ≤ x → m_L * x + b_L < T.edgeLine e x from
    this j.val j.isLt hjp hLj
  intro k
  induction k with
  | zero =>
    intro hk hp0 _
    have hp' := (T.mem_graph_iff p).mp hp
    have hmin : T.xMin = (T.verts ⟨0, hk⟩).1 := by rw [T.xMin_eq, T.firstVert_eq]
    linarith [hp'.1]
  | succ k ih =>
    intro hk hp_lt hL_lt
    set e : Fin T.numEdges := ⟨k, by change k < T.n - 1; omega⟩
    have heL : T.leftVert e = T.verts ⟨k, by omega⟩ := by rw [T.leftVert_eq]; rfl
    have heR : T.rightVert e = T.verts ⟨k + 1, hk⟩ := by rw [T.rightVert_eq]; congr 1
    by_cases hprev : p.1 < (T.verts ⟨k, by omega⟩).1 ∧
        m_L * (T.verts ⟨k, by omega⟩).1 + b_L < (T.verts ⟨k, by omega⟩).2
    · obtain ⟨e', heR', hgt'⟩ := ih (by omega) hprev.1 hprev.2
      have hvk_lt : (T.verts ⟨k, by omega⟩).1 < (T.verts ⟨k + 1, hk⟩).1 :=
        T.strictMono_x (by change k < k + 1; omega)
      exact ⟨e', heR'.trans hvk_lt.le, fun x hx => hgt' x (hvk_lt.le.trans hx)⟩
    · refine ⟨e, by rw [heR], fun x hx => ?_⟩
      have hdx : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hR_val : T.edgeLine e (T.rightVert e).1 = (T.verts ⟨k + 1, hk⟩).2 := by
        rw [T.edgeLine_right, heR]
      have hslope : m_L < T.edgeSlope e := by
        by_cases hpk : p.1 < (T.verts ⟨k, by omega⟩).1
        · have hge : (T.verts ⟨k, by omega⟩).2 ≤ m_L * (T.verts ⟨k, by omega⟩).1 + b_L :=
            not_lt.mp (fun h => hprev ⟨hpk, h⟩)
          rw [T.edgeSlope_eq, heL, heR, lt_div_iff₀ (heL ▸ heR ▸ hdx)]
          linarith
        · have hkp : (T.leftVert e).1 ≤ p.1 := heL.symm ▸ not_lt.mp hpk
          have hp_eq : p.2 = T.edgeLine e p.1 := by
            rw [((T.mem_graph_iff p).mp hp).2.2,
              T.eval_eq_edgeLine hkp (heR.symm ▸ hp_lt.le)]
          rw [T.edgeLine_eq] at hp_eq
          have hR_eq : (T.verts ⟨k + 1, hk⟩).2 =
              (T.leftVert e).2 + T.edgeSlope e * ((T.verts ⟨k + 1, hk⟩).1 - (T.leftVert e).1) := by
            rw [← T.edgeLine_eq, ← heR, T.edgeLine_right, heR]
          have hsub : (T.verts ⟨k + 1, hk⟩).2 - p.2 =
              T.edgeSlope e * ((T.verts ⟨k + 1, hk⟩).1 - p.1) := by
            linarith
          nlinarith [sub_pos.mpr hp_lt]
      have hlin : T.edgeLine e x - (m_L * x + b_L) =
          ((T.verts ⟨k + 1, hk⟩).2 - (m_L * (T.verts ⟨k + 1, hk⟩).1 + b_L)) +
          (T.edgeSlope e - m_L) * (x - (T.verts ⟨k + 1, hk⟩).1) := by
        rw [T.edgeLine_eq, ← hR_val, T.edgeLine_eq, heR]
        ring
      nlinarith

/-- Symmetric helper for leftward visibility: if `v_j.1 < p.1`, `L(p.1) = p.2`, and
`L(v_j.1) < v_j.2`, then some edge `e` with `v_j.1 ≤ (T.leftVert e).1` has
`L(x) < T.edgeLine e x` for every `x ≤ v_j.1`. -/
private lemma exists_edge_above_line_left {p : ℝ × ℝ} {j : Fin T.n} {m_L b_L : ℝ}
    (hp : p ∈ T.graph) (hjp : (T.verts j).1 < p.1)
    (hLp : m_L * p.1 + b_L = p.2) (hLj : m_L * (T.verts j).1 + b_L < (T.verts j).2) :
    ∃ e : Fin T.numEdges, (T.verts j).1 ≤ (T.leftVert e).1 ∧
      ∀ x, x ≤ (T.verts j).1 → m_L * x + b_L < T.edgeLine e x := by
  suffices ∀ (d : ℕ) (k : ℕ) (hk : k < T.n), T.n - 1 - k = d →
      (T.verts ⟨k, hk⟩).1 < p.1 →
      m_L * (T.verts ⟨k, hk⟩).1 + b_L < (T.verts ⟨k, hk⟩).2 →
      ∃ e : Fin T.numEdges, (T.verts ⟨k, hk⟩).1 ≤ (T.leftVert e).1 ∧
        ∀ x, x ≤ (T.verts ⟨k, hk⟩).1 → m_L * x + b_L < T.edgeLine e x from
    this (T.n - 1 - j.val) j.val j.isLt rfl hjp hLj
  intro d
  induction d with
  | zero =>
    intro k hk hd hkp _
    have hk_eq : k = T.n - 1 := by omega
    have hp' := (T.mem_graph_iff p).mp hp
    have hmax : T.xMax = (T.verts ⟨k, hk⟩).1 := by
      rw [T.xMax_eq, T.lastVert_eq]; congr 2; exact Fin.ext hk_eq.symm
    linarith [hp'.2.1]
  | succ d ih =>
    intro k hk hd hkp hL_lt
    have hk1 : k + 1 < T.n := by omega
    set e : Fin T.numEdges := ⟨k, by change k < T.n - 1; omega⟩
    have heL : T.leftVert e = T.verts ⟨k, hk⟩ := by rw [T.leftVert_eq]; rfl
    have heR : T.rightVert e = T.verts ⟨k + 1, hk1⟩ := by rw [T.rightVert_eq]; congr 1
    by_cases hnext : (T.verts ⟨k + 1, hk1⟩).1 < p.1 ∧
        m_L * (T.verts ⟨k + 1, hk1⟩).1 + b_L < (T.verts ⟨k + 1, hk1⟩).2
    · obtain ⟨e', heL', hgt'⟩ := ih (k + 1) hk1 (by omega) hnext.1 hnext.2
      have hvk_lt : (T.verts ⟨k, hk⟩).1 < (T.verts ⟨k + 1, hk1⟩).1 :=
        T.strictMono_x (by change k < k + 1; omega)
      exact ⟨e', hvk_lt.le.trans heL', fun x hx => hgt' x (hx.trans hvk_lt.le)⟩
    · refine ⟨e, by rw [heL], fun x hx => ?_⟩
      have hdx : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hL_val : T.edgeLine e (T.leftVert e).1 = (T.verts ⟨k, hk⟩).2 := by
        rw [T.edgeLine_left, heL]
      have hslope : T.edgeSlope e < m_L := by
        by_cases hpk : (T.verts ⟨k + 1, hk1⟩).1 < p.1
        · have hge : (T.verts ⟨k + 1, hk1⟩).2 ≤ m_L * (T.verts ⟨k + 1, hk1⟩).1 + b_L :=
            not_lt.mp (fun h => hnext ⟨hpk, h⟩)
          rw [T.edgeSlope_eq, heL, heR, div_lt_iff₀ (heL ▸ heR ▸ hdx)]
          linarith
        · have hpk' : p.1 ≤ (T.rightVert e).1 := heR.symm ▸ not_lt.mp hpk
          have hp_eq : p.2 = T.edgeLine e p.1 := by
            rw [((T.mem_graph_iff p).mp hp).2.2,
              T.eval_eq_edgeLine (heL.symm ▸ hkp.le) hpk']
          rw [T.edgeLine_eq, heL] at hp_eq
          nlinarith [sub_pos.mpr hkp]
      have hlin : T.edgeLine e x - (m_L * x + b_L) =
          ((T.verts ⟨k, hk⟩).2 - (m_L * (T.verts ⟨k, hk⟩).1 + b_L)) +
          (T.edgeSlope e - m_L) * (x - (T.verts ⟨k, hk⟩).1) := by
        rw [T.edgeLine_eq, heL]
        ring
      nlinarith

/-- A single guard `(x, h)` at altitude `h ≥ T.maxY` covers `T` if and only if `(x, h)` belongs to
the upper half-plane $e^+$ of every edge $e$ of $T$. -/
theorem covers_singleton_iff_mem_all_edgeUpperHalfPlane {h x : ℝ} (hh : T.maxY ≤ h) :
    T.Covers {(x, h)} ↔ ∀ e : Fin T.numEdges, (x, h) ∈ T.edgeUpperHalfPlane e := by
  constructor
  · intro hcov e
    have hL : T.Visible (x, h) (T.leftVert e) := by
      obtain ⟨u, hu, huv⟩ := (T.covers_iff _).mp hcov (T.leftVert e) (T.leftVert_mem_graph e)
      rwa [Finset.mem_singleton.mp hu] at huv
    have hR : T.Visible (x, h) (T.rightVert e) := by
      obtain ⟨u, hu, huv⟩ := (T.covers_iff _).mp hcov (T.rightVert e) (T.rightVert_mem_graph e)
      rwa [Finset.mem_singleton.mp hu] at huv
    exact T.mem_edgeUpperHalfPlane_of_visible_endpoints hh hL hR
  · intro hall
    rw [T.covers_iff]
    intro p hp
    refine ⟨(x, h), Finset.mem_singleton_self _, ?_⟩
    rcases lt_trichotomy p.1 x with hpx | hpx | hxp
    · rw [T.visible_altitude_iff_right hh hp hpx]
      intro j hjp hjx
      by_contra hlt
      push Not at hlt
      set m_L := (h - p.2) / (x - p.1)
      set b_L := p.2 - m_L * p.1
      have hdx : 0 < x - p.1 := sub_pos.mpr hpx
      have hLp : m_L * p.1 + b_L = p.2 := by dsimp only [b_L]; ring
      have hLx : m_L * x + b_L = h := by dsimp only [m_L, b_L]; field_simp [hdx.ne']; ring
      have hLj : m_L * (T.verts j).1 + b_L < (T.verts j).2 := by
        have h1 : m_L * ((T.verts j).1 - p.1) < (T.verts j).2 - p.2 := by
          dsimp only [m_L]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hdx]
          linarith
        dsimp only [b_L]
        linarith
      obtain ⟨e, _, hgt⟩ := T.exists_edge_above_line_right hp hjp hLp hLj
      have he_le : T.edgeLine e x ≤ h := (T.mem_edgeUpperHalfPlane_iff e (x, h)).mp (hall e)
      linarith [hgt x hjx]
    · rw [← hpx]
      exact T.visible_vertical_of_maxY hh hp
    · rw [T.visible_altitude_iff_left hh hp hxp]
      intro j hxj hjp
      by_contra hlt
      push Not at hlt
      set m_L := (p.2 - h) / (p.1 - x)
      set b_L := p.2 - m_L * p.1
      have hdx : 0 < p.1 - x := sub_pos.mpr hxp
      have hLp : m_L * p.1 + b_L = p.2 := by dsimp only [b_L]; ring
      have hLx : m_L * x + b_L = h := by dsimp only [m_L, b_L]; field_simp [hdx.ne']; ring
      have hLj : m_L * (T.verts j).1 + b_L < (T.verts j).2 := by
        have h1 : m_L * ((T.verts j).1 - p.1) < (T.verts j).2 - p.2 := by
          dsimp only [m_L]
          have h2 : (p.2 - h) * (p.1 - (T.verts j).1) / (p.1 - x) > p.2 - (T.verts j).2 := by
            rw [gt_iff_lt, lt_div_iff₀ hdx]; linarith
          have heq : (p.2 - h) / (p.1 - x) * ((T.verts j).1 - p.1) =
              -((p.2 - h) * (p.1 - (T.verts j).1) / (p.1 - x)) := by ring
          linarith
        dsimp only [b_L]
        linarith
      obtain ⟨e, _, hgt⟩ := T.exists_edge_above_line_left hp hjp hLp hLj
      have he_le : T.edgeLine e x ≤ h := (T.mem_edgeUpperHalfPlane_iff e (x, h)).mp (hall e)
      linarith [hgt x hxj]

/-! ### Monotonicity, existence, and closedness of `ATCFeasible` and `optAltitude` -/

/-- `ATCFeasible k` is monotone in altitude $h$ (from **Lemma 1**). -/
theorem atcFeasible_mono {k : ℕ} {h₁ h₂ : ℝ} (hfeas : T.ATCFeasible k h₁) (hle : h₁ ≤ h₂) :
    T.ATCFeasible k h₂ := by
  obtain ⟨hh₁, G, hcard, hline, hcov⟩ := (T.atcFeasible_iff k h₁).mp hfeas
  rw [T.atcFeasible_iff]
  set G' := G.image (fun u => (u.1, h₂))
  refine ⟨hh₁.trans hle, G', Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
    exact (mem_altitudeLine_iff h₂ _).mpr rfl
  · rw [T.covers_iff]
    intro p hp
    obtain ⟨u, hu, huv⟩ := (T.covers_iff G).mp hcov p hp
    have hu2 : u.2 = h₁ := (mem_altitudeLine_iff h₁ u).mp (hline u hu)
    have hadd := T.visible_of_add_y_nonneg (sub_nonneg.mpr hle) huv
    have heq : (u.1, u.2 + (h₂ - h₁)) = (u.1, h₂) := by rw [hu2]; ring_nf
    exact ⟨(u.1, h₂), Finset.mem_image.mpr ⟨u, hu, rfl⟩, heq ▸ hadd⟩

/-- For every `k ≥ 1`, there exists a finite altitude $h \ge y(T)$ where `T.ATCFeasible k h`. -/
theorem exists_atcFeasible {k : ℕ} (hk : 1 ≤ k) : ∃ h : ℝ, T.ATCFeasible k h := by
  set S : Finset (Fin T.numEdges) := Finset.univ
  have hS : S.Nonempty := ⟨⟨0, T.numEdges_pos⟩, Finset.mem_univ _⟩
  set M := S.sup' hS (fun e => T.edgeLine e T.xMin)
  set h := max T.maxY M
  have hh : T.maxY ≤ h := le_max_left _ _
  have hcov : T.Covers {(T.xMin, h)} := by
    rw [T.covers_singleton_iff_mem_all_edgeUpperHalfPlane hh]
    intro e
    rw [T.mem_edgeUpperHalfPlane_iff]
    exact (Finset.le_sup' (fun e => T.edgeLine e T.xMin) (Finset.mem_univ e)).trans
      (le_max_right _ _)
  refine ⟨h, (T.atcFeasible_iff k h).mpr ⟨hh, {(T.xMin, h)}, by simpa using hk, ?_, hcov⟩⟩
  intro u hu
  rcases Finset.mem_singleton.mp hu with rfl
  exact (mem_altitudeLine_iff h _).mpr rfl

/-- Exact infimum feasible altitude $h^* = \inf \{ h \mid \text{ATCFeasible}\, k\, h \}$ for the
$k$-guard Altitude Terrain Cover problem. -/
noncomputable def optAltitude (k : ℕ) : ℝ :=
  sInf {h : ℝ | T.ATCFeasible k h}

/-- `T.optAltitude k ≥ T.maxY` for all `k ≥ 1`. -/
theorem maxY_le_optAltitude {k : ℕ} (hk : 1 ≤ k) : T.maxY ≤ T.optAltitude k := by
  unfold optAltitude
  exact le_csInf (T.exists_atcFeasible hk) (fun _ h => ((T.atcFeasible_iff k _).mp h).1)

/-- `T.optAltitude k ≤ h` whenever `T.ATCFeasible k h`. -/
theorem optAltitude_le_of_feasible {k : ℕ} {h : ℝ} (hfeas : T.ATCFeasible k h) :
    T.optAltitude k ≤ h := by
  unfold optAltitude
  exact csInf_le ⟨T.maxY, fun _ hm => ((T.atcFeasible_iff k _).mp hm).1⟩ hfeas

/-- Visibility is sequentially closed in guard coordinates `(x, h)` on `{h ≥ T.maxY}`. -/
private lemma visible_of_tendsto {x h : ℝ} {xs hs : ℕ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ T.graph) (hhs : ∀ m, T.maxY ≤ hs m)
    (hx : Tendsto xs atTop (𝓝 x)) (hh : Tendsto hs atTop (𝓝 h))
    (hvis : ∀ m, T.Visible (xs m, hs m) p) :
    T.Visible (x, h) p := by
  have hh_ge : T.maxY ≤ h := ge_of_tendsto hh (Eventually.of_forall hhs)
  rcases lt_trichotomy p.1 x with hpx | hpx | hxp
  · rw [T.visible_altitude_iff_right hh_ge hp hpx]
    intro j hjp hjx
    rcases hjx.eq_or_lt with heq | hlt
    · have hjh : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh_ge
      rw [heq]
      nlinarith [sub_pos.mpr hpx]
    · have hev1 : ∀ᶠ m in atTop, p.1 < xs m := hx.eventually (Ioi_mem_nhds hpx)
      have hev2 : ∀ᶠ m in atTop, (T.verts j).1 < xs m := hx.eventually (Ioi_mem_nhds hlt)
      have hle_ev : ∀ᶠ m in atTop,
          ((T.verts j).2 - p.2) * (xs m - p.1) ≤ (hs m - p.2) * ((T.verts j).1 - p.1) := by
        filter_upwards [hev1, hev2] with m hm1 hm2
        exact (T.visible_altitude_iff_right (hhs m) hp hm1).mp (hvis m) j hjp hm2.le
      have ht1 : Tendsto (fun m => ((T.verts j).2 - p.2) * (xs m - p.1)) atTop
          (𝓝 (((T.verts j).2 - p.2) * (x - p.1))) :=
        (hx.sub tendsto_const_nhds).const_mul _
      have ht2 : Tendsto (fun m => (hs m - p.2) * ((T.verts j).1 - p.1)) atTop
          (𝓝 ((h - p.2) * ((T.verts j).1 - p.1))) :=
        (hh.sub tendsto_const_nhds).mul_const _
      exact le_of_tendsto_of_tendsto ht1 ht2 hle_ev
  · rw [← hpx]
    exact T.visible_vertical_of_maxY hh_ge hp
  · rw [T.visible_altitude_iff_left hh_ge hp hxp]
    intro j hxj hjp
    rcases hxj.eq_or_lt with heq | hlt
    · have hjh : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh_ge
      rw [← heq]
      nlinarith [sub_pos.mpr hxp]
    · have hev1 : ∀ᶠ m in atTop, xs m < p.1 := hx.eventually (Iio_mem_nhds hxp)
      have hev2 : ∀ᶠ m in atTop, xs m < (T.verts j).1 := hx.eventually (Iio_mem_nhds hlt)
      have hle_ev : ∀ᶠ m in atTop,
          ((T.verts j).2 - p.2) * (p.1 - xs m) ≤ (hs m - p.2) * (p.1 - (T.verts j).1) := by
        filter_upwards [hev1, hev2] with m hm1 hm2
        exact (T.visible_altitude_iff_left (hhs m) hp hm1).mp (hvis m) j hm2.le hjp
      have ht1 : Tendsto (fun m => ((T.verts j).2 - p.2) * (p.1 - xs m)) atTop
          (𝓝 (((T.verts j).2 - p.2) * (p.1 - x))) :=
        (tendsto_const_nhds.sub hx).const_mul _
      have ht2 : Tendsto (fun m => (hs m - p.2) * (p.1 - (T.verts j).1)) atTop
          (𝓝 ((h - p.2) * (p.1 - (T.verts j).1))) :=
        (hh.sub tendsto_const_nhds).mul_const _
      exact le_of_tendsto_of_tendsto ht1 ht2 hle_ev

/-- Clamping any guard `x` on $L(h)$ into `[T.xMin, T.xMax]` preserves visibility of every point on
`T.graph`. -/
theorem visible_clamp_x {h x : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ} (hvis : T.Visible (x, h) p) :
    T.Visible (max T.xMin (min T.xMax x), h) p := by
  have hp' := (T.mem_graph_iff p).mp hvis.mem_graph
  rcases lt_or_ge x T.xMin with hlt | hge
  · have hclamp : max T.xMin (min T.xMax x) = T.xMin := by
      rw [min_eq_right (hlt.le.trans T.xMin_lt_xMax.le), max_eq_left hlt.le]
    rw [hclamp]
    exact T.visible_of_le_le_x hh hlt.le hp'.1 hvis
  · rcases le_or_gt x T.xMax with hle | hgt
    · have hclamp : max T.xMin (min T.xMax x) = x := by
        rw [min_eq_right hle, max_eq_right hge]
      rwa [hclamp]
    · have hclamp : max T.xMin (min T.xMax x) = T.xMax := by
        rw [min_eq_left hgt.le, max_eq_right T.xMin_lt_xMax.le]
      rw [hclamp]
      exact T.visible_of_x_le_le hh hp'.2.1 hgt.le hvis

/-- The infimum feasible altitude `T.optAltitude k` is attained for every `k ≥ 1`. -/
theorem optAltitude_feasible {k : ℕ} (hk : 1 ≤ k) : T.ATCFeasible k (T.optAltitude k) := by
  set hStar := T.optAltitude k
  have hhStar : T.maxY ≤ hStar := T.maxY_le_optAltitude hk
  -- For each `m : ℕ`, pick a feasible altitude `h_m ≤ h* + 1 / (m + 1)` and clamp its `≤ k` guards
  have hfeas_m : ∀ m : ℕ, ∃ g : Fin k → ℝ,
      (∀ i, g i ∈ Set.Icc T.xMin T.xMax) ∧
      T.Covers (Finset.univ.image (fun i => (g i, hStar + 1 / ((m : ℝ) + 1)))) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hlt : hStar < hStar + 1 / ((m : ℝ) + 1) := by linarith
    have hex : ∃ h', T.ATCFeasible k h' ∧ h' < hStar + 1 / ((m : ℝ) + 1) := by
      by_contra hall
      push Not at hall
      have hle : hStar + 1 / ((m : ℝ) + 1) ≤ hStar :=
        le_csInf (T.exists_atcFeasible hk) (fun h' hh' => hall h' hh')
      linarith
    obtain ⟨h', hfeas', hh'lt⟩ := hex
    have hm_feas := T.atcFeasible_mono hfeas' hh'lt.le
    set hm := hStar + 1 / ((m : ℝ) + 1)
    have hhm : T.maxY ≤ hm := hhStar.trans hlt.le
    obtain ⟨_, G, hGcard, hGline, hGcov⟩ := (T.atcFeasible_iff k hm).mp hm_feas
    have hGne : G.Nonempty := by
      obtain ⟨u, hu, _⟩ := (T.covers_iff G).mp hGcov
        (T.verts ⟨0, by have := T.hn; omega⟩) (T.vert_mem_graph _)
      exact ⟨u, hu⟩
    let l := G.toList
    have hl_ne : l ≠ [] := fun h0 => by
      obtain ⟨u, hu⟩ := hGne
      have hu_l : u ∈ l := Finset.mem_toList.mpr hu
      rw [h0] at hu_l
      cases hu_l
    have hl_len : l.length ≤ k := by rw [Finset.length_toList]; exact hGcard
    set dflt := max T.xMin (min T.xMax (l.head hl_ne).1)
    let g : Fin k → ℝ := fun i =>
      if hi : i.val < l.length then max T.xMin (min T.xMax (l[i.val]'hi).1) else dflt
    refine ⟨g, fun i => ?_, ?_⟩
    · have hclamp_mem : ∀ x : ℝ, max T.xMin (min T.xMax x) ∈ Set.Icc T.xMin T.xMax := fun x =>
        ⟨le_max_left _ _, max_le T.xMin_lt_xMax.le (min_le_left _ _)⟩
      dsimp only [g]
      split_ifs
      · exact hclamp_mem _
      · exact hclamp_mem _
    · rw [T.covers_iff]
      intro p hp
      obtain ⟨u, hu, huv⟩ := (T.covers_iff G).mp hGcov p hp
      have hu_l : u ∈ l := Finset.mem_toList.mpr hu
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu_l
      have hidx_k : idx < k := lt_of_lt_of_le hidx hl_len
      have hu2 : (l[idx]'hidx).2 = hm := (mem_altitudeLine_iff hm _).mp (hGline _ hu)
      have huv' : T.Visible ((l[idx]'hidx).1, hm) p := by
        have : ((l[idx]'hidx).1, hm) = l[idx]'hidx := Prod.ext rfl hu2.symm
        rwa [this]
      refine ⟨(g ⟨idx, hidx_k⟩, hm), Finset.mem_image.mpr ⟨⟨idx, hidx_k⟩, Finset.mem_univ _, rfl⟩,
        ?_⟩
      dsimp only [g]
      simp only [hidx, ↓reduceDIte]
      exact T.visible_clamp_x hhm huv'
  choose gseq hg_mem hg_cov using hfeas_m
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin k => Set.Icc T.xMin T.xMax)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨gStar, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (x := gseq) (fun m i _ => hg_mem m i)
  have hhm_tend : Tendsto (fun m => hStar + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 hStar) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.add h2
  refine (T.atcFeasible_iff k hStar).mpr ⟨hhStar, Finset.univ.image (fun i => (gStar i, hStar)),
    by simpa using Finset.card_image_le (f := fun i : Fin k => (gStar i, hStar)) (s := Finset.univ),
    ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact (mem_altitudeLine_iff hStar _).mpr rfl
  · rw [T.covers_iff]
    intro p hp
    have hpick : ∀ m : ℕ, ∃ i : Fin k,
        T.Visible (gseq (φ m) i, hStar + 1 / ((φ m : ℝ) + 1)) p := by
      intro m
      obtain ⟨u, hu, huv⟩ := (T.covers_iff _).mp (hg_cov (φ m)) p hp
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact ⟨i, huv⟩
    choose iseq hiseq using hpick
    obtain ⟨i0, hi0_inf⟩ := Finite.exists_infinite_fiber iseq
    have hi0_set : (iseq ⁻¹' {i0}).Infinite := Set.infinite_coe_iff.mp hi0_inf
    have hex_sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, iseq (ψ m) = i0 :=
      ⟨Nat.nth (fun n => iseq n = i0), Nat.nth_strictMono hi0_set,
        fun m => Nat.nth_mem_of_infinite hi0_set m⟩
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hex_sub
    have hgx_tend : Tendsto (fun m => gseq (φ (ψ m)) i0) atTop (𝓝 (gStar i0)) :=
      ((tendsto_pi_nhds.mp hφ_tend) i0).comp hψ_mono.tendsto_atTop
    have hgh_tend : Tendsto (fun m => hStar + 1 / ((φ (ψ m) : ℝ) + 1)) atTop (𝓝 hStar) :=
      hhm_tend.comp hψ_mono.tendsto_atTop
    have hvis0 : T.Visible (gStar i0, hStar) p :=
      T.visible_of_tendsto hp
        (fun m => by
          have hpos : (0 : ℝ) < 1 / ((φ (ψ m) : ℝ) + 1) := by positivity
          linarith)
        hgx_tend hgh_tend (fun m => by simpa [hψ_eq m] using hiseq (ψ m))
    exact ⟨(gStar i0, hStar), Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩, hvis0⟩

/-- Exact threshold characterization: `T.ATCFeasible k h ↔ T.optAltitude k ≤ h` for `k ≥ 1`. -/
theorem atcFeasible_iff_optAltitude_le {k : ℕ} (hk : 1 ≤ k) (h : ℝ) :
    T.ATCFeasible k h ↔ T.optAltitude k ≤ h :=
  ⟨T.optAltitude_le_of_feasible, fun hle => T.atcFeasible_mono (T.optAltitude_feasible hk) hle⟩

/-- Once `h = T.optAltitude k`, the guard list returned by `minGuardsAtAltitudeM h` forms an
exact optimal ATC solution `T.IsOptimalATC k h G`. -/
theorem isOptimalATC_of_eq_optAltitude {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (heq : h = T.optAltitude k) :
    let gs := ⟪T.minGuardsAtAltitudeM h⟫
    let G := (gs.map (fun x => (x, h))).toFinset
    T.IsOptimalATC k h G := by
  have hh : T.maxY ≤ h := heq ▸ T.maxY_le_optAltitude hk
  have hfeas : T.ATCFeasible k h := heq ▸ T.optAltitude_feasible hk
  have hlen : ⟪T.minGuardsAtAltitudeM h⟫.length ≤ k :=
    (T.atcFeasible_iff_minGuards_le hh).mp hfeas
  obtain ⟨_, hcov, hcard, _⟩ := T.minGuardsAtAltitudeM_spec hh
  rw [T.isOptimalATC_iff]
  refine ⟨hh, hcard.symm ▸ hlen, ?_, hcov, fun h' hh' => heq ▸ T.optAltitude_le_of_feasible hh'⟩
  intro u hu
  simp only [List.mem_toFinset, List.mem_map] at hu
  obtain ⟨x, _, rfl⟩ := hu
  exact (mem_altitudeLine_iff h _).mpr rfl

/-! ### Two-guard feasibility characterization via `(f(h), h)` and `(g(h), h)` -/

/-- If `T.fFunc h = ⊤` (at `h ≥ T.maxY`), then `(T.xMax, h)` covers `T`, so `T.ATCFeasible 1 h`. -/
theorem atcFeasible_one_of_fFunc_eq_top {h : ℝ} (hh : T.maxY ≤ h) (htop : T.fFunc h = ⊤) :
    T.ATCFeasible 1 h := by
  rw [T.atcFeasible_iff]
  refine ⟨hh, {(T.xMax, h)}, by simp, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_singleton.mp hu with rfl
    exact (mem_altitudeLine_iff h _).mpr rfl
  · rw [T.covers_iff]
    intro p hp
    refine ⟨(T.xMax, h), Finset.mem_singleton_self _, ?_⟩
    exact T.visible_of_le_fFunc hh (by rw [htop]; exact le_top) hp ((T.mem_graph_iff p).mp hp).2.1

/-- If `T.gFunc h = ⊥` (at `h ≥ T.maxY`), then `(T.xMin, h)` covers `T`, so `T.ATCFeasible 1 h`. -/
theorem atcFeasible_one_of_gFunc_eq_bot {h : ℝ} (hh : T.maxY ≤ h) (hbot : T.gFunc h = ⊥) :
    T.ATCFeasible 1 h := by
  rw [T.atcFeasible_iff]
  refine ⟨hh, {(T.xMin, h)}, by simp, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_singleton.mp hu with rfl
    exact (mem_altitudeLine_iff h _).mpr rfl
  · rw [T.covers_iff]
    intro p hp
    refine ⟨(T.xMin, h), Finset.mem_singleton_self _, ?_⟩
    exact T.visible_of_gFunc_le hh (by rw [hbot]; exact bot_le) hp ((T.mem_graph_iff p).mp hp).1

/-- Monotonicity of `ATCFeasible` in the number of guards `k`. -/
theorem atcFeasible_mono_k {k₁ k₂ : ℕ} {h : ℝ} (hfeas : T.ATCFeasible k₁ h) (hle : k₁ ≤ k₂) :
    T.ATCFeasible k₂ h := by
  obtain ⟨hh, G, hcard, hline, hcov⟩ := (T.atcFeasible_iff k₁ h).mp hfeas
  exact (T.atcFeasible_iff k₂ h).mpr ⟨hh, G, hcard.trans hle, hline, hcov⟩

/-- If `T.fFunc h = some fx` and `T.gFunc h = some gx` with `gx ≤ fx` (at `h ≥ T.maxY`), then
`(fx, h)` alone covers `T`, so `T.ATCFeasible 1 h`. -/
theorem atcFeasible_one_of_gFunc_le_fFunc {h fx gx : ℝ} (hh : T.maxY ≤ h)
    (hf : T.fFunc h = (fx : WithTop ℝ)) (hg : T.gFunc h = (gx : WithBot ℝ)) (hle : gx ≤ fx) :
    T.ATCFeasible 1 h := by
  rw [T.atcFeasible_iff]
  refine ⟨hh, {(fx, h)}, by simp, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_singleton.mp hu with rfl
    exact (mem_altitudeLine_iff h _).mpr rfl
  · rw [T.covers_iff]
    intro p hp
    refine ⟨(fx, h), Finset.mem_singleton_self _, ?_⟩
    rcases le_or_gt p.1 fx with hpf | hfp
    · exact T.visible_of_le_fFunc hh (by rw [hf]) hp hpf
    · exact T.visible_of_gFunc_le hh (by rw [hg]; exact WithBot.coe_le_coe.mpr hle) hp hfp.le

/-- Exact characterization of 2-guard feasibility at altitude `h ≥ T.maxY` when `f(h)` and `g(h)`
are finite: `T.ATCFeasible 2 h ↔ T.Covers {(fx, h), (gx, h)}` (from **Lemmas 2, 3, 5**). -/
theorem atcFeasible_two_iff_covers_fg {h fx gx : ℝ} (hh : T.maxY ≤ h)
    (hf : T.fFunc h = (fx : WithTop ℝ)) (hg : T.gFunc h = (gx : WithBot ℝ)) :
    T.ATCFeasible 2 h ↔ T.Covers {(fx, h), (gx, h)} := by
  constructor
  · intro hfeas
    obtain ⟨_, G, hcard, hline, hcov⟩ := (T.atcFeasible_iff 2 h).mp hfeas
    by_cases h1 : G.card ≤ 1
    · have hne : G.Nonempty := by
        obtain ⟨u, hu, _⟩ := (T.covers_iff G).mp hcov
          (T.verts ⟨0, by have := T.hn; omega⟩) (T.vert_mem_graph _)
        exact ⟨u, hu⟩
      have hcard1 : G.card = 1 := le_antisymm h1 (Finset.one_le_card.mpr hne)
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hu2 : u.2 = h := (mem_altitudeLine_iff h u).mp (hline u (Finset.mem_singleton_self u))
      have hu_eq : u = (u.1, h) := Prod.ext rfl hu2
      have hle_f : (u.1 : WithTop ℝ) ≤ T.fFunc h := by
        rw [T.fFunc_eq_inf_verts, Finset.le_inf_iff]
        intro i _
        obtain ⟨v, hv, hvis⟩ := (T.covers_iff _).mp hcov (T.verts i) (T.vert_mem_graph i)
        rw [Finset.mem_singleton.mp hv, hu_eq] at hvis
        exact ((T.visible_iff_mem_gPoint_fPoint hh (T.vert_mem_graph i)).mp hvis).2
      have hge_g : T.gFunc h ≤ (u.1 : WithBot ℝ) := by
        rw [T.gFunc_eq_sup_verts, Finset.sup_le_iff]
        intro i _
        obtain ⟨v, hv, hvis⟩ := (T.covers_iff _).mp hcov (T.verts i) (T.vert_mem_graph i)
        rw [Finset.mem_singleton.mp hv, hu_eq] at hvis
        exact ((T.visible_iff_mem_gPoint_fPoint hh (T.vert_mem_graph i)).mp hvis).1
      rw [hf] at hle_f; rw [hg] at hge_g
      have huf : u.1 ≤ fx := WithTop.coe_le_coe.mp hle_f
      have hgu : gx ≤ u.1 := WithBot.coe_le_coe.mp hge_g
      rw [T.covers_iff]
      intro p hp
      refine ⟨(fx, h), Finset.mem_insert_self _ _, ?_⟩
      rcases le_or_gt p.1 fx with hpf | hfp
      · exact T.visible_of_le_fFunc hh (by rw [hf]) hp hpf
      · exact T.visible_of_gFunc_le hh (by rw [hg]; exact WithBot.coe_le_coe.mpr (hgu.trans huf))
          hp hfp.le
    · have hcard2 : G.card = 2 := by omega
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hu2 : u.2 = h := (mem_altitudeLine_iff h u).mp (hline u (Finset.mem_insert_self _ _))
      have hv2 : v.2 = h := (mem_altitudeLine_iff h v).mp
        (hline v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hxne : u.1 ≠ v.1 := fun h1 => huv (Prod.ext h1 (hu2.trans hv2.symm))
      have hpair : ∀ x₁ x₂ : ℝ, x₁ < x₂ → T.Covers {(x₁, h), (x₂, h)} →
          T.Covers {(fx, h), (gx, h)} := by
        intro x₁ x₂ hx12 hcov2
        have ⟨hx1, hx2⟩ := T.two_guards_cover_necessary hh hx12 hcov2
        rw [hf] at hx1; rw [hg] at hx2
        have hsub1 := T.visSet_subset_visSet_fFunc hh (by rw [hf]) (WithTop.coe_le_coe.mp hx1)
        have hsub2 := T.visSet_subset_visSet_gFunc hh (by rw [hg]) (WithBot.coe_le_coe.mp hx2)
        rw [T.covers_iff] at hcov2 ⊢
        intro p hp
        obtain ⟨w, hw, hwp⟩ := hcov2 p hp
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨(fx, h), Finset.mem_insert_self _ _,
            (T.mem_visSet_iff _ _).mp (hsub1 ((T.mem_visSet_iff _ _).mpr hwp))⟩
        · rcases Finset.mem_singleton.mp hw' with rfl
          exact ⟨(gx, h), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            (T.mem_visSet_iff _ _).mp (hsub2 ((T.mem_visSet_iff _ _).mpr hwp))⟩
      have hGu : u = (u.1, h) := Prod.ext rfl hu2
      have hGv : v = (v.1, h) := Prod.ext rfl hv2
      rw [hGu, hGv] at hcov
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · exact hpair u.1 v.1 hlt hcov
      · exact hpair v.1 u.1 hgt (by rwa [Finset.pair_comm])
  · intro hcov
    rw [T.atcFeasible_iff]
    refine ⟨hh, {(fx, h), (gx, h)}, Finset.card_le_two, ?_, hcov⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact (mem_altitudeLine_iff h _).mpr rfl
    · rcases Finset.mem_singleton.mp hu' with rfl
      exact (mem_altitudeLine_iff h _).mpr rfl

/-! ### Reusable $O(\log m)$ binary search and event-refinement engine in `TimeM ℕ` -/

/-- Convert a list to an array in `TimeM ℕ`, charging 1 tick per element. -/
def listToArrayAuxM {α : Type*} : List α → Array α → TimeM ℕ (Array α)
  | [], acc => pure acc
  | x :: xs, acc => do
    ✓
    listToArrayAuxM xs (acc.push x)

private lemma listToArrayAuxM_ret {α : Type*} (xs : List α) (acc : Array α) :
    ⟪listToArrayAuxM xs acc⟫.toList = acc.toList ++ xs := by
  induction xs generalizing acc with
  | nil => simp [listToArrayAuxM]
  | cons x xs ih =>
    simp only [listToArrayAuxM, ret_bind, ih, Array.toList_push, List.append_assoc,
      List.singleton_append]

private lemma listToArrayAuxM_time {α : Type*} (xs : List α) (acc : Array α) :
    (listToArrayAuxM xs acc).time = xs.length := by
  induction xs generalizing acc with
  | nil => simp [listToArrayAuxM]
  | cons x xs ih =>
    simp only [listToArrayAuxM, time_bind, time_tick, ih, List.length_cons]
    omega

/-- Convert a list `xs` into an `Array` with `⟪listToArrayM xs⟫.toList = xs` in `xs.length` ticks.
-/
def listToArrayM {α : Type*} (xs : List α) : TimeM ℕ (Array α) :=
  listToArrayAuxM xs #[]

/-- `listToArrayM xs` preserves the element sequence. -/
theorem listToArrayM_toList {α : Type*} (xs : List α) : ⟪listToArrayM xs⟫.toList = xs := by
  simp [listToArrayM, listToArrayAuxM_ret]

/-- `listToArrayM xs` has size `xs.length`. -/
theorem listToArrayM_size {α : Type*} (xs : List α) : ⟪listToArrayM xs⟫.size = xs.length := by
  rw [← Array.length_toList, listToArrayM_toList]

/-- `listToArrayM xs` takes `xs.length` ticks. -/
theorem listToArrayM_time {α : Type*} (xs : List α) : (listToArrayM xs).time = xs.length :=
  listToArrayAuxM_time xs #[]

/-- Filter a list in `TimeM ℕ` by a decidable predicate, charging 1 tick per element. -/
def listFilterM {α : Type*} (p : α → Bool) : List α → TimeM ℕ (List α)
  | [] => pure []
  | x :: xs => do
    ✓
    let rest ← listFilterM p xs
    pure (if p x then x :: rest else rest)

/-- `listFilterM` matches `List.filter`. -/
theorem listFilterM_ret {α : Type*} (p : α → Bool) (xs : List α) :
    ⟪listFilterM p xs⟫ = xs.filter p := by
  induction xs with
  | nil => simp [listFilterM]
  | cons x xs ih =>
    simp only [listFilterM, ret_bind, ret_pure, ih, List.filter_cons]

/-- `listFilterM` takes `xs.length` ticks. -/
theorem listFilterM_time {α : Type*} (p : α → Bool) (xs : List α) :
    (listFilterM p xs).time = xs.length := by
  induction xs with
  | nil => simp [listFilterM]
  | cons x xs ih =>
    simp only [listFilterM, time_bind, time_tick, time_pure, ih, List.length_cons]
    omega

/-- Binary search in `TimeM ℕ` on `[lo, hi)` over an array `a` with oracle `P : ℝ → TimeM ℕ Bool`,
returning the first index `idx ∈ [lo, hi]` where `⟪P (a.getD idx 0)⟫ = true` (matching
`Cslib.Algorithms.Lean.lowerBound`). -/
def binSearchAuxM (a : Array ℝ) (P : ℝ → TimeM ℕ Bool) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then do
    let mid := (lo + hi) / 2
    let b ← P (a.getD mid 0)
    ✓
    if b then
      binSearchAuxM a P lo mid
    else
      binSearchAuxM a P (mid + 1) hi
  else
    pure lo
termination_by hi - lo

/-- `binSearchAuxM` returns `Cslib.Algorithms.Lean.lowerBound (fun i => !⟪P (a.getD i 0)⟫) lo hi`.
-/
theorem binSearchAuxM_ret (a : Array ℝ) (P : ℝ → TimeM ℕ Bool) (lo hi : ℕ) :
    ⟪binSearchAuxM a P lo hi⟫ = lowerBound (fun i => !⟪P (a.getD i 0)⟫) lo hi := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [binSearchAuxM, lowerBound]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, ret_bind]
      cases hb : ⟪P (a.getD ((lo + hi) / 2) 0)⟫ with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl
      | false =>
        simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        exact ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl
    · simp only [hlt, ↓reduceDIte, ret_pure]

/-- Time complexity of `binSearchAuxM`: if every oracle call costs at most `C` ticks, then
`(binSearchAuxM a P lo hi).time ≤ (C + 1) * (Nat.log 2 (hi - lo) + 1)`. -/
theorem binSearchAuxM_time (a : Array ℝ) (P : ℝ → TimeM ℕ Bool) (C : ℕ)
    (hP : ∀ i, i < a.size → (P (a.getD i 0)).time ≤ C) (lo hi : ℕ) (hhi : hi ≤ a.size) :
    (binSearchAuxM a P lo hi).time ≤ (C + 1) * (Nat.log 2 (hi - lo) + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [binSearchAuxM]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, time_bind, time_tick]
      have hmid_lt : (lo + hi) / 2 < a.size := by omega
      have hcall := hP ((lo + hi) / 2) hmid_lt
      have hlog_half : ∀ r : ℕ, 2 ≤ d → r ≤ d / 2 → Nat.log 2 r + 1 ≤ Nat.log 2 d := by
        intro r hd2 hr
        rcases eq_or_ne r 0 with rfl | hr0
        · simp only [Nat.log_zero_right, zero_add]
          exact Nat.log_pos one_lt_two hd2
        · have h1 : Nat.log 2 r ≤ Nat.log 2 (d / 2) := Nat.log_mono_right hr
          have h2 : Nat.log 2 d = Nat.log 2 (d / 2) + 1 :=
            Nat.log_of_one_lt_of_le one_lt_two hd2
          omega
      cases ⟪P (a.getD ((lo + hi) / 2) 0)⟫ with
      | true =>
        simp only [↓reduceIte]
        have hsub := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) rfl
        rcases Nat.eq_or_lt_of_le (show 1 ≤ d by omega) with hd1 | hd2
        · have hzero : (binSearchAuxM a P lo ((lo + hi) / 2)).time = 0 := by
            rw [binSearchAuxM]; simp [show ¬ lo < (lo + hi) / 2 by omega]
          rw [hzero]
          nlinarith
        · have hstep : Nat.log 2 ((lo + hi) / 2 - lo) + 1 ≤ Nat.log 2 d :=
            hlog_half _ (by omega) (by omega)
          have h1 : (C + 1) * (Nat.log 2 ((lo + hi) / 2 - lo) + 1) ≤ (C + 1) * Nat.log 2 d :=
            Nat.mul_le_mul_left (C + 1) hstep
          nlinarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi hhi rfl
        rcases Nat.eq_or_lt_of_le (show 1 ≤ d by omega) with hd1 | hd2
        · have hzero : (binSearchAuxM a P ((lo + hi) / 2 + 1) hi).time = 0 := by
            rw [binSearchAuxM]; simp [show ¬ (lo + hi) / 2 + 1 < hi by omega]
          rw [hzero]
          nlinarith
        · have hstep : Nat.log 2 (hi - ((lo + hi) / 2 + 1)) + 1 ≤ Nat.log 2 d :=
            hlog_half _ (by omega) (by omega)
          have h1 : (C + 1) * (Nat.log 2 (hi - ((lo + hi) / 2 + 1)) + 1) ≤
              (C + 1) * Nat.log 2 d :=
            Nat.mul_le_mul_left (C + 1) hstep
          nlinarith
    · simp only [hlt, ↓reduceDIte, time_pure]
      exact Nat.zero_le _

/-- Reusable $O(m \log m + n \log m)$ event-interval refinement engine:
given `(lo, hi]` bracketing $h^*$ (`T.maxY ≤ lo < T.optAltitude k ≤ hi`) and a list `events` of
candidate critical altitudes, filters `events` to `(lo, hi)`, sorts with `Cslib`'s `mergeSort`,
and binary-searches using `T.checkATCFeasibleM k` (**Lemma 9**) to return a refined bracket
`(lo', hi'] ⊆ (lo, hi]` containing no points of `events` in its open interior `(lo', hi')`. -/
noncomputable def searchSortedEventsM (k : ℕ) (lo : ℝ) (hi : WithTop ℝ) (events : List ℝ) :
    TimeM ℕ (ℝ × WithTop ℝ) := do
  let filtered ← listFilterM (fun e => decide (lo < e ∧ (e : WithTop ℝ) < hi)) events
  let sorted ← mergeSort filtered
  let arr ← listToArrayM sorted
  let idx ← binSearchAuxM arr (fun h => T.checkATCFeasibleM k h) 0 arr.size
  ✓
  let lo' := if idx = 0 then lo else arr.getD (idx - 1) lo
  let hi' : WithTop ℝ := if idx < arr.size then (arr.getD idx 0 : WithTop ℝ) else hi
  pure (lo', hi')

/-- Running time of `searchSortedEventsM`: at most
`m * Nat.clog 2 m + 92 * T.n * (Nat.log 2 m + 1) + 2 * m + 1`, where `m = events.length`. -/
theorem searchSortedEventsM_time (k : ℕ) (lo : ℝ) (hi : WithTop ℝ) (events : List ℝ) :
    (T.searchSortedEventsM k lo hi events).time ≤
      events.length * Nat.clog 2 events.length +
      92 * T.n * (Nat.log 2 events.length + 1) + 2 * events.length + 1 := by
  unfold searchSortedEventsM
  simp only [time_bind, time_tick, time_pure]
  set filt := ⟪listFilterM (fun e => decide (lo < e ∧ (e : WithTop ℝ) < hi)) events⟫
  have hfilt_len : filt.length ≤ events.length := by
    rw [show filt = events.filter _ from listFilterM_ret _ _]
    exact List.length_filter_le _ _
  have h1 := listFilterM_time (fun e => decide (lo < e ∧ (e : WithTop ℝ) < hi)) events
  have h2 : (mergeSort filt).time ≤ filt.length * Nat.clog 2 filt.length := mergeSort_time filt
  have h2' : filt.length * Nat.clog 2 filt.length ≤ events.length * Nat.clog 2 events.length :=
    Nat.mul_le_mul hfilt_len (Nat.clog_mono_right 2 hfilt_len)
  set sorted := ⟪mergeSort filt⟫
  have hsorted_len : sorted.length = filt.length := mergeSort_same_length filt
  have h3 : (listToArrayM sorted).time = sorted.length := listToArrayM_time sorted
  set arr := ⟪listToArrayM sorted⟫
  have harr_sz : arr.size = filt.length := by rw [listToArrayM_size, hsorted_len]
  have h4 := binSearchAuxM_time arr (fun h => T.checkATCFeasibleM k h) (91 * T.n)
    (fun i _ => T.checkATCFeasibleM_time k _) 0 arr.size le_rfl
  rw [Nat.sub_zero, harr_sz] at h4
  have hlog : Nat.log 2 filt.length ≤ Nat.log 2 events.length := Nat.log_mono_right hfilt_len
  have h91 : 91 * T.n + 1 ≤ 92 * T.n := by have := T.hn; omega
  have h4' : (91 * T.n + 1) * (Nat.log 2 filt.length + 1) ≤
      92 * T.n * (Nat.log 2 events.length + 1) :=
    Nat.mul_le_mul h91 (Nat.add_le_add_right hlog 1)
  have h4_eq : (binSearchAuxM arr (fun h => T.checkATCFeasibleM k h) 0 arr.size).time ≤
      92 * T.n * (Nat.log 2 events.length + 1) := by
    have h4'' : (binSearchAuxM arr (fun h => T.checkATCFeasibleM k h) 0 arr.size).time ≤
        (91 * T.n + 1) * (Nat.log 2 filt.length + 1) := by
      simpa [harr_sz] using h4
    exact h4''.trans h4'
  omega

/-- Exact specification of `searchSortedEventsM`: given `1 ≤ k`, `T.maxY ≤ lo`,
`lo < T.optAltitude k`, and `(T.optAltitude k : WithTop ℝ) ≤ hi`, the returned interval
`(lo', hi')` satisfies:
1. `lo ≤ lo'`, `(lo' : WithTop ℝ) < hi'`, and `hi' ≤ hi`;
2. `lo' < T.optAltitude k` and `(T.optAltitude k : WithTop ℝ) ≤ hi'`;
3. no event `e ∈ events` lies in the open interval `(lo', hi')`. -/
theorem searchSortedEventsM_spec {k : ℕ} (hk : 1 ≤ k) {lo : ℝ} {hi : WithTop ℝ}
    (hlo_max : T.maxY ≤ lo) (hlo_lt : lo < T.optAltitude k)
    (hhi_ge : (T.optAltitude k : WithTop ℝ) ≤ hi) (events : List ℝ) :
    let res := ⟪T.searchSortedEventsM k lo hi events⟫
    lo ≤ res.1 ∧ (res.1 : WithTop ℝ) < res.2 ∧ res.2 ≤ hi ∧
    res.1 < T.optAltitude k ∧ (T.optAltitude k : WithTop ℝ) ≤ res.2 ∧
    ∀ e ∈ events, e ≤ res.1 ∨ res.2 ≤ (e : WithTop ℝ) := by
  unfold searchSortedEventsM
  simp only [ret_bind, ret_pure]
  set p : ℝ → Bool := fun e => decide (lo < e ∧ (e : WithTop ℝ) < hi)
  set filt := ⟪listFilterM p events⟫
  have hfilt_eq : filt = events.filter p := listFilterM_ret p events
  set sorted := ⟪mergeSort filt⟫
  have ⟨hsorted_pw, hsorted_perm⟩ := mergeSort_correct filt
  set arr := ⟪listToArrayM sorted⟫
  have harr_list : arr.toList = sorted := listToArrayM_toList sorted
  have harr_sz : arr.size = sorted.length := listToArrayM_size sorted
  have getD_eq : ∀ (i : ℕ) (d : ℝ) (hi' : i < arr.size), arr.getD i d = arr[i]'hi' :=
    fun i d hi' => by simp [Array.getD, hi']
  have hgetD_mem : ∀ i (hi' : i < arr.size), arr.getD i 0 ∈ filt := by
    intro i hi'
    rw [getD_eq i 0 hi']
    have hmem_arr : arr[i]'hi' ∈ arr.toList := Array.getElem_mem_toList hi'
    rw [harr_list] at hmem_arr
    exact hsorted_perm.subset hmem_arr
  have hgetD_bounds : ∀ i, i < arr.size → lo < arr.getD i 0 ∧ (arr.getD i 0 : WithTop ℝ) < hi := by
    intro i hi'
    have hm := hgetD_mem i hi'
    rw [hfilt_eq, List.mem_filter] at hm
    exact of_decide_eq_true hm.2
  have hgetD_mono : ∀ i j, i ≤ j → j < arr.size → arr.getD i 0 ≤ arr.getD j 0 := by
    intro i j hij hj
    have hi_lt : i < arr.size := lt_of_le_of_lt hij hj
    rw [getD_eq i 0 hi_lt, getD_eq j 0 hj]
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hi_s : i < sorted.length := harr_sz ▸ hi_lt
      have hj_s : j < sorted.length := harr_sz ▸ hj
      have hpw := List.pairwise_iff_getElem.mp hsorted_pw i j hi_s hj_s hlt
      have heq_elem : ∀ m (hm : m < arr.size), arr[m]'hm = sorted[m]'(harr_sz ▸ hm) := by
        intro m hm
        rw [← Array.getElem_toList hm]
        congr 1
      rw [heq_elem i hi_lt, heq_elem j hj]
      exact hpw
  set t : ℕ → Bool := fun i => !⟪T.checkATCFeasibleM k (arr.getD i 0)⟫
  have ht_mono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm_lt : m < arr.size := lt_of_le_of_lt hmm' hm'
    have hmax_m : T.maxY ≤ arr.getD m 0 := hlo_max.trans (hgetD_bounds m hm_lt).1.le
    have hmax_m' : T.maxY ≤ arr.getD m' 0 := hlo_max.trans (hgetD_bounds m' hm').1.le
    have hfalse' : ⟪T.checkATCFeasibleM k (arr.getD m' 0)⟫ = false := by
      dsimp only [t] at htm'
      cases h : ⟪T.checkATCFeasibleM k (arr.getD m' 0)⟫ with
      | false => rfl
      | true => rw [h] at htm'; cases htm'
    have hnot' : ¬ T.ATCFeasible k (arr.getD m' 0) := fun hfeas =>
      Bool.false_ne_true (hfalse'.symm.trans ((T.checkATCFeasibleM_spec hmax_m').mpr hfeas))
    have hnot : ¬ T.ATCFeasible k (arr.getD m 0) :=
      fun hfeas => hnot' (T.atcFeasible_mono hfeas (hgetD_mono m m' hmm' hm'))
    have hfalse : ⟪T.checkATCFeasibleM k (arr.getD m 0)⟫ = false :=
      Bool.eq_false_iff.mpr (fun ht => hnot ((T.checkATCFeasibleM_spec hmax_m).mp ht))
    dsimp only [t]
    rw [hfalse]
    rfl
  set idx := ⟪binSearchAuxM arr (fun h => T.checkATCFeasibleM k h) 0 arr.size⟫
  have hidx_eq : idx = lowerBound t 0 arr.size := binSearchAuxM_ret arr _ 0 arr.size
  obtain ⟨_, hidx_le, hlt_true, hge_false⟩ := lowerBound_spec t ht_mono
  rw [← hidx_eq] at hidx_le hlt_true hge_false
  rw [Nat.max_eq_right (Nat.zero_le _)] at hidx_le
  have hidx_not_feas : ∀ i, i < idx → ¬ T.ATCFeasible k (arr.getD i 0) := by
    intro i hi_lt hfeas
    have hi_sz : i < arr.size := lt_of_lt_of_le hi_lt hidx_le
    have hmax_i : T.maxY ≤ arr.getD i 0 := hlo_max.trans (hgetD_bounds i hi_sz).1.le
    have ht_i := hlt_true i (Nat.zero_le _) hi_lt
    have htrue := (T.checkATCFeasibleM_spec hmax_i).mpr hfeas
    dsimp only [t] at ht_i
    rw [htrue] at ht_i
    cases ht_i
  have hidx_feas : ∀ i, idx ≤ i → i < arr.size → T.ATCFeasible k (arr.getD i 0) := by
    intro i hi_ge hi_sz
    have hmax_i : T.maxY ≤ arr.getD i 0 := hlo_max.trans (hgetD_bounds i hi_sz).1.le
    have hf_i := hge_false i hi_ge hi_sz
    have htrue : ⟪T.checkATCFeasibleM k (arr.getD i 0)⟫ = true := by
      dsimp only [t] at hf_i
      cases h : ⟪T.checkATCFeasibleM k (arr.getD i 0)⟫ with
      | true => rfl
      | false => rw [h] at hf_i; cases hf_i
    exact (T.checkATCFeasibleM_spec hmax_i).mp htrue
  set lo' := if idx = 0 then lo else arr.getD (idx - 1) lo
  set hi' : WithTop ℝ := if idx < arr.size then (arr.getD idx 0 : WithTop ℝ) else hi
  have hlo'_ge : lo ≤ lo' := by
    dsimp only [lo']
    split_ifs with h0
    · exact le_rfl
    · have hlt : idx - 1 < arr.size := by omega
      have hsame : arr.getD (idx - 1) lo = arr.getD (idx - 1) 0 := by
        rw [getD_eq (idx - 1) lo hlt, getD_eq (idx - 1) 0 hlt]
      rw [hsame]
      exact (hgetD_bounds (idx - 1) hlt).1.le
  have hlo'_lt_star : lo' < T.optAltitude k := by
    dsimp only [lo']
    split_ifs with h0
    · exact hlo_lt
    · have hlt : idx - 1 < arr.size := by omega
      have hsame : arr.getD (idx - 1) lo = arr.getD (idx - 1) 0 := by
        rw [getD_eq (idx - 1) lo hlt, getD_eq (idx - 1) 0 hlt]
      rw [hsame]
      exact lt_of_not_ge (fun hge =>
        hidx_not_feas (idx - 1) (by omega) ((T.atcFeasible_iff_optAltitude_le hk _).mpr hge))
  have hstar_le_hi' : (T.optAltitude k : WithTop ℝ) ≤ hi' := by
    dsimp only [hi']
    by_cases hlt : idx < arr.size
    · simp only [hlt, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr
        ((T.atcFeasible_iff_optAltitude_le hk _).mp (hidx_feas idx le_rfl hlt))
    · simp only [hlt, ↓reduceIte]
      exact hhi_ge
  have hhi'_le : hi' ≤ hi := by
    dsimp only [hi']
    by_cases hlt : idx < arr.size
    · simp only [hlt, ↓reduceIte]
      exact (hgetD_bounds idx hlt).2.le
    · simp only [hlt, ↓reduceIte]
      exact le_rfl
  refine ⟨hlo'_ge, (WithTop.coe_lt_coe.mpr hlo'_lt_star).trans_le hstar_le_hi',
    hhi'_le, hlo'_lt_star, hstar_le_hi', fun e he => ?_⟩
  rcases le_or_gt e lo with helo | hloe
  · exact Or.inl (helo.trans hlo'_ge)
  · rcases le_or_gt hi (e : WithTop ℝ) with hhie | hehi
    · exact Or.inr (hhi'_le.trans hhie)
    · have he_filt : e ∈ filt := by
        rw [hfilt_eq, List.mem_filter]
        exact ⟨he, decide_eq_true ⟨hloe, hehi⟩⟩
      have he_sorted : e ∈ sorted := hsorted_perm.symm.subset he_filt
      rw [← harr_list] at he_sorted
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he_sorted
      have hj_sz : j < arr.size := by rwa [Array.length_toList] at hj
      have hj_getD : arr.getD j 0 = e := by
        rw [getD_eq j 0 hj_sz]
        simpa using hje
      rcases lt_or_ge j idx with hlt | hge
      · left
        have hne0 : idx ≠ 0 := by omega
        have hlt1 : idx - 1 < arr.size := by omega
        dsimp only [lo']
        simp only [hne0, ↓reduceIte]
        have hsame : arr.getD (idx - 1) lo = arr.getD (idx - 1) 0 := by
          rw [getD_eq (idx - 1) lo hlt1, getD_eq (idx - 1) 0 hlt1]
        rw [hsame, ← hj_getD]
        exact hgetD_mono j (idx - 1) (by omega) hlt1
      · right
        have hidx_lt : idx < arr.size := lt_of_le_of_lt hge hj_sz
        dsimp only [hi']
        simp only [hidx_lt, ↓reduceIte, WithTop.coe_le_coe, ← hj_getD]
        exact hgetD_mono idx j hge hj_sz

end Terrain

end Papers.arxiv_2505_02373
