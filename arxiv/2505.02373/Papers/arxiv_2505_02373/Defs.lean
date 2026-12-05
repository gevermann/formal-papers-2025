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

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Guarding Terrains with Guards on a Line

This module formalizes the foundational geometric definitions of Sections 1 and 2 of
Byeonguk Kang, Hwi Kim, and Hee-Kap Ahn, *"Guarding Terrains with Guards on a Line"*
(`arXiv:2505.02373`), together with Lemma 1 (`lem:guard.monotone`, `main.tex:128-131`) and the
exact algebraic characterization of point-guard visibility on an $x$-monotone polygonal terrain.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain`: an $x$-monotone polygonal chain $T = \langle v_1, \dots,
  v_n \rangle$ in $\mathbb{R}^2$ with $n \ge 2$ and strictly increasing $x$-coordinates.
- `Papers.arxiv_2505_02373.Terrain.eval`: the piecewise-linear height function $T(x)$.
- `Papers.arxiv_2505_02373.Terrain.graph`, `Terrain.upperRegion`, `Terrain.maxY`,
  `Terrain.altitudeLine`: the terrain chain $T$, upper region $\tilde{T}$, maximum vertex
  height $y(T)$, and horizontal altitude line $L(h)$.
- `Papers.arxiv_2505_02373.Terrain.Visible`, `Terrain.visSet`, `Terrain.FullyVisible`,
  `Terrain.Covers`: segment visibility, visibility sets $\mathsf{Vis}(T, u)$, and terrain covering.
- `Papers.arxiv_2505_02373.Terrain.edgeUpperHalfPlane`: closed upper half-plane $e^+$ of an edge.
- `Papers.arxiv_2505_02373.Terrain.ATCFeasible`, `Terrain.IsOptimalATC`: Altitude Terrain Cover.
- `Papers.arxiv_2505_02373.Terrain.BATCPartition`, `Terrain.IsOptimalBATCGuards`,
  `Terrain.IsOptimalBATCAltitude`: Bijective Altitude Terrain Cover (cases (1) and (2)).

## Main results

- `Papers.arxiv_2505_02373.Terrain.visible_of_add_y_pos`: Lemma 1 (`lem:guard.monotone`,
  `main.tex:128-131`), vertical monotonicity of visibility on a terrain.
- `Papers.arxiv_2505_02373.Terrain.visible_iff_verts_below_right` and
  `Terrain.visible_iff_verts_below_left`: exact vertex-based visibility criteria.
- `Papers.arxiv_2505_02373.Terrain.fullyVisible_edge_iff_endpoints`: an edge of $T$ is fully
  visible from a guard on $L(h)$ ($h \ge y(T)$) iff both of its endpoints are visible.
-/

public section

namespace Papers.arxiv_2505_02373

/-- A polygonal terrain $T = \langle v_1, \dots, v_n \rangle$ is an $x$-monotone polygonal chain
in $\mathbb{R}^2$ with $n \ge 2$ vertices and strictly increasing $x$-coordinates
(`main.tex:335-340`). -/
@[ext]
structure Terrain where
  /-- Number of vertices $n \ge 2$ of the terrain. -/
  n : ℕ
  /-- A terrain has at least two vertices (at least one edge). -/
  hn : 2 ≤ n
  /-- Vertex coordinates $v_0, \dots, v_{n-1} \in \mathbb{R}^2$ (0-indexed). -/
  verts : Fin n → ℝ × ℝ
  /-- Strict $x$-monotonicity: $x(v_i) < x(v_j)$ for $i < j$. -/
  strictMono_x : StrictMono (fun i => (verts i).1)

namespace Terrain

variable (T : Terrain)

/-- Number of edges $n - 1 \ge 1$ of the terrain. -/
abbrev numEdges : ℕ := T.n - 1

/-- Formula for `numEdges`. -/
theorem numEdges_eq : T.numEdges = T.n - 1 := by rfl

/-- Every terrain has at least one edge. -/
theorem numEdges_pos : 0 < T.numEdges := by
  change 0 < T.n - 1
  have := T.hn
  omega

/-- Left vertex index of edge `i`. -/
@[expose] def leftIdx (i : Fin T.numEdges) : Fin T.n :=
  ⟨i.val, by
    have h1 : i.val < T.n - 1 := i.isLt
    have h2 := T.hn
    omega⟩

/-- Index value of `leftIdx i` is `i.val`. -/
theorem leftIdx_val (i : Fin T.numEdges) : (T.leftIdx i).val = i.val := by rfl

/-- Right vertex index of edge `i`. -/
@[expose] def rightIdx (i : Fin T.numEdges) : Fin T.n :=
  ⟨i.val + 1, by
    have h1 : i.val < T.n - 1 := i.isLt
    have h2 := T.hn
    omega⟩

/-- Index value of `rightIdx i` is `i.val + 1`. -/
theorem rightIdx_val (i : Fin T.numEdges) : (T.rightIdx i).val = i.val + 1 := by rfl

/-- Left endpoint $v_i$ of edge $i$. -/
def leftVert (i : Fin T.numEdges) : ℝ × ℝ :=
  T.verts (T.leftIdx i)

/-- Right endpoint $v_{i+1}$ of edge $i$. -/
def rightVert (i : Fin T.numEdges) : ℝ × ℝ :=
  T.verts (T.rightIdx i)

/-- First (leftmost) vertex $v_1$ of the terrain. -/
def firstVert : ℝ × ℝ :=
  T.verts ⟨0, by have := T.hn; omega⟩

/-- Last (rightmost) vertex $v_n$ of the terrain. -/
def lastVert : ℝ × ℝ :=
  T.verts ⟨T.n - 1, by have := T.hn; omega⟩

/-- Minimum $x$-coordinate $x(v_1)$ of the terrain. -/
def xMin : ℝ := T.firstVert.1

/-- Maximum $x$-coordinate $x(v_n)$ of the terrain. -/
def xMax : ℝ := T.lastVert.1

/-- Left endpoint equals vertex `leftIdx i`. -/
theorem leftVert_eq (i : Fin T.numEdges) : T.leftVert i = T.verts (T.leftIdx i) := by rfl

/-- Right endpoint equals vertex `rightIdx i`. -/
theorem rightVert_eq (i : Fin T.numEdges) : T.rightVert i = T.verts (T.rightIdx i) := by rfl

/-- First vertex equals vertex `0`. -/
theorem firstVert_eq : T.firstVert = T.verts ⟨0, by have := T.hn; omega⟩ := by rfl

/-- Last vertex equals vertex `n - 1`. -/
theorem lastVert_eq : T.lastVert = T.verts ⟨T.n - 1, by have := T.hn; omega⟩ := by rfl

/-- Minimum `x`-coordinate equals `firstVert.1`. -/
theorem xMin_eq : T.xMin = T.firstVert.1 := by rfl

/-- Maximum `x`-coordinate equals `lastVert.1`. -/
theorem xMax_eq : T.xMax = T.lastVert.1 := by rfl

/-- Strict increase of $x$-coordinates across edge `i`. -/
theorem leftVert_x_lt_rightVert_x (i : Fin T.numEdges) :
    (T.leftVert i).1 < (T.rightVert i).1 := by
  apply T.strictMono_x
  change (T.leftIdx i).val < (T.rightIdx i).val
  simp only [leftIdx, rightIdx]
  omega

/-- Positive horizontal length of edge `i`. -/
theorem edgeDx_pos (i : Fin T.numEdges) :
    0 < (T.rightVert i).1 - (T.leftVert i).1 :=
  sub_pos.mpr (T.leftVert_x_lt_rightVert_x i)

/-- Every vertex $x$-coordinate is at least `xMin`. -/
theorem xMin_le_vert_x (i : Fin T.n) : T.xMin ≤ (T.verts i).1 := by
  have h0 : (⟨0, by have := T.hn; omega⟩ : Fin T.n) ≤ i := by
    simp only [Fin.le_def]
    exact Nat.zero_le _
  exact T.strictMono_x.monotone h0

/-- Every vertex $x$-coordinate is at most `xMax`. -/
theorem vert_x_le_xMax (i : Fin T.n) : (T.verts i).1 ≤ T.xMax := by
  have hlast : i ≤ (⟨T.n - 1, by have := T.hn; omega⟩ : Fin T.n) := by
    simp only [Fin.le_def]
    omega
  exact T.strictMono_x.monotone hlast

/-- Strict inequality `xMin < xMax`. -/
theorem xMin_lt_xMax : T.xMin < T.xMax := by
  apply T.strictMono_x
  simp only [Fin.lt_def]
  have := T.hn
  omega

/-- Algebraic slope $\frac{y(v_{i+1}) - y(v_i)}{x(v_{i+1}) - x(v_i)}$ of edge `i`. -/
noncomputable def edgeSlope (i : Fin T.numEdges) : ℝ :=
  ((T.rightVert i).2 - (T.leftVert i).2) / ((T.rightVert i).1 - (T.leftVert i).1)

/-- The line $\overline{e_i}$ extending edge `i`, evaluated at `x`. -/
noncomputable def edgeLine (i : Fin T.numEdges) (x : ℝ) : ℝ :=
  (T.leftVert i).2 + T.edgeSlope i * (x - (T.leftVert i).1)

@[simp]
theorem edgeLine_left (i : Fin T.numEdges) :
    T.edgeLine i (T.leftVert i).1 = (T.leftVert i).2 := by
  simp [edgeLine]

@[simp]
theorem edgeLine_right (i : Fin T.numEdges) :
    T.edgeLine i (T.rightVert i).1 = (T.rightVert i).2 := by
  unfold edgeLine edgeSlope
  have hdx : (T.rightVert i).1 - (T.leftVert i).1 ≠ 0 := (T.edgeDx_pos i).ne'
  field_simp [hdx]
  ring

/-- The closed line segment $e_i = v_i v_{i+1}$ of edge `i`. -/
def edgeSeg (i : Fin T.numEdges) : Set (ℝ × ℝ) :=
  segment ℝ (T.leftVert i) (T.rightVert i)

/-- The closed upper half-plane $e_i^+$ bounded by $\overline{e_i}$ (`main.tex:331-333`). -/
def edgeUpperHalfPlane (i : Fin T.numEdges) : Set (ℝ × ℝ) :=
  {p | T.edgeLine i p.1 ≤ p.2}

/-- Membership in `edgeUpperHalfPlane`. -/
theorem mem_edgeUpperHalfPlane_iff (i : Fin T.numEdges) (p : ℝ × ℝ) :
    p ∈ T.edgeUpperHalfPlane i ↔ T.edgeLine i p.1 ≤ p.2 :=
  Iff.rfl

/-- Characterization of `edgeSeg` in terms of `edgeLine`. -/
theorem mem_edgeSeg_iff (i : Fin T.numEdges) (p : ℝ × ℝ) :
    p ∈ T.edgeSeg i ↔
      (T.leftVert i).1 ≤ p.1 ∧ p.1 ≤ (T.rightVert i).1 ∧ p.2 = T.edgeLine i p.1 := by
  have hdx := T.edgeDx_pos i
  constructor
  · rintro ⟨a, b, ha, hb, hab, hp⟩
    have hx : p.1 = a * (T.leftVert i).1 + b * (T.rightVert i).1 := by
      have := congrArg Prod.fst hp
      simpa [smul_eq_mul] using this.symm
    have hy : p.2 = a * (T.leftVert i).2 + b * (T.rightVert i).2 := by
      have := congrArg Prod.snd hp
      simpa [smul_eq_mul] using this.symm
    have ha_eq : a = 1 - b := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hx, ha_eq]
      nlinarith
    · rw [hx, ha_eq]
      nlinarith
    · rw [hy, edgeLine, edgeSlope, hx, ha_eq]
      have hne : (T.rightVert i).1 - (T.leftVert i).1 ≠ 0 := hdx.ne'
      field_simp [hne]
      ring
  · rintro ⟨hl, hr, hy⟩
    let b := (p.1 - (T.leftVert i).1) / ((T.rightVert i).1 - (T.leftVert i).1)
    let a := 1 - b
    have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) hdx.le
    have hb1 : b ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hr _)
    have ha0 : 0 ≤ a := sub_nonneg.mpr hb1
    refine ⟨a, b, ha0, hb0, by ring, ?_⟩
    apply Prod.ext
    · change a * (T.leftVert i).1 + b * (T.rightVert i).1 = p.1
      dsimp only [a, b]
      have hne : (T.rightVert i).1 - (T.leftVert i).1 ≠ 0 := hdx.ne'
      field_simp [hne]
      ring
    · change a * (T.leftVert i).2 + b * (T.rightVert i).2 = p.2
      rw [hy, edgeLine, edgeSlope]
      dsimp only [a, b]
      have hne : (T.rightVert i).1 - (T.leftVert i).1 ≠ 0 := hdx.ne'
      field_simp [hne]
      ring

/-- Helper returning the largest edge index `i` with `(T.leftVert i).1 ≤ x` (or `0` if none). -/
noncomputable def edgeIdx (x : ℝ) : Fin T.numEdges :=
  let _ := Classical.decPred fun i : Fin T.numEdges => (T.leftVert i).1 ≤ x
  let S := Finset.univ.filter fun i : Fin T.numEdges => (T.leftVert i).1 ≤ x
  if hS : S.Nonempty then S.max' hS else ⟨0, T.numEdges_pos⟩

/-- For `x ∈ [xMin, xMax]`, `T.edgeIdx x` brackets `x`. -/
theorem edgeIdx_spec {x : ℝ} (hl : T.xMin ≤ x) (hr : x ≤ T.xMax) :
    (T.leftVert (T.edgeIdx x)).1 ≤ x ∧ x ≤ (T.rightVert (T.edgeIdx x)).1 := by
  classical
  unfold edgeIdx
  set S := Finset.univ.filter fun i : Fin T.numEdges => (T.leftVert i).1 ≤ x
  have h0mem : (⟨0, T.numEdges_pos⟩ : Fin T.numEdges) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hl
  have hS : S.Nonempty := ⟨⟨0, T.numEdges_pos⟩, h0mem⟩
  rw [dite_eq_left hS]
  set i := S.max' hS
  have hi_mem : i ∈ S := Finset.max'_mem S hS
  have hleft : (T.leftVert i).1 ≤ x := (Finset.mem_filter.mp hi_mem).2
  refine ⟨hleft, ?_⟩
  by_cases hlast : i.val + 1 < T.numEdges
  · let j : Fin T.numEdges := ⟨i.val + 1, hlast⟩
    have hj_not : j ∉ S := by
      intro hj
      have hle : j ≤ i := Finset.le_max' S j hj
      simp only [Fin.le_def, j] at hle
      omega
    have hj_gt : x < (T.leftVert j).1 := by
      simpa [S, Finset.mem_filter] using hj_not
    have heq : T.rightVert i = T.leftVert j := rfl
    rw [heq]
    exact hj_gt.le
  · have hlast_eq : i.val + 1 = T.n - 1 := by
      have hi1 : i.val < T.n - 1 := i.isLt
      have hi2 : ¬ i.val + 1 < T.n - 1 := hlast
      have := T.hn
      omega
    have heq : T.rightVert i = T.lastVert := by
      unfold rightVert lastVert
      congr 1
      apply Fin.ext
      simpa only [rightIdx] using hlast_eq
    rw [heq]
    exact hr

/-- The piecewise-linear height function $T(x)$ on $[x(v_1), x(v_n)]$ (`main.tex:103-106`). -/
noncomputable def eval (x : ℝ) : ℝ :=
  T.edgeLine (T.edgeIdx x) x

/-- On any edge interval `[x(v_i), x(v_{i+1})]`, `T.eval x` equals `T.edgeLine i x`. -/
theorem eval_eq_edgeLine {i : Fin T.numEdges} {x : ℝ}
    (hl : (T.leftVert i).1 ≤ x) (hr : x ≤ (T.rightVert i).1) :
    T.eval x = T.edgeLine i x := by
  have hxMin : T.xMin ≤ x := (T.xMin_le_vert_x _).trans hl
  have hxMax : x ≤ T.xMax := hr.trans (T.vert_x_le_xMax _)
  have ⟨hjl, hjr⟩ := T.edgeIdx_spec hxMin hxMax
  set j := T.edgeIdx x
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : (T.rightVert i).1 ≤ (T.leftVert j).1 := by
      apply T.strictMono_x.monotone
      change (T.rightIdx i).val ≤ (T.leftIdx j).val
      simp only [rightIdx, leftIdx]
      exact Nat.succ_le_of_lt hij
    have hx_eq : x = (T.rightVert i).1 := le_antisymm hr (hle.trans hjl)
    have hxj_eq : x = (T.leftVert j).1 := le_antisymm (hr.trans hle) hjl
    have hvert_eq : T.leftVert j = T.rightVert i := by
      have hfst : (T.leftVert j).1 = (T.rightVert i).1 := hxj_eq.symm.trans hx_eq
      have hidx : T.leftIdx j = T.rightIdx i := T.strictMono_x.injective hfst
      exact congrArg T.verts hidx
    unfold eval
    change T.edgeLine j x = T.edgeLine i x
    rw [hxj_eq, T.edgeLine_left, hvert_eq, ← hx_eq, hx_eq, T.edgeLine_right]
  · rfl
  · have hle : (T.rightVert j).1 ≤ (T.leftVert i).1 := by
      apply T.strictMono_x.monotone
      change (T.rightIdx j).val ≤ (T.leftIdx i).val
      simp only [rightIdx, leftIdx]
      exact Nat.succ_le_of_lt hji
    have hx_eq : x = (T.leftVert i).1 := le_antisymm (hjr.trans hle) hl
    have hxj_eq : x = (T.rightVert j).1 := le_antisymm hjr (hle.trans hl)
    have hvert_eq : T.rightVert j = T.leftVert i := by
      have hfst : (T.rightVert j).1 = (T.leftVert i).1 := hxj_eq.symm.trans hx_eq
      have hidx : T.rightIdx j = T.leftIdx i := T.strictMono_x.injective hfst
      exact congrArg T.verts hidx
    unfold eval
    change T.edgeLine j x = T.edgeLine i x
    rw [hxj_eq, T.edgeLine_right, hvert_eq, ← hx_eq, hx_eq, T.edgeLine_left]

/-- `T.eval` interpolates every vertex of `T`. -/
@[simp]
theorem eval_vert (i : Fin T.n) : T.eval (T.verts i).1 = (T.verts i).2 := by
  by_cases hi : i.val < T.n - 1
  · let e : Fin T.numEdges := ⟨i.val, hi⟩
    have hl_eq : T.leftVert e = T.verts i := rfl
    have h := T.eval_eq_edgeLine (i := e) le_rfl (T.leftVert_x_lt_rightVert_x e).le
    rw [T.edgeLine_left] at h
    simpa only [hl_eq] using h
  · have hi_eq : i.val = T.n - 1 := by
      have := i.isLt
      have := T.hn
      omega
    let e : Fin T.numEdges := ⟨T.n - 2, by change T.n - 2 < T.n - 1; have := T.hn; omega⟩
    have he_right : T.rightVert e = T.verts i := by
      unfold rightVert
      congr 1
      apply Fin.ext
      simp only [rightIdx, e]
      have := T.hn
      omega
    have h := T.eval_eq_edgeLine (i := e) (T.leftVert_x_lt_rightVert_x e).le le_rfl
    rw [T.edgeLine_right] at h
    simpa only [he_right] using h

@[simp]
theorem eval_leftVert (i : Fin T.numEdges) : T.eval (T.leftVert i).1 = (T.leftVert i).2 :=
  T.eval_vert (T.leftIdx i)

@[simp]
theorem eval_rightVert (i : Fin T.numEdges) : T.eval (T.rightVert i).1 = (T.rightVert i).2 :=
  T.eval_vert (T.rightIdx i)

/-- The graph (polygonal chain) of $T$ in $\mathbb{R}^2$. -/
def graph : Set (ℝ × ℝ) :=
  {p | T.xMin ≤ p.1 ∧ p.1 ≤ T.xMax ∧ p.2 = T.eval p.1}

/-- Membership in `T.graph`. -/
theorem mem_graph_iff (p : ℝ × ℝ) :
    p ∈ T.graph ↔ T.xMin ≤ p.1 ∧ p.1 ≤ T.xMax ∧ p.2 = T.eval p.1 :=
  Iff.rfl

/-- Every vertex belongs to `T.graph`. -/
theorem vert_mem_graph (i : Fin T.n) : T.verts i ∈ T.graph :=
  ⟨T.xMin_le_vert_x i, T.vert_x_le_xMax i, (T.eval_vert i).symm⟩

/-- Every left edge endpoint belongs to `T.graph`. -/
theorem leftVert_mem_graph (i : Fin T.numEdges) : T.leftVert i ∈ T.graph :=
  T.vert_mem_graph (T.leftIdx i)

/-- Every right edge endpoint belongs to `T.graph`. -/
theorem rightVert_mem_graph (i : Fin T.numEdges) : T.rightVert i ∈ T.graph :=
  T.vert_mem_graph (T.rightIdx i)

/-- Every edge segment is a subset of `T.graph`. -/
theorem edgeSeg_subset_graph (i : Fin T.numEdges) : T.edgeSeg i ⊆ T.graph := by
  intro p hp
  rw [T.mem_edgeSeg_iff] at hp
  rcases hp with ⟨hl, hr, hy⟩
  refine ⟨(T.xMin_le_vert_x _).trans hl, hr.trans (T.vert_x_le_xMax _), ?_⟩
  rw [hy, T.eval_eq_edgeLine hl hr]

/-- The terrain graph is the union of its edge segments. -/
theorem graph_eq_iUnion_edgeSeg : T.graph = ⋃ i : Fin T.numEdges, T.edgeSeg i := by
  ext p
  constructor
  · rintro ⟨hl, hr, hy⟩
    refine Set.mem_iUnion.mpr ⟨T.edgeIdx p.1, ?_⟩
    rw [T.mem_edgeSeg_iff]
    have ⟨hjl, hjr⟩ := T.edgeIdx_spec hl hr
    exact ⟨hjl, hjr, hy.trans (T.eval_eq_edgeLine hjl hjr)⟩
  · intro hp
    rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
    exact T.edgeSeg_subset_graph i hi

/-- The upper region $\tilde{T}$ lying on or above $T$ within $[x(v_1), x(v_n)]$
(`main.tex:341-342`). -/
def upperRegion : Set (ℝ × ℝ) :=
  {u | T.xMin ≤ u.1 ∧ u.1 ≤ T.xMax ∧ T.eval u.1 ≤ u.2}

/-- Maximum $y$-coordinate $y(T) = \max_{p \in T} y(p)$ of the terrain (`main.tex:345-346`). -/
noncomputable def maxY : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := T.hn; omega⟩, Finset.mem_univ _⟩ (fun i => (T.verts i).2)

/-- Every vertex height is at most `T.maxY`. -/
theorem vert_y_le_maxY (i : Fin T.n) : (T.verts i).2 ≤ T.maxY :=
  Finset.le_sup' (fun j => (T.verts j).2) (Finset.mem_univ i)

/-- There exists a vertex attaining `T.maxY`. -/
theorem exists_vert_y_eq_maxY : ∃ i : Fin T.n, (T.verts i).2 = T.maxY := by
  have hne : (Finset.univ : Finset (Fin T.n)).Nonempty :=
    ⟨⟨0, by have := T.hn; omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j => (T.verts j).2)
  exact ⟨i, hi.symm⟩

/-- Every point on the terrain has height at most `T.maxY`. -/
theorem eval_le_maxY {x : ℝ} (hl : T.xMin ≤ x) (hr : x ≤ T.xMax) : T.eval x ≤ T.maxY := by
  have ⟨hjl, hjr⟩ := T.edgeIdx_spec hl hr
  set i := T.edgeIdx x
  have hL : (T.leftVert i).2 ≤ T.maxY := T.vert_y_le_maxY _
  have hR : (T.rightVert i).2 ≤ T.maxY := T.vert_y_le_maxY _
  have hdx := T.edgeDx_pos i
  rw [T.eval_eq_edgeLine hjl hjr, edgeLine, edgeSlope]
  have hfrac : (x - (T.leftVert i).1) / ((T.rightVert i).1 - (T.leftVert i).1) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hjl) hdx.le, (div_le_one hdx).mpr (sub_le_sub_right hjr _)⟩
  set t := (x - (T.leftVert i).1) / ((T.rightVert i).1 - (T.leftVert i).1)
  have hcomb : (T.leftVert i).2 +
      ((T.rightVert i).2 - (T.leftVert i).2) / ((T.rightVert i).1 - (T.leftVert i).1) *
        (x - (T.leftVert i).1) = (1 - t) * (T.leftVert i).2 + t * (T.rightVert i).2 := by
    dsimp only [t]
    have hne : (T.rightVert i).1 - (T.leftVert i).1 ≠ 0 := hdx.ne'
    field_simp [hne]
    ring
  rw [hcomb]
  nlinarith [hfrac.1, hfrac.2]

/-- The horizontal altitude line $L(h) = \{(x, y) \in \mathbb{R}^2 \mid y = h\}$
(`main.tex:347`). -/
def altitudeLine (h : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = h}

/-- Membership in `altitudeLine h`. -/
@[simp]
theorem mem_altitudeLine_iff (h : ℝ) (p : ℝ × ℝ) : p ∈ altitudeLine h ↔ p.2 = h := Iff.rfl

/-- A point `p` on $T$ is visible from a guard `u` if the line segment $pu$ does not drop
strictly below $T$ (`main.tex:107-109`). -/
def Visible (u p : ℝ × ℝ) : Prop :=
  p ∈ T.graph ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let q := AffineMap.lineMap p u t
      T.xMin ≤ q.1 → q.1 ≤ T.xMax → T.eval q.1 ≤ q.2

/-- Characterization of `Visible`. -/
theorem visible_iff (u p : ℝ × ℝ) :
    T.Visible u p ↔
      p ∈ T.graph ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let q := AffineMap.lineMap p u t
          T.xMin ≤ q.1 → q.1 ≤ T.xMax → T.eval q.1 ≤ q.2 := Iff.rfl

/-- Visible points belong to the terrain graph. -/
theorem Visible.mem_graph {T : Terrain} {u p : ℝ × ℝ} (h : T.Visible u p) : p ∈ T.graph := h.1

/-- The visibility region $\mathsf{Vis}(T, u)$ of points on $T$ visible from `u`
(`main.tex:419-420`). -/
def visSet (u : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | T.Visible u p}

/-- Membership in `visSet u`. -/
@[simp]
theorem mem_visSet_iff (u p : ℝ × ℝ) : p ∈ T.visSet u ↔ T.Visible u p := Iff.rfl

/-- A subset $S \subseteq T$ is fully visible from `u` if every point of $S$ is visible from `u`
(`main.tex:110-111, 343-344`). -/
def FullyVisible (S : Set (ℝ × ℝ)) (u : ℝ × ℝ) : Prop :=
  ∀ p ∈ S, T.Visible u p

/-- Characterization of `FullyVisible`. -/
theorem fullyVisible_iff (S : Set (ℝ × ℝ)) (u : ℝ × ℝ) :
    T.FullyVisible S u ↔ ∀ p ∈ S, T.Visible u p := Iff.rfl

/-- A finite set of guards `G` covers a subset `S` if every point of `S` is visible from some
guard in `G` (`main.tex:112-113`). -/
def CoversSet (G : Finset (ℝ × ℝ)) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∃ u ∈ G, T.Visible u p

/-- Characterization of `CoversSet`. -/
theorem coversSet_iff (G : Finset (ℝ × ℝ)) (S : Set (ℝ × ℝ)) :
    T.CoversSet G S ↔ ∀ p ∈ S, ∃ u ∈ G, T.Visible u p := Iff.rfl

/-- A finite set of guards `G` covers the entire terrain `T`. -/
def Covers (G : Finset (ℝ × ℝ)) : Prop :=
  T.CoversSet G T.graph

/-- Characterization of `Covers`. -/
theorem covers_iff (G : Finset (ℝ × ℝ)) :
    T.Covers G ↔ ∀ p ∈ T.graph, ∃ u ∈ G, T.Visible u p := Iff.rfl

/-- **Lemma 1** (`lem:guard.monotone`, `main.tex:128-131`):
Every point on $T$ visible from a guard $u = (x, y)$ is also visible from $u' = (x, y + \delta)$
for any $\delta > 0$ (in fact for any $\delta \ge 0$). -/
theorem visible_of_add_y_nonneg {u p : ℝ × ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hvis : T.Visible u p) :
    T.Visible (u.1, u.2 + δ) p := by
  refine ⟨hvis.1, fun t ht hl hr => ?_⟩
  have h1 : (AffineMap.lineMap p (u.1, u.2 + δ) t).1 = (AffineMap.lineMap p u t).1 := by
    simp [AffineMap.lineMap_apply_module]
  have h2 : (AffineMap.lineMap p (u.1, u.2 + δ) t).2 =
      (AffineMap.lineMap p u t).2 + t * δ := by
    simp [AffineMap.lineMap_apply_module]
    ring
  rw [h1] at hl hr ⊢
  rw [h2]
  have hbase := hvis.2 t ht hl hr
  have htδ : 0 ≤ t * δ := mul_nonneg ht.1 hδ
  linarith

/-- **Lemma 1** (`lem:guard.monotone`, `main.tex:128-131`), strict $\delta > 0$ form matching
the paper verbatim. -/
theorem visible_of_add_y_pos {u p : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (hvis : T.Visible u p) :
    T.Visible (u.1, u.2 + δ) p :=
  T.visible_of_add_y_nonneg hδ.le hvis

/-- Visibility is preserved when raising a guard vertically at fixed $x$. -/
theorem visSet_subset_of_add_y_nonneg {u : ℝ × ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    T.visSet u ⊆ T.visSet (u.1, u.2 + δ) :=
  fun _ hp => T.visible_of_add_y_nonneg hδ hp

/-- Visibility from a guard directly above a point `p ∈ T.graph`. -/
theorem visible_vertical {p : ℝ × ℝ} {h : ℝ} (hp : p ∈ T.graph) (hh : p.2 ≤ h) :
    T.Visible (p.1, h) p := by
  refine ⟨hp, fun t ht _ _ => ?_⟩
  have h1 : (AffineMap.lineMap p (p.1, h) t).1 = p.1 := by
    simp [AffineMap.lineMap_apply_module]
    ring
  have h2 : (AffineMap.lineMap p (p.1, h) t).2 = (1 - t) * p.2 + t * h := by
    simp [AffineMap.lineMap_apply_module]
  rw [h1, h2, ← hp.2.2]
  nlinarith [ht.1, ht.2]

/-- Auxiliary: affine interpolation on a closed interval `[a, b]` is `≥ 0` iff it is `≥ 0` at both
endpoints. -/
private lemma affine_nonneg_on_Icc {a b c d x : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h1 : 0 ≤ c * a + d) (h2 : 0 ≤ c * b + d) : 0 ≤ c * x + d := by
  by_cases hab : a = b
  · have : x = a := le_antisymm (hb.trans_eq hab.symm) ha
    simpa [this] using h1
  · have hlt : a < b := lt_of_le_of_ne (ha.trans hb) hab
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hcomb : (b - a) * (c * x + d) =
        (b - x) * (c * a + d) + (x - a) * (c * b + d) := by ring
    have hrhs : 0 ≤ (b - x) * (c * a + d) + (x - a) * (c * b + d) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hb) h1) (mul_nonneg (sub_nonneg.mpr ha) h2)
    nlinarith

/-- Line height through `p` and `u` at horizontal coordinate `x` (valid when `p.1 ≠ u.1`). -/
noncomputable def lineThrough (p u : ℝ × ℝ) (x : ℝ) : ℝ :=
  p.2 + (u.2 - p.2) / (u.1 - p.1) * (x - p.1)

/-- Evaluation formula for `lineThrough`. -/
theorem lineThrough_eq (p u : ℝ × ℝ) (x : ℝ) :
    lineThrough p u x = p.2 + (u.2 - p.2) / (u.1 - p.1) * (x - p.1) := by rfl

/-- Line through `p` and `u` equals the `y`-coordinate of `lineMap p u t`
at `x = (lineMap p u t).1`. -/
theorem lineThrough_lineMap {p u : ℝ × ℝ} (hne : p.1 ≠ u.1) (t : ℝ) :
    lineThrough p u (AffineMap.lineMap p u t).1 = (AffineMap.lineMap p u t).2 := by
  unfold lineThrough
  have hsub : u.1 - p.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
    Prod.snd_add, Prod.smul_snd]
  field_simp [hsub]
  ring

/-- **Exact algebraic vertex characterization (right guard `p.1 < u.1`)**:
A point `p ∈ T.graph` is visible from `u` with `p.1 < u.1` iff `u` lies on or above `T`
(when `u.1 ≤ xMax`) and every vertex `v_j` with `p.1 < x(v_j) ≤ u.1` lies on or below segment
`pu`. -/
theorem visible_iff_verts_below_right {u p : ℝ × ℝ} (hpu : p.1 < u.1) :
    T.Visible u p ↔
      p ∈ T.graph ∧ (u.1 ≤ T.xMax → T.eval u.1 ≤ u.2) ∧
        ∀ j : Fin T.n, p.1 < (T.verts j).1 → (T.verts j).1 ≤ u.1 →
          ((T.verts j).2 - p.2) * (u.1 - p.1) ≤ (u.2 - p.2) * ((T.verts j).1 - p.1) := by
  have hdx : 0 < u.1 - p.1 := sub_pos.mpr hpu
  constructor
  · intro hvis
    refine ⟨hvis.1, ?_, ?_⟩
    · intro huMax
      have huMin : T.xMin ≤ u.1 := hvis.1.1.trans hpu.le
      have h1 := hvis.2 1 ⟨zero_le_one, le_rfl⟩
      rw [AffineMap.lineMap_apply_one] at h1
      exact h1 huMin huMax
    · intro j hjp hju
      let t := ((T.verts j).1 - p.1) / (u.1 - p.1)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hjp.le) hdx.le
      have ht1 : t ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hju _)
      have hq1 : (AffineMap.lineMap p u t).1 = (T.verts j).1 := by
        simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
        have hne : u.1 - p.1 ≠ 0 := hdx.ne'
        field_simp [hne]
        ring
      have hq2 : (AffineMap.lineMap p u t).2 =
          p.2 + (u.2 - p.2) * ((T.verts j).1 - p.1) / (u.1 - p.1) := by
        simp only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
        have hne : u.1 - p.1 ≠ 0 := hdx.ne'
        field_simp [hne]
        ring
      have heval := hvis.2 t ⟨ht0, ht1⟩ (hq1.symm ▸ T.xMin_le_vert_x j)
        (hq1.symm ▸ T.vert_x_le_xMax j)
      rw [hq1, T.eval_vert, hq2] at heval
      have hmul := (le_div_iff₀ hdx).mp (by linarith : (T.verts j).2 - p.2 ≤
        (u.2 - p.2) * ((T.verts j).1 - p.1) / (u.1 - p.1))
      linarith
  · rintro ⟨hp, hu_above, hverts⟩
    refine ⟨hp, fun t ht hqMin hqMax => ?_⟩
    set q := AffineMap.lineMap p u t
    have hq_ge : p.1 ≤ q.1 := by
      have : q.1 = p.1 + t * (u.1 - p.1) := by
        simp only [q, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      rw [this]
      nlinarith [ht.1]
    have hq_le : q.1 ≤ u.1 := by
      have : q.1 = p.1 + t * (u.1 - p.1) := by
        simp only [q, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      rw [this]
      nlinarith [ht.2]
    set i := T.edgeIdx q.1
    have ⟨hil, hir⟩ := T.edgeIdx_spec hqMin hqMax
    have hq_line : q.2 = lineThrough p u q.1 := (lineThrough_lineMap hpu.ne t).symm
    rw [T.eval_eq_edgeLine hil hir, hq_line]
    -- Show `lineThrough p u x - T.edgeLine i x ≥ 0` on `[a, b]`
    let a := max p.1 (T.leftVert i).1
    let b := min u.1 (T.rightVert i).1
    have haq : a ≤ q.1 := max_le hq_ge hil
    have hqb : q.1 ≤ b := le_min hq_le hir
    have hdiff_form : ∀ x, lineThrough p u x - T.edgeLine i x =
        ((u.2 - p.2) / (u.1 - p.1) - T.edgeSlope i) * x +
          (p.2 - (u.2 - p.2) / (u.1 - p.1) * p.1 -
            ((T.leftVert i).2 - T.edgeSlope i * (T.leftVert i).1)) := by
      intro x
      unfold lineThrough edgeLine
      ring
    have hpt_nonneg : ∀ x, (T.leftVert i).1 ≤ x → x ≤ (T.rightVert i).1 →
        p.1 ≤ x → x ≤ u.1 → T.eval x ≤ lineThrough p u x →
        0 ≤ lineThrough p u x - T.edgeLine i x := by
      intro x h1 h2 _ _ hle
      rw [← T.eval_eq_edgeLine h1 h2]
      linarith
    have ha_ok : 0 ≤ lineThrough p u a - T.edgeLine i a := by
      rcases le_total p.1 (T.leftVert i).1 with hpl | hlp
      · have ha_eq : a = (T.leftVert i).1 := max_eq_right hpl
        rw [ha_eq, T.edgeLine_left]
        rcases eq_or_lt_of_le hpl with hpeq | hplt
        · rw [← hpeq, lineThrough]
          have : (T.leftVert i).2 = p.2 := by
            have := hp.2.2
            rw [hpeq, T.eval_leftVert] at this
            exact this.symm
          simp [this]
        · have hle_u : (T.leftVert i).1 ≤ u.1 := (ha_eq ▸ haq).trans hq_le
          have hv := hverts (T.leftIdx i) hplt hle_u
          unfold lineThrough
          have : (T.leftVert i).2 - p.2 ≤
              (u.2 - p.2) / (u.1 - p.1) * ((T.leftVert i).1 - p.1) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hdx]
            exact hv
          linarith
      · have ha_eq : a = p.1 := max_eq_left hlp
        have hp_le_r : p.1 ≤ (T.rightVert i).1 := hq_ge.trans hir
        refine hpt_nonneg p.1 hlp hp_le_r le_rfl hpu.le ?_ |>.trans_eq (by rw [ha_eq])
        unfold lineThrough
        simp [hp.2.2]
    have hb_ok : 0 ≤ lineThrough p u b - T.edgeLine i b := by
      rcases le_total u.1 (T.rightVert i).1 with hur | hru
      · have hb_eq : b = u.1 := min_eq_left hur
        have huMax : u.1 ≤ T.xMax := hur.trans (T.vert_x_le_xMax _)
        have hu_ge_l : (T.leftVert i).1 ≤ u.1 := hil.trans hq_le
        refine hpt_nonneg u.1 hu_ge_l hur hpu.le le_rfl ?_ |>.trans_eq (by rw [hb_eq])
        unfold lineThrough
        have hne : u.1 - p.1 ≠ 0 := hdx.ne'
        have : p.2 + (u.2 - p.2) / (u.1 - p.1) * (u.1 - p.1) = u.2 := by
          field_simp [hne]
          ring
        rw [this]
        exact hu_above huMax
      · have hb_eq : b = (T.rightVert i).1 := min_eq_right hru
        rw [hb_eq, T.edgeLine_right]
        have hpr_le : p.1 ≤ (T.rightVert i).1 := hq_ge.trans hir
        rcases eq_or_lt_of_le hpr_le with hpeq | hpr
        · have hy_eq : (T.rightVert i).2 = p.2 := by
            have := hp.2.2
            rw [hpeq, T.eval_rightVert] at this
            exact this.symm
          unfold lineThrough
          simp [hpeq, hy_eq]
        · have hv := hverts (T.rightIdx i) hpr hru
          unfold lineThrough
          have : (T.rightVert i).2 - p.2 ≤
              (u.2 - p.2) / (u.1 - p.1) * ((T.rightVert i).1 - p.1) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hdx]
            exact hv
          linarith
    have hq_nonneg := affine_nonneg_on_Icc haq hqb
      (hdiff_form a ▸ ha_ok) (hdiff_form b ▸ hb_ok)
    rw [← hdiff_form q.1] at hq_nonneg
    linarith

/-- **Exact algebraic vertex characterization (left guard `u.1 < p.1`)**:
A point `p ∈ T.graph` is visible from `u` with `u.1 < p.1` iff `u` lies on or above `T`
(when `xMin ≤ u.1`) and every vertex `v_j` with `u.1 ≤ x(v_j) < p.1` lies on or below segment
`up`. -/
theorem visible_iff_verts_below_left {u p : ℝ × ℝ} (hup : u.1 < p.1) :
    T.Visible u p ↔
      p ∈ T.graph ∧ (T.xMin ≤ u.1 → T.eval u.1 ≤ u.2) ∧
        ∀ j : Fin T.n, u.1 ≤ (T.verts j).1 → (T.verts j).1 < p.1 →
          ((T.verts j).2 - p.2) * (p.1 - u.1) ≤ (u.2 - p.2) * (p.1 - (T.verts j).1) := by
  have hdx : 0 < p.1 - u.1 := sub_pos.mpr hup
  constructor
  · intro hvis
    refine ⟨hvis.1, ?_, ?_⟩
    · intro huMin
      have huMax : u.1 ≤ T.xMax := hup.le.trans hvis.1.2.1
      have h1 := hvis.2 1 ⟨zero_le_one, le_rfl⟩
      rw [AffineMap.lineMap_apply_one] at h1
      exact h1 huMin huMax
    · intro j huj hjp
      let t := (p.1 - (T.verts j).1) / (p.1 - u.1)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hjp.le) hdx.le
      have ht1 : t ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_left huj _)
      have hq1 : (AffineMap.lineMap p u t).1 = (T.verts j).1 := by
        simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
        have hne : p.1 - u.1 ≠ 0 := hdx.ne'
        field_simp [hne]
        ring
      have hq2 : (AffineMap.lineMap p u t).2 =
          p.2 + (u.2 - p.2) * (p.1 - (T.verts j).1) / (p.1 - u.1) := by
        simp only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
        have hne : p.1 - u.1 ≠ 0 := hdx.ne'
        field_simp [hne]
        ring
      have heval := hvis.2 t ⟨ht0, ht1⟩ (hq1.symm ▸ T.xMin_le_vert_x j)
        (hq1.symm ▸ T.vert_x_le_xMax j)
      rw [hq1, T.eval_vert, hq2] at heval
      have hmul := (le_div_iff₀ hdx).mp (by linarith : (T.verts j).2 - p.2 ≤
        (u.2 - p.2) * (p.1 - (T.verts j).1) / (p.1 - u.1))
      linarith
  · rintro ⟨hp, hu_above, hverts⟩
    refine ⟨hp, fun t ht hqMin hqMax => ?_⟩
    set q := AffineMap.lineMap p u t
    have hq_le : q.1 ≤ p.1 := by
      have : q.1 = p.1 - t * (p.1 - u.1) := by
        simp only [q, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      rw [this]
      nlinarith [ht.1]
    have hq_ge : u.1 ≤ q.1 := by
      have : q.1 = p.1 - t * (p.1 - u.1) := by
        simp only [q, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      rw [this]
      nlinarith [ht.2]
    set i := T.edgeIdx q.1
    have ⟨hil, hir⟩ := T.edgeIdx_spec hqMin hqMax
    have hq_line : q.2 = lineThrough p u q.1 := (lineThrough_lineMap hup.ne' t).symm
    rw [T.eval_eq_edgeLine hil hir, hq_line]
    let a := max u.1 (T.leftVert i).1
    let b := min p.1 (T.rightVert i).1
    have haq : a ≤ q.1 := max_le hq_ge hil
    have hqb : q.1 ≤ b := le_min hq_le hir
    have hdiff_form : ∀ x, lineThrough p u x - T.edgeLine i x =
        ((u.2 - p.2) / (u.1 - p.1) - T.edgeSlope i) * x +
          (p.2 - (u.2 - p.2) / (u.1 - p.1) * p.1 -
            ((T.leftVert i).2 - T.edgeSlope i * (T.leftVert i).1)) := by
      intro x
      unfold lineThrough edgeLine
      ring
    have ha_ok : 0 ≤ lineThrough p u a - T.edgeLine i a := by
      rcases le_total u.1 (T.leftVert i).1 with hul | hlu
      · have ha_eq : a = (T.leftVert i).1 := max_eq_right hul
        rw [ha_eq, T.edgeLine_left]
        have hlp : (T.leftVert i).1 ≤ p.1 := hil.trans hq_le
        rcases eq_or_lt_of_le hlp with hleq | hlt
        · have hpeq : (T.leftVert i).2 = p.2 := by
            have := hp.2.2
            rw [← hleq, T.eval_leftVert] at this
            exact this.symm
          unfold lineThrough
          simp [hleq, hpeq]
        · have hv := hverts (T.leftIdx i) hul hlt
          unfold lineThrough
          have hneg : u.1 - p.1 = -(p.1 - u.1) := by ring
          have hsub : (T.leftVert i).1 - p.1 = -(p.1 - (T.leftVert i).1) := by ring
          rw [hneg, hsub, div_neg, mul_neg, neg_mul, neg_neg, div_mul_eq_mul_div]
          have : (T.leftVert i).2 - p.2 ≤
              (u.2 - p.2) * (p.1 - (T.leftVert i).1) / (p.1 - u.1) := by
            rw [le_div_iff₀ hdx]
            exact hv
          linarith
      · have ha_eq : a = u.1 := max_eq_left hlu
        have huMin : T.xMin ≤ u.1 := (T.xMin_le_vert_x _).trans hlu
        have hu_le_r : u.1 ≤ (T.rightVert i).1 := hq_ge.trans hir
        rw [ha_eq, ← T.eval_eq_edgeLine hlu hu_le_r]
        unfold lineThrough
        have hne : u.1 - p.1 ≠ 0 := sub_ne_zero.mpr hup.ne
        have : p.2 + (u.2 - p.2) / (u.1 - p.1) * (u.1 - p.1) = u.2 := by
          field_simp [hne]
          ring
        rw [this]
        linarith [hu_above huMin]
    have hb_ok : 0 ≤ lineThrough p u b - T.edgeLine i b := by
      rcases le_total p.1 (T.rightVert i).1 with hpr | hrp
      · have hb_eq : b = p.1 := min_eq_left hpr
        have hp_ge_l : (T.leftVert i).1 ≤ p.1 := hil.trans hq_le
        rw [hb_eq, ← T.eval_eq_edgeLine hp_ge_l hpr]
        unfold lineThrough
        simp [hp.2.2]
      · have hb_eq : b = (T.rightVert i).1 := min_eq_right hrp
        rw [hb_eq, T.edgeLine_right]
        rcases eq_or_lt_of_le hrp with hreq | hrlt
        · have hpeq : (T.rightVert i).2 = p.2 := by
            have := hp.2.2
            rw [← hreq, T.eval_rightVert] at this
            exact this.symm
          unfold lineThrough
          simp [hreq, hpeq]
        · have hur : u.1 ≤ (T.rightVert i).1 := hq_ge.trans hir
          have hv := hverts (T.rightIdx i) hur hrlt
          unfold lineThrough
          have hneg : u.1 - p.1 = -(p.1 - u.1) := by ring
          have hsub : (T.rightVert i).1 - p.1 = -(p.1 - (T.rightVert i).1) := by ring
          rw [hneg, hsub, div_neg, mul_neg, neg_mul, neg_neg, div_mul_eq_mul_div]
          have : (T.rightVert i).2 - p.2 ≤
              (u.2 - p.2) * (p.1 - (T.rightVert i).1) / (p.1 - u.1) := by
            rw [le_div_iff₀ hdx]
            exact hv
          linarith
    have hq_nonneg := affine_nonneg_on_Icc haq hqb
      (hdiff_form a ▸ ha_ok) (hdiff_form b ▸ hb_ok)
    rw [← hdiff_form q.1] at hq_nonneg
    linarith

/-- For a guard at altitude `h ≥ T.maxY` and any point `p ∈ T.graph` with `p.1 < u.1`,
visibility reduces purely to vertices in `(p.1, u.1]`. -/
theorem visible_altitude_iff_right {h x : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ}
    (hp : p ∈ T.graph) (hpx : p.1 < x) :
    T.Visible (x, h) p ↔
      ∀ j : Fin T.n, p.1 < (T.verts j).1 → (T.verts j).1 ≤ x →
        ((T.verts j).2 - p.2) * (x - p.1) ≤ (h - p.2) * ((T.verts j).1 - p.1) := by
  rw [T.visible_iff_verts_below_right hpx]
  refine ⟨fun ⟨_, _, h⟩ => h, fun hverts => ⟨hp, fun hxMax => ?_, hverts⟩⟩
  exact (T.eval_le_maxY (hp.1.trans hpx.le) hxMax).trans hh

/-- For a guard at altitude `h ≥ T.maxY` and any point `p ∈ T.graph` with `x < p.1`,
visibility reduces purely to vertices in `[x, p.1)`. -/
theorem visible_altitude_iff_left {h x : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ}
    (hp : p ∈ T.graph) (hxp : x < p.1) :
    T.Visible (x, h) p ↔
      ∀ j : Fin T.n, x ≤ (T.verts j).1 → (T.verts j).1 < p.1 →
        ((T.verts j).2 - p.2) * (p.1 - x) ≤ (h - p.2) * (p.1 - (T.verts j).1) := by
  rw [T.visible_iff_verts_below_left hxp]
  refine ⟨fun ⟨_, _, h⟩ => h, fun hverts => ⟨hp, fun hxMin => ?_, hverts⟩⟩
  exact (T.eval_le_maxY hxMin (hxp.le.trans hp.2.1)).trans hh

/-- An edge of $T$ is fully visible from `(x, h)` (with `h ≥ T.maxY`) whenever `x` lies in its
horizontal span `[x(v_i), x(v_{i+1})]`. -/
theorem fullyVisible_edge_of_x_mem {i : Fin T.numEdges} {h x : ℝ} (hh : T.maxY ≤ h)
    (hl : (T.leftVert i).1 ≤ x) (hr : x ≤ (T.rightVert i).1) :
    T.FullyVisible (T.edgeSeg i) (x, h) := by
  intro p hp
  have hp_graph := T.edgeSeg_subset_graph i hp
  rw [T.mem_edgeSeg_iff] at hp
  rcases lt_trichotomy p.1 x with hlt | heq | hgt
  · rw [T.visible_altitude_iff_right hh hp_graph hlt]
    intro j hjp hjx
    have hlt_j : T.leftIdx i < j := by
      apply T.strictMono_x.lt_iff_lt.mp
      exact hp.1.trans_lt hjp
    have hle_j : T.rightIdx i ≤ j := by
      change (T.rightIdx i).val ≤ j.val
      simp only [rightIdx]
      exact Nat.succ_le_of_lt hlt_j
    have hge_r : (T.rightVert i).1 ≤ (T.verts j).1 := T.strictMono_x.monotone hle_j
    have hjeq : (T.verts j).1 = x := le_antisymm hjx (hr.trans hge_r)
    have hjy : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh
    rw [hjeq]
    nlinarith [hlt]
  · rw [← heq]
    exact T.visible_vertical hp_graph
      (hp_graph.2.2.trans_le ((T.eval_le_maxY hp_graph.1 hp_graph.2.1).trans hh))
  · rw [T.visible_altitude_iff_left hh hp_graph hgt]
    intro j hjx hjp
    have hlt_j : j < T.rightIdx i := by
      apply T.strictMono_x.lt_iff_lt.mp
      exact hjp.trans_le hp.2.1
    have hle_j : j ≤ T.leftIdx i := by
      change j.val ≤ (T.leftIdx i).val
      have : j.val < i.val + 1 := hlt_j
      simp only [leftIdx]
      omega
    have hle_l : (T.verts j).1 ≤ (T.leftVert i).1 := T.strictMono_x.monotone hle_j
    have hjeq : (T.verts j).1 = x := le_antisymm (hle_l.trans hl) hjx
    have hjy : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh
    rw [hjeq]
    nlinarith [hgt]

/-- If an edge `e_i` is visible at both endpoints from `(x, h)` (with `h ≥ T.maxY`), then
`(x, h)` lies in the upper half-plane $e_i^+$ (`main.tex:353-354`). -/
theorem mem_edgeUpperHalfPlane_of_visible_endpoints {i : Fin T.numEdges} {h x : ℝ}
    (hh : T.maxY ≤ h) (hL : T.Visible (x, h) (T.leftVert i))
    (hR : T.Visible (x, h) (T.rightVert i)) : (x, h) ∈ T.edgeUpperHalfPlane i := by
  rw [mem_edgeUpperHalfPlane_iff, edgeLine, edgeSlope]
  have hdx := T.edgeDx_pos i
  rcases lt_trichotomy x (T.leftVert i).1 with hxl | hxl | hxl
  · rw [T.visible_altitude_iff_left hh (T.rightVert_mem_graph i)
      (hxl.trans (T.leftVert_x_lt_rightVert_x i))] at hR
    have hv := hR (T.leftIdx i) hxl.le (T.leftVert_x_lt_rightVert_x i)
    have hmul : ((T.rightVert i).2 - (T.leftVert i).2) * (x - (T.leftVert i).1) ≤
        (h - (T.leftVert i).2) * ((T.rightVert i).1 - (T.leftVert i).1) := by
      change ((T.leftVert i).2 - (T.rightVert i).2) * ((T.rightVert i).1 - x) ≤
        (h - (T.rightVert i).2) * ((T.rightVert i).1 - (T.leftVert i).1) at hv
      nlinarith
    have hdiv := (div_le_iff₀ hdx).mpr hmul
    rw [← div_mul_eq_mul_div] at hdiv
    linarith
  · subst hxl
    simp only [sub_self, mul_zero, add_zero]
    exact (T.vert_y_le_maxY _).trans hh
  · rcases le_or_gt x (T.rightVert i).1 with hxr | hxr
    · have hle := T.eval_le_maxY ((T.xMin_le_vert_x _).trans hxl.le)
        (hxr.trans (T.vert_x_le_xMax _))
      rw [T.eval_eq_edgeLine hxl.le hxr, edgeLine, edgeSlope] at hle
      exact hle.trans hh
    · rw [T.visible_altitude_iff_right hh (T.leftVert_mem_graph i)
        ((T.leftVert_x_lt_rightVert_x i).trans hxr)] at hL
      have hv := hL (T.rightIdx i) (T.leftVert_x_lt_rightVert_x i) hxr.le
      have hmul : ((T.rightVert i).2 - (T.leftVert i).2) * (x - (T.leftVert i).1) ≤
          (h - (T.leftVert i).2) * ((T.rightVert i).1 - (T.leftVert i).1) := hv
      have hdiv := (div_le_iff₀ hdx).mpr hmul
      rw [← div_mul_eq_mul_div] at hdiv
      linarith

/-- **Edge full visibility equivalence**:
An edge `e_i` of $T$ is fully visible from `(x, h)` (with `h ≥ T.maxY`) if and only if both of
its endpoints `leftVert i` and `rightVert i` are visible from `(x, h)`. -/
theorem fullyVisible_edge_iff_endpoints {i : Fin T.numEdges} {h x : ℝ} (hh : T.maxY ≤ h) :
    T.FullyVisible (T.edgeSeg i) (x, h) ↔
      T.Visible (x, h) (T.leftVert i) ∧ T.Visible (x, h) (T.rightVert i) := by
  constructor
  · intro hfv
    exact ⟨hfv _ (left_mem_segment ℝ _ _), hfv _ (right_mem_segment ℝ _ _)⟩
  · rintro ⟨hL, hR⟩ p hp
    have hupper := T.mem_edgeUpperHalfPlane_of_visible_endpoints hh hL hR
    rw [mem_edgeUpperHalfPlane_iff] at hupper
    have hp_graph := T.edgeSeg_subset_graph i hp
    rw [T.mem_edgeSeg_iff] at hp
    rcases hp with ⟨hpl, hpr, hpy⟩
    have hdx := T.edgeDx_pos i
    have hslope : ((T.rightVert i).2 - (T.leftVert i).2) * (x - (T.leftVert i).1) ≤
        (h - (T.leftVert i).2) * ((T.rightVert i).1 - (T.leftVert i).1) := by
      unfold edgeLine edgeSlope at hupper
      rw [div_mul_eq_mul_div] at hupper
      exact (div_le_iff₀ hdx).mp (by linarith)
    have hpy_mul : (p.2 - (T.leftVert i).2) * ((T.rightVert i).1 - (T.leftVert i).1) =
        ((T.rightVert i).2 - (T.leftVert i).2) * (p.1 - (T.leftVert i).1) := by
      rw [hpy, edgeLine, edgeSlope]
      have hne := hdx.ne'
      field_simp [hne]
      ring
    rcases lt_or_ge x (T.leftVert i).1 with hxl | hxl
    · have hxp : x < p.1 := hxl.trans_le hpl
      rw [T.visible_altitude_iff_left hh hp_graph hxp]
      intro j hjx hjp
      by_cases hjl : (T.verts j).1 < (T.leftVert i).1
      · rw [T.visible_altitude_iff_left hh (T.leftVert_mem_graph i) hxl] at hL
        have hv := hL j hjx hjl
        have hkey : ((T.leftVert i).2 - p.2) * (p.1 - x) ≤
            (h - p.2) * (p.1 - (T.leftVert i).1) := by
          nlinarith
        have h1 : 0 < (T.leftVert i).1 - x := sub_pos.mpr hxl
        have h2 : 0 < p.1 - x := sub_pos.mpr hxp
        have h3 : 0 ≤ (T.verts j).1 - x := sub_nonneg.mpr hjx
        have h4 : 0 < (T.leftVert i).1 - (T.verts j).1 := sub_pos.mpr hjl
        nlinarith
      · have hjeq : (T.verts j).1 = (T.leftVert i).1 := by
          have hge : (T.leftVert i).1 ≤ (T.verts j).1 := not_lt.mp hjl
          have hle : (T.verts j).1 ≤ (T.leftVert i).1 := by
            have hlt_r : (T.verts j).1 < (T.rightVert i).1 := hjp.trans_le hpr
            have hjlt : j < T.rightIdx i := T.strictMono_x.lt_iff_lt.mp hlt_r
            have hjle : j ≤ T.leftIdx i := by
              change j.val ≤ (T.leftIdx i).val
              have : j.val < i.val + 1 := hjlt
              simp only [leftIdx]
              omega
            exact T.strictMono_x.monotone hjle
          exact le_antisymm hle hge
        have hjy : (T.verts j).2 = (T.leftVert i).2 := by
          have hjidx : j = T.leftIdx i := T.strictMono_x.injective hjeq
          exact congrArg (fun k => (T.verts k).2) hjidx
        rw [hjeq, hjy]
        nlinarith
    · rcases le_or_gt x (T.rightVert i).1 with hxr | hxr
      · exact T.fullyVisible_edge_of_x_mem hh hxl hxr p (by
          rw [T.mem_edgeSeg_iff]
          exact ⟨hpl, hpr, hpy⟩)
      · have hpx : p.1 < x := hpr.trans_lt hxr
        rw [T.visible_altitude_iff_right hh hp_graph hpx]
        intro j hjp hjx
        by_cases hjr : (T.rightVert i).1 < (T.verts j).1
        · rw [T.visible_altitude_iff_right hh (T.rightVert_mem_graph i) hxr] at hR
          have hv := hR j hjr hjx
          have hkey : ((T.rightVert i).2 - p.2) * (x - p.1) ≤
              (h - p.2) * ((T.rightVert i).1 - p.1) := by
            nlinarith
          have h1 : 0 < x - (T.rightVert i).1 := sub_pos.mpr hxr
          have h2 : 0 < x - p.1 := sub_pos.mpr hpx
          have h3 : 0 ≤ x - (T.verts j).1 := sub_nonneg.mpr hjx
          have h4 : 0 < (T.verts j).1 - (T.rightVert i).1 := sub_pos.mpr hjr
          nlinarith
        · have hjeq : (T.verts j).1 = (T.rightVert i).1 := by
            have hle : (T.verts j).1 ≤ (T.rightVert i).1 := not_lt.mp hjr
            have hge : (T.rightVert i).1 ≤ (T.verts j).1 := by
              have hgt_l : (T.leftVert i).1 < (T.verts j).1 := hpl.trans_lt hjp
              have hjgt : T.leftIdx i < j := T.strictMono_x.lt_iff_lt.mp hgt_l
              have hjge : T.rightIdx i ≤ j := by
                change (T.rightIdx i).val ≤ j.val
                simp only [rightIdx]
                exact Nat.succ_le_of_lt hjgt
              exact T.strictMono_x.monotone hjge
            exact le_antisymm hle hge
          have hjy : (T.verts j).2 = (T.rightVert i).2 := by
            have hjidx : j = T.rightIdx i := T.strictMono_x.injective hjeq
            exact congrArg (fun k => (T.verts k).2) hjidx
          rw [hjeq, hjy]
          nlinarith

/-! ### Altitude Terrain Cover (ATC) and Bijective Altitude Terrain Cover (BATC) definitions -/

/-- Altitude `h ≥ T.maxY` is `k`-feasible for ATC if there exists a set `G` of at most `k` guards
on $L(h)$ covering $T$ (`main.tex:143-145`). -/
def ATCFeasible (k : ℕ) (h : ℝ) : Prop :=
  T.maxY ≤ h ∧ ∃ G : Finset (ℝ × ℝ), G.card ≤ k ∧ (∀ u ∈ G, u ∈ altitudeLine h) ∧ T.Covers G

/-- `(h, G)` is an optimal solution to the Altitude Terrain Cover problem for `k` guards:
`h ≥ T.maxY`, `G` has at most `k` guards on $L(h)$ covering $T$, and no `h' < h` is `k`-feasible
(`main.tex:143-145`). -/
def IsOptimalATC (k : ℕ) (h : ℝ) (G : Finset (ℝ × ℝ)) : Prop :=
  T.maxY ≤ h ∧ G.card ≤ k ∧ (∀ u ∈ G, u ∈ altitudeLine h) ∧ T.Covers G ∧
    ∀ h', T.ATCFeasible k h' → h ≤ h'

/-- The subchain $T(a, b)$ of $T$ consisting of points with $a \le x(p) \le b$
(`main.tex:990-991`). -/
def subchain (a b : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ T.graph | a ≤ p.1 ∧ p.1 ≤ b}

/-- Membership in `subchain a b`. -/
theorem mem_subchain_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ T.subchain a b ↔ p ∈ T.graph ∧ a ≤ p.1 ∧ p.1 ≤ b := Iff.rfl

/-- Characterization of `ATCFeasible`. -/
theorem atcFeasible_iff (k : ℕ) (h : ℝ) :
    T.ATCFeasible k h ↔
      T.maxY ≤ h ∧ ∃ G : Finset (ℝ × ℝ), G.card ≤ k ∧
        (∀ u ∈ G, u ∈ altitudeLine h) ∧ T.Covers G := Iff.rfl

/-- Characterization of `IsOptimalATC`. -/
theorem isOptimalATC_iff (k : ℕ) (h : ℝ) (G : Finset (ℝ × ℝ)) :
    T.IsOptimalATC k h G ↔
      T.maxY ≤ h ∧ G.card ≤ k ∧ (∀ u ∈ G, u ∈ altitudeLine h) ∧ T.Covers G ∧
        ∀ h', T.ATCFeasible k h' → h ≤ h' := Iff.rfl

/-- Formula for `edgeSlope`. -/
theorem edgeSlope_eq (i : Fin T.numEdges) :
    T.edgeSlope i = ((T.rightVert i).2 - (T.leftVert i).2) /
      ((T.rightVert i).1 - (T.leftVert i).1) := by rfl

/-- Formula for `edgeLine`. -/
theorem edgeLine_eq (i : Fin T.numEdges) (x : ℝ) :
    T.edgeLine i x = (T.leftVert i).2 + T.edgeSlope i * (x - (T.leftVert i).1) := by rfl

/-- Membership in `upperRegion`. -/
theorem mem_upperRegion_iff (u : ℝ × ℝ) :
    u ∈ T.upperRegion ↔ T.xMin ≤ u.1 ∧ u.1 ≤ T.xMax ∧ T.eval u.1 ≤ u.2 := Iff.rfl

end Terrain

/-- A guard-subchain partition of $T$ into `k` contiguous subchains paired with `k` guards on
altitude line $L(h)$ (`main.tex:157-166`). -/
@[ext]
structure Terrain.BATCPartition (T : Terrain) (k : ℕ) (h : ℝ) where
  /-- Nondecreasing split coordinates $x(v_1) = b_0 \le b_1 \le \dots \le b_k = x(v_n)$. -/
  splits : Fin (k + 1) → ℝ
  /-- Leftmost split equals `xMin`. -/
  splits_zero : splits 0 = T.xMin
  /-- Rightmost split equals `xMax`. -/
  splits_last : splits (Fin.last k) = T.xMax
  /-- Splits are monotone nondecreasing. -/
  splits_mono : Monotone splits
  /-- Guard positions on $L(h)$, one per subchain. -/
  guards : Fin k → ℝ × ℝ
  /-- Each guard lies on $L(h)$. -/
  guards_on_line : ∀ i, guards i ∈ Terrain.altitudeLine h
  /-- Each guard covers its paired subchain $T(b_i, b_{i+1})$. -/
  guards_cover : ∀ i, T.FullyVisible (T.subchain (splits i.castSucc) (splits i.succ)) (guards i)

namespace Terrain

variable (T : Terrain)

/-- A BATC partition is a vertex (edge) partition if every split coordinate is the $x$-coordinate
of a vertex of $T$ (`main.tex:997-1004`). -/
def BATCPartition.IsVertexPartition {T : Terrain} {k : ℕ} {h : ℝ} (P : T.BATCPartition k h) :
    Prop :=
  ∀ i : Fin (k + 1), ∃ v : Fin T.n, P.splits i = (T.verts v).1

/-- Feasibility of BATC with `k` guards at altitude `h`. -/
def BATCFeasible (k : ℕ) (h : ℝ) : Prop :=
  T.maxY ≤ h ∧ Nonempty (T.BATCPartition k h)

/-- Optimality for BATC case (1): minimum number of guards `k` on a fixed line $L(h)$
(`main.tex:164-165, 1085-1087`). -/
def IsOptimalBATCGuards (h : ℝ) (k : ℕ) (_P : T.BATCPartition k h) : Prop :=
  T.maxY ≤ h ∧ ∀ k', T.BATCFeasible k' h → k ≤ k'

/-- Optimality for BATC case (2): minimum altitude `h ≥ T.maxY` for a fixed number `k` of guards
(`main.tex:166, 1227-1230`). -/
def IsOptimalBATCAltitude (k : ℕ) (h : ℝ) (_P : T.BATCPartition k h) : Prop :=
  T.maxY ≤ h ∧ ∀ h', T.BATCFeasible k h' → h ≤ h'

/-- Characterization of `BATCFeasible`. -/
theorem batcFeasible_iff (k : ℕ) (h : ℝ) :
    T.BATCFeasible k h ↔ T.maxY ≤ h ∧ Nonempty (T.BATCPartition k h) := Iff.rfl

/-- Characterization of `IsOptimalBATCGuards`. -/
theorem isOptimalBATCGuards_iff (h : ℝ) (k : ℕ) (P : T.BATCPartition k h) :
    T.IsOptimalBATCGuards h k P ↔ T.maxY ≤ h ∧ ∀ k', T.BATCFeasible k' h → k ≤ k' := Iff.rfl

/-- Characterization of `IsOptimalBATCAltitude`. -/
theorem isOptimalBATCAltitude_iff (k : ℕ) (h : ℝ) (P : T.BATCPartition k h) :
    T.IsOptimalBATCAltitude k h P ↔ T.maxY ≤ h ∧ ∀ h', T.BATCFeasible k h' → h ≤ h' := Iff.rfl

/-- Characterization of `BATCPartition.IsVertexPartition`. -/
theorem isVertexPartition_iff {k : ℕ} {h : ℝ} (P : T.BATCPartition k h) :
    P.IsVertexPartition ↔ ∀ i : Fin (k + 1), ∃ v : Fin T.n, P.splits i = (T.verts v).1 := Iff.rfl

end Terrain

end Papers.arxiv_2505_02373
