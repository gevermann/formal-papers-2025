module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2511_15855.CoarseGeometry
public import Papers.arxiv_2511_15855.Defs
public import Papers.arxiv_2511_15855.ExamplesGraphs
public import Papers.arxiv_2511_15855.GraphPaths
public import Papers.arxiv_2511_15855.PropertyA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7, Remark 3: Hausdorff Metric on Path Spaces (`arXiv:2511.15855`)

Formalization of Section 7, Remark 3 (pp. 13–14) of V. Manuilov, *Paths in graphs: bounded
geometry and property A* (`arXiv:2511.15855`), proved under standard Lean axioms:

1. **Double-chain graph and metric-graph realization**: `doubleChainGraph` ($\Gamma_{\mathbf{k},2}$
   with $k_i = 2i$, equivalent to $k_i = 2i + 1$ since only $k_{i+1} - k_i = 2$ enters),
   `DoubleChainPoint` with its exact shortest-path `MetricSpace`, `doubleChainEdgeSet`, and
   `doubleChainPathSet`.
2. **Hausdorff metric on $P_v(\Gamma)$**: `doubleChainHausdorffMetric` via Mathlib's
   `Metric.hausdorffDist`, with the exact bounds `doubleChainHausdorff_cut_le_one` ($\le 1$ at
   $v_{2n}$), `doubleChainHausdorff_inner_le_three_halves` ($\le 3/2$ at $v_{2n+1,\pm}$), and
   `doubleChainHausdorff_le_three` (uniform diameter $\le 3$).
3. **Coarse disjoint union**: `DoubleChainHausdorffData`, `DoubleChainHausdorffSpace`,
   `exists_doubleChainHausdorff_data`, `doubleChainHausdorff_not_hasBoundedGeometry`,
   `doubleChainHausdorff_hasWeightFreePropertyA`, and `doubleChainHausdorff_hasPropertyA`.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

/-! ## Section 1: The Double-Chain Graph and Its Metric-Graph Realization -/

section MetricGraphRealization

/-- The double-chain graph $\Gamma_{\mathbf{k}, 2}$ with $k_i = 2i$ (Section 7, Remark 3). -/
abbrev doubleChainGraph :
    Graph (GammaKLVert (fun i ↦ 2 * i) 2) (GammaKLEdge (fun i ↦ 2 * i) 2) :=
  gammaKL (fun i ↦ 2 * i) 2

/-- Metric-graph realization of `doubleChainGraph`: pairs `(x, b)` with `x ≥ 0` and branch
`b : Fin 2`, pinned to `b = 0` at every even integer `x = 2i` (cut vertices `v_{2i}`). -/
@[ext]
structure DoubleChainPoint : Type where
  /-- Coordinate `(x, b)` with longitudinal position `x ≥ 0` and branch `b : Fin 2`. -/
  val : ℝ × Fin 2
  /-- Longitudinal coordinate is nonnegative. -/
  nonneg : 0 ≤ val.1
  /-- At every even integer `2i` (cut vertex `v_{2i}`), the branch is pinned to `0`. -/
  cut_branch : ∀ i : ℕ, val.1 = 2 * (i : ℝ) → val.2 = 0

/-- `p` and `q` lie strictly inside block `(2i, 2i + 2)` on opposite branches. -/
def doubleChainOppositeInBlock (p q : DoubleChainPoint) (i : ℕ) : Prop :=
  2 * (i : ℝ) < p.val.1 ∧ p.val.1 < 2 * (i : ℝ) + 2 ∧
  2 * (i : ℝ) < q.val.1 ∧ q.val.1 < 2 * (i : ℝ) + 2 ∧ p.val.2 ≠ q.val.2

theorem doubleChainOppositeInBlock_def (p q : DoubleChainPoint) (i : ℕ) :
    doubleChainOppositeInBlock p q i =
      (2 * (i : ℝ) < p.val.1 ∧ p.val.1 < 2 * (i : ℝ) + 2 ∧
       2 * (i : ℝ) < q.val.1 ∧ q.val.1 < 2 * (i : ℝ) + 2 ∧ p.val.2 ≠ q.val.2) := by rfl

@[simp]
theorem doubleChainOppositeInBlock_iff (p q : DoubleChainPoint) (i : ℕ) :
    doubleChainOppositeInBlock p q i ↔
      2 * (i : ℝ) < p.val.1 ∧ p.val.1 < 2 * (i : ℝ) + 2 ∧
      2 * (i : ℝ) < q.val.1 ∧ q.val.1 < 2 * (i : ℝ) + 2 ∧ p.val.2 ≠ q.val.2 := by rfl

private lemma doubleChain_floor_eq {x : ℝ} {i : ℕ}
    (hlo : 2 * (i : ℝ) < x) (hhi : x < 2 * (i : ℝ) + 2) : Nat.floor (x / 2) = i :=
  (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩

/-- Exact shortest-path distance on `DoubleChainPoint` (each edge has unit length). -/
noncomputable def doubleChainDist (p q : DoubleChainPoint) : ℝ := by
  classical
  let i : ℕ := Nat.floor (p.val.1 / 2)
  exact if doubleChainOppositeInBlock p q i then
    min ((p.val.1 - 2 * (i : ℝ)) + (q.val.1 - 2 * (i : ℝ)))
        ((2 * (i : ℝ) + 2 - p.val.1) + (2 * (i : ℝ) + 2 - q.val.1))
  else |p.val.1 - q.val.1|

theorem doubleChainDist_of_opposite {p q : DoubleChainPoint} {i : ℕ}
    (h : doubleChainOppositeInBlock p q i) :
    doubleChainDist p q =
      min ((p.val.1 - 2 * (i : ℝ)) + (q.val.1 - 2 * (i : ℝ)))
          ((2 * (i : ℝ) + 2 - p.val.1) + (2 * (i : ℝ) + 2 - q.val.1)) := by
  unfold doubleChainDist; dsimp only; rw [doubleChain_floor_eq h.1 h.2.1]; split_ifs; rfl

theorem doubleChainDist_of_not_opposite {p q : DoubleChainPoint}
    (h : ∀ i : ℕ, ¬ doubleChainOppositeInBlock p q i) :
    doubleChainDist p q = |p.val.1 - q.val.1| := by
  unfold doubleChainDist; dsimp only; split_ifs with hc
  · exact absurd hc (h _)
  · rfl

theorem abs_sub_le_doubleChainDist (p q : DoubleChainPoint) :
    |p.val.1 - q.val.1| ≤ doubleChainDist p q := by
  by_cases h : ∃ i : ℕ, doubleChainOppositeInBlock p q i
  · obtain ⟨i, h1, h2, h3, h4, h5⟩ := h
    rw [doubleChainDist_of_opposite ⟨h1, h2, h3, h4, h5⟩, le_min_iff, abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · push Not at h; rw [doubleChainDist_of_not_opposite h]

/-- Exact shortest-path `MetricSpace` structure on the metric graph `DoubleChainPoint`. -/
noncomputable instance DoubleChainPoint.instMetricSpace : MetricSpace DoubleChainPoint where
  dist := doubleChainDist
  dist_self p := by
    rw [doubleChainDist_of_not_opposite (fun i hi ↦ hi.2.2.2.2 rfl), sub_self, abs_zero]
  dist_comm p q := by
    by_cases h : ∃ i : ℕ, doubleChainOppositeInBlock p q i
    · obtain ⟨i, hi⟩ := h
      rw [doubleChainDist_of_opposite hi,
        doubleChainDist_of_opposite ⟨hi.2.2.1, hi.2.2.2.1, hi.1, hi.2.1, hi.2.2.2.2.symm⟩]
      congr 1 <;> ring
    · push Not at h
      rw [doubleChainDist_of_not_opposite h,
        doubleChainDist_of_not_opposite (fun i hi ↦
          h i ⟨hi.2.2.1, hi.2.2.2.1, hi.1, hi.2.1, hi.2.2.2.2.symm⟩), abs_sub_comm]
  dist_triangle p q r := by
    by_cases hpr : ∃ i : ℕ, doubleChainOppositeInBlock p r i
    · obtain ⟨i, hp1, hp2, hr1, hr2, hbr⟩ := hpr
      rw [doubleChainDist_of_opposite ⟨hp1, hp2, hr1, hr2, hbr⟩]
      have hpq_ab := abs_sub_le_doubleChainDist p q
      have hqr_ab := abs_sub_le_doubleChainDist q r
      by_cases hq_le : q.val.1 ≤ 2 * (i : ℝ)
      · exact (min_le_left _ _).trans
          (by linarith [le_abs_self (p.val.1 - q.val.1), neg_le_abs (q.val.1 - r.val.1)])
      · by_cases hq_ge : 2 * (i : ℝ) + 2 ≤ q.val.1
        · exact (min_le_right _ _).trans
            (by linarith [neg_le_abs (p.val.1 - q.val.1), le_abs_self (q.val.1 - r.val.1)])
        · have hq1 : 2 * (i : ℝ) < q.val.1 := lt_of_not_ge hq_le
          have hq2 : q.val.1 < 2 * (i : ℝ) + 2 := lt_of_not_ge hq_ge
          by_cases hbpq : p.val.2 = q.val.2
          · rw [doubleChainDist_of_not_opposite (fun k hk ↦ hk.2.2.2.2 hbpq),
              doubleChainDist_of_opposite ⟨hq1, hq2, hr1, hr2, hbpq ▸ hbr⟩, add_min]
            exact min_le_min (by linarith [le_abs_self (p.val.1 - q.val.1)])
              (by linarith [neg_le_abs (p.val.1 - q.val.1)])
          · have hbqr : q.val.2 = r.val.2 := by
              have h1 : p.val.2.1 ≠ r.val.2.1 := fun h ↦ hbr (Fin.ext h)
              have h2 : p.val.2.1 ≠ q.val.2.1 := fun h ↦ hbpq (Fin.ext h)
              exact Fin.ext (by have := p.val.2.2; have := q.val.2.2; have := r.val.2.2; omega)
            rw [doubleChainDist_of_opposite ⟨hp1, hp2, hq1, hq2, hbpq⟩,
              doubleChainDist_of_not_opposite (fun k hk ↦ hk.2.2.2.2 hbqr), min_add]
            exact min_le_min (by linarith [neg_le_abs (q.val.1 - r.val.1)])
              (by linarith [le_abs_self (q.val.1 - r.val.1)])
    · push Not at hpr
      rw [doubleChainDist_of_not_opposite hpr]
      exact (abs_sub_le p.val.1 q.val.1 r.val.1).trans
        (add_le_add (abs_sub_le_doubleChainDist p q) (abs_sub_le_doubleChainDist q r))
  eq_of_dist_eq_zero := fun {p q} h ↦ by
    have hab : |p.val.1 - q.val.1| ≤ 0 := (abs_sub_le_doubleChainDist p q).trans h.le
    have hx : p.val.1 = q.val.1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hab (abs_nonneg _)))
    have hb : p.val.2 = q.val.2 := by
      by_contra hne
      let i : ℕ := Nat.floor (p.val.1 / 2)
      have hlo : 2 * (i : ℝ) ≤ p.val.1 := by
        linarith [Nat.floor_le (by linarith [p.nonneg] : 0 ≤ p.val.1 / 2)]
      have hhi : p.val.1 < 2 * (i : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (p.val.1 / 2)]
      by_cases heq : p.val.1 = 2 * (i : ℝ)
      · exact hne ((p.cut_branch i heq).trans (q.cut_branch i (hx.symm.trans heq)).symm)
      · have hgt : 2 * (i : ℝ) < p.val.1 := lt_of_le_of_ne hlo (Ne.symm heq)
        have hopp : doubleChainOppositeInBlock p q i :=
          ⟨hgt, hhi, by rwa [← hx], by rwa [← hx], hne⟩
        rw [doubleChainDist_of_opposite hopp] at h
        have hpos : 0 < min ((p.val.1 - 2 * (i : ℝ)) + (q.val.1 - 2 * (i : ℝ)))
            ((2 * (i : ℝ) + 2 - p.val.1) + (2 * (i : ℝ) + 2 - q.val.1)) :=
          lt_min (by linarith) (by linarith)
        linarith
    exact DoubleChainPoint.ext (Prod.ext hx hb)

@[simp]
theorem DoubleChainPoint.dist_eq (p q : DoubleChainPoint) :
    dist p q = doubleChainDist p q := by rfl

/-- Cut-vertex point `v_{2i}` in `DoubleChainPoint`, located at `(2i, 0)`. -/
def doubleChainCutPt (i : ℕ) : DoubleChainPoint :=
  ⟨(2 * (i : ℝ), 0), by positivity, fun _ _ ↦ rfl⟩

/-- Inner-vertex point `v_{2i+1, j}` in `DoubleChainPoint`, located at `(2i + 1, j)`. -/
def doubleChainInnerPt (i : ℕ) (j : Fin 2) : DoubleChainPoint :=
  ⟨(2 * (i : ℝ) + 1, j), by positivity, fun k hk ↦ by
    exfalso
    have hnat : 2 * i + 1 = 2 * k := by
      exact_mod_cast (show ((2 * i + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; simpa using hk)
    omega⟩

/-- Point in `DoubleChainPoint` corresponding to a vertex of `doubleChainGraph`. -/
def doubleChainVertPt : GammaKLVert (fun i ↦ 2 * i) 2 → DoubleChainPoint
  | .cut i => doubleChainCutPt i
  | .inner i j _ => doubleChainInnerPt i j

/-- Midpoint of an edge `e = .step i j m` in `DoubleChainPoint`, at `2i + m + 1/2`. -/
noncomputable def doubleChainEdgeMidpoint (e : GammaKLEdge (fun i ↦ 2 * i) 2) :
    DoubleChainPoint :=
  match e with
  | .step i j m =>
    ⟨(2 * (i : ℝ) + (m.1 : ℝ) + 1 / 2, j), by positivity, fun k hk ↦ by
      exfalso
      have h2 : 2 * (2 * i + m.1) + 1 = 4 * k := by
        exact_mod_cast (show ((2 * (2 * i + m.1) + 1 : ℕ) : ℝ) = ((4 * k : ℕ) : ℝ) by
          push_cast; linarith)
      omega⟩

theorem doubleChainDist_cutPt (i : ℕ) (p : DoubleChainPoint) :
    dist p (doubleChainCutPt i) = |p.val.1 - 2 * (i : ℝ)| := by
  rw [DoubleChainPoint.dist_eq]
  refine doubleChainDist_of_not_opposite fun k hk ↦ ?_
  have h1 : 2 * (k : ℝ) < 2 * (i : ℝ) := hk.2.2.1
  have h2 : 2 * (i : ℝ) < 2 * (k : ℝ) + 2 := hk.2.2.2.1
  have hlt1 : k < i := by exact_mod_cast (by linarith : (k : ℝ) < (i : ℝ))
  have hlt2 : i < k + 1 := by exact_mod_cast (by push_cast; linarith : (i : ℝ) < ((k + 1 : ℕ) : ℝ))
  omega

/-- Geometric realization of an edge `e` of `doubleChainGraph` as a unit-length arc. -/
def doubleChainEdgeSet (e : GammaKLEdge (fun i ↦ 2 * i) 2) : Set DoubleChainPoint :=
  match e with
  | .step i j m =>
    {p : DoubleChainPoint |
      2 * (i : ℝ) + (m.1 : ℝ) ≤ p.val.1 ∧ p.val.1 ≤ 2 * (i : ℝ) + (m.1 : ℝ) + 1 ∧
      (2 * (i : ℝ) < p.val.1 ∧ p.val.1 < 2 * (i : ℝ) + 2 → p.val.2 = j)}

/-- Geometric realization of a simple path `γ ∈ P_v(doubleChainGraph)` as a nonempty bounded
subset of `DoubleChainPoint`. -/
def doubleChainPathSet {v : GammaKLVert (fun i ↦ 2 * i) 2}
    (γ : EndpointSimplePath doubleChainGraph (.cut 0) v) : Set DoubleChainPoint :=
  {doubleChainCutPt 0} ∪ ⋃ e ∈ γ.edgeFinset, doubleChainEdgeSet e

theorem doubleChainCutPt_zero_mem_pathSet {v : GammaKLVert (fun i ↦ 2 * i) 2}
    (γ : EndpointSimplePath doubleChainGraph (.cut 0) v) :
    doubleChainCutPt 0 ∈ doubleChainPathSet γ := Or.inl rfl

theorem doubleChainPathSet_nonempty {v : GammaKLVert (fun i ↦ 2 * i) 2}
    (γ : EndpointSimplePath doubleChainGraph (.cut 0) v) :
    (doubleChainPathSet γ).Nonempty := ⟨doubleChainCutPt 0, doubleChainCutPt_zero_mem_pathSet γ⟩

theorem doubleChainPathSet_isBounded {v : GammaKLVert (fun i ↦ 2 * i) 2}
    (γ : EndpointSimplePath doubleChainGraph (.cut 0) v) :
    Bornology.IsBounded (doubleChainPathSet γ) := by
  let M : ℕ := γ.edgeFinset.sup fun e ↦ match e with | .step i _ _ => 2 * i + 2
  refine (Metric.isBounded_closedBall (x := doubleChainCutPt 0) (r := (M : ℝ))).subset ?_
  intro p hp
  rw [Metric.mem_closedBall, doubleChainDist_cutPt]
  simp only [Nat.cast_zero, mul_zero, sub_zero, abs_of_nonneg p.nonneg]
  rcases hp with rfl | hpU
  · simp only [doubleChainCutPt, Nat.cast_zero, mul_zero]; positivity
  · simp only [Set.mem_iUnion] at hpU
    obtain ⟨⟨i, j, m⟩, he, hpe⟩ := hpU
    have hm1 : (m.1 : ℝ) ≤ 1 := by exact_mod_cast (by have := m.2; omega : m.1 ≤ 1)
    have hsup_r : 2 * (i : ℝ) + 2 ≤ (M : ℝ) := by
      exact_mod_cast Finset.le_sup
        (f := fun e : GammaKLEdge (fun i ↦ 2 * i) 2 ↦ match e with | .step i _ _ => 2 * i + 2) he
    linarith [hpe.2.1]

theorem doubleChainPathSet_hausdorffEDist_ne_top {v : GammaKLVert (fun i ↦ 2 * i) 2}
    (γ δ : EndpointSimplePath doubleChainGraph (.cut 0) v) :
    Metric.hausdorffEDist (doubleChainPathSet γ) (doubleChainPathSet δ) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (doubleChainPathSet_nonempty γ) (doubleChainPathSet_nonempty δ)
    (doubleChainPathSet_isBounded γ) (doubleChainPathSet_isBounded δ)

private lemma half_le_dist_edgeMidpoint_cutZero (e : GammaKLEdge (fun i ↦ 2 * i) 2) :
    (1 / 2 : ℝ) ≤ dist (doubleChainEdgeMidpoint e) (doubleChainCutPt 0) := by
  rcases e with ⟨i, j, m⟩
  rw [doubleChainDist_cutPt]; simp only [doubleChainEdgeMidpoint, Nat.cast_zero, mul_zero, sub_zero]
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hm : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
  rw [abs_of_nonneg (by linarith)]; linarith

private lemma half_le_dist_edgeMidpoint_other_edge {e e' : GammaKLEdge (fun i ↦ 2 * i) 2}
    (hne : e ≠ e') {q : DoubleChainPoint} (hq : q ∈ doubleChainEdgeSet e') :
    (1 / 2 : ℝ) ≤ dist (doubleChainEdgeMidpoint e) q := by
  rcases e with ⟨i, j, m⟩; rcases e' with ⟨i', j', m'⟩
  have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
  have hm1 : (m.1 : ℝ) ≤ 1 := by exact_mod_cast (by have := m.2; omega : m.1 ≤ 1)
  have hm'0 : (0 : ℝ) ≤ (m'.1 : ℝ) := Nat.cast_nonneg _
  have hm'1 : (m'.1 : ℝ) ≤ 1 := by exact_mod_cast (by have := m'.2; omega : m'.1 ≤ 1)
  have h1 : 2 * (i' : ℝ) + (m'.1 : ℝ) ≤ q.val.1 := hq.1
  have h2 : q.val.1 ≤ 2 * (i' : ℝ) + (m'.1 : ℝ) + 1 := hq.2.1
  by_cases hsame : i = i' ∧ m.1 = m'.1
  · rcases hsame with ⟨rfl, hm⟩; have hm' : m = m' := Fin.ext hm; subst hm'
    have hj : j ≠ j' := fun h ↦ hne (by subst h; rfl)
    by_cases hq_in : 2 * (i : ℝ) < q.val.1 ∧ q.val.1 < 2 * (i : ℝ) + 2
    · have hopp : doubleChainOppositeInBlock (doubleChainEdgeMidpoint (.step i j m)) q i :=
        ⟨by dsimp [doubleChainEdgeMidpoint]; linarith, by dsimp [doubleChainEdgeMidpoint]; linarith,
         hq_in.1, hq_in.2, by dsimp [doubleChainEdgeMidpoint]; rw [hq.2.2 hq_in]; exact hj⟩
      rw [DoubleChainPoint.dist_eq, doubleChainDist_of_opposite hopp, le_min_iff]
      dsimp only [doubleChainEdgeMidpoint]; exact ⟨by linarith [hq_in.1], by linarith [hq_in.2]⟩
    · refine le_trans ?_ (abs_sub_le_doubleChainDist _ _); dsimp only [doubleChainEdgeMidpoint]
      rcases (show q.val.1 ≤ 2 * (i : ℝ) ∨ 2 * (i : ℝ) + 2 ≤ q.val.1 by
        by_contra hnot; push Not at hnot; exact hq_in hnot) with hqlo | hqhi
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
  · refine le_trans ?_ (abs_sub_le_doubleChainDist _ _); dsimp only [doubleChainEdgeMidpoint]
    by_cases hi : i = i'
    · subst hi
      have hcases : (m.1 = 0 ∧ m'.1 = 1) ∨ (m.1 = 1 ∧ m'.1 = 0) := by
        have hne_m : m.1 ≠ m'.1 := fun h ↦ hsame ⟨rfl, h⟩
        have := m.2; have := m'.2; omega
      rcases hcases with ⟨h0, h1'⟩ | ⟨h1', h0⟩
      · rw [h0] at *; rw [h1'] at h1 h2; simp only [Nat.cast_zero, Nat.cast_one] at *
        rw [abs_of_nonpos (by linarith)]; linarith
      · rw [h1'] at *; rw [h0] at h1 h2; simp only [Nat.cast_zero, Nat.cast_one] at *
        rw [abs_of_nonneg (by linarith)]; linarith
    · rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (i' : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hle : (i' : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith

end MetricGraphRealization

/-! ## Section 2: Hausdorff Metric on $P_v(\Gamma)$ -/

section HausdorffMetricDef

/-- Genuine `MetricSpace` on `EndpointSimplePath doubleChainGraph (.cut 0) v` induced by Mathlib's
Hausdorff distance `Metric.hausdorffDist` on `DoubleChainPoint` (Section 7, Remark 3, p. 14). -/
@[instance_reducible]
noncomputable def doubleChainHausdorffMetric (v : GammaKLVert (fun i ↦ 2 * i) 2) :
    MetricSpace (EndpointSimplePath doubleChainGraph (.cut 0) v) where
  dist γ δ := Metric.hausdorffDist (doubleChainPathSet γ) (doubleChainPathSet δ)
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle γ δ η :=
    Metric.hausdorffDist_triangle (doubleChainPathSet_hausdorffEDist_ne_top γ δ)
  eq_of_dist_eq_zero := fun {γ δ} h ↦ by
    by_contra hne
    have hne_fin : γ.edgeFinset ≠ δ.edgeFinset :=
      fun hEq ↦ hne (EndpointSimplePath.ext_edgeFinset hEq)
    have hdiff : ∃ e, (e ∈ γ.edgeFinset ∧ e ∉ δ.edgeFinset) ∨
        (e ∈ δ.edgeFinset ∧ e ∉ γ.edgeFinset) := by
      by_contra hall; push Not at hall; apply hne_fin; ext e; exact ⟨(hall e).1, (hall e).2⟩
    have hge_half : ∀ {a b : EndpointSimplePath doubleChainGraph (.cut 0) v}
        {e : GammaKLEdge (fun i ↦ 2 * i) 2}, e ∈ a.edgeFinset → e ∉ b.edgeFinset →
        (1 / 2 : ℝ) ≤ Metric.hausdorffDist (doubleChainPathSet a) (doubleChainPathSet b) := by
      intro a b e hea heb
      by_contra hlt; push Not at hlt
      have hmid_mem : doubleChainEdgeMidpoint e ∈ doubleChainEdgeSet e := by
        rcases e with ⟨i, j, m⟩
        exact ⟨by dsimp [doubleChainEdgeMidpoint]; linarith,
          by dsimp [doubleChainEdgeMidpoint]; linarith, fun _ ↦ rfl⟩
      obtain ⟨q, hqb, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
        (Or.inr (Set.mem_iUnion₂.mpr ⟨e, hea, hmid_mem⟩)) hlt
        (doubleChainPathSet_hausdorffEDist_ne_top a b)
      rcases hqb with rfl | hqU
      · linarith [half_le_dist_edgeMidpoint_cutZero e]
      · simp only [Set.mem_iUnion] at hqU; obtain ⟨e', he'b, hqe'⟩ := hqU
        have hnee' : e ≠ e' := fun hEq ↦ heb (hEq ▸ he'b)
        linarith [half_le_dist_edgeMidpoint_other_edge hnee' hqe']
    rcases hdiff with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · linarith [hge_half h1 h2]
    · rw [Metric.hausdorffDist_comm] at h; linarith [hge_half h1 h2]

@[simp]
theorem doubleChainHausdorffMetric_dist_eq (v : GammaKLVert (fun i ↦ 2 * i) 2)
    (γ δ : EndpointSimplePath doubleChainGraph (.cut 0) v) :
    @dist _ (doubleChainHausdorffMetric v).toDist γ δ =
      Metric.hausdorffDist (doubleChainPathSet γ) (doubleChainPathSet δ) := by rfl

end HausdorffMetricDef

/-! ## Section 3: Path Structure and Sharp Hausdorff Diameter Bounds -/

section HausdorffBounds

private def doubleChainVertPos : GammaKLVert (fun i ↦ 2 * i) 2 → ℕ
  | .cut i => 2 * i
  | .inner i _ _ => 2 * i + 1

private lemma doubleChainBranchVert_two (i : ℕ) (j : Fin 2) :
    gammaKLBranchVert (fun t ↦ 2 * t) 2 i j 2 = .cut (i + 1) :=
  (congrArg (gammaKLBranchVert (fun t ↦ 2 * t) 2 i j)
    (show 2 * (i + 1) - 2 * i = 2 by omega)).symm.trans
    (gammaKLBranchVert_end (fun t ↦ 2 * t) 2 i j (by omega))

private lemma doubleChainVertPos_branchVert (i : ℕ) (j : Fin 2) {m : ℕ} (hm : m ≤ 2) :
    doubleChainVertPos (gammaKLBranchVert (fun t ↦ 2 * t) 2 i j m) = 2 * i + m := by
  match m with
  | 0 => rw [gammaKLBranchVert_zero]; rfl
  | 1 => rw [gammaKLBranchVert_inner (fun t ↦ 2 * t) 2 i j (m := 0) (by omega)]; rfl
  | 2 => rw [doubleChainBranchVert_two]; simp only [doubleChainVertPos]; omega

private lemma doubleChainVertPt_mem_edgeSet_of_inc {e : GammaKLEdge (fun i ↦ 2 * i) 2}
    {w : GammaKLVert (fun i ↦ 2 * i) 2} (hinc : doubleChainGraph.Inc e w) :
    doubleChainVertPt w ∈ doubleChainEdgeSet e := by
  rcases e with ⟨i, j, m⟩; obtain ⟨y, hlink⟩ := hinc
  have hw : w = gammaKLBranchVert (fun t ↦ 2 * t) 2 i j m.1 ∨
      w = gammaKLBranchVert (fun t ↦ 2 * t) 2 i j (m.1 + 1) :=
    (hlink.eq_and_eq_or_eq_and_eq (gammaKL_isLink_step _ 2 i j m)).imp And.left And.left
  rcases hw with rfl | rfl <;> rcases (show m.1 = 0 ∨ m.1 = 1 by have := m.2; omega) with h0 | h1
  · rw [h0, gammaKLBranchVert_zero]
    exact ⟨by simp only [doubleChainVertPt, doubleChainCutPt, h0]; push_cast; linarith,
      by simp only [doubleChainVertPt, doubleChainCutPt, h0]; push_cast; linarith,
      fun h ↦ by exfalso; simp only [doubleChainVertPt, doubleChainCutPt] at h; linarith⟩
  · rw [h1, gammaKLBranchVert_inner _ 2 i j (m := 0) (by omega)]
    refine ⟨?_, ?_, fun _ ↦ rfl⟩ <;>
      simp only [doubleChainVertPt, doubleChainInnerPt, h1] <;> push_cast <;> linarith
  · rw [h0, zero_add, gammaKLBranchVert_inner _ 2 i j (m := 0) (by omega)]
    refine ⟨?_, ?_, fun _ ↦ rfl⟩ <;>
      simp only [doubleChainVertPt, doubleChainInnerPt, h0] <;> push_cast <;> linarith
  · rw [h1, doubleChainBranchVert_two]
    exact ⟨by simp only [doubleChainVertPt, doubleChainCutPt, h1]; push_cast; linarith,
      by simp only [doubleChainVertPt, doubleChainCutPt, h1]; push_cast; linarith,
      fun h ↦ by
        exfalso; simp only [doubleChainVertPt, doubleChainCutPt] at h; push_cast at h; linarith⟩

private lemma doubleChain_walk_hits_cut {a b : GammaKLVert (fun i ↦ 2 * i) 2}
    (p : doubleChainGraph.Walk a b) (k : ℕ)
    (ha : doubleChainVertPos a ≤ 2 * k) (hb : 2 * k ≤ doubleChainVertPos b) :
    GammaKLVert.cut k ∈ p.support := by
  induction p with
  | @nil u =>
    cases u with
    | cut i =>
      simp only [doubleChainVertPos] at ha hb
      have hik : i = k := by omega
      subst hik; simp
    | inner _ _ _ => simp only [doubleChainVertPos] at ha hb; omega
  | @cons u v b e h p' ih =>
    rw [Graph.Walk.support_cons, List.mem_cons]
    by_cases hu : u = .cut k
    · exact Or.inl hu.symm
    · right
      have hu_lt : doubleChainVertPos u < 2 * k := by
        cases u with
        | cut i =>
          simp only [doubleChainVertPos] at ha ⊢
          have : i ≠ k := fun hEq ↦ hu (congrArg GammaKLVert.cut hEq); omega
        | inner _ _ _ => simp only [doubleChainVertPos] at ha ⊢; omega
      have hv_le : doubleChainVertPos v ≤ 2 * k := by
        rcases e with ⟨i, j, m⟩; have hm_lt : m.1 < 2 := by have := m.2; omega
        have h1 := doubleChainVertPos_branchVert i j (m := m.1) (by omega)
        have h2 := doubleChainVertPos_branchVert i j (m := m.1 + 1) (by omega)
        rcases h.eq_and_eq_or_eq_and_eq (gammaKL_isLink_step (fun t ↦ 2 * t) 2 i j m) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      exact ih hv_le hb

private lemma doubleChain_path_edge_block_lt {a b : GammaKLVert (fun i ↦ 2 * i) 2}
    (p : doubleChainGraph.Walk a b) (hp : p.IsPath) (t : ℕ)
    (ha : doubleChainVertPos a ≤ 2 * t) (hb : doubleChainVertPos b ≤ 2 * t)
    {i : ℕ} {j : Fin 2} {m : Fin (2 * (i + 1) - 2 * i)}
    (he : GammaKLEdge.step i j m ∈ p.edges) : i < t := by
  by_contra hge; have hti : t ≤ i := le_of_not_gt hge; have hm_lt : m.1 < 2 := by have := m.2; omega
  let w₀ := gammaKLBranchVert (fun s ↦ 2 * s) 2 i j (m.1 + 1)
  have hw₀_pos : 2 * t < doubleChainVertPos w₀ := by
    have hpos := doubleChainVertPos_branchVert i j (m := m.1 + 1) (by omega); dsimp only [w₀]; omega
  have hw₀_mem : w₀ ∈ p.support :=
    p.mem_support_of_isLink_of_mem_edges (gammaKL_isLink_step (fun s ↦ 2 * s) 2 i j m).symm he
  let p₁ := p.takeUntil w₀ hw₀_mem; let p₂ := p.dropUntil w₀ hw₀_mem
  have hcut1 : GammaKLVert.cut t ∈ p₁.support :=
    doubleChain_walk_hits_cut p₁ t ha (le_of_lt hw₀_pos)
  have hcut2 : GammaKLVert.cut t ∈ p₂.support := by
    simpa using doubleChain_walk_hits_cut p₂.reverse t hb (le_of_lt hw₀_pos)
  have hne_w₀ : GammaKLVert.cut t ≠ w₀ := fun hEq ↦ by
    have : 2 * t = doubleChainVertPos w₀ := congrArg doubleChainVertPos hEq; omega
  have hhead : ∀ {x y : GammaKLVert (fun s ↦ 2 * s) 2} (q : doubleChainGraph.Walk x y),
      q.support = x :: q.support.tail := fun q ↦ by cases q <;> simp
  have hcut2_tail : GammaKLVert.cut t ∈ p₂.support.tail := by
    rw [hhead p₂, List.mem_cons] at hcut2; exact hcut2.resolve_left hne_w₀
  have hnodup : (p₁.append p₂).support.Nodup := by
    rw [p.takeUntil_append_dropUntil hw₀_mem]; exact (Graph.Walk.isPath_def p).mp hp
  rw [Graph.Walk.support_append, List.nodup_append] at hnodup
  exact hnodup.2.2 (.cut t) hcut1 (.cut t) hcut2_tail rfl

private lemma walk_mem_support_eq_or_inc {a b : GammaKLVert (fun i ↦ 2 * i) 2}
    (p : doubleChainGraph.Walk a b) {w : GammaKLVert (fun i ↦ 2 * i) 2} (hw : w ∈ p.support) :
    w = a ∨ ∃ e ∈ p.edges, doubleChainGraph.Inc e w := by
  induction p with
  | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hw; exact Or.inl hw
  | @cons u y z e h q ih =>
    simp only [Graph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact Or.inr ⟨e, by simp, h.inc_left⟩
    · rcases ih hwq with rfl | ⟨e', he', hinc'⟩
      · exact Or.inr ⟨e, by simp, h.inc_right⟩
      · exact Or.inr ⟨e', by simp [he'], hinc'⟩

private lemma doubleChainVertPt_mem_pathSet_of_mem_support {v : GammaKLVert (fun i ↦ 2 * i) 2}
    (γ : EndpointSimplePath doubleChainGraph (.cut 0) v)
    {w : GammaKLVert (fun i ↦ 2 * i) 2} (hw : w ∈ γ.1.support) :
    doubleChainVertPt w ∈ doubleChainPathSet γ := by
  rcases walk_mem_support_eq_or_inc γ.1 hw with rfl | ⟨e, he, hinc⟩
  · exact doubleChainCutPt_zero_mem_pathSet γ
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, (EndpointSimplePath.mem_edgeFinset_iff γ e).mpr he,
      doubleChainVertPt_mem_edgeSet_of_inc hinc⟩)

private lemma doubleChain_exists_cutPt_dist_le_one {v : GammaKLVert (fun i ↦ 2 * i) 2}
    (b : EndpointSimplePath doubleChainGraph (.cut 0) v)
    {i : ℕ} (hi : 2 * (i + 1) ≤ doubleChainVertPos v)
    {p : DoubleChainPoint} (hplo : 2 * (i : ℝ) ≤ p.val.1) (hphi : p.val.1 ≤ 2 * (i : ℝ) + 2) :
    ∃ q ∈ doubleChainPathSet b, dist p q ≤ 1 := by
  have hcut_i : doubleChainCutPt i ∈ doubleChainPathSet b :=
    doubleChainVertPt_mem_pathSet_of_mem_support b
      (doubleChain_walk_hits_cut b.1 i (by simp [doubleChainVertPos]) (by omega))
  have hcut_i1 : doubleChainCutPt (i + 1) ∈ doubleChainPathSet b :=
    doubleChainVertPt_mem_pathSet_of_mem_support b
      (doubleChain_walk_hits_cut b.1 (i + 1) (by simp [doubleChainVertPos]) hi)
  by_cases hmid : p.val.1 ≤ 2 * (i : ℝ) + 1
  · exact ⟨doubleChainCutPt i, hcut_i, by
      rw [doubleChainDist_cutPt, abs_of_nonneg (by linarith)]; linarith⟩
  · exact ⟨doubleChainCutPt (i + 1), hcut_i1, by
      rw [doubleChainDist_cutPt]; push_cast; rw [abs_of_nonpos (by linarith)]; linarith⟩

/-- **Section 7, Remark 3 (first bound, p. 14)**: for $v = v_{2n}$ (`cut n`), any two simple paths
$\gamma, \delta \in P_v(\Gamma)$ have Hausdorff distance at most $1$. -/
theorem doubleChainHausdorff_cut_le_one (n : ℕ)
    (γ δ : EndpointSimplePath doubleChainGraph (.cut 0) (.cut n)) :
    @dist _ (doubleChainHausdorffMetric (.cut n)).toDist γ δ ≤ 1 := by
  rw [doubleChainHausdorffMetric_dist_eq]
  have hside : ∀ a b : EndpointSimplePath doubleChainGraph (.cut 0) (.cut n),
      ∀ p ∈ doubleChainPathSet a, ∃ q ∈ doubleChainPathSet b, dist p q ≤ 1 := by
    intro a b p hp
    rcases hp with rfl | hpU
    · exact ⟨doubleChainCutPt 0, doubleChainCutPt_zero_mem_pathSet b, by simp⟩
    · simp only [Set.mem_iUnion] at hpU; obtain ⟨⟨i, j, m⟩, he, hpe⟩ := hpU
      have hi_lt : i < n := doubleChain_path_edge_block_lt a.1 a.2 n (by simp [doubleChainVertPos])
        (by simp [doubleChainVertPos]) ((EndpointSimplePath.mem_edgeFinset_iff a _).mp he)
      have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
      have hm1 : (m.1 : ℝ) ≤ 1 := by exact_mod_cast (by have := m.2; omega : m.1 ≤ 1)
      exact doubleChain_exists_cutPt_dist_le_one b (by simp [doubleChainVertPos]; omega)
        (by linarith [hpe.1]) (by linarith [hpe.2.1])
  exact Metric.hausdorffDist_le_of_mem_dist zero_le_one (hside γ δ) (hside δ γ)

/-- **Section 7, Remark 3 (second bound, p. 14)**: for $v = v_{2n+1, \pm}$ (`inner n j₀ m₀`), any
two simple paths $\gamma, \delta \in P_v(\Gamma)$ have Hausdorff distance at most $\frac{3}{2}$. -/
theorem doubleChainHausdorff_inner_le_three_halves (n : ℕ) (j₀ : Fin 2)
    (m₀ : Fin (2 * (n + 1) - 2 * n - 1))
    (γ δ : EndpointSimplePath doubleChainGraph (.cut 0) (.inner n j₀ m₀)) :
    @dist _ (doubleChainHausdorffMetric (.inner n j₀ m₀)).toDist γ δ ≤ 3 / 2 := by
  rw [doubleChainHausdorffMetric_dist_eq]
  have hside : ∀ a b : EndpointSimplePath doubleChainGraph (.cut 0) (.inner n j₀ m₀),
      ∀ p ∈ doubleChainPathSet a, ∃ q ∈ doubleChainPathSet b, dist p q ≤ 3 / 2 := by
    intro a b p hp
    rcases hp with rfl | hpU
    · exact ⟨doubleChainCutPt 0, doubleChainCutPt_zero_mem_pathSet b, by norm_num⟩
    · simp only [Set.mem_iUnion] at hpU; obtain ⟨⟨i, j, m⟩, he, hpe⟩ := hpU
      have hi_lt : i < n + 1 :=
        doubleChain_path_edge_block_lt a.1 a.2 (n + 1) (by simp [doubleChainVertPos])
          (by simp [doubleChainVertPos]) ((EndpointSimplePath.mem_edgeFinset_iff a _).mp he)
      have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
      have hm1 : (m.1 : ℝ) ≤ 1 := by exact_mod_cast (by have := m.2; omega : m.1 ≤ 1)
      have hplo : 2 * (i : ℝ) ≤ p.val.1 := by linarith [hpe.1]
      have hphi : p.val.1 ≤ 2 * (i : ℝ) + 2 := by linarith [hpe.2.1]
      by_cases hin : i < n
      · obtain ⟨q, hqb, hqle⟩ := doubleChain_exists_cutPt_dist_le_one b
          (by simp [doubleChainVertPos]; omega) hplo hphi
        exact ⟨q, hqb, hqle.trans (by norm_num)⟩
      · have hi_eq : i = n := by omega
        rw [hi_eq] at hplo hphi
        have hcut_n : doubleChainCutPt n ∈ doubleChainPathSet b :=
          doubleChainVertPt_mem_pathSet_of_mem_support b
            (doubleChain_walk_hits_cut b.1 n (by simp [doubleChainVertPos])
              (by simp [doubleChainVertPos]))
        have hinner_n : doubleChainInnerPt n j₀ ∈ doubleChainPathSet b :=
          doubleChainVertPt_mem_pathSet_of_mem_support b b.1.end_mem_support
        by_cases hle : p.val.1 ≤ 2 * (n : ℝ) + 3 / 2
        · exact ⟨doubleChainCutPt n, hcut_n, by
            rw [doubleChainDist_cutPt, abs_of_nonneg (by linarith)]; linarith⟩
        · refine ⟨doubleChainInnerPt n j₀, hinner_n, ?_⟩
          rw [DoubleChainPoint.dist_eq]
          by_cases hopp : ∃ k : ℕ, doubleChainOppositeInBlock p (doubleChainInnerPt n j₀) k
          · obtain ⟨k, hk⟩ := hopp
            have h1' : 2 * (k : ℝ) < 2 * (n : ℝ) + 1 := hk.2.2.1
            have h2' : 2 * (n : ℝ) + 1 < 2 * (k : ℝ) + 2 := hk.2.2.2.1
            have h1 : 2 * k < 2 * n + 1 := by exact_mod_cast h1'
            have h2 : 2 * n + 1 < 2 * k + 2 := by exact_mod_cast h2'
            have hkn : k = n := by omega
            subst hkn; rw [doubleChainDist_of_opposite hk]
            exact (min_le_right _ _).trans (by dsimp [doubleChainInnerPt]; linarith)
          · push Not at hopp; rw [doubleChainDist_of_not_opposite hopp]
            dsimp only [doubleChainInnerPt]; rw [abs_of_nonneg (by linarith)]; linarith
  exact Metric.hausdorffDist_le_of_mem_dist (by norm_num) (hside γ δ) (hside δ γ)

/-- **Section 7, Remark 3 (uniform diameter bound, p. 14)**: every component $P_v(\Gamma)$ of
`doubleChainGraph` has Hausdorff diameter at most $3$ (in fact at most $\frac{3}{2}$). -/
theorem doubleChainHausdorff_le_three (v : GammaKLVert (fun i ↦ 2 * i) 2)
    (γ δ : EndpointSimplePath doubleChainGraph (.cut 0) v) :
    @dist _ (doubleChainHausdorffMetric v).toDist γ δ ≤ 3 := by
  cases v with
  | cut n => exact (doubleChainHausdorff_cut_le_one n γ δ).trans (by norm_num)
  | inner n j₀ m₀ =>
    exact (doubleChainHausdorff_inner_le_three_halves n j₀ m₀ γ δ).trans (by norm_num)

end HausdorffBounds

/-! ## Section 4: Coarse Disjoint Union Under the Hausdorff Metric -/

section HausdorffCoarseUnion

/-- Coarse disjoint union data for $P(\Gamma)$ of `doubleChainGraph` with Hausdorff metric. -/
abbrev DoubleChainHausdorffData : Type :=
  @CoarseDisjointUnionData doubleChainGraph.vertexSet
    (fun v ↦ EndpointSimplePath doubleChainGraph (.cut 0) v.1)
    (fun v ↦ (doubleChainHausdorffMetric v.1).toPseudoMetricSpace)

/-- Carrier type of $P(\Gamma)$ of `doubleChainGraph` with the Hausdorff metric. -/
abbrev DoubleChainHausdorffSpace (D : DoubleChainHausdorffData) : Type :=
  @CoarseDisjointUnion doubleChainGraph.vertexSet
    (fun v ↦ EndpointSimplePath doubleChainGraph (.cut 0) v.1)
    (fun v ↦ (doubleChainHausdorffMetric v.1).toPseudoMetricSpace) D

/-- `MetricSpace` structure on `DoubleChainHausdorffSpace D`. -/
@[instance_reducible]
noncomputable def DoubleChainHausdorffSpace.metricSpace (D : DoubleChainHausdorffData) :
    MetricSpace (DoubleChainHausdorffSpace D) :=
  @CoarseDisjointUnion.metricSpace doubleChainGraph.vertexSet
    (fun v ↦ EndpointSimplePath doubleChainGraph (.cut 0) v.1)
    (fun v ↦ doubleChainHausdorffMetric v.1) D

private lemma doubleChainCut_mem_vertexSet (n : ℕ) :
    GammaKLVert.cut n ∈ doubleChainGraph.vertexSet := by
  have h := (gammaKL_isLink_step (fun t ↦ 2 * t) 2 n 0 ⟨0, by omega⟩).left_mem
  rwa [gammaKLBranchVert_zero] at h

/-- Non-vacuity: coarse disjoint union data for `DoubleChainHausdorffSpace` exists. -/
theorem exists_doubleChainHausdorff_data : Nonempty DoubleChainHausdorffData := by
  classical
  let _ : ∀ v : doubleChainGraph.vertexSet,
      PseudoMetricSpace (EndpointSimplePath doubleChainGraph (.cut 0) v.1) :=
    fun v ↦ (doubleChainHausdorffMetric v.1).toPseudoMetricSpace
  have hconn : doubleChainGraph.Connected := gammaKL_connected (fun _ _ h ↦ by omega) le_rfl
  have hbase : ∀ v : doubleChainGraph.vertexSet,
      Nonempty (EndpointSimplePath doubleChainGraph (.cut 0) v.1) := fun v ↦
    let ⟨p, hp⟩ := (hconn.reachable (doubleChainCut_mem_vertexSet 0) v.2).exists_isPath; ⟨⟨p, hp⟩⟩
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat doubleChainGraph.vertexSet
  let sep : doubleChainGraph.vertexSet → doubleChainGraph.vertexSet → ℝ :=
    fun u w ↦ if u = w then 0 else ((e u + e w + 1 : ℕ) : ℝ)
  have hnn : ∀ u w, 0 ≤ sep u w := fun u w ↦ by dsimp only [sep]; split_ifs <;> positivity
  refine ⟨⟨fun v ↦ Classical.choice (hbase v), sep, fun u ↦ by simp [sep], ?_, hnn, ?_, ?_, ?_⟩⟩
  · intro u w; by_cases h : u = w
    · subst h; simp [sep]
    · simp only [sep, h, Ne.symm h, ↓reduceIte]; push_cast; ring
  · intro u w huw; simp only [sep, huw, ↓reduceIte]; exact_mod_cast Nat.succ_pos (e u + e w)
  · intro u v w
    by_cases huw : u = w
    · subst huw; simp only [sep, ↓reduceIte]; linarith [hnn u v, hnn v u]
    · by_cases huv : u = v
      · subst huv; simp [sep, huw]
      · by_cases hvw : v = w
        · subst hvw; simp [sep, huw]
        · simp only [sep, huw, huv, hvw, ↓reduceIte]
          exact_mod_cast (by omega : e u + e w + 1 ≤ (e u + e v + 1) + (e v + e w + 1))
  · intro M
    let N : ℕ := Nat.floor (max M 0) + 1
    let boxF : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
    refine ((Finset.finite_toSet boxF).preimage (he_inj.prodMap he_inj).injOn).subset ?_
    rintro ⟨u, w⟩ ⟨huw, hle⟩; simp only [sep, huw, ↓reduceIte] at hle
    have hfl : e u + e w + 1 ≤ Nat.floor (max M 0) :=
      Nat.le_floor (by exact_mod_cast hle.trans (le_max_left M 0))
    simp only [Set.mem_preimage, Prod.map_apply, boxF, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, N]; omega

private def doubleChainWalkOfBits :
    ∀ (n : ℕ), (Fin n → Fin 2) → doubleChainGraph.Walk (.cut 0) (.cut n)
  | 0, _ => Graph.Walk.nil
  | n + 1, x => (doubleChainWalkOfBits n (fun i ↦ x i.castSucc)).append
      (gammaKLBranchWalk (fun t ↦ 2 * t) 2 n (x (Fin.last n)) (by omega))

private lemma doubleChainWalkOfBits_support_pos (n : ℕ) (x : Fin n → Fin 2)
    {w : GammaKLVert (fun t ↦ 2 * t) 2} (hw : w ∈ (doubleChainWalkOfBits n x).support) :
    doubleChainVertPos w ≤ 2 * n := by
  induction n with
  | zero =>
    simp only [doubleChainWalkOfBits, Graph.Walk.support_nil, List.mem_singleton] at hw
    subst hw; simp [doubleChainVertPos]
  | succ n ih =>
    simp only [doubleChainWalkOfBits, Graph.Walk.support_append, List.mem_append] at hw
    rcases hw with hw1 | hw2
    · exact (ih _ hw1).trans (by omega)
    · have hw2' := List.mem_of_mem_tail hw2; rw [gammaKLBranchWalk_support] at hw2'
      rcases hw2' with rfl | rfl | ⟨_, rfl⟩ <;> simp only [doubleChainVertPos] <;> omega

private lemma doubleChainWalkOfBits_isPath (n : ℕ) (x : Fin n → Fin 2) :
    (doubleChainWalkOfBits n x).IsPath := by
  induction n with
  | zero => simp [doubleChainWalkOfBits]
  | succ n ih =>
    rw [Graph.Walk.isPath_def, doubleChainWalkOfBits, Graph.Walk.support_append, List.nodup_append]
    have hbw := gammaKLBranchWalk_isPath (fun t ↦ 2 * t) 2 n (x (Fin.last n)) (by omega)
    refine ⟨(Graph.Walk.isPath_def _).mp (ih _),
      ((Graph.Walk.isPath_def _).mp hbw).tail, fun v hv w hw hEq ↦ ?_⟩
    subst hEq
    have hv_le := doubleChainWalkOfBits_support_pos n (fun i ↦ x i.castSucc) hv
    have hw_ne : v ≠ .cut n := by
      have hnd := (Graph.Walk.isPath_def _).mp hbw
      cases hwalk : gammaKLBranchWalk (fun t ↦ 2 * t) 2 n (x (Fin.last n)) (by omega) with
      | cons _ _ _ =>
        rw [hwalk, Graph.Walk.support_cons, List.nodup_cons] at hnd
        rw [hwalk, Graph.Walk.support_cons, List.tail_cons] at hw
        rintro rfl; exact hnd.1 hw
    have hw_mem := List.mem_of_mem_tail hw; rw [gammaKLBranchWalk_support] at hw_mem
    rcases hw_mem with rfl | rfl | ⟨_, rfl⟩
    · exact hw_ne rfl
    · simp only [doubleChainVertPos] at hv_le; omega
    · simp only [doubleChainVertPos] at hv_le; omega

private lemma doubleChainWalkOfBits_mem_edges (n : ℕ) :
    ∀ (x : Fin n → Fin 2) (i : Fin n) (j : Fin 2),
      GammaKLEdge.step i.1 j ⟨0, by omega⟩ ∈ (doubleChainWalkOfBits n x).edges ↔ j = x i := by
  induction n with
  | zero => intro _ i _; exact Fin.elim0 i
  | succ n ih =>
    intro x i j; refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [doubleChainWalkOfBits, Graph.Walk.edges_append, List.mem_append, Fin.val_last]
      have hnot_l : GammaKLEdge.step n j ⟨0, by omega⟩ ∉
          (doubleChainWalkOfBits n (fun k ↦ x k.castSucc)).edges := fun hmem ↦ by
        have hlt := doubleChain_path_edge_block_lt _ (doubleChainWalkOfBits_isPath n _) n
          (by simp [doubleChainVertPos]) (by simp [doubleChainVertPos]) hmem; omega
      simp only [hnot_l, false_or, ← mem_walkEdgeFinset_iff, gammaKLBranchWalk_edgeFinset,
        mem_gammaKLBranchEdges_iff]
      exact ⟨fun ⟨_, h⟩ ↦ by cases h; rfl, fun h ↦ h ▸ ⟨⟨0, by omega⟩, rfl⟩⟩
    · simp only [doubleChainWalkOfBits, Graph.Walk.edges_append, List.mem_append, Fin.val_castSucc]
      have hnot_r : GammaKLEdge.step i.1 j ⟨0, by omega⟩ ∉
          (gammaKLBranchWalk (fun t ↦ 2 * t) 2 n (x (Fin.last n)) (by omega)).edges := by
        rw [← mem_walkEdgeFinset_iff, gammaKLBranchWalk_edgeFinset, mem_gammaKLBranchEdges_iff]
        rintro ⟨_, h⟩; injection h with hi; omega
      simp only [hnot_r, or_false]; exact ih (fun k ↦ x k.castSucc) i j

/-- **Section 7, Remark 3 (failure of bounded geometry, p. 14)**: $P(\Gamma)$ of `doubleChainGraph`
with the Hausdorff metric does not have bounded geometry (balls of radius $2$ around paths in
$P_{v_{2n}}(\Gamma)$ contain at least $2^n$ distinct simple paths). -/
theorem doubleChainHausdorff_not_hasBoundedGeometry (D : DoubleChainHausdorffData) :
    ¬ @HasBoundedGeometry (DoubleChainHausdorffSpace D)
      (DoubleChainHausdorffSpace.metricSpace D).toPseudoMetricSpace := by
  let _ : MetricSpace (DoubleChainHausdorffSpace D) := DoubleChainHausdorffSpace.metricSpace D
  let _ : ∀ v : doubleChainGraph.vertexSet,
      MetricSpace (EndpointSimplePath doubleChainGraph (.cut 0) v.1) :=
    fun v ↦ doubleChainHausdorffMetric v.1
  rw [hasBoundedGeometry_iff]; push Not; refine ⟨2, by norm_num, fun C ↦ ?_⟩
  let vn : doubleChainGraph.vertexSet := ⟨.cut C, doubleChainCut_mem_vertexSet C⟩
  let f : (Fin C → Fin 2) → DoubleChainHausdorffSpace D :=
    fun x ↦ ⟨vn, ⟨doubleChainWalkOfBits C x, doubleChainWalkOfBits_isPath C x⟩⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hEq : doubleChainWalkOfBits C x = doubleChainWalkOfBits C y :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
    funext i; exact (doubleChainWalkOfBits_mem_edges C y i (x i)).mp
      (hEq ▸ (doubleChainWalkOfBits_mem_edges C x i (x i)).mpr rfl)
  let x₀ : DoubleChainHausdorffSpace D := f (fun _ ↦ 0)
  have hsub : Set.range f ⊆ openBall 2 x₀ := by
    rintro _ ⟨x, rfl⟩; rw [mem_openBall_iff]
    have hdist : dist x₀ (f x) =
        @dist _ (doubleChainHausdorffMetric (.cut C)).toDist
          ⟨doubleChainWalkOfBits C (fun _ ↦ 0), doubleChainWalkOfBits_isPath C (fun _ ↦ 0)⟩
          ⟨doubleChainWalkOfBits C x, doubleChainWalkOfBits_isPath C x⟩ := by
      rw [CoarseDisjointUnion.metric_dist_eq]; exact coarseDisjointUnionDist_same D vn _ _
    rw [hdist]; exact lt_of_le_of_lt (doubleChainHausdorff_cut_le_one C _ _) (by norm_num)
  refine ⟨x₀, fun hfin ↦ ?_⟩
  have hcard : (Set.range f).ncard = 2 ^ C := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card]; simp
  have hle : 2 ^ C ≤ (openBall 2 x₀).ncard := hcard ▸ Set.ncard_le_ncard hsub hfin
  have hpow : C < 2 ^ C := Nat.lt_two_pow_self; omega

/-- **Section 7, Remark 3 (weight-free property A, p. 14)**: $P(\Gamma)$ of `doubleChainGraph`
with the Hausdorff metric has weight-free property $\mathrm{A}$. -/
theorem doubleChainHausdorff_hasWeightFreePropertyA (D : DoubleChainHausdorffData)
    [DecidableEq (DoubleChainHausdorffSpace D)] :
    @HasWeightFreePropertyA (DoubleChainHausdorffSpace D)
      (DoubleChainHausdorffSpace.metricSpace D).toPseudoMetricSpace _ := by
  let _ : ∀ v : doubleChainGraph.vertexSet,
      MetricSpace (EndpointSimplePath doubleChainGraph (.cut 0) v.1) :=
    fun v ↦ doubleChainHausdorffMetric v.1
  have hwf := hasWeightFreePropertyA_coarseDisjointUnion_of_uniform_diam D
    (B := 3) (by norm_num) (fun v γ δ ↦ doubleChainHausdorff_le_three v.1 γ δ)
  rw [@hasWeightFreePropertyA_iff (DoubleChainHausdorffSpace D)
      (CoarseDisjointUnion.pseudoMetricSpace D) _] at hwf
  rw [@hasWeightFreePropertyA_iff (DoubleChainHausdorffSpace D)
      (DoubleChainHausdorffSpace.metricSpace D).toPseudoMetricSpace _]
  intro R hR ε hε; obtain ⟨S, hS, A, hne, hsym, hball⟩ := hwf R hR ε hε
  refine ⟨S, hS, A, hne, fun x y hxy ↦ hsym x y ?_, fun x z hz ↦ ?_⟩
  · rw [CoarseDisjointUnion.dist_eq]; rwa [CoarseDisjointUnion.metric_dist_eq] at hxy
  · rw [@mem_openBall_iff (DoubleChainHausdorffSpace D)
        (DoubleChainHausdorffSpace.metricSpace D).toPseudoMetricSpace,
      CoarseDisjointUnion.metric_dist_eq]
    simpa only [@mem_openBall_iff (DoubleChainHausdorffSpace D)
      (CoarseDisjointUnion.pseudoMetricSpace D), CoarseDisjointUnion.dist_eq] using hball x z hz

/-- **Section 7, Remark 3 (Yu's property A, p. 14)**: $P(\Gamma)$ of `doubleChainGraph` with the
Hausdorff metric has Yu's property $\mathrm{A}$ while failing bounded geometry. -/
theorem doubleChainHausdorff_hasPropertyA (D : DoubleChainHausdorffData)
    [DecidableEq (DoubleChainHausdorffSpace D)] :
    @HasPropertyA (DoubleChainHausdorffSpace D)
      (DoubleChainHausdorffSpace.metricSpace D).toPseudoMetricSpace _ := by
  let _ : PseudoMetricSpace (DoubleChainHausdorffSpace D) :=
    (DoubleChainHausdorffSpace.metricSpace D).toPseudoMetricSpace
  exact (doubleChainHausdorff_hasWeightFreePropertyA D).hasPropertyA

end HausdorffCoarseUnion

end Papers.arxiv_2511_15855
