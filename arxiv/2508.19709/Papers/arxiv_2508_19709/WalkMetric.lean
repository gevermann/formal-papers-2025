module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, A. González Cortés, E. A. Sánchez
   Pérez, S. Sanjuan, "Metric spaces of walks and Lipschitz duality on graphs", arXiv:2508.19709
   (v1), https://arxiv.org/abs/2508.19709v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.Instances.Nat

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Metric Space of Infinite Walks on a Graph

This module formalizes Section 1 (preliminaries on connected bounded graphs) and Section 2 of
R. Arnau, A. González Cortés, E. A. Sánchez Pérez, and S. Sanjuan,
*Metric spaces of walks and Lipschitz duality on graphs* (`arXiv:2508.19709v1`).

## Main declarations

- `Papers.arxiv_2508_19709.IsGraphBounded`: diameter bound `∀ u v : V, G.dist u v ≤ D` on a
  simple graph `G`.
- `Papers.arxiv_2508_19709.completeSpace_withGraphDist`: completeness of `G.WithGraphDist`
  (the shortest-path metric space on a connected graph `G`).
- `Papers.arxiv_2508_19709.isGraphBounded_iff_isBounded`: equivalence between `∃ D, IsGraphBounded
  G D` and bornological boundedness of `Set.univ : Set G.WithGraphDist`.
- `Papers.arxiv_2508_19709.GraphWalk`: the set $W(G)$ of infinite walks $w : \mathbb{N} \to V$
  satisfying $d(w(i), w(i + 1)) \le 1$, together with `GraphWalk.toWithGraphDistSeq`.
- `Papers.arxiv_2508_19709.WeightSeq`: normalized positive weight sequences
  $\tau : \mathbb{N} \to \mathbb{R}$ with $\tau_i > 0$ and $\sum_{i=0}^\infty \tau_i = 1$.
- `Papers.arxiv_2508_19709.walkDist`, `Papers.arxiv_2508_19709.walkMetricSpace`:
  the weighted metric $d_\tau(w, u) = \sum_{i=0}^\infty \tau_i \, d(w(i), u(i))$ on $W(G)$.
- `GraphWalk.nonconst_walk_iff_lipschitzSeminorm_eq_one`: characterization of nonconstant walks
  as $S_{\mathrm{Lip}}(G)$.
- `GraphWalk.mem_walk_iff_lipschitzSeminorm_le_one`: identification of $W(G)$ with
  $B_{\mathrm{Lip}}(G)$.
- `Papers.arxiv_2508_19709.completeSpace_walkMetricSpace`: completeness of
  $(W(G), d_\tau)$ for connected bounded graphs.
- `Papers.arxiv_2508_19709.IsEventuallyConstantWalk`,
  `Papers.arxiv_2508_19709.eventuallyConstant_iff_tendsto_dist`,
  `Papers.arxiv_2508_19709.not_isClosed_eventuallyConstant`: characterization of eventually
  constant walks and counterexample showing that the limit of eventually constant walks need not
  be eventually constant.

## Source correspondence

- `arXivMetWalks.tex` (`arXiv:2508.19709v1`), Section 1 (graph metric preliminaries) and Section 2:
  - Section 1 (line 216): `completeSpace_withGraphDist`, `IsGraphBounded`,
    `isGraphBounded_iff_isBounded`.
  - `\label{le1}`: `GraphWalk.nonconst_walk_iff_lipschitzSeminorm_eq_one`.
  - `\label{prop:walklip}`: `GraphWalk.mem_walk_iff_lipschitzSeminorm_le_one`.
  - `\label{prop:com}`: `walkDist`, `walkMetricSpace`, `completeSpace_walkMetricSpace`.
  - Section 2 unlabelled lemma & example (lines 302–339): `eventuallyConstant_iff_tendsto_dist`,
    `not_isClosed_eventuallyConstant`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_19709

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### Graph Shortest-Path Metric Space -/

section GraphMetric

/-- Diameter bound on a graph `G`: every pair of vertices has shortest-path distance at most `D`. -/
@[expose]
def IsGraphBounded {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ u v : V, G.dist u v ≤ D

/-- Definitional unfolding of `IsGraphBounded`. -/
theorem isGraphBounded_def {V : Type*} (G : SimpleGraph V) (D : ℕ) :
    IsGraphBounded G D = ∀ u v : V, G.dist u v ≤ D :=
  rfl

variable {V : Type*} {G : SimpleGraph V}

/-- Every connected graph endowed with its shortest-path metric `G.WithGraphDist` is a complete
metric space (Section 1, line 216). -/
theorem completeSpace_withGraphDist [hconn : Fact G.Connected] :
    CompleteSpace G.WithGraphDist := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_nhds.mpr fun U hU _ ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt : (G.dist (u n).toVert (u N).toVert : ℝ) < 1 := by
    simpa [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] using hN n hn N le_rfl
  have heq : u n = u N := SimpleGraph.WithGraphDist.ext
    (hconn.out.dist_eq_zero_iff.mp (Nat.lt_one_iff.mp (by exact_mod_cast hlt)))
  rwa [heq]

/-- If `G` is connected, then `IsGraphBounded G D` holds for some `D : ℕ` if and only if
`(Set.univ : Set G.WithGraphDist)` is bornologically bounded. -/
theorem isGraphBounded_iff_isBounded [Fact G.Connected] :
    (∃ D : ℕ, IsGraphBounded G D) ↔ Bornology.IsBounded (Set.univ : Set G.WithGraphDist) := by
  constructor
  · rintro ⟨D, hD⟩
    refine Metric.isBounded_iff.mpr ⟨(D : ℝ), fun x _ y _ ↦ ?_⟩
    rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    exact_mod_cast hD x.toVert y.toVert
  · intro hb
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb
    obtain ⟨D, hD⟩ := exists_nat_ge (max C 0)
    refine ⟨D, fun u v ↦ ?_⟩
    have h := hC (x := .ofVert u) (mem_univ _) (y := .ofVert v) (mem_univ _)
    rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at h
    exact_mod_cast (h.trans (le_max_left _ _)).trans hD

end GraphMetric

/-! ### Infinite Walks and Lipschitz Characterization -/

section Walks

/-- An infinite walk $w : \mathbb{N} \to V$ on `G` (where self-loops $(v, v) \in E$ are allowed at
every vertex, so consecutive vertices satisfy `G.Adj (w i) (w (i + 1)) ∨ w i = w (i + 1)`). -/
structure GraphWalk {V : Type*} (G : SimpleGraph V) where
  /-- Underlying sequence of vertices. -/
  toFun : ℕ → V
  /-- Step condition: consecutive vertices are adjacent or equal. -/
  step' : ∀ i : ℕ, G.Adj (toFun i) (toFun (i + 1)) ∨ toFun i = toFun (i + 1)

namespace GraphWalk

variable {V : Type*} {G : SimpleGraph V}

instance : FunLike (GraphWalk G) ℕ V where
  coe := GraphWalk.toFun
  coe_injective w₁ w₂ h := by cases w₁; cases w₂; cases h; rfl

@[ext]
theorem ext {w₁ w₂ : GraphWalk G} (h : ∀ i : ℕ, w₁ i = w₂ i) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

@[simp]
theorem coe_mk (f : ℕ → V) (hf : ∀ i : ℕ, G.Adj (f i) (f (i + 1)) ∨ f i = f (i + 1)) :
    (GraphWalk.mk f hf : ℕ → V) = f :=
  rfl

theorem step (w : GraphWalk G) (i : ℕ) : G.Adj (w i) (w (i + 1)) ∨ w i = w (i + 1) :=
  w.step' i

/-- Step distance bound: consecutive vertices of a walk have `G.dist (w i) (w (i + 1)) ≤ 1`. -/
theorem dist_succ_le_one (w : GraphWalk G) (i : ℕ) : G.dist (w i) (w (i + 1)) ≤ 1 := by
  rcases w.step i with hadj | heq
  · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
  · simp [heq]

/-- Construct an infinite walk on a connected graph from `∀ i, G.dist (f i) (f (i + 1)) ≤ 1`. -/
def ofDistSuccLeOne [hconn : Fact G.Connected] (f : ℕ → V)
    (hf : ∀ i : ℕ, G.dist (f i) (f (i + 1)) ≤ 1) : GraphWalk G where
  toFun := f
  step' i := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hf i) with h0 | h1'
    · exact Or.inr (hconn.out.dist_eq_zero_iff.mp h0)
    · exact Or.inl (SimpleGraph.dist_eq_one_iff_adj.mp h1')

@[simp]
theorem ofDistSuccLeOne_apply [Fact G.Connected] (f : ℕ → V)
    (hf : ∀ i : ℕ, G.dist (f i) (f (i + 1)) ≤ 1) (i : ℕ) :
    ofDistSuccLeOne f hf i = f i := by unfold ofDistSuccLeOne; rfl

/-- Constant walk remaining at a single vertex `v : V`. -/
def const (v : V) : GraphWalk G where
  toFun _ := v
  step' _ := Or.inr rfl

@[simp]
theorem const_apply (v : V) (i : ℕ) : const (G := G) v i = v := by unfold const; rfl

/-- Extend a finite `G.Walk u v` to an infinite `GraphWalk G` by remaining at `v` after
`p.length` steps. -/
def ofWalk {u v : V} (p : G.Walk u v) : GraphWalk G where
  toFun i := p.getVert i
  step' i := by
    by_cases hi : i < p.length
    · exact Or.inl (p.adj_getVert_succ hi)
    · push Not at hi
      rw [p.getVert_of_length_le hi, p.getVert_of_length_le (Nat.le_succ_of_le hi)]
      exact Or.inr rfl

@[simp]
theorem ofWalk_zero {u v : V} (p : G.Walk u v) : ofWalk p 0 = u :=
  p.getVert_zero

@[simp]
theorem ofWalk_length {u v : V} (p : G.Walk u v) : ofWalk p p.length = v :=
  p.getVert_length

theorem ofWalk_of_length_le {u v : V} (p : G.Walk u v) {i : ℕ} (hi : p.length ≤ i) :
    ofWalk p i = v :=
  p.getVert_of_length_le hi

private theorem nat_dist_succ (i : ℕ) : dist i (i + 1) = 1 := by
  rw [Nat.dist_eq, Nat.cast_add, Nat.cast_one, abs_sub_comm]
  simp

/-- Equation: for every walk `w` on a connected graph `G` and all
`i, j : ℕ`, `(G.dist (w i) (w j) : ℝ) ≤ dist i j`. -/
theorem dist_le_dist [hconn : Fact G.Connected] (w : GraphWalk G) (i j : ℕ) :
    (G.dist (w i) (w j) : ℝ) ≤ dist i j := by
  suffices h : ∀ m k : ℕ, G.dist (w m) (w (m + k)) ≤ k by
    have hadd : ∀ m k : ℕ, (G.dist (w m) (w (m + k)) : ℝ) ≤ dist m (m + k) := fun m k ↦ by
      have hd : dist m (m + k) = (k : ℝ) := by
        rw [Nat.dist_eq, Nat.cast_add, abs_sub_comm]; simp
      rw [hd]
      exact_mod_cast h m k
    rcases le_total i j with hij | hji
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; exact hadd i k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [SimpleGraph.dist_comm, dist_comm]; exact hadd j k
  intro m k
  induction k with
  | zero => simp
  | succ k ih =>
    calc G.dist (w m) (w (m + (k + 1)))
      _ ≤ G.dist (w m) (w (m + k)) + G.dist (w (m + k)) (w (m + k + 1)) :=
        hconn.out.dist_triangle
      _ ≤ k + 1 := Nat.add_le_add ih (w.dist_succ_le_one (m + k))

/-- View a walk `w : GraphWalk G` as a sequence `ℕ → G.WithGraphDist`. -/
def toWithGraphDistSeq (w : GraphWalk G) : ℕ → G.WithGraphDist :=
  fun i ↦ .ofVert (w i)

/-- Definitional unfolding of `GraphWalk.toWithGraphDistSeq`. -/
theorem toWithGraphDistSeq_def (w : GraphWalk G) :
    w.toWithGraphDistSeq = fun i ↦ .ofVert (w i) := by unfold toWithGraphDistSeq; rfl

@[simp]
theorem toWithGraphDistSeq_apply (w : GraphWalk G) (i : ℕ) :
    w.toWithGraphDistSeq i = .ofVert (w i) := by unfold toWithGraphDistSeq; rfl

theorem dist_toWithGraphDistSeq [Fact G.Connected] (w : GraphWalk G) (i j : ℕ) :
    dist (w.toWithGraphDistSeq i) (w.toWithGraphDistSeq j) = (G.dist (w i) (w j) : ℝ) := by
  simp [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]

/-- Every walk `w : GraphWalk G` is 1-Lipschitz into `G.WithGraphDist`. -/
theorem lipschitzWith_toWithGraphDistSeq [Fact G.Connected] (w : GraphWalk G) :
    LipschitzWith 1 w.toWithGraphDistSeq :=
  LipschitzWith.of_dist_le_mul fun i j ↦ by
    rw [NNReal.coe_one, one_mul, dist_toWithGraphDistSeq]
    exact w.dist_le_dist i j

/-- Every walk `w : GraphWalk G` has optimal Lipschitz seminorm at most `1`. -/
theorem lipschitzSeminorm_toWithGraphDistSeq_le_one [Fact G.Connected] (w : GraphWalk G) :
    Metric.lipschitzSeminorm w.toWithGraphDistSeq ≤ 1 :=
  Metric.lipschitzSeminorm_le_coe w.lipschitzWith_toWithGraphDistSeq

private theorem exists_ne_of_not_const {w : GraphWalk G} (hnc : ¬∃ v : V, ∀ i : ℕ, w i = v) :
    ∃ i : ℕ, w i ≠ w (i + 1) := by
  by_contra h
  push Not at h
  refine hnc ⟨w 0, fun i ↦ ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => rw [← h i, ih]

private theorem dist_toVert_succ_le_one [Fact G.Connected] {α : ℕ → G.WithGraphDist}
    (hlip : Metric.IsLipschitz α) (hnorm : Metric.lipschitzSeminorm α ≤ 1) (i : ℕ) :
    G.dist (α i).toVert (α (i + 1)).toVert ≤ 1 := by
  have h1 := Metric.dist_le_lipschitzSeminorm_mul_dist hlip i (i + 1)
  rw [nat_dist_succ, mul_one, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at h1
  exact_mod_cast h1.trans hnorm

/-- **Lemma 2.1**: on a connected graph `G`, a sequence `α : ℕ → G.WithGraphDist`
corresponds to a nonconstant walk in `GraphWalk G` if and only if `α` is Lipschitz with optimal
Lipschitz seminorm equal to `1` (the unit sphere $S_{\mathrm{Lip}}(G)$). -/
theorem nonconst_walk_iff_lipschitzSeminorm_eq_one [hconn : Fact G.Connected]
    (α : ℕ → G.WithGraphDist) :
    (∃ w : GraphWalk G, w.toWithGraphDistSeq = α ∧ ¬∃ v : V, ∀ i : ℕ, w i = v) ↔
      Metric.IsLipschitz α ∧ Metric.lipschitzSeminorm α = 1 := by
  constructor
  · rintro ⟨w, rfl, hnc⟩
    refine ⟨w.lipschitzWith_toWithGraphDistSeq.isLipschitz, le_antisymm ?_ ?_⟩
    · exact w.lipschitzSeminorm_toWithGraphDistSeq_le_one
    · obtain ⟨i, hi⟩ := exists_ne_of_not_const hnc
      have hd1 : G.dist (w i) (w (i + 1)) = 1 :=
        Nat.le_antisymm (w.dist_succ_le_one i) (hconn.out.pos_dist_of_ne hi)
      have h1 := Metric.dist_le_lipschitzSeminorm_mul_dist
        w.lipschitzWith_toWithGraphDistSeq.isLipschitz i (i + 1)
      rwa [dist_toWithGraphDistSeq, hd1, Nat.cast_one, nat_dist_succ, mul_one] at h1
  · rintro ⟨hlip, hnorm⟩
    let w : GraphWalk G := ofDistSuccLeOne (fun i ↦ (α i).toVert)
      (dist_toVert_succ_le_one hlip hnorm.le)
    refine ⟨w, funext fun i ↦ SimpleGraph.WithGraphDist.ofVert_toVert (α i), ?_⟩
    rintro ⟨v, hv⟩
    have hconst : α = fun _ ↦ .ofVert v := funext fun i ↦ by
      rw [← SimpleGraph.WithGraphDist.ofVert_toVert (α i)]
      exact congrArg SimpleGraph.WithGraphDist.ofVert (hv i)
    rw [hconst, Metric.lipschitzSeminorm_const] at hnorm
    norm_num at hnorm

/-- **Proposition 2.2**: on a connected graph `G`, the set of walks
`GraphWalk G` is identified with the closed unit ball
$B_{\mathrm{Lip}}(G) = \{\alpha : \mathbb{N} \to V \mid \|\alpha\|_{\mathrm{Lip}} \le 1\}$. -/
theorem mem_walk_iff_lipschitzSeminorm_le_one [Fact G.Connected] (α : ℕ → G.WithGraphDist) :
    (∃ w : GraphWalk G, w.toWithGraphDistSeq = α) ↔
      Metric.IsLipschitz α ∧ Metric.lipschitzSeminorm α ≤ 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.lipschitzWith_toWithGraphDistSeq.isLipschitz,
      w.lipschitzSeminorm_toWithGraphDistSeq_le_one⟩
  · rintro ⟨hlip, hnorm⟩
    exact ⟨ofDistSuccLeOne (fun i ↦ (α i).toVert) (dist_toVert_succ_le_one hlip hnorm),
      funext fun i ↦ SimpleGraph.WithGraphDist.ofVert_toVert (α i)⟩

end GraphWalk

end Walks

/-! ### Normalized Weight Sequences and Complete Walk Metric Space -/

section WeightedWalkMetric

/-- A positive weight sequence $\tau : \mathbb{N} \to \mathbb{R}$ normalized so that
$\sum_{i=0}^\infty \tau_i = 1$. -/
structure WeightSeq where
  /-- Sequence of weights. -/
  toFun : ℕ → ℝ
  /-- Strict positivity of every weight. -/
  pos' : ∀ i : ℕ, 0 < toFun i
  /-- Total mass normalization $\sum_{i=0}^\infty \tau_i = 1$. -/
  tsum_eq_one' : ∑' i : ℕ, toFun i = 1

namespace WeightSeq

instance : FunLike WeightSeq ℕ ℝ where
  coe := WeightSeq.toFun
  coe_injective τ₁ τ₂ h := by cases τ₁; cases τ₂; cases h; rfl

@[ext]
theorem ext {τ₁ τ₂ : WeightSeq} (h : ∀ i : ℕ, τ₁ i = τ₂ i) : τ₁ = τ₂ :=
  DFunLike.ext τ₁ τ₂ h

theorem pos (τ : WeightSeq) (i : ℕ) : 0 < τ i := τ.pos' i

theorem nonneg (τ : WeightSeq) (i : ℕ) : 0 ≤ τ i := (τ.pos i).le

theorem tsum_eq_one (τ : WeightSeq) : ∑' i : ℕ, τ i = 1 := τ.tsum_eq_one'

theorem summable (τ : WeightSeq) : Summable τ := by
  by_contra hns
  have h0 : ∑' i : ℕ, τ i = 0 := tsum_eq_zero_of_not_summable hns
  rw [τ.tsum_eq_one] at h0
  norm_num at h0

theorem le_one (τ : WeightSeq) (i : ℕ) : τ i ≤ 1 := by
  calc τ i
    _ ≤ ∑' j : ℕ, τ j := τ.summable.le_tsum i (fun j _ ↦ τ.nonneg j)
    _ = 1 := τ.tsum_eq_one

/-- Canonical dyadic weight sequence $\tau_i = 2^{-(i+1)}$ (corresponding to $2^{-i}$ for
$i \ge 1$). -/
noncomputable def geometricTwo : WeightSeq where
  toFun i := (1 / 2 : ℝ) ^ (i + 1)
  pos' _ := by positivity
  tsum_eq_one' := by
    have hgeom : ∑' i : ℕ, (1 / 2 : ℝ) ^ i = 2 := by
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    have hshift : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [hshift, hgeom]
    norm_num

@[simp]
theorem geometricTwo_apply (i : ℕ) : geometricTwo i = (1 / 2 : ℝ) ^ (i + 1) := by
  unfold geometricTwo; rfl

end WeightSeq

variable {V : Type*} {G : SimpleGraph V}

/-- Weighted distance $d_\tau(w, u) = \sum_{i=0}^\infty \tau_i \, d(w(i), u(i))$ between two
sequences `w u : ℕ → V`. -/
noncomputable def seqGraphDist (G : SimpleGraph V) (τ : WeightSeq) (w u : ℕ → V) : ℝ :=
  ∑' i : ℕ, τ i * (G.dist (w i) (u i) : ℝ)

theorem seqGraphDist_def (G : SimpleGraph V) (τ : WeightSeq) (w u : ℕ → V) :
    seqGraphDist G τ w u = ∑' i : ℕ, τ i * (G.dist (w i) (u i) : ℝ) := by
  unfold seqGraphDist; rfl

/-- Weighted distance $d_\tau(w, u) = \sum_{i=0}^\infty \tau_i \, d(w(i), u(i))$ between two walks
`w u : GraphWalk G`. -/
noncomputable def walkDist (τ : WeightSeq) (w u : GraphWalk G) : ℝ :=
  seqGraphDist G τ w u

theorem walkDist_def (τ : WeightSeq) (w u : GraphWalk G) :
    walkDist τ w u = ∑' i : ℕ, τ i * (G.dist (w i) (u i) : ℝ) := by
  unfold walkDist seqGraphDist; rfl

theorem summable_seqGraphDist (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (w u : ℕ → V) : Summable (fun i : ℕ ↦ τ i * (G.dist (w i) (u i) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _))
    (fun i ↦ ?_) (τ.summable.mul_right (D : ℝ))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD (w i) (u i)) (τ.nonneg i)

theorem seqGraphDist_le_bound (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (w u : ℕ → V) : seqGraphDist G τ w u ≤ (D : ℝ) := by
  calc seqGraphDist G τ w u
    _ ≤ ∑' i : ℕ, τ i * (D : ℝ) :=
      (summable_seqGraphDist τ hD w u).tsum_le_tsum
        (fun i ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast hD (w i) (u i)) (τ.nonneg i))
        (τ.summable.mul_right (D : ℝ))
    _ = (∑' i : ℕ, τ i) * (D : ℝ) := tsum_mul_right
    _ = (D : ℝ) := by rw [τ.tsum_eq_one, one_mul]

theorem seqGraphDist_nonneg (τ : WeightSeq) (w u : ℕ → V) : 0 ≤ seqGraphDist G τ w u :=
  tsum_nonneg fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)

@[simp]
theorem seqGraphDist_self (τ : WeightSeq) (w : ℕ → V) : seqGraphDist G τ w w = 0 := by
  simp [seqGraphDist]

theorem seqGraphDist_comm (τ : WeightSeq) (w u : ℕ → V) :
    seqGraphDist G τ w u = seqGraphDist G τ u w := by
  simp [seqGraphDist, SimpleGraph.dist_comm]

theorem seqGraphDist_triangle [hconn : Fact G.Connected] (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (w u z : ℕ → V) :
    seqGraphDist G τ w z ≤ seqGraphDist G τ w u + seqGraphDist G τ u z := by
  rw [seqGraphDist, seqGraphDist, seqGraphDist,
    ← (summable_seqGraphDist τ hD w u).tsum_add (summable_seqGraphDist τ hD u z)]
  refine (summable_seqGraphDist τ hD w z).tsum_le_tsum (fun i ↦ ?_)
    ((summable_seqGraphDist τ hD w u).add (summable_seqGraphDist τ hD u z))
  have htri : (G.dist (w i) (z i) : ℝ) ≤ (G.dist (w i) (u i) : ℝ) + (G.dist (u i) (z i) : ℝ) := by
    exact_mod_cast hconn.out.dist_triangle
  calc τ i * (G.dist (w i) (z i) : ℝ)
    _ ≤ τ i * ((G.dist (w i) (u i) : ℝ) + (G.dist (u i) (z i) : ℝ)) :=
      mul_le_mul_of_nonneg_left htri (τ.nonneg i)
    _ = τ i * (G.dist (w i) (u i) : ℝ) + τ i * (G.dist (u i) (z i) : ℝ) := mul_add _ _ _

/-- Stepwise domination: for every index `i`, `τ i * G.dist (w i) (u i) ≤ seqGraphDist G τ w u`. -/
theorem term_le_seqGraphDist (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (w u : ℕ → V) (i : ℕ) : τ i * (G.dist (w i) (u i) : ℝ) ≤ seqGraphDist G τ w u :=
  (summable_seqGraphDist τ hD w u).le_tsum i (fun j _ ↦ mul_nonneg (τ.nonneg j) (Nat.cast_nonneg _))

theorem eq_of_seqGraphDist_eq_zero [hconn : Fact G.Connected] (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {w u : ℕ → V} (h : seqGraphDist G τ w u = 0) :
    w = u := by
  funext i
  have hle : τ i * (G.dist (w i) (u i) : ℝ) ≤ 0 :=
    (term_le_seqGraphDist τ hD w u i).trans_eq h
  have hge : 0 ≤ τ i * (G.dist (w i) (u i) : ℝ) :=
    mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)
  rcases mul_eq_zero.mp (le_antisymm hle hge) with hτ | hd
  · exact absurd hτ (ne_of_gt (τ.pos i))
  · exact hconn.out.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp hd)

/-- **Proposition 2.3 (part 1)**: `(GraphWalk G, d_τ)` is a metric space for
every connected bounded graph `G` and normalized positive weight sequence `τ`. -/
@[instance_reducible]
noncomputable def walkMetricSpace [Fact G.Connected] (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) : MetricSpace (GraphWalk G) where
  dist := walkDist τ
  dist_self w := seqGraphDist_self τ w
  dist_comm w u := seqGraphDist_comm τ w u
  dist_triangle w u z := seqGraphDist_triangle τ hD w u z
  eq_of_dist_eq_zero h := GraphWalk.ext fun i ↦ congrFun (eq_of_seqGraphDist_eq_zero τ hD h) i
  edist_dist w u := by
    have hnonneg : 0 ≤ walkDist τ w u := seqGraphDist_nonneg τ w u
    rw [ENNReal.ofReal_eq_coe_nnreal hnonneg]

@[simp]
theorem walkMetricSpace_dist [Fact G.Connected] (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (w u : GraphWalk G) :
    @Dist.dist (GraphWalk G) (walkMetricSpace τ hD).toDist w u = walkDist τ w u := by
  unfold walkMetricSpace; rfl

private theorem seqGraphDist_le_mul_tsum_tail (τ : WeightSeq) {D M : ℕ}
    (hD : IsGraphBounded G D) {w₁ w₂ : ℕ → V} (hpre : ∀ i < M, w₁ i = w₂ i) :
    seqGraphDist G τ w₁ w₂ ≤ (D : ℝ) * ∑' i : ℕ, τ (i + M) := by
  have hsplit := (summable_seqGraphDist τ hD w₁ w₂).sum_add_tsum_nat_add M
  have hzero : ∑ i ∈ Finset.range M, τ i * (G.dist (w₁ i) (w₂ i) : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hpre i (Finset.mem_range.mp hi), SimpleGraph.dist_self, Nat.cast_zero, mul_zero]
  have htail : (∑' i : ℕ, τ (i + M) * (G.dist (w₁ (i + M)) (w₂ (i + M)) : ℝ)) ≤
      (D : ℝ) * ∑' i : ℕ, τ (i + M) := by
    rw [← tsum_mul_left]
    refine ((summable_seqGraphDist τ hD w₁ w₂).comp_injective (add_left_injective M)).tsum_le_tsum
      (fun i ↦ ?_) ((τ.summable.comp_injective (add_left_injective M)).mul_left (D : ℝ))
    rw [mul_comm (D : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD _ _) (τ.nonneg _)
  rw [seqGraphDist, ← hsplit, hzero, zero_add]
  exact htail

private theorem tsum_add_lt_of_sum_sub_one_lt (τ : WeightSeq) {M : ℕ} {δ : ℝ}
    (hM : |∑ i ∈ Finset.range M, τ i - 1| < δ) : ∑' i : ℕ, τ (i + M) < δ := by
  have h1 : (∑ i ∈ Finset.range M, τ i) + (∑' i : ℕ, τ (i + M)) = 1 :=
    (τ.summable.sum_add_tsum_nat_add M).trans τ.tsum_eq_one
  have hnonneg : 0 ≤ ∑' i : ℕ, τ (i + M) := tsum_nonneg fun i ↦ τ.nonneg (i + M)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hM
  linarith

/-- **Proposition 2.3 (part 2)**: `(GraphWalk G, d_τ)` is a complete metric
space. -/
theorem completeSpace_walkMetricSpace [hconn : Fact G.Connected] (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) :
    @CompleteSpace (GraphWalk G) (walkMetricSpace τ hD).toUniformSpace := by
  let _ : MetricSpace (GraphWalk G) := walkMetricSpace τ hD
  refine Metric.complete_of_cauchySeq_tendsto fun w hCauchy ↦ ?_
  have hCauchyCoord : ∀ i : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, (w n) i = (w k) i := by
    intro i
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hCauchy (τ i / 2) (half_pos (τ.pos i))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have h1 := (term_le_seqGraphDist τ hD (w n) (w k) i).trans_lt (hN n hn k hk)
    have h2 : (G.dist ((w n) i) ((w k) i) : ℝ) < 1 := by nlinarith [τ.pos i]
    exact hconn.out.dist_eq_zero_iff.mp (Nat.lt_one_iff.mp (by exact_mod_cast h2))
  choose N_coord hN_coord using hCauchyCoord
  let w₀_fun : ℕ → V := fun i ↦ (w (N_coord i)) i
  have hlimit_coord : ∀ i : ℕ, ∀ n ≥ N_coord i, (w n) i = w₀_fun i :=
    fun i n hn ↦ hN_coord i n hn (N_coord i) le_rfl
  have hw₀_step : ∀ i : ℕ, G.dist (w₀_fun i) (w₀_fun (i + 1)) ≤ 1 := by
    intro i
    let m := max (N_coord i) (N_coord (i + 1))
    rw [← hlimit_coord i m (le_max_left _ _), ← hlimit_coord (i + 1) m (le_max_right _ _)]
    exact (w m).dist_succ_le_one i
  let w₀ : GraphWalk G := GraphWalk.ofDistSuccLeOne w₀_fun hw₀_step
  refine ⟨w₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases eq_or_ne D 0 with rfl | hDne
  · refine ⟨0, fun n _ ↦ ?_⟩
    have h0 : seqGraphDist G τ (w n) w₀ ≤ 0 := by
      simpa using seqGraphDist_le_bound τ hD (w n) w₀
    have hdist0 : seqGraphDist G τ (w n) w₀ = 0 :=
      le_antisymm h0 (seqGraphDist_nonneg τ (w n) w₀)
    change walkDist τ (w n) w₀ < ε
    rw [walkDist, hdist0]
    exact hε
  · have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hDne)
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp τ.summable.tendsto_sum_tsum_nat
      (ε / (D : ℝ)) (div_pos hε hDpos)
    refine ⟨(Finset.range M₀).sup N_coord, fun n hn ↦ ?_⟩
    have hbound : walkDist τ (w n) w₀ ≤ (D : ℝ) * ∑' i : ℕ, τ (i + M₀) :=
      seqGraphDist_le_mul_tsum_tail τ hD fun i hi ↦
        hlimit_coord i n ((Finset.le_sup (Finset.mem_range.mpr hi)).trans hn)
    have htail_lt : ∑' i : ℕ, τ (i + M₀) < ε / (D : ℝ) :=
      tsum_add_lt_of_sum_sub_one_lt τ
        (by simpa [τ.tsum_eq_one, Real.dist_eq] using hM₀ M₀ le_rfl)
    change walkDist τ (w n) w₀ < ε
    calc walkDist τ (w n) w₀
      _ ≤ (D : ℝ) * ∑' i : ℕ, τ (i + M₀) := hbound
      _ < (D : ℝ) * (ε / (D : ℝ)) := mul_lt_mul_of_pos_left htail_lt hDpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hDpos)

/-! ### Eventually Constant Walks and Counterexample to Closedness -/

/-- A walk `w : GraphWalk G` is *eventually constant* if there exists an index `i₀ : ℕ` such
that `w i = w (i + 1)` for all `i ≥ i₀`. -/
def IsEventuallyConstantWalk (w : GraphWalk G) : Prop :=
  ∃ i₀ : ℕ, ∀ i ≥ i₀, w i = w (i + 1)

theorem isEventuallyConstantWalk_iff_exists_eq (w : GraphWalk G) :
    IsEventuallyConstantWalk w ↔ ∃ (i₀ : ℕ) (v : V), ∀ i ≥ i₀, w i = v := by
  constructor
  · rintro ⟨i₀, hi₀⟩
    refine ⟨i₀, w i₀, fun i hi ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, ← hi₀ (i₀ + k) (Nat.le_add_right _ _)]
      exact ih (Nat.le_add_right _ _)
  · rintro ⟨i₀, v, hv⟩
    exact ⟨i₀, fun i hi ↦ (hv i hi).trans (hv (i + 1) (Nat.le_succ_of_le hi)).symm⟩

/-- **Section 2 Lemma (unlabelled, line 302)**: on a connected graph `G`, a walk `w` is eventually
constant if and only if there exists a vertex `v : V` such that `lim_{i → ∞} d(w(i), v) = 0`. -/
theorem eventuallyConstant_iff_tendsto_dist [hconn : Fact G.Connected] (w : GraphWalk G) :
    IsEventuallyConstantWalk w ↔
      ∃ v : V, Tendsto (fun i : ℕ ↦ (G.dist (w i) v : ℝ)) atTop (𝓝 0) := by
  rw [isEventuallyConstantWalk_iff_exists_eq]
  constructor
  · rintro ⟨i₀, v, hv⟩
    refine ⟨v, tendsto_atTop_nhds.mpr fun U hU _ ↦ ⟨i₀, fun i hi ↦ ?_⟩⟩
    simpa [hv i hi] using hU
  · rintro ⟨v, hv⟩
    obtain ⟨i₀, hi₀⟩ := Metric.tendsto_atTop.mp hv 1 zero_lt_one
    refine ⟨i₀, v, fun i hi ↦ ?_⟩
    have hlt : (G.dist (w i) v : ℝ) < 1 := by simpa [Real.dist_eq] using hi₀ i hi
    exact hconn.out.dist_eq_zero_iff.mp (Nat.lt_one_iff.mp (by exact_mod_cast hlt))

/-- **Section 2 Counterexample (lines 306–339)**: on the two-vertex complete graph `⊤ : SimpleGraph
Bool`, the sequence of eventually constant walks `w_n` alternating between `false` and `true` up
to index `n` and constant thereafter converges in `d_τ` to the alternating walk `w_0`, which is not
eventually constant. -/
theorem not_isClosed_eventuallyConstant (τ : WeightSeq) :
    ∃ (w : ℕ → GraphWalk (⊤ : SimpleGraph Bool)) (w₀ : GraphWalk (⊤ : SimpleGraph Bool)),
      (∀ n : ℕ, IsEventuallyConstantWalk (w n)) ∧
      ¬ IsEventuallyConstantWalk w₀ ∧
      Tendsto (fun n : ℕ ↦ walkDist τ (w n) w₀) atTop (𝓝 0) := by
  have : Fact (⊤ : SimpleGraph Bool).Connected := ⟨SimpleGraph.connected_top⟩
  have hD : IsGraphBounded (⊤ : SimpleGraph Bool) 1 := fun u v ↦ by
    by_cases huv : u = v <;> simp [huv, SimpleGraph.dist_top_of_ne]
  let alt : ℕ → Bool := fun i ↦ decide (Even i)
  let w₀ : GraphWalk (⊤ : SimpleGraph Bool) := GraphWalk.ofDistSuccLeOne alt fun _ ↦ hD _ _
  let seq : ℕ → ℕ → Bool := fun n i ↦ if i ≤ n then alt i else alt n
  let w : ℕ → GraphWalk (⊤ : SimpleGraph Bool) := fun n ↦
    GraphWalk.ofDistSuccLeOne (seq n) fun _ ↦ hD _ _
  refine ⟨w, w₀, ?_, ?_, ?_⟩
  · intro n
    refine ⟨n, fun i hi ↦ ?_⟩
    have h1 : ¬ (i + 1 ≤ n) := by omega
    by_cases h2 : i = n
    · subst h2; simp [w, seq, h1]
    · have h3 : ¬ (i ≤ n) := by omega
      simp [w, seq, h1, h3]
  · intro ⟨i₀, hi₀⟩
    have heq : alt i₀ = alt (i₀ + 1) := hi₀ i₀ le_rfl
    have heven : Even i₀ ↔ Even (i₀ + 1) := decide_eq_decide.mp heq
    rw [Nat.even_add_one] at heven
    exact iff_not_self heven
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp τ.summable.tendsto_sum_tsum_nat ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbound : walkDist τ (w n) w₀ ≤ ∑' i : ℕ, τ (i + (n + 1)) := by
      simpa [walkDist] using seqGraphDist_le_mul_tsum_tail τ (M := n + 1) hD
        (w₁ := w n) (w₂ := w₀) fun i hi ↦ by simp [w, w₀, seq, Nat.lt_succ_iff.mp hi]
    have htail_lt : ∑' i : ℕ, τ (i + (n + 1)) < ε :=
      tsum_add_lt_of_sum_sub_one_lt τ
        (by simpa [τ.tsum_eq_one, Real.dist_eq] using hN (n + 1) (Nat.le_succ_of_le hn))
    have hnonneg : 0 ≤ walkDist τ (w n) w₀ := seqGraphDist_nonneg τ (w n) w₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hbound.trans_lt htail_lt

end WeightedWalkMetric

end Papers.arxiv_2508_19709
