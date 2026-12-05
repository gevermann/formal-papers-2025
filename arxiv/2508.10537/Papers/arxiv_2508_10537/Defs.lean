module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fréchet Distance and $c$-Packed Curves

This module defines the fundamental geometric objects from Conradi, van der Hoog, van der Horst,
and Ophelders, *"Computing the Fréchet Distance When Just One Curve is $c$-Packed: A Simple
Almost-Tight Algorithm"* (`arXiv:2508.10537`), Section 2 (Preliminaries) and Section 3
(Definition 3.1):

- Directed line segments (`Segment`) and their arc length inside Euclidean closed balls.
- Polygonal curves (`PolygonalCurve`) in `EuclideanSpace ℝ (Fin d)` parameterized piecewise
  linearly on `[0, numVertices - 1]` (0-indexed equivalent of `[1, n]`).
- $c$-packed sets of segments (`IsPackedSegments`) and $c$-packed curves (`IsPacked`).
- Reparametrisations (`Reparam`), continuous Fréchet distance (`frechetDist`), $\Delta$-free
  space (`freeSpace`), $\Delta$-reachability (`IsReachable`), and free parameter-space cells
  (`freeCells`, `shortFreeCells`, `longFreeCells`).
- Greedy $\mu$-simplifications (`greedySimplification`, Definition 3.1).
-/

public section

namespace Papers.arxiv_2508_10537

open scoped BigOperators

/-! ### Line Segments and Length Inside Balls -/

/-- A directed line segment in `ℝ^d` from `start` to `finish`. -/
@[ext]
structure Segment (d : ℕ) where
  /-- The starting endpoint of the segment. -/
  start : EuclideanSpace ℝ (Fin d)
  /-- The ending endpoint of the segment. -/
  finish : EuclideanSpace ℝ (Fin d)

namespace Segment

variable {d : ℕ}

/-- Linear parameterization of a segment `e` at parameter `t ∈ ℝ`, mapping `0 ↦ start` and
`1 ↦ finish`. -/
def eval (e : Segment d) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 - t) • e.start + t • e.finish

/-- Euclidean length of a line segment. -/
noncomputable def length (e : Segment d) : ℝ :=
  dist e.start e.finish

/-- Midpoint of a line segment. -/
noncomputable def midpoint (e : Segment d) : EuclideanSpace ℝ (Fin d) :=
  e.eval (1 / 2)

/-- Parameter subset of `[α, β]` where `e` lies inside the closed Euclidean ball `B(p, r)`. -/
def subBallParam (e : Segment d) (α β : ℝ) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set ℝ :=
  {t ∈ Set.Icc α β | dist (e.eval t) p ≤ r}

/-- Parameter subset of `[0, 1]` where `e` lies inside the closed Euclidean ball `B(p, r)`. -/
def ballParam (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set ℝ :=
  e.subBallParam 0 1 p r

/-- Predicate that a line segment intersects the closed ball `B(p, r)`. -/
def IntersectsBall (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Prop :=
  (e.ballParam p r).Nonempty

/-- Arc length of the subsegment `e[α, β]` inside the closed Euclidean ball `B(p, r)`. -/
noncomputable def subLengthInBall (e : Segment d) (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ := by
  classical
  exact if (e.subBallParam α β p r).Nonempty then
    (sSup (e.subBallParam α β p r) - sInf (e.subBallParam α β p r)) * e.length
  else 0

/-- Arc length of the segment `e` inside the closed Euclidean ball `B(p, r)`. -/
noncomputable def lengthInBall (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  e.subLengthInBall 0 1 p r

/-- Segment length inside a ball equals `subLengthInBall` over `[0, 1]`. -/
theorem lengthInBall_eq_subLengthInBall (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.lengthInBall p r = e.subLengthInBall 0 1 p r := by
  rfl

/-- Segment `ballParam` equals `subBallParam` over `[0, 1]`. -/
theorem ballParam_eq (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.ballParam p r = {t ∈ Set.Icc (0 : ℝ) 1 | dist (e.eval t) p ≤ r} := by
  rfl

/-- Segment `ballParam` equals `subBallParam 0 1`. -/
theorem ballParam_eq_subBallParam (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.ballParam p r = e.subBallParam 0 1 p r := by
  rfl

/-- Membership characterization for `Segment.subBallParam`. -/
theorem mem_subBallParam_iff (e : Segment d) (α β : ℝ) (p : EuclideanSpace ℝ (Fin d)) (r t : ℝ) :
    t ∈ e.subBallParam α β p r ↔ t ∈ Set.Icc α β ∧ dist (e.eval t) p ≤ r :=
  Iff.rfl

/-- Characterization of `Segment.IntersectsBall`. -/
theorem intersectsBall_iff (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.IntersectsBall p r ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (e.eval t) p ≤ r := by
  rfl

/-- Characterization of `Segment.IntersectsBall` via `subBallParam 0 1`. -/
theorem intersectsBall_iff_subBallParam (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.IntersectsBall p r ↔ (e.subBallParam 0 1 p r).Nonempty :=
  Iff.rfl

/-- A segment not intersecting `B(p, r)` has zero length inside `B(p, r)`. -/
theorem lengthInBall_eq_zero_of_not_intersectsBall (e : Segment d)
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ} (h : ¬ e.IntersectsBall p r) :
    e.lengthInBall p r = 0 := by
  classical
  have h' : ¬ (e.subBallParam 0 1 p r).Nonempty := h
  rw [lengthInBall_eq_subLengthInBall, subLengthInBall, ite_eq_right h']

/-- Segment length equals the distance between its endpoints. -/
theorem length_eq_dist (e : Segment d) : e.length = dist e.start e.finish := by
  rfl

/-- Evaluating a segment at `t` equals `(1 - t) • start + t • finish`. -/
theorem eval_eq (e : Segment d) (t : ℝ) : e.eval t = (1 - t) • e.start + t • e.finish := by
  rfl

/-- Evaluating a segment at `0` returns `start`. -/
@[simp]
theorem eval_zero (e : Segment d) : e.eval 0 = e.start := by
  simp [eval]

/-- Evaluating a segment at `1` returns `finish`. -/
@[simp]
theorem eval_one (e : Segment d) : e.eval 1 = e.finish := by
  simp [eval]

/-- Difference of two points along a segment is linear in the parameter difference. -/
theorem eval_sub_eval (e : Segment d) (t₁ t₂ : ℝ) :
    e.eval t₂ - e.eval t₁ = (t₂ - t₁) • (e.finish - e.start) := by
  simp only [eval]
  module

/-- Distance between two points along a segment equals `|t₂ - t₁| * e.length`. -/
theorem dist_eval_eval (e : Segment d) (t₁ t₂ : ℝ) :
    dist (e.eval t₁) (e.eval t₂) = |t₂ - t₁| * e.length := by
  rw [dist_comm, dist_eq_norm, eval_sub_eval, norm_smul, Real.norm_eq_abs, length,
    dist_comm, dist_eq_norm]

/-- Every segment has nonnegative Euclidean length. -/
theorem length_nonneg (e : Segment d) : 0 ≤ e.length :=
  dist_nonneg

/-- Segment evaluation is continuous. -/
@[fun_prop]
theorem continuous_eval (e : Segment d) : Continuous e.eval := by
  unfold eval
  fun_prop

/-- Evaluating a segment at a convex combination of parameters equals the convex combination of
evaluated points. -/
theorem eval_convexComb (e : Segment d) (t₁ t₂ θ : ℝ) :
    e.eval ((1 - θ) * t₁ + θ * t₂) = (1 - θ) • e.eval t₁ + θ • e.eval t₂ := by
  simp only [eval]
  module

/-- Convexity of Euclidean distance to a fixed point along a segment. -/
theorem dist_eval_convex_le (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) {t₁ t₂ θ r : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₁ : dist (e.eval t₁) p ≤ r) (h₂ : dist (e.eval t₂) p ≤ r) :
    dist (e.eval ((1 - θ) * t₁ + θ * t₂)) p ≤ r := by
  rw [eval_convexComb, dist_eq_norm]
  have hsub :
      (1 - θ) • e.eval t₁ + θ • e.eval t₂ - p =
        (1 - θ) • (e.eval t₁ - p) + θ • (e.eval t₂ - p) := by
    module
  rw [hsub]
  calc
    ‖(1 - θ) • (e.eval t₁ - p) + θ • (e.eval t₂ - p)‖
        ≤ ‖(1 - θ) • (e.eval t₁ - p)‖ + ‖θ • (e.eval t₂ - p)‖ := norm_add_le _ _
    _ = (1 - θ) * dist (e.eval t₁) p + θ * dist (e.eval t₂) p := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0,
        ← dist_eq_norm, ← dist_eq_norm]
    _ ≤ (1 - θ) * r + θ * r := by
      nlinarith
    _ = r := by ring

/-- Every point on a segment lies within half the segment's length of its midpoint. -/
theorem dist_eval_midpoint_le (e : Segment d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (e.eval t) e.midpoint ≤ e.length / 2 := by
  rw [midpoint, dist_eval_eval]
  have h1 : |1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlen := e.length_nonneg
  nlinarith

/-- The parameter set `subBallParam` is compact. -/
theorem isCompact_subBallParam (e : Segment d) (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (e.subBallParam α β p r) := by
  have hclosed : IsClosed {t : ℝ | dist (e.eval t) p ≤ r} :=
    isClosed_le (e.continuous_eval.dist continuous_const) continuous_const
  exact isCompact_Icc.inter_right hclosed

/-- The parameter set `subBallParam` is order-connected (convex in `ℝ`). -/
theorem ordConnected_subBallParam (e : Segment d) (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (e.subBallParam α β p r).OrdConnected := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht => ?_⟩
  refine ⟨⟨le_trans ht₁.1.1 ht.1, le_trans ht.2 ht₂.1.2⟩, ?_⟩
  by_cases hEq : t₁ = t₂
  · subst hEq
    have hteq : t = t₁ := le_antisymm ht.2 ht.1
    rw [hteq]
    exact ht₁.2
  · have hlt : t₁ < t₂ := lt_of_le_of_ne (le_trans ht.1 ht.2) hEq
    let θ : ℝ := (t - t₁) / (t₂ - t₁)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le)
    have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 t₁)
    have hcomb : (1 - θ) * t₁ + θ * t₂ = t := by
      dsimp only [θ]
      have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne]
      ring
    rw [← hcomb]
    exact e.dist_eval_convex_le p hθ0 hθ1 ht₁.2 ht₂.2

/-- When nonempty, `subBallParam` equals the closed interval `[sInf, sSup]`. -/
theorem subBallParam_eq_Icc (e : Segment d) {α β : ℝ} {p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hne : (e.subBallParam α β p r).Nonempty) :
    e.subBallParam α β p r =
      Set.Icc (sInf (e.subBallParam α β p r)) (sSup (e.subBallParam α β p r)) := by
  set S := e.subBallParam α β p r
  have hcomp : IsCompact S := e.isCompact_subBallParam α β p r
  have hinf : sInf S ∈ S := hcomp.sInf_mem hne
  have hsup : sSup S ∈ S := hcomp.sSup_mem hne
  ext t
  constructor
  · intro ht
    exact ⟨csInf_le hcomp.bddBelow ht, le_csSup hcomp.bddAbove ht⟩
  · intro ht
    exact (e.ordConnected_subBallParam α β p r).out hinf hsup ht

/-- Subsegment length inside a ball is nonnegative. -/
theorem subLengthInBall_nonneg (e : Segment d) (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ e.subLengthInBall α β p r := by
  classical
  unfold subLengthInBall
  split_ifs with hne
  · have hcomp := e.isCompact_subBallParam α β p r
    have hle : sInf (e.subBallParam α β p r) ≤ sSup (e.subBallParam α β p r) :=
      csInf_le_csSup hne hcomp.bddBelow hcomp.bddAbove
    exact mul_nonneg (sub_nonneg.mpr hle) e.length_nonneg
  · exact le_rfl

/-- Segment length inside a ball is nonnegative. -/
theorem lengthInBall_nonneg (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    0 ≤ e.lengthInBall p r :=
  e.subLengthInBall_nonneg 0 1 p r

/-- When `subBallParam` is nonempty, `subLengthInBall` equals the distance between its extreme
points. -/
theorem subLengthInBall_eq_dist_sInf_sSup (e : Segment d) {α β : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hne : (e.subBallParam α β p r).Nonempty) :
    e.subLengthInBall α β p r =
      dist (e.eval (sInf (e.subBallParam α β p r))) (e.eval (sSup (e.subBallParam α β p r))) := by
  classical
  have hcomp := e.isCompact_subBallParam α β p r
  have hle : sInf (e.subBallParam α β p r) ≤ sSup (e.subBallParam α β p r) :=
    csInf_le_csSup hne hcomp.bddBelow hcomp.bddAbove
  rw [subLengthInBall, ite_eq_left hne, dist_eval_eval, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- The distance between any two points of `e[α, β]` inside `B(p, r)` is at most
`subLengthInBall`. -/
theorem subLengthInBall_ge_dist (e : Segment d) {α β : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ} {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ e.subBallParam α β p r) (h₂ : t₂ ∈ e.subBallParam α β p r) :
    dist (e.eval t₁) (e.eval t₂) ≤ e.subLengthInBall α β p r := by
  classical
  have hne : (e.subBallParam α β p r).Nonempty := ⟨t₁, h₁⟩
  have hcomp := e.isCompact_subBallParam α β p r
  rw [subLengthInBall, ite_eq_left hne, dist_eval_eval]
  have hinf₁ : sInf (e.subBallParam α β p r) ≤ t₁ := csInf_le hcomp.bddBelow h₁
  have hinf₂ : sInf (e.subBallParam α β p r) ≤ t₂ := csInf_le hcomp.bddBelow h₂
  have hsup₁ : t₁ ≤ sSup (e.subBallParam α β p r) := le_csSup hcomp.bddAbove h₁
  have hsup₂ : t₂ ≤ sSup (e.subBallParam α β p r) := le_csSup hcomp.bddAbove h₂
  have habs : |t₂ - t₁| ≤ sSup (e.subBallParam α β p r) - sInf (e.subBallParam α β p r) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_right habs e.length_nonneg

/-- If the entire subsegment `e[α, β]` lies inside `B(p, r)`, its length inside `B(p, r)` is
`(β - α) * e.length`. -/
theorem subLengthInBall_eq_of_subset (e : Segment d) {α β : ℝ} (hαβ : α ≤ β)
    {p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hsub : ∀ t ∈ Set.Icc α β, dist (e.eval t) p ≤ r) :
    e.subLengthInBall α β p r = (β - α) * e.length := by
  classical
  have hEq : e.subBallParam α β p r = Set.Icc α β := by
    ext t
    exact ⟨fun ht => ht.1, fun ht => ⟨ht, hsub t ht⟩⟩
  have hne : (e.subBallParam α β p r).Nonempty := ⟨α, ⟨le_rfl, hαβ⟩, hsub α ⟨le_rfl, hαβ⟩⟩
  rw [subLengthInBall, ite_eq_left hne, hEq, csSup_Icc hαβ, csInf_Icc hαβ]

/-- Subsegment length inside a ball is monotone in the radius. -/
theorem subLengthInBall_mono_radius (e : Segment d) (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    e.subLengthInBall α β p r₁ ≤ e.subLengthInBall α β p r₂ := by
  classical
  unfold subLengthInBall
  split_ifs with h₁ h₂ h₃
  · have hsub : e.subBallParam α β p r₁ ⊆ e.subBallParam α β p r₂ :=
      fun t ht => ⟨ht.1, le_trans ht.2 hr⟩
    have hc₂ := e.isCompact_subBallParam α β p r₂
    have hsup := csSup_le_csSup hc₂.bddAbove h₁ hsub
    have hinf := csInf_le_csInf hc₂.bddBelow h₁ hsub
    exact mul_le_mul_of_nonneg_right (by linarith) e.length_nonneg
  · exfalso
    obtain ⟨t, ht⟩ := h₁
    exact h₂ ⟨t, ht.1, le_trans ht.2 hr⟩
  · have hc₂ := e.isCompact_subBallParam α β p r₂
    have hle := csInf_le_csSup h₃ hc₂.bddBelow hc₂.bddAbove
    exact mul_nonneg (sub_nonneg.mpr hle) e.length_nonneg
  · exact le_rfl

/-- Subsegment length inside a ball is monotone with respect to interval inclusion. -/
theorem subLengthInBall_mono_interval (e : Segment d) {α₁ β₁ α₂ β₂ : ℝ}
    (hα : α₂ ≤ α₁) (hβ : β₁ ≤ β₂) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.subLengthInBall α₁ β₁ p r ≤ e.subLengthInBall α₂ β₂ p r := by
  classical
  unfold subLengthInBall
  split_ifs with h₁ h₂ h₃
  · have hsub : e.subBallParam α₁ β₁ p r ⊆ e.subBallParam α₂ β₂ p r :=
      fun t ht => ⟨⟨le_trans hα ht.1.1, le_trans ht.1.2 hβ⟩, ht.2⟩
    have hc₂ := e.isCompact_subBallParam α₂ β₂ p r
    have hsup := csSup_le_csSup hc₂.bddAbove h₁ hsub
    have hinf := csInf_le_csInf hc₂.bddBelow h₁ hsub
    exact mul_le_mul_of_nonneg_right (by linarith) e.length_nonneg
  · exfalso
    obtain ⟨t, ht⟩ := h₁
    exact h₂ ⟨t, ⟨le_trans hα ht.1.1, le_trans ht.1.2 hβ⟩, ht.2⟩
  · have hc₂ := e.isCompact_subBallParam α₂ β₂ p r
    have hle := csInf_le_csSup h₃ hc₂.bddBelow hc₂.bddAbove
    exact mul_nonneg (sub_nonneg.mpr hle) e.length_nonneg
  · exact le_rfl

/-- Additivity of `subLengthInBall` over a split point `γ ∈ [α, β]`. -/
theorem subLengthInBall_add (e : Segment d) {α γ β : ℝ} (hαγ : α ≤ γ) (hγβ : γ ≤ β)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.subLengthInBall α γ p r + e.subLengthInBall γ β p r = e.subLengthInBall α β p r := by
  classical
  by_cases hne : (e.subBallParam α β p r).Nonempty
  · set S := e.subBallParam α β p r
    set t₀ := sInf S
    set t₁ := sSup S
    have hS : S = Set.Icc t₀ t₁ := e.subBallParam_eq_Icc hne
    have hcomp := e.isCompact_subBallParam α β p r
    have ht₀₁ : t₀ ≤ t₁ := csInf_le_csSup hne hcomp.bddBelow hcomp.bddAbove
    have hS₁ : e.subBallParam α γ p r = Set.Icc t₀ (min t₁ γ) := by
      ext t
      have : t ∈ e.subBallParam α γ p r ↔ t ∈ S ∧ t ≤ γ := by
        constructor
        · intro ht
          exact ⟨⟨⟨ht.1.1, le_trans ht.1.2 hγβ⟩, ht.2⟩, ht.1.2⟩
        · rintro ⟨htS, htγ⟩
          exact ⟨⟨htS.1.1, htγ⟩, htS.2⟩
      rw [this, hS]
      simp [Set.mem_Icc, le_min_iff, and_assoc]
    have hS₂ : e.subBallParam γ β p r = Set.Icc (max t₀ γ) t₁ := by
      ext t
      have : t ∈ e.subBallParam γ β p r ↔ t ∈ S ∧ γ ≤ t := by
        constructor
        · intro ht
          exact ⟨⟨⟨le_trans hαγ ht.1.1, ht.1.2⟩, ht.2⟩, ht.1.1⟩
        · rintro ⟨htS, hγt⟩
          exact ⟨⟨hγt, htS.1.2⟩, htS.2⟩
      rw [this, hS]
      simp [Set.mem_Icc, max_le_iff]
      tauto
    have hfull : e.subLengthInBall α β p r = (t₁ - t₀) * e.length := by
      rw [subLengthInBall, ite_eq_left hne]
    rw [hfull]
    rcases le_total t₁ γ with ht₁γ | hγt₁
    · have h1 : e.subLengthInBall α γ p r = (t₁ - t₀) * e.length := by
        have hmin : min t₁ γ = t₁ := min_eq_left ht₁γ
        have hne1 : (e.subBallParam α γ p r).Nonempty := by
          rw [hS₁, hmin]; exact ⟨t₀, le_rfl, ht₀₁⟩
        rw [subLengthInBall, ite_eq_left hne1, hS₁, hmin, csSup_Icc ht₀₁, csInf_Icc ht₀₁]
      have h2 : e.subLengthInBall γ β p r = 0 := by
        have hmax : max t₀ γ = γ := max_eq_right (le_trans ht₀₁ ht₁γ)
        unfold subLengthInBall
        split_ifs with hne2
        · rw [hS₂, hmax] at hne2 ⊢
          obtain ⟨x, hx1, hx2⟩ := hne2
          have hEq : γ = t₁ := le_antisymm (le_trans hx1 hx2) ht₁γ
          subst hEq
          rw [csSup_Icc le_rfl, csInf_Icc le_rfl, sub_self, zero_mul]
        · rfl
      rw [h1, h2, add_zero]
    · rcases le_total γ t₀ with hγt₀ | ht₀γ
      · have h1 : e.subLengthInBall α γ p r = 0 := by
          have hmin : min t₁ γ = γ := min_eq_right hγt₁
          unfold subLengthInBall
          split_ifs with hne1
          · rw [hS₁, hmin] at hne1 ⊢
            obtain ⟨x, hx1, hx2⟩ := hne1
            have hEq : t₀ = γ := le_antisymm (le_trans hx1 hx2) hγt₀
            subst hEq
            rw [csSup_Icc le_rfl, csInf_Icc le_rfl, sub_self, zero_mul]
          · rfl
        have h2 : e.subLengthInBall γ β p r = (t₁ - t₀) * e.length := by
          have hmax : max t₀ γ = t₀ := max_eq_left hγt₀
          have hne2 : (e.subBallParam γ β p r).Nonempty := by
            rw [hS₂, hmax]; exact ⟨t₀, le_rfl, ht₀₁⟩
          rw [subLengthInBall, ite_eq_left hne2, hS₂, hmax, csSup_Icc ht₀₁, csInf_Icc ht₀₁]
        rw [h1, h2, zero_add]
      · have h1 : e.subLengthInBall α γ p r = (γ - t₀) * e.length := by
          have hmin : min t₁ γ = γ := min_eq_right hγt₁
          have hne1 : (e.subBallParam α γ p r).Nonempty := by
            rw [hS₁, hmin]; exact ⟨t₀, le_rfl, ht₀γ⟩
          rw [subLengthInBall, ite_eq_left hne1, hS₁, hmin, csSup_Icc ht₀γ, csInf_Icc ht₀γ]
        have h2 : e.subLengthInBall γ β p r = (t₁ - γ) * e.length := by
          have hmax : max t₀ γ = γ := max_eq_right ht₀γ
          have hne2 : (e.subBallParam γ β p r).Nonempty := by
            rw [hS₂, hmax]; exact ⟨γ, le_rfl, hγt₁⟩
          rw [subLengthInBall, ite_eq_left hne2, hS₂, hmax, csSup_Icc hγt₁, csInf_Icc hγt₁]
        rw [h1, h2]
        ring
  · have hne1 : ¬ (e.subBallParam α γ p r).Nonempty := by
      rintro ⟨t, ht⟩
      exact hne ⟨t, ⟨ht.1.1, le_trans ht.1.2 hγβ⟩, ht.2⟩
    have hne2 : ¬ (e.subBallParam γ β p r).Nonempty := by
      rintro ⟨t, ht⟩
      exact hne ⟨t, ⟨le_trans hαγ ht.1.1, ht.1.2⟩, ht.2⟩
    simp [subLengthInBall, hne, hne1, hne2]

/-- A line segment contributes at most the diameter `2 * r` inside `B(p, r)`. -/
theorem lengthInBall_le_two_mul (e : Segment d) (p : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    e.lengthInBall p r ≤ 2 * r := by
  classical
  unfold lengthInBall
  by_cases hne : (e.subBallParam 0 1 p r).Nonempty
  · rw [e.subLengthInBall_eq_dist_sInf_sSup hne]
    have hcomp := e.isCompact_subBallParam 0 1 p r
    have hinf := (hcomp.sInf_mem hne).2
    have hsup := (hcomp.sSup_mem hne).2
    calc
      dist (e.eval (sInf (e.subBallParam 0 1 p r))) (e.eval (sSup (e.subBallParam 0 1 p r)))
          ≤ dist (e.eval (sInf (e.subBallParam 0 1 p r))) p +
            dist p (e.eval (sSup (e.subBallParam 0 1 p r))) := dist_triangle _ _ _
      _ ≤ r + r := by rw [dist_comm p]; linarith
      _ = 2 * r := by ring
  · rw [subLengthInBall, ite_eq_right hne]
    linarith

/-- The length of a segment inside any ball is at most its total length. -/
theorem lengthInBall_le_length (e : Segment d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    e.lengthInBall p r ≤ e.length := by
  classical
  unfold lengthInBall subLengthInBall
  split_ifs with hne
  · have hcomp := e.isCompact_subBallParam 0 1 p r
    have hinf := (hcomp.sInf_mem hne).1.1
    have hsup := (hcomp.sSup_mem hne).1.2
    have hle : sSup (e.subBallParam 0 1 p r) - sInf (e.subBallParam 0 1 p r) ≤ 1 := by linarith
    calc
      (sSup (e.subBallParam 0 1 p r) - sInf (e.subBallParam 0 1 p r)) * e.length
          ≤ 1 * e.length := mul_le_mul_of_nonneg_right hle e.length_nonneg
      _ = e.length := one_mul _
  · exact e.length_nonneg

/-- Any segment of length at least `ℓ` intersecting `B(p, r)` has length at least `ℓ` inside
`B(p, r + ℓ)`. -/
theorem le_lengthInBall_of_intersectsBall (e : Segment d) {p : EuclideanSpace ℝ (Fin d)}
    {r ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hlen : ℓ ≤ e.length) (hint : e.IntersectsBall p r) :
    ℓ ≤ e.lengthInBall p (r + ℓ) := by
  obtain ⟨t, ht01, htp⟩ := hint
  by_cases h0 : dist (e.eval 0) p ≤ r + ℓ
  · by_cases h1 : dist (e.eval 1) p ≤ r + ℓ
    · have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (e.eval s) p ≤ r + ℓ := by
        intro s hs
        have hcomb : (1 - s) * 0 + s * 1 = s := by ring
        rw [← hcomb]
        exact e.dist_eval_convex_le p hs.1 hs.2 h0 h1
      rw [lengthInBall, e.subLengthInBall_eq_of_subset (by norm_num) hsub]
      linarith
    · push Not at h1
      have hcont : ContinuousOn (fun s => dist (e.eval s) p) (Set.Icc t 1) :=
        (e.continuous_eval.dist continuous_const).continuousOn
      have hmem : r + ℓ ∈ Set.Icc (dist (e.eval t) p) (dist (e.eval 1) p) :=
        ⟨by linarith, h1.le⟩
      obtain ⟨s, hsIcc, hsEq⟩ := intermediate_value_Icc ht01.2 hcont hmem
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht01.1 hsIcc.1, hsIcc.2⟩
      have htmem : t ∈ e.subBallParam 0 1 p (r + ℓ) := ⟨ht01, by linarith⟩
      have hsmem : s ∈ e.subBallParam 0 1 p (r + ℓ) := ⟨hs01, hsEq.le⟩
      calc
        ℓ = (r + ℓ) - r := by ring
        _ ≤ dist (e.eval s) p - dist (e.eval t) p := by linarith
        _ ≤ dist (e.eval t) (e.eval s) := by
          have := dist_triangle (e.eval s) (e.eval t) p
          rw [dist_comm (e.eval s) (e.eval t)] at this
          linarith
        _ ≤ e.lengthInBall p (r + ℓ) := e.subLengthInBall_ge_dist htmem hsmem
  · push Not at h0
    have hcont : ContinuousOn (fun s => dist (e.eval s) p) (Set.Icc 0 t) :=
      (e.continuous_eval.dist continuous_const).continuousOn
    have hmem : r + ℓ ∈ Set.Icc (dist (e.eval t) p) (dist (e.eval 0) p) :=
      ⟨by linarith, h0.le⟩
    obtain ⟨s, hsIcc, hsEq⟩ := intermediate_value_Icc' ht01.1 hcont hmem
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hsIcc.1, le_trans hsIcc.2 ht01.2⟩
    have htmem : t ∈ e.subBallParam 0 1 p (r + ℓ) := ⟨ht01, by linarith⟩
    have hsmem : s ∈ e.subBallParam 0 1 p (r + ℓ) := ⟨hs01, hsEq.le⟩
    calc
      ℓ = (r + ℓ) - r := by ring
      _ ≤ dist (e.eval s) p - dist (e.eval t) p := by linarith
      _ ≤ dist (e.eval t) (e.eval s) := by
        have := dist_triangle (e.eval s) (e.eval t) p
        rw [dist_comm (e.eval s) (e.eval t)] at this
        linarith
      _ ≤ e.lengthInBall p (r + ℓ) := e.subLengthInBall_ge_dist htmem hsmem

end Segment

/-! ### Polygonal Curves and $c$-Packedness -/

/-- A polygonal curve in `ℝ^d` given by an ordered nonempty sequence of `numVertices` vertices. -/
@[ext]
structure PolygonalCurve (d : ℕ) where
  /-- The number of vertices of the curve (always at least `1`). -/
  numVertices : ℕ
  /-- Every polygonal curve has at least one vertex. -/
  numVertices_pos : 0 < numVertices
  /-- The ordered vertices of the polygonal curve in `ℝ^d`. -/
  vertex : Fin numVertices → EuclideanSpace ℝ (Fin d)

namespace PolygonalCurve

variable {d : ℕ}

/-- The number of directed edges of `P`, equal to `numVertices - 1`. -/
@[expose]
def numEdges (P : PolygonalCurve d) : ℕ :=
  P.numVertices - 1

/-- `numEdges` equals `numVertices - 1`. -/
theorem numEdges_eq (P : PolygonalCurve d) : P.numEdges = P.numVertices - 1 := by
  rfl

/-- Any edge index `i : Fin P.numEdges` satisfies `i.1 < P.numVertices`. -/
theorem edge_lt_numVertices (P : PolygonalCurve d) (i : Fin P.numEdges) :
    i.1 < P.numVertices := by
  have hi : i.1 < P.numVertices - 1 := i.2
  omega

/-- Any edge index `i : Fin P.numEdges` satisfies `i.1 + 1 < P.numVertices`. -/
theorem edge_succ_lt_numVertices (P : PolygonalCurve d) (i : Fin P.numEdges) :
    i.1 + 1 < P.numVertices := by
  have hi : i.1 < P.numVertices - 1 := i.2
  omega

/-- Upper endpoint `n - 1` of the 0-indexed parameter domain `[0, n - 1]`. -/
def paramLen (P : PolygonalCurve d) : ℝ :=
  (P.numEdges : ℝ)

/-- `paramLen` equals `(P.numEdges : ℝ)`. -/
theorem paramLen_eq (P : PolygonalCurve d) : P.paramLen = (P.numEdges : ℝ) := by
  rfl

/-- The parameter domain length `P.paramLen` is nonnegative. -/
theorem paramLen_nonneg (P : PolygonalCurve d) : 0 ≤ P.paramLen :=
  Nat.cast_nonneg _

/-- The `i`-th directed edge of `P`, connecting `vertex i` to `vertex (i + 1)`. -/
def edge (P : PolygonalCurve d) (i : Fin P.numEdges) : Segment d :=
  ⟨P.vertex ⟨i.1, by have := i.2; unfold numEdges at this; omega⟩,
   P.vertex ⟨i.1 + 1, by have := i.2; unfold numEdges at this; omega⟩⟩

/-- Start endpoint of the `i`-th edge of `P`. -/
theorem edge_start (P : PolygonalCurve d) (i : Fin P.numEdges) :
    (P.edge i).start = P.vertex ⟨i.1, by have := i.2; unfold numEdges at this; omega⟩ := by
  rfl

/-- Finish endpoint of the `i`-th edge of `P`. -/
theorem edge_finish (P : PolygonalCurve d) (i : Fin P.numEdges) :
    (P.edge i).finish =
      P.vertex ⟨i.1 + 1, by have := i.2; unfold numEdges at this; omega⟩ := by
  rfl

/-- Piecewise-linear evaluation of a polygonal curve `P` at parameter `t ∈ ℝ`, clamped outside
`[0, P.paramLen]`. -/
noncomputable def eval (P : PolygonalCurve d) (t : ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h0 : t ≤ 0 then
    P.vertex ⟨0, P.numVertices_pos⟩
  else if h1 : P.paramLen ≤ t then
    P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩
  else
    let i : ℕ := Nat.floor t
    have hi : i < P.numEdges := by
      have hlt : t < (P.numEdges : ℝ) := lt_of_not_ge h1
      have hpos : 0 ≤ t := le_of_not_ge h0
      exact (Nat.floor_lt hpos).mpr hlt
    (P.edge ⟨i, hi⟩).eval (t - (i : ℝ))

/-- On each unit edge interval `[i, i + 1]`, `P.eval` agrees with `(P.edge i).eval (t - i)`. -/
theorem eval_of_mem_edge (P : PolygonalCurve d) (i : Fin P.numEdges) {t : ℝ}
    (ht : t ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1)) :
    P.eval t = (P.edge i).eval (t - (i.1 : ℝ)) := by
  classical
  unfold eval
  by_cases h0 : t ≤ 0
  · rw [dite_eq_left h0]
    have hi0 : i.1 = 0 := by
      have : (i.1 : ℝ) ≤ 0 := le_trans ht.1 h0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have ht0 : t = 0 := le_antisymm h0 (by have := ht.1; rw [hi0] at this; simpa using this)
    rw [ht0, hi0]
    simp only [Nat.cast_zero, sub_zero, Segment.eval_zero, edge]
    congr 1
    exact Fin.ext hi0.symm
  · rw [dite_eq_right h0]
    by_cases h1 : P.paramLen ≤ t
    · rw [dite_eq_left h1]
      have hi_le : i.1 + 1 ≤ P.numEdges := i.2
      have ht_le : t ≤ (P.numEdges : ℝ) :=
        le_trans ht.2 (by exact_mod_cast hi_le)
      have ht_eq : t = (P.numEdges : ℝ) := le_antisymm ht_le h1
      have hi_eq : i.1 + 1 = P.numEdges := by
        have hcast : (P.numEdges : ℝ) ≤ (i.1 : ℝ) + 1 := ht_eq ▸ ht.2
        have : P.numEdges ≤ i.1 + 1 := by exact_mod_cast hcast
        omega
      have hsub : t - (i.1 : ℝ) = 1 := by
        have hcast : (P.numEdges : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast hi_eq.symm
        linarith
      rw [hsub, Segment.eval_one]
      simp only [edge]
      congr 1
      ext
      simpa [numEdges] using hi_eq.symm
    · rw [dite_eq_right h1]
      dsimp only
      by_cases htop : t = (i.1 : ℝ) + 1
      · have hfl : Nat.floor t = i.1 + 1 := by
          rw [htop]
          exact_mod_cast Nat.floor_natCast (i.1 + 1)
        have hsub1 : t - (Nat.floor t : ℝ) = 0 := by
          rw [hfl, htop]; push_cast; ring
        have hsub2 : t - (i.1 : ℝ) = 1 := by
          rw [htop]; ring
        rw [hsub1, hsub2, Segment.eval_zero, Segment.eval_one]
        simp only [edge]
        congr 1
        exact Fin.ext hfl
      · have hlt : t < (i.1 : ℝ) + 1 := lt_of_le_of_ne ht.2 htop
        have hfl : Nat.floor t = i.1 := by
          rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) ht.1)]
          exact ⟨ht.1, hlt⟩
        have hfin : (⟨Nat.floor t, (Nat.floor_lt (le_of_not_ge h0)).mpr (lt_of_not_ge h1)⟩ :
            Fin P.numEdges) = i := Fin.ext hfl
        have hsub : t - (Nat.floor t : ℝ) = t - (i.1 : ℝ) := by rw [hfl]
        rw [hsub, hfin]

/-- Evaluating `P` at integer parameter `k` returns `P.vertex k`. -/
theorem eval_natCast (P : PolygonalCurve d) (k : Fin P.numVertices) :
    P.eval (k.1 : ℝ) = P.vertex k := by
  by_cases hlt : k.1 < P.numEdges
  · have h := P.eval_of_mem_edge ⟨k.1, hlt⟩ ⟨le_rfl, by linarith⟩
    rw [h, sub_self, Segment.eval_zero]
    rfl
  · have hk : k.1 = P.numVertices - 1 := by
      unfold numEdges at hlt
      have := k.2
      omega
    by_cases h0 : k.1 = 0
    · classical
      unfold eval
      rw [dite_eq_left (by simp [h0])]
      congr 1
      ext
      omega
    · have hkpos : 0 < (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      classical
      unfold eval
      rw [dite_eq_right (not_le.mpr hkpos), dite_eq_left (by simp [paramLen, numEdges, hk])]
      congr 1
      ext
      exact hk.symm

/-- Evaluating `P` at `0` returns the initial vertex. -/
@[simp]
theorem eval_zero (P : PolygonalCurve d) :
    P.eval 0 = P.vertex ⟨0, P.numVertices_pos⟩ := by
  simpa using P.eval_natCast ⟨0, P.numVertices_pos⟩

/-- Evaluating `P` at `P.paramLen` returns the final vertex. -/
@[simp]
theorem eval_paramLen (P : PolygonalCurve d) :
    P.eval P.paramLen =
      P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩ := by
  simpa [paramLen, numEdges] using
    P.eval_natCast ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩

/-- For `t ≤ 0`, `P.eval t` is clamped to the initial vertex. -/
theorem eval_of_le_zero (P : PolygonalCurve d) {t : ℝ} (ht : t ≤ 0) :
    P.eval t = P.vertex ⟨0, P.numVertices_pos⟩ := by
  classical
  unfold eval
  rw [dite_eq_left ht]

/-- For `P.paramLen ≤ t`, `P.eval t` is clamped to the final vertex. -/
theorem eval_of_paramLen_le (P : PolygonalCurve d) {t : ℝ} (ht : P.paramLen ≤ t) :
    P.eval t = P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩ := by
  by_cases h0 : t ≤ 0
  · have hlen0 : P.numEdges = 0 := by
      have : (P.numEdges : ℝ) ≤ 0 := le_trans ht h0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hn1 : P.numVertices = 1 := by unfold numEdges at hlen0; have := P.numVertices_pos; omega
    rw [P.eval_of_le_zero h0]
    congr 1
    ext
    omega
  · classical
    unfold eval
    rw [dite_eq_right h0, dite_eq_left ht]

private theorem continuousOn_Icc_nat (P : PolygonalCurve d) :
    ∀ k : ℕ, k ≤ P.numEdges → ContinuousOn P.eval (Set.Icc (0 : ℝ) (k : ℝ))
  | 0, _ => by
      have hEq : Set.EqOn P.eval (fun _ => P.vertex ⟨0, P.numVertices_pos⟩)
          (Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ)) :=
        fun t ht => P.eval_of_le_zero (by simpa using ht.2)
      exact continuousOn_const.congr hEq
  | k + 1, hk => by
      have h1 : ContinuousOn P.eval (Set.Icc (0 : ℝ) (k : ℝ)) :=
        P.continuousOn_Icc_nat k (Nat.le_of_succ_le hk)
      have h2 : ContinuousOn P.eval (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
        have hEq : Set.EqOn P.eval (fun t => (P.edge ⟨k, hk⟩).eval (t - (k : ℝ)))
            (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
          fun t ht => P.eval_of_mem_edge ⟨k, hk⟩ ht
        have hcont : ContinuousOn (fun t => (P.edge ⟨k, hk⟩).eval (t - (k : ℝ)))
            (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
          ((P.edge ⟨k, hk⟩).continuous_eval.comp (continuous_id.sub continuous_const)).continuousOn
        exact hcont.congr hEq
      have hunion : Set.Icc (0 : ℝ) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) =
          Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) := by
        push_cast
        exact Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg k) (by linarith)
      rw [← hunion]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- Piecewise-linear curve evaluation is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_eval (P : PolygonalCurve d) : Continuous P.eval := by
  have hmid : ContinuousOn P.eval (Set.Icc 0 P.paramLen) :=
    P.continuousOn_Icc_nat P.numEdges le_rfl
  have hleft : ContinuousOn P.eval (Set.Iic 0) :=
    continuousOn_const.congr (fun t ht => P.eval_of_le_zero ht)
  have hright : ContinuousOn P.eval (Set.Ici P.paramLen) :=
    continuousOn_const.congr (fun t ht => P.eval_of_paramLen_le ht)
  have h1 : ContinuousOn P.eval (Set.Iic 0 ∪ Set.Icc 0 P.paramLen) :=
    hleft.union_of_isClosed hmid isClosed_Iic isClosed_Icc
  have h2 : ContinuousOn P.eval ((Set.Iic 0 ∪ Set.Icc 0 P.paramLen) ∪ Set.Ici P.paramLen) :=
    h1.union_of_isClosed hright (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Set.Iic (0 : ℝ) ∪ Set.Icc 0 P.paramLen) ∪ Set.Ici P.paramLen = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_total t 0 with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total t P.paramLen with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  rw [huniv] at h2
  exact continuousOn_univ.mp h2

/-- Arc length of the subcurve `P[u, v]` inside the closed ball `B(p, r)`. -/
noncomputable def subcurveLengthInBall (P : PolygonalCurve d) (u v : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ∑ i : Fin P.numEdges,
    (P.edge i).subLengthInBall (max 0 (min 1 (u - (i.1 : ℝ))))
      (max 0 (min 1 (v - (i.1 : ℝ)))) p r

/-- Sum formula for `subcurveLengthInBall`. -/
theorem subcurveLengthInBall_eq_sum (P : PolygonalCurve d) (u v : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    P.subcurveLengthInBall u v p r =
      ∑ i : Fin P.numEdges,
        (P.edge i).subLengthInBall (max 0 (min 1 (u - (i.1 : ℝ))))
          (max 0 (min 1 (v - (i.1 : ℝ)))) p r := by
  rfl

/-- Total arc length of the polygonal curve `P` inside the closed ball `B(p, r)`. -/
noncomputable def lengthInBall (P : PolygonalCurve d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ∑ i : Fin P.numEdges, (P.edge i).lengthInBall p r

/-- Sum formula for `lengthInBall`. -/
theorem lengthInBall_eq_sum (P : PolygonalCurve d) (p : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    P.lengthInBall p r = ∑ i : Fin P.numEdges, (P.edge i).lengthInBall p r := by
  rfl

end PolygonalCurve

/-! ### $c$-Packedness -/

/-- A finite indexed family of line segments `E` in `ℝ^d` is `$c$-packed` if for every Euclidean
ball `B(p, r)` of radius `r > 0`, the total arc length of `E` inside `B(p, r)` is at most `c * r`.
Using an indexed family preserves edge multiplicities for curves with overlapping edges. -/
def IsPackedSegments {d : ℕ} {ι : Type*} [Fintype ι] (E : ι → Segment d) (c : ℝ) : Prop :=
  ∀ (p : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
    ∑ i : ι, (E i).lengthInBall p r ≤ c * r

/-- Characterization of `IsPackedSegments`. -/
theorem isPackedSegments_iff {d : ℕ} {ι : Type*} [Fintype ι] (E : ι → Segment d) (c : ℝ) :
    IsPackedSegments E c ↔
      ∀ (p : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∑ i : ι, (E i).lengthInBall p r ≤ c * r :=
  Iff.rfl

/-- A polygonal curve `P` is `$c$-packed` if its edge family is `$c$-packed`. -/
def IsPacked {d : ℕ} (P : PolygonalCurve d) (c : ℝ) : Prop :=
  IsPackedSegments P.edge c

/-- Characterization of `IsPacked` in terms of `PolygonalCurve.lengthInBall`. -/
theorem isPacked_iff {d : ℕ} (P : PolygonalCurve d) (c : ℝ) :
    IsPacked P c ↔ ∀ (p : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      P.lengthInBall p r ≤ c * r :=
  Iff.rfl

/-- Characterization of `IsPacked` in terms of `IsPackedSegments P.edge`. -/
theorem isPacked_iff_segments {d : ℕ} (P : PolygonalCurve d) (c : ℝ) :
    IsPacked P c ↔ IsPackedSegments P.edge c :=
  Iff.rfl

/-- Packedness constant is monotone: a `c₁`-packed curve is `c₂`-packed for `c₁ ≤ c₂`. -/
theorem IsPacked.mono {d : ℕ} {P : PolygonalCurve d} {c₁ c₂ : ℝ}
    (hP : IsPacked P c₁) (h : c₁ ≤ c₂) : IsPacked P c₂ := by
  intro p r hr
  exact le_trans (hP p r hr) (mul_le_mul_of_nonneg_right h hr.le)

/-! ### Reparametrisations, Continuous Fréchet Distance, and Free Space -/

/-- A reparametrisation of `[0, L]`: a non-decreasing surjection `[0, 1] → [0, L]`. -/
@[ext]
structure Reparam (L : ℝ) where
  /-- The underlying reparametrisation function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- The function is non-decreasing on `[0, 1]`. -/
  monotone_on : MonotoneOn toFun (Set.Icc 0 1)
  /-- The function maps `[0, 1]` into `[0, L]`. -/
  maps_to : Set.MapsTo toFun (Set.Icc 0 1) (Set.Icc 0 L)
  /-- The function surjects `[0, 1]` onto `[0, L]`. -/
  surj_on : Set.SurjOn toFun (Set.Icc 0 1) (Set.Icc 0 L)

/-- Bottleneck cost `max_{t ∈ [0, 1]} ‖P(f(t)) - Q(g(t))‖` of a matching `(f, g)`. -/
noncomputable def matchingCost {d : ℕ} (P Q : PolygonalCurve d)
    (f : Reparam P.paramLen) (g : Reparam Q.paramLen) : ℝ :=
  sSup ((fun t => dist (P.eval (f.toFun t)) (Q.eval (g.toFun t))) '' Set.Icc 0 1)

/-- Defining formula for `matchingCost`. -/
theorem matchingCost_eq {d : ℕ} (P Q : PolygonalCurve d)
    (f : Reparam P.paramLen) (g : Reparam Q.paramLen) :
    matchingCost P Q f g =
      sSup ((fun t => dist (P.eval (f.toFun t)) (Q.eval (g.toFun t))) '' Set.Icc 0 1) := by
  rfl

/-- The continuous Fréchet distance `d_F(P, Q)` between two polygonal curves in `ℝ^d`. -/
noncomputable def frechetDist {d : ℕ} (P Q : PolygonalCurve d) : ℝ :=
  sInf {Δ : ℝ | ∃ (f : Reparam P.paramLen) (g : Reparam Q.paramLen),
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ Δ}

/-- Defining formula for `frechetDist`. -/
theorem frechetDist_eq_sInf {d : ℕ} (P Q : PolygonalCurve d) :
    frechetDist P Q =
      sInf {Δ : ℝ | ∃ (f : Reparam P.paramLen) (g : Reparam Q.paramLen),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f.toFun t)) (Q.eval (g.toFun t)) ≤ Δ} := by
  rfl

/-- A point `(x, y)` in the parameter space `[0, P.paramLen] × [0, Q.paramLen]` is `Δ`-free
if `‖P(x) - Q(y)‖ ≤ Δ` (Section 2, Definition). -/
def IsFreePoint {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ) (x y : ℝ) : Prop :=
  x ∈ Set.Icc 0 P.paramLen ∧ y ∈ Set.Icc 0 Q.paramLen ∧ dist (P.eval x) (Q.eval y) ≤ Δ

/-- Characterization of `IsFreePoint`. -/
theorem isFreePoint_iff {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ) (x y : ℝ) :
    IsFreePoint P Q Δ x y ↔
      x ∈ Set.Icc 0 P.paramLen ∧ y ∈ Set.Icc 0 Q.paramLen ∧ dist (P.eval x) (Q.eval y) ≤ Δ :=
  Iff.rfl

/-- The `Δ`-free space (`Δ`-FS) of curves `P` and `Q` (Section 2, Definition). -/
def freeSpace {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ) : Set (ℝ × ℝ) :=
  {p | IsFreePoint P Q Δ p.1 p.2}

/-- Membership characterization for `freeSpace`. -/
theorem mem_freeSpace_iff {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ) (p : ℝ × ℝ) :
    p ∈ freeSpace P Q Δ ↔ IsFreePoint P Q Δ p.1 p.2 := Iff.rfl

/-- A point `(x, y)` is `Δ`-reachable if there is a monotone continuous path from `(0, 0)` to
`(x, y)` contained in `freeSpace P Q Δ` (Section 2, Definition). -/
def IsReachable {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ) (x y : ℝ) : Prop :=
  ∃ (f : Reparam x) (g : Reparam y),
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (f.toFun t, g.toFun t) ∈ freeSpace P Q Δ

/-- Characterization of `IsReachable`. -/
theorem isReachable_iff {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ) (x y : ℝ) :
    IsReachable P Q Δ x y ↔
      ∃ (f : Reparam x) (g : Reparam y),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (f.toFun t, g.toFun t) ∈ freeSpace P Q Δ := Iff.rfl

/-- Predicate that cell `[i, i + 1] × [j, j + 1]` of the parameter space of `P` and `Q` contains
at least one `Δ`-free point. -/
def CellIntersectsFreeSpace {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ)
    (i : Fin P.numEdges) (j : Fin Q.numEdges) : Prop :=
  ∃ x ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1),
    ∃ y ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1),
      dist (P.eval x) (Q.eval y) ≤ Δ

/-- Cell intersection with `Δ`-free space expressed directly in terms of edge segments. -/
theorem cellIntersectsFreeSpace_iff_edges {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ)
    (i : Fin P.numEdges) (j : Fin Q.numEdges) :
    CellIntersectsFreeSpace P Q Δ i j ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        dist ((P.edge i).eval s) ((Q.edge j).eval t) ≤ Δ := by
  constructor
  · rintro ⟨x, hx, y, hy, hdist⟩
    refine ⟨x - (i.1 : ℝ), ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      y - (j.1 : ℝ), ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rwa [← P.eval_of_mem_edge i hx, ← Q.eval_of_mem_edge j hy]
  · rintro ⟨s, hs, t, ht, hdist⟩
    have hx : (i.1 : ℝ) + s ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy : (j.1 : ℝ) + t ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨(i.1 : ℝ) + s, hx, (j.1 : ℝ) + t, hy, ?_⟩
    rw [P.eval_of_mem_edge i hx, Q.eval_of_mem_edge j hy]
    have h1 : (i.1 : ℝ) + s - (i.1 : ℝ) = s := by ring
    have h2 : (j.1 : ℝ) + t - (j.1 : ℝ) = t := by ring
    rwa [h1, h2]

/-- The finite set of parameter-space cells of `P` and `Q` intersecting `freeSpace P Q Δ`. -/
noncomputable def freeCells {d : ℕ} (P Q : PolygonalCurve d) (Δ : ℝ) :
    Finset (Fin P.numEdges × Fin Q.numEdges) := by
  classical
  exact Finset.univ.filter fun c => CellIntersectsFreeSpace P Q Δ c.1 c.2

/-- Membership characterization for `freeCells`. -/
theorem mem_freeCells {d : ℕ} {P Q : PolygonalCurve d} {Δ : ℝ}
    {c : Fin P.numEdges × Fin Q.numEdges} :
    c ∈ freeCells P Q Δ ↔ CellIntersectsFreeSpace P Q Δ c.1 c.2 := by
  classical
  unfold freeCells
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- An edge of `Q` is *short* (relative to `P`) if its length is at most `4 * d_F(P, Q)`
(Section 3.1). -/
def IsShortEdge {d : ℕ} (P Q : PolygonalCurve d) (j : Fin Q.numEdges) : Prop :=
  (Q.edge j).length ≤ 4 * frechetDist P Q

/-- Characterization of `IsShortEdge`. -/
theorem isShortEdge_iff {d : ℕ} (P Q : PolygonalCurve d) (j : Fin Q.numEdges) :
    IsShortEdge P Q j ↔ (Q.edge j).length ≤ 4 * frechetDist P Q := Iff.rfl

/-- An edge of `Q` is *long* (relative to `P`) if its length exceeds `4 * d_F(P, Q)`
(Section 3.1). -/
def IsLongEdge {d : ℕ} (P Q : PolygonalCurve d) (j : Fin Q.numEdges) : Prop :=
  4 * frechetDist P Q < (Q.edge j).length

/-- Characterization of `IsLongEdge`. -/
theorem isLongEdge_iff {d : ℕ} (P Q : PolygonalCurve d) (j : Fin Q.numEdges) :
    IsLongEdge P Q j ↔ 4 * frechetDist P Q < (Q.edge j).length := Iff.rfl

/-- The finite set of long edges of `Q` relative to `P` (Section 3.1). -/
noncomputable def longEdges {d : ℕ} (P Q : PolygonalCurve d) : Finset (Fin Q.numEdges) := by
  classical
  exact Finset.univ.filter fun j => IsLongEdge P Q j

/-- Membership characterization for `longEdges`. -/
theorem mem_longEdges {d : ℕ} {P Q : PolygonalCurve d} {j : Fin Q.numEdges} :
    j ∈ longEdges P Q ↔ IsLongEdge P Q j := by
  classical
  unfold longEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Short parameter-space cells of `(S, Q)` containing a `Δ`-free point (Section 3.1–3.2). -/
noncomputable def shortFreeCells {d : ℕ} (P Q S : PolygonalCurve d) (Δ : ℝ) :
    Finset (Fin S.numEdges × Fin Q.numEdges) := by
  classical
  exact (freeCells S Q Δ).filter fun c => IsShortEdge P Q c.2

/-- Long parameter-space cells of `(S, Q)` containing a `Δ`-free point (Section 3.1–3.2). -/
noncomputable def longFreeCells {d : ℕ} (P Q S : PolygonalCurve d) (Δ : ℝ) :
    Finset (Fin S.numEdges × Fin Q.numEdges) := by
  classical
  exact (freeCells S Q Δ).filter fun c => IsLongEdge P Q c.2

/-- Membership characterization for `shortFreeCells`. -/
theorem mem_shortFreeCells {d : ℕ} {P Q S : PolygonalCurve d} {Δ : ℝ}
    {c : Fin S.numEdges × Fin Q.numEdges} :
    c ∈ shortFreeCells P Q S Δ ↔ c ∈ freeCells S Q Δ ∧ IsShortEdge P Q c.2 := by
  classical
  unfold shortFreeCells
  simp only [Finset.mem_filter]

/-- Membership characterization for `longFreeCells`. -/
theorem mem_longFreeCells {d : ℕ} {P Q S : PolygonalCurve d} {Δ : ℝ}
    {c : Fin S.numEdges × Fin Q.numEdges} :
    c ∈ longFreeCells P Q S Δ ↔ c ∈ freeCells S Q Δ ∧ IsLongEdge P Q c.2 := by
  classical
  unfold longFreeCells
  simp only [Finset.mem_filter]

/-- Free cells partition disjointly into short free cells and long free cells. -/
theorem card_freeCells_eq_short_add_long {d : ℕ} (P Q S : PolygonalCurve d) (Δ : ℝ) :
    (freeCells S Q Δ).card =
      (shortFreeCells P Q S Δ).card + (longFreeCells P Q S Δ).card := by
  have hdisj : Disjoint (shortFreeCells P Q S Δ) (longFreeCells P Q S Δ) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [mem_shortFreeCells, IsShortEdge] at hc1
    rw [mem_longFreeCells, IsLongEdge] at hc2
    linarith [hc1.2, hc2.2]
  have hunion : shortFreeCells P Q S Δ ∪ longFreeCells P Q S Δ = freeCells S Q Δ := by
    ext c
    simp only [Finset.mem_union, mem_shortFreeCells, mem_longFreeCells, IsShortEdge, IsLongEdge]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (Q.edge c.2).length (4 * frechetDist P Q) with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-! ### Greedy $\mu$-Simplification (Definition 3.1) -/

/-- Auxiliary forward scan selecting the next vertex at distance at least `μ` from `last`. -/
noncomputable def greedyScan {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (last : Fin P.numVertices) : List (Fin P.numVertices) → List (Fin P.numVertices)
  | [] => []
  | cur :: rest => by
    classical
    exact if μ ≤ dist (P.vertex last) (P.vertex cur) then
      cur :: greedyScan P μ cur rest
    else
      greedyScan P μ last rest

/-- `greedyScan` on the empty list returns `[]`. -/
@[simp]
theorem greedyScan_nil {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) (last : Fin P.numVertices) :
    greedyScan P μ last [] = [] := by
  rfl

/-- `greedyScan` step equation on a cons list. -/
theorem greedyScan_cons {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (last cur : Fin P.numVertices) (rest : List (Fin P.numVertices)) :
    greedyScan P μ last (cur :: rest) =
      (by classical
        exact if μ ≤ dist (P.vertex last) (P.vertex cur) then
          cur :: greedyScan P μ cur rest
        else
          greedyScan P μ last rest) := by
  rfl

/-- The ordered list of vertex indices chosen by the greedy `μ`-simplification of `P`
(Definition 3.1). Starts at index `0` and greedily appends the first subsequent vertex at
distance at least `μ` from the previously selected vertex. -/
noncomputable def greedySimplIndices {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    List (Fin P.numVertices) :=
  let v0 : Fin P.numVertices := ⟨0, P.numVertices_pos⟩
  v0 :: greedyScan P μ v0 (List.finRange P.numVertices).tail

/-- Defining equation for `greedySimplIndices`. -/
theorem greedySimplIndices_eq {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    greedySimplIndices P μ =
      ⟨0, P.numVertices_pos⟩ ::
        greedyScan P μ ⟨0, P.numVertices_pos⟩ (List.finRange P.numVertices).tail := by
  rfl

/-- Every greedy `μ`-simplification has at least one vertex. -/
theorem greedySimplIndices_length_pos {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    0 < (greedySimplIndices P μ).length := by
  simp [greedySimplIndices]

/-- The greedy `μ`-simplification of a polygonal curve `P` (Definition 3.1,
`def:greedy_simplification`). -/
noncomputable def greedySimplification {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    PolygonalCurve d where
  numVertices := (greedySimplIndices P μ).length
  numVertices_pos := greedySimplIndices_length_pos P μ
  vertex i := P.vertex ((greedySimplIndices P μ).get i)

/-- Number of vertices of the greedy `μ`-simplification. -/
theorem greedySimplification_numVertices {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    (greedySimplification P μ).numVertices = (greedySimplIndices P μ).length := by
  rfl

/-- The `i`-th vertex of `greedySimplification P μ` matches `greedySimplIndices P μ`. -/
theorem greedySimplification_vertex {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (i : Fin (greedySimplification P μ).numVertices) :
    (greedySimplification P μ).vertex i =
      P.vertex ((greedySimplIndices P μ).get
        (Fin.cast (greedySimplification_numVertices P μ) i)) := by
  rfl

end Papers.arxiv_2508_10537
