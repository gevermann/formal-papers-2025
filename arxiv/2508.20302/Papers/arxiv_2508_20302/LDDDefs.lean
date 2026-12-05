module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_20302.LDDBalancedSet
public import CslibFrontier.Probability.PMF.Uniform

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Directed Low-Diameter Decomposition: Algorithm and Structural Invariants

Defines Algorithm 1 (`LowDiameterDecomposition`, Appendix A, `main.tex:568-624`), proves
Phase 1 Hoeffding concentration (`not_goodMark_prob_le`), heavy-pair diameter
(`heavy_pair_dist_le`), recursion-depth bounds (`lddLevels_le_ten_mul_log`), and the
deterministic support invariants (`lddAuxPMF_support_valid`). The per-edge cut-probability
proof and Lemma 3.5 (`lem:LDD`) are completed in `LDD.lean`.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.LddOut`: output record `(cutEdges, blocks, cost)`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.lddLevels`: recursion-depth recurrence.
- `Papers.«arxiv-2508.20302».WeightedDigraph.lddAuxPMF`: recursive Algorithm 1 on `G[W]`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.lddPMF`: top-level Algorithm 1 on `G`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.LddValid`: deterministic structural invariants.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.lddLevels_le_ten_mul_log`:
  `lddLevels k ≤ 10 * log k` for `k ≥ 1`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.not_goodMark_prob_le`: Phase 1 marking failure
  probability is at most `4 / n ^ (deg + 2)`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.lddAuxPMF_support_valid`: every output in the
  support of `lddAuxPMF` is valid, topologically ordered, of weak diameter `≤ d`, and
  satisfies the deterministic work and depth bounds.
-/

public section

namespace Papers.arxiv_2508_20302

open Cslib.Probability.PMF
open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Auxiliary Graph Lemmas -/

/-- Reversal commutes with induced-subgraph restriction. -/
theorem restrict_reverse [DecidableEq V] (G : WeightedDigraph V) (W : Finset V) :
    (G.restrict W).reverse = G.reverse.restrict W := by
  ext u v; simp [restrict, reverse, and_comm]

/-- Distances in an induced subgraph decrease monotonically when enlarging the vertex subset. -/
theorem dist_restrict_mono [DecidableEq V] {G : WeightedDigraph V} {S W : Finset V}
    (hSW : S ⊆ W) (u v : V) :
    (G.restrict W).dist u v ≤ (G.restrict S).dist u v := by
  refine le_dist_of_forall_walk fun p ↦ ?_
  let q : Walk (G.restrict W) u v :=
    p.map fun h ↦ by
      rw [adj_restrict_iff] at h ⊢
      exact ⟨hSW h.1, hSW h.2.1, h.2.2⟩
  have hwt : q.weight = p.weight :=
    p.weight_map_eq _ fun _ ↦ by simp [edgeLen_restrict]
  simpa [hwt] using dist_le_walk_weight q

/-! ### Output Type and Recursion-Depth Bound -/

/-- Output of Algorithm 1 (`LowDiameterDecomposition`, `main.tex:569`): cut edge set `E^{rem}`,
topologically ordered vertex blocks `V₁, ..., V_ℓ`, and parallel work-depth cost. -/
@[ext]
structure LddOut (V : Type*) where
  /-- Removed edges `E^{rem}`. -/
  cutEdges : Finset (V × V)
  /-- Topologically ordered vertex partition `V₁, ..., V_ℓ`. -/
  blocks : List (Finset V)
  /-- Structural parallel work-depth accounting. -/
  cost : ParCost

/-- Maximum recursion depth of Algorithm 1 when every recursive subproblem shrinks by at least
a `9 / 10` factor: `lddLevels k = 0` for `k ≤ 1`, and `1 + lddLevels (9 * k / 10)` otherwise. -/
def lddLevels (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else 1 + lddLevels (9 * k / 10)
termination_by k
decreasing_by omega

/-- Recursive step equation of `lddLevels` for `k ≥ 2`. -/
theorem lddLevels_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    lddLevels k = 1 + lddLevels (9 * k / 10) := by
  rw [lddLevels.eq_def]; simp [show ¬k ≤ 1 by omega]

/-- `lddLevels` is monotone. -/
theorem lddLevels_mono : Monotone lddLevels := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [lddLevels.eq_def, lddLevels.eq_def (k := b)]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · have hrec : 9 * a / 10 ≤ 9 * b / 10 := Nat.div_le_div_right (by omega)
      exact Nat.add_le_add_left (ih (9 * b / 10) (by omega) hrec) 1

/-- `lddLevels k ≤ 10 * log k` for all `k ≥ 1`. -/
theorem lddLevels_le_ten_mul_log {k : ℕ} (hk : 1 ≤ k) :
    (lddLevels k : ℝ) ≤ 10 * Real.log (k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [lddLevels.eq_def]
    split_ifs with hk1
    · have hkeq : k = 1 := by omega
      subst hkeq; simp
    · have hk2 : 2 ≤ k := by omega
      set k' := 9 * k / 10
      have hlog_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      by_cases hk'1 : k' ≤ 1
      · have h0 : lddLevels k' = 0 := by rw [lddLevels.eq_def]; simp [hk'1]
        rw [h0, add_zero]
        have hlog2_le : Real.log 2 ≤ Real.log (k : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
        push_cast
        linarith
      · have hk'_pos : 1 ≤ k' := by omega
        have hk'_lt : k' < k := by omega
        have hrec := ih k' hk'_lt hk'_pos
        have hk'R_le : (k' : ℝ) ≤ (9 / 10 : ℝ) * (k : ℝ) := by
          have h10 : 10 * k' ≤ 9 * k := by omega
          have h10R : (10 : ℝ) * (k' : ℝ) ≤ 9 * (k : ℝ) := by exact_mod_cast h10
          linarith
        have hlog_step : Real.log (k' : ℝ) ≤ Real.log (k : ℝ) - Real.log (10 / 9 : ℝ) := by
          have hk'_posR : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'_pos
          have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
          have h1 : Real.log (k' : ℝ) ≤ Real.log ((9 / 10 : ℝ) * (k : ℝ)) :=
            Real.log_le_log hk'_posR hk'R_le
          rw [Real.log_mul (by norm_num) (ne_of_gt hk_posR)] at h1
          have hinv : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
            rw [← Real.log_inv]; norm_num
          linarith
        have hlog_10_9 : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
          have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
          linarith
        push_cast
        linarith

/-! ### Phase 1 Marking Parameters and Hoeffding Concentration -/

/-- Number of uniform vertex samples in Phase 1 of Algorithm 1 (`main.tex:576`). -/
noncomputable def lddSampleCount (n deg : ℕ) : ℕ :=
  Nat.ceil (50 * ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ)) + 1

/-- `lddSampleCount` is always at least `1`. -/
theorem one_le_lddSampleCount (n deg : ℕ) : 1 ≤ lddSampleCount n deg := by
  simp [lddSampleCount]

/-- Geometric parameter `p = min(1, (deg + 3) log n / ⌊d / 4⌋)` for Algorithm 2 (`main.tex:629`). -/
noncomputable def lddGeomParam (n deg d : ℕ) : ℝ :=
  min 1 (((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) / ((d / 4 : ℕ) : ℝ))

/-- Semantic formula for `lddGeomParam`. -/
theorem lddGeomParam_eq (n deg d : ℕ) :
    lddGeomParam n deg d = min 1 (((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) / ((d / 4 : ℕ) : ℝ)) := by
  rfl

/-- Nonnegativity of `lddGeomParam`. -/
theorem lddGeomParam_nonneg {n : ℕ} (hn : 1 ≤ n) (deg d : ℕ) :
    0 ≤ lddGeomParam n deg d := by
  unfold lddGeomParam
  refine le_min zero_le_one ?_
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  positivity

/-- Upper bound `lddGeomParam ≤ 1`. -/
theorem lddGeomParam_le_one (n deg d : ℕ) :
    lddGeomParam n deg d ≤ 1 :=
  min_le_left _ _

/-- Number of Phase 1 samples landing in `Ball_{G[W]}^{in}(v, d / 4)`. -/
noncomputable def inLightCount [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W : Finset V)
    (d : ℕ) {s : ℕ} (S : Fin s → W) (v : V) : ℕ :=
  (Finset.univ.filter (fun j : Fin s ↦ (S j).1 ∈ (G.restrict W).inBall v (d / 4))).card

/-- Number of Phase 1 samples landing in `Ball_{G[W]}^{out}(v, d / 4)`. -/
noncomputable def outLightCount [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W : Finset V)
    (d : ℕ) {s : ℕ} (S : Fin s → W) (v : V) : ℕ :=
  (Finset.univ.filter (fun j : Fin s ↦ (S j).1 ∈ (G.restrict W).outBall v (d / 4))).card

/-- Set `V_in` of vertices marked in-light in Phase 1 (`main.tex:584`). -/
noncomputable def vInSet [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W : Finset V) (d : ℕ)
    {s : ℕ} (S : Fin s → W) : Finset V :=
  W.filter (fun v ↦ 10 * inLightCount G W d S v ≤ 6 * s)

/-- Every vertex in `vInSet G W d S` belongs to `W`. -/
theorem vInSet_subset [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W : Finset V) (d : ℕ)
    {s : ℕ} (S : Fin s → W) : vInSet G W d S ⊆ W := by
  exact Finset.filter_subset _ W

/-- Set `V_out` of vertices marked out-light in Phase 1 (`main.tex:586`). -/
noncomputable def vOutSet [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W : Finset V) (d : ℕ)
    {s : ℕ} (S : Fin s → W) : Finset V :=
  W.filter (fun v ↦ ¬(10 * inLightCount G W d S v ≤ 6 * s) ∧
    10 * outLightCount G W d S v ≤ 6 * s)

/-- Every vertex in `vOutSet G W d S` belongs to `W`. -/
theorem vOutSet_subset [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W : Finset V) (d : ℕ)
    {s : ℕ} (S : Fin s → W) : vOutSet G W d S ⊆ W := by
  exact Finset.filter_subset _ W

/-- Phase 1 empirical-concentration event: for every `v ∈ W`, both in-ball and out-ball sample
fractions deviate from their true fractions in `W` by strictly less than `1 / 10`. -/
def GoodMark [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W : Finset V) (d : ℕ)
    {s : ℕ} (S : Fin s → W) : Prop :=
  ∀ v ∈ W,
    |(inLightCount G W d S v : ℝ) -
      (s : ℝ) * (((G.restrict W).inBall v (d / 4)).card : ℝ) / (W.card : ℝ)| < (s : ℝ) / 10 ∧
    |(outLightCount G W d S v : ℝ) -
      (s : ℝ) * (((G.restrict W).outBall v (d / 4)).card : ℝ) / (W.card : ℝ)| < (s : ℝ) / 10

/-- Every vertex in `(G.restrict W).inBall v r` lies in `W` whenever `v ∈ W`. -/
theorem inBall_restrict_subset [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) {v : V} (hv : v ∈ W) (r : ℕ) :
    (G.restrict W).inBall v r ⊆ W := by
  intro x hx
  rw [inBall_eq_outBall_reverse, restrict_reverse] at hx
  exact outBall_restrict_subset G.reverse W hv r hx

/-- Under `GoodMark`, every vertex in `vInSet` has `|Ball^{in}(v, d/4)| ≤ 0.7 |W|`, every vertex
in `vOutSet` has `|Ball^{out}(v, d/4)| ≤ 0.7 |W|`, and every remaining heavy vertex has both balls
strictly larger than `0.5 |W|`. -/
theorem goodMark_card_bounds [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {W : Finset V} {d s : ℕ} (hW : W.Nonempty) (hs : 1 ≤ s) {S : Fin s → W}
    (hgood : GoodMark G W d S) :
    (∀ v ∈ vInSet G W d S, 10 * ((G.restrict W).inBall v (d / 4)).card ≤ 7 * W.card) ∧
    (∀ v ∈ vOutSet G W d S, 10 * ((G.restrict W).outBall v (d / 4)).card ≤ 7 * W.card) ∧
    (∀ v ∈ W, v ∉ vInSet G W d S → v ∉ vOutSet G W d S →
      W.card < 2 * ((G.restrict W).inBall v (d / 4)).card ∧
      W.card < 2 * ((G.restrict W).outBall v (d / 4)).card) := by
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsne : (s : ℝ) ≠ 0 := ne_of_gt hspos
  have hWne : (W.card : ℝ) ≠ 0 := ne_of_gt hWpos
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [vInSet, Finset.mem_filter] at hv
    have habs := (hgood v hv.1).1
    rw [abs_lt] at habs
    have hcnt : (10 : ℝ) * (inLightCount G W d S v : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hv.2
    have h2 : (10 : ℝ) * ((s : ℝ) * (((G.restrict W).inBall v (d / 4)).card : ℝ) / (W.card : ℝ)) <
        7 * (s : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_right h2 hWpos
    field_simp at hmul
    exact_mod_cast (by linarith : (10 : ℝ) * (((G.restrict W).inBall v (d / 4)).card : ℝ) ≤
      7 * (W.card : ℝ))
  · intro v hv
    simp only [vOutSet, Finset.mem_filter] at hv
    have habs := (hgood v hv.1).2
    rw [abs_lt] at habs
    have hcnt : (10 : ℝ) * (outLightCount G W d S v : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hv.2.2
    have h2 : (10 : ℝ) * ((s : ℝ) * (((G.restrict W).outBall v (d / 4)).card : ℝ) / (W.card : ℝ)) <
        7 * (s : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_right h2 hWpos
    field_simp at hmul
    exact_mod_cast (by linarith : (10 : ℝ) * (((G.restrict W).outBall v (d / 4)).card : ℝ) ≤
      7 * (W.card : ℝ))
  · intro v hv hnin hnout
    simp only [vInSet, vOutSet, Finset.mem_filter, hv, true_and, not_and] at hnin hnout
    have hgt_in : 6 * s < 10 * inLightCount G W d S v := by omega
    have hgt_out : 6 * s < 10 * outLightCount G W d S v := by have := hnout hnin; omega
    have hinR : 6 * (s : ℝ) < 10 * (inLightCount G W d S v : ℝ) := by exact_mod_cast hgt_in
    have houtR : 6 * (s : ℝ) < 10 * (outLightCount G W d S v : ℝ) := by exact_mod_cast hgt_out
    have habs_in := (hgood v hv).1
    have habs_out := (hgood v hv).2
    rw [abs_lt] at habs_in habs_out
    constructor
    · have h2 : 5 * (s : ℝ) <
          10 * ((s : ℝ) * (((G.restrict W).inBall v (d / 4)).card : ℝ) / (W.card : ℝ)) := by
        linarith
      have hmul := mul_lt_mul_of_pos_right h2 hWpos
      field_simp at hmul
      exact_mod_cast (by linarith : (W.card : ℝ) <
        2 * (((G.restrict W).inBall v (d / 4)).card : ℝ))
    · have h2 : 5 * (s : ℝ) <
          10 * ((s : ℝ) * (((G.restrict W).outBall v (d / 4)).card : ℝ) / (W.card : ℝ)) := by
        linarith
      have hmul := mul_lt_mul_of_pos_right h2 hWpos
      field_simp at hmul
      exact_mod_cast (by linarith : (W.card : ℝ) <
        2 * (((G.restrict W).outBall v (d / 4)).card : ℝ))

/-- Pigeonhole diameter lemma for heavy vertices: if `|outBall(u, d/4)| > |W|/2` and
`|inBall(v, d/4)| > |W|/2` inside `G[W]`, then `dist_{G[W]}(u, v) ≤ d / 2`. -/
theorem heavy_pair_dist_le [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {W : Finset V} {d : ℕ} {u v : V} (hu : u ∈ W) (hv : v ∈ W)
    (hu_out : W.card < 2 * ((G.restrict W).outBall u (d / 4)).card)
    (hv_in : W.card < 2 * ((G.restrict W).inBall v (d / 4)).card) :
    (G.restrict W).dist u v ≤ (d / 2 : ℕ) := by
  set B₁ := (G.restrict W).outBall u (d / 4)
  set B₂ := (G.restrict W).inBall v (d / 4)
  have hsub1 : B₁ ⊆ W := outBall_restrict_subset G W hu (d / 4)
  have hsub2 : B₂ ⊆ W := inBall_restrict_subset G W hv (d / 4)
  have hunion : (B₁ ∪ B₂).card ≤ W.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hadd := Finset.card_union_add_card_inter B₁ B₂
  have hinter_pos : 0 < (B₁ ∩ B₂).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hz
  have h1 : (G.restrict W).dist u z ≤ (d / 4 : ℕ) := (mem_outBall_iff _ _ _ _).mp hz.1
  have h2 : (G.restrict W).dist z v ≤ (d / 4 : ℕ) := (mem_inBall_iff _ _ _ _).mp hz.2
  calc (G.restrict W).dist u v
      ≤ (G.restrict W).dist u z + (G.restrict W).dist z v := dist_triangle _ _ _ _
    _ ≤ (d / 4 : ℕ) + (d / 4 : ℕ) := add_le_add h1 h2
    _ = ((d / 4 + d / 4 : ℕ) : ℕ∞) := by simp
    _ ≤ (d / 2 : ℕ) := Nat.cast_le.mpr (by omega)

/-- Single-subset Hoeffding tail for `s` independent uniform samples from `W`. -/
private theorem uniform_subset_hoeffding [DecidableEq V] (W B : Finset V)
    [Nonempty W] (hBW : B ⊆ W) (s : ℕ) :
    ((iid (uniformOfFintype W) s).toOuterMeasure
      {S : Fin s → W | (s : ℝ) / 10 ≤
        |((Finset.univ.filter (fun j : Fin s ↦ (S j).1 ∈ B)).card : ℝ) -
          (s : ℝ) * (B.card : ℝ) / (W.card : ℝ)|}).toReal ≤
      2 * Real.exp (-(s : ℝ) / 50) := by
  have hmean : ∀ (_ : Fin s),
      ∑ w : W, (uniformOfFintype W w).toReal * (if w.1 ∈ B then (1 : ℝ) else 0) =
        (B.card : ℝ) / (W.card : ℝ) := by
    intro _
    have hcard : Fintype.card W = W.card := Fintype.card_coe W
    have hterm : ∀ w : W, (uniformOfFintype W w).toReal = (W.card : ℝ)⁻¹ := by
      intro w
      simp [uniformOfFintype_apply, hcard]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum : (∑ w : W, if w.1 ∈ B then (1 : ℝ) else 0) = (B.card : ℝ) := by
      simp only [Finset.sum_boole, Nat.cast_inj]
      have hcard_eq : (Finset.univ.filter (fun w : W ↦ w.1 ∈ B)).card =
          (W.filter (fun x ↦ x ∈ B)).card := by
        refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨w.2, hw⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro x hx
          simp only [Finset.mem_filter] at hx
          exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
      rw [hcard_eq]
      congr 1
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ hBW hx
    rw [hsum, inv_mul_eq_div]
  have hhoef := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin s ↦ uniformOfFintype W)
    (fun (_ : Fin s) (w : W) ↦ if w.1 ∈ B then (1 : ℝ) else 0)
    (fun _ w _ ↦ by split_ifs <;> norm_num) (γ := 1 / 10) (by norm_num)
  have hsum_mean : (∑ i : Fin s, ∑ w : W,
      (uniformOfFintype W w).toReal * (if w.1 ∈ B then (1 : ℝ) else 0)) =
      (s : ℝ) * (B.card : ℝ) / (W.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hmean i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  have hsum_emp : ∀ S : Fin s → W,
      (∑ j : Fin s, if (S j).1 ∈ B then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun j : Fin s ↦ (S j).1 ∈ B)).card : ℝ) := by
    intro S; simp
  have hexp : -2 * (Fintype.card (Fin s) : ℝ) * (1 / 10 : ℝ) ^ 2 = -(s : ℝ) / 50 := by
    simp only [Fintype.card_fin]; ring
  have hev : {S : Fin s → W | (s : ℝ) / 10 ≤
      |((Finset.univ.filter (fun j : Fin s ↦ (S j).1 ∈ B)).card : ℝ) -
        (s : ℝ) * (B.card : ℝ) / (W.card : ℝ)|} =
      {S : Fin s → W | (Fintype.card (Fin s) : ℝ) * (1 / 10 : ℝ) ≤
        |(∑ j : Fin s, if (S j).1 ∈ B then (1 : ℝ) else 0) -
          ∑ i : Fin s, ∑ w : W,
            (uniformOfFintype W w).toReal * (if w.1 ∈ B then (1 : ℝ) else 0)|} := by
    ext S
    simp only [Set.mem_ofPred_eq, hsum_mean, hsum_emp, Fintype.card_fin, mul_one_div]
  rw [hev, ← hexp, iid_eq_pi]
  exact hhoef

/-- Failure probability of Phase 1 marking `GoodMark` is at most `4 / n ^ (deg + 2)`. -/
theorem not_goodMark_prob_le [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) [Nonempty W] (deg d : ℕ) (hn : 2 ≤ Fintype.card V) :
    ((iid (uniformOfFintype W) (lddSampleCount (Fintype.card V) deg)).toOuterMeasure
      {S : Fin (lddSampleCount (Fintype.card V) deg) → W | ¬GoodMark G W d S}).toReal ≤
      4 / (Fintype.card V : ℝ) ^ (deg + 2) := by
  set n := Fintype.card V
  set s := lddSampleCount n deg
  set D := iid (uniformOfFintype W) s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_bound : Real.exp (-(s : ℝ) / 50) ≤ 1 / (n : ℝ) ^ (deg + 3) := by
    have hs_ge : 50 * ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ) := by
      have hceil : 50 * ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
          (Nat.ceil (50 * ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
      have hs_eq : (s : ℝ) = (Nat.ceil (50 * ((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ)) : ℝ) + 1 := by
        simp [s, lddSampleCount]
      linarith
    have harg : -(s : ℝ) / 50 ≤ -(((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ)) := by linarith
    calc Real.exp (-(s : ℝ) / 50)
        ≤ Real.exp (-(((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (((deg + 3 : ℕ) : ℝ) * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((n : ℝ) ^ (deg + 3))⁻¹ := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
      _ = 1 / (n : ℝ) ^ (deg + 3) := (one_div _).symm
  let badIn : V → Set (Fin s → W) := fun v ↦
    {S | (s : ℝ) / 10 ≤ |(inLightCount G W d S v : ℝ) -
      (s : ℝ) * (((G.restrict W).inBall v (d / 4)).card : ℝ) / (W.card : ℝ)|}
  let badOut : V → Set (Fin s → W) := fun v ↦
    {S | (s : ℝ) / 10 ≤ |(outLightCount G W d S v : ℝ) -
      (s : ℝ) * (((G.restrict W).outBall v (d / 4)).card : ℝ) / (W.card : ℝ)|}
  have hincl : {S : Fin s → W | ¬GoodMark G W d S} ⊆
      (⋃ v ∈ W, badIn v) ∪ (⋃ v ∈ W, badOut v) := by
    intro S hS
    simp only [Set.mem_ofPred_eq, GoodMark, not_forall, not_and_or, not_lt] at hS
    rcases hS with ⟨v, hv, hbad | hbad⟩
    · left; exact Set.mem_biUnion hv hbad
    · right; exact Set.mem_biUnion hv hbad
  have hsub : (D.toOuterMeasure {S | ¬GoodMark G W d S}).toReal ≤
      (D.toOuterMeasure (⋃ v ∈ W, badIn v)).toReal +
      (D.toOuterMeasure (⋃ v ∈ W, badOut v)).toReal := by
    have hle : D.toOuterMeasure {S | ¬GoodMark G W d S} ≤
        D.toOuterMeasure (⋃ v ∈ W, badIn v) + D.toOuterMeasure (⋃ v ∈ W, badOut v) :=
      le_trans ((D.toOuterMeasure).mono hincl)
        (MeasureTheory.measure_union_le (μ := D.toOuterMeasure) _ _)
    have hnt1 := toOuterMeasure_ne_top D (⋃ v ∈ W, badIn v)
    have hnt2 := toOuterMeasure_ne_top D (⋃ v ∈ W, badOut v)
    simpa only [ENNReal.toReal_add hnt1 hnt2] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt1, hnt2⟩) hle
  have hIn : (D.toOuterMeasure (⋃ v ∈ W, badIn v)).toReal ≤
      (W.card : ℝ) * (2 / (n : ℝ) ^ (deg + 3)) := by
    calc (D.toOuterMeasure (⋃ v ∈ W, badIn v)).toReal
        ≤ ∑ v ∈ W, (D.toOuterMeasure (badIn v)).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le D W badIn
      _ ≤ ∑ _v ∈ W, (2 / (n : ℝ) ^ (deg + 3)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hh := uniform_subset_hoeffding W ((G.restrict W).inBall v (d / 4))
            (inBall_restrict_subset G W hv (d / 4)) s
          calc (D.toOuterMeasure (badIn v)).toReal
              ≤ 2 * Real.exp (-(s : ℝ) / 50) := hh
            _ ≤ 2 * (1 / (n : ℝ) ^ (deg + 3)) := by linarith
            _ = 2 / (n : ℝ) ^ (deg + 3) := by ring
      _ = (W.card : ℝ) * (2 / (n : ℝ) ^ (deg + 3)) := by simp
  have hOut : (D.toOuterMeasure (⋃ v ∈ W, badOut v)).toReal ≤
      (W.card : ℝ) * (2 / (n : ℝ) ^ (deg + 3)) := by
    calc (D.toOuterMeasure (⋃ v ∈ W, badOut v)).toReal
        ≤ ∑ v ∈ W, (D.toOuterMeasure (badOut v)).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le D W badOut
      _ ≤ ∑ _v ∈ W, (2 / (n : ℝ) ^ (deg + 3)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hh := uniform_subset_hoeffding W ((G.restrict W).outBall v (d / 4))
            (outBall_restrict_subset G W hv (d / 4)) s
          calc (D.toOuterMeasure (badOut v)).toReal
              ≤ 2 * Real.exp (-(s : ℝ) / 50) := hh
            _ ≤ 2 * (1 / (n : ℝ) ^ (deg + 3)) := by linarith
            _ = 2 / (n : ℝ) ^ (deg + 3) := by ring
      _ = (W.card : ℝ) * (2 / (n : ℝ) ^ (deg + 3)) := by simp
  have hWle : (W.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ W
  have hpow : (n : ℝ) ^ (deg + 3) = (n : ℝ) * (n : ℝ) ^ (deg + 2) := by
    rw [show deg + 3 = (deg + 2) + 1 by omega, pow_succ]; ring
  calc (D.toOuterMeasure {S | ¬GoodMark G W d S}).toReal
      ≤ (W.card : ℝ) * (2 / (n : ℝ) ^ (deg + 3)) + (W.card : ℝ) * (2 / (n : ℝ) ^ (deg + 3)) :=
        by linarith
    _ = (W.card : ℝ) * (4 / (n : ℝ) ^ (deg + 3)) := by ring
    _ ≤ (n : ℝ) * (4 / (n : ℝ) ^ (deg + 3)) :=
        mul_le_mul_of_nonneg_right hWle (by positivity)
    _ = 4 / (n : ℝ) ^ (deg + 2) := by
        rw [hpow]
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp

/-! ### Algorithm 1: `LowDiameterDecomposition` -/

/-- Check whether `W \ (A_in ∪ A_out)` passes the Clean-up weak-diameter and size check
(`main.tex:613-616`). -/
def lddCleanupOk [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (W Ain Aout : Finset V)
    (d : ℕ) : Prop :=
  2 * (Ain ∪ Aout).card < W.card ∧
  ∃ u ∈ W \ (Ain ∪ Aout),
    W \ (Ain ∪ Aout) ⊆ (G.restrict W).inBall u (d / 2) ∩ (G.restrict W).outBall u (d / 2)

/-- Characterization of `lddCleanupOk`. -/
theorem lddCleanupOk_iff [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W Ain Aout : Finset V) (d : ℕ) :
    lddCleanupOk G W Ain Aout d ↔
      2 * (Ain ∪ Aout).card < W.card ∧
      ∃ u ∈ W \ (Ain ∪ Aout),
        W \ (Ain ∪ Aout) ⊆
          (G.restrict W).inBall u (d / 2) ∩ (G.restrict W).outBall u (d / 2) := by
  rfl

/-- Recursive Algorithm 1 (`LowDiameterDecomposition`, Appendix A, `main.tex:568-624`) on the
induced subgraph `G[W]`, returning a distribution over `LddOut V`. -/
noncomputable def lddAuxPMF [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) (deg d : ℕ) (W : Finset V) : PMF (LddOut V) := by
  classical
  let n := Fintype.card V
  let s := lddSampleCount n deg
  let localCost : ParCost :=
    ParCost.localOp (4 * s * ((G.restrict W).edgeCount + W.card)) (d + 1)
  if hW1 : W.card ≤ 1 then
    exact PMF.pure ⟨∅, if W.Nonempty then [W] else [], localCost⟩
  else if hd4 : d < 4 then
    exact PMF.pure ⟨(G.restrict W).edgeSet, W.toList.map (fun v ↦ {v}), localCost⟩
  else
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty W := Finset.nonempty_coe_sort.mpr hWne
    let p := lddGeomParam n deg d
    have hp0 : 0 ≤ p := lddGeomParam_nonneg Fintype.card_pos deg d
    have hp1 : p ≤ 1 := lddGeomParam_le_one n deg d
    exact (iid (uniformOfFintype W) s).bind fun S ↦
      let vsIn := (vInSet G W d S).toList
      let vsOut := (vOutSet G W d S).toList
      (findBalancedSetOutPMF G.reverse W vsIn p hp0 hp1 (d / 4)).bind fun Ain ↦
      (findBalancedSetOutPMF G W vsOut p hp0 hp1 (d / 4)).bind fun Aout ↦
        if hbalIn : Ain ⊆ W ∧ W.card < 10 * Ain.card ∧ 10 * Ain.card ≤ 9 * W.card then
          let E_in := (G.restrict W).inCut Ain
          have _h1 : Ain.card < W.card := by omega
          have _h2 : (W \ Ain).card < W.card := by
            rw [Finset.card_sdiff_of_subset hbalIn.1]; omega
          (lddAuxPMF G deg d Ain).bind fun r1 ↦
          (lddAuxPMF G deg d (W \ Ain)).map fun r2 ↦
            ⟨E_in ∪ r1.cutEdges ∪ r2.cutEdges, r1.blocks ++ r2.blocks,
              ParCost.seq localCost (ParCost.par r1.cost r2.cost)⟩
        else if hbalOut :
            Aout ⊆ W ∧ W.card < 10 * Aout.card ∧ 10 * Aout.card ≤ 9 * W.card then
          let E_out := (G.restrict W).outCut Aout
          have _h1 : Aout.card < W.card := by omega
          have _h2 : (W \ Aout).card < W.card := by
            rw [Finset.card_sdiff_of_subset hbalOut.1]; omega
          (lddAuxPMF G deg d Aout).bind fun r1 ↦
          (lddAuxPMF G deg d (W \ Aout)).map fun r2 ↦
            ⟨E_out ∪ r1.cutEdges ∪ r2.cutEdges, r2.blocks ++ r1.blocks,
              ParCost.seq localCost (ParCost.par r1.cost r2.cost)⟩
        else if hok : Ain ⊆ W ∧ Aout ⊆ W ∧ lddCleanupOk G W Ain Aout d then
          let E_in := (G.restrict W).inCut Ain
          let E_out := (G.restrict W).outCut Aout
          have hcup : 2 * (Ain ∪ Aout).card < W.card := hok.2.2.1
          have _h1 : Ain.card < W.card := by
            have := Finset.card_le_card (Finset.subset_union_left (s₁ := Ain) (s₂ := Aout))
            omega
          have _h2 : (Aout \ Ain).card < W.card := by
            have hle1 : (Aout \ Ain).card ≤ Aout.card := Finset.card_le_card Finset.sdiff_subset
            have hle2 : Aout.card ≤ (Ain ∪ Aout).card :=
              Finset.card_le_card Finset.subset_union_right
            omega
          (lddAuxPMF G deg d Ain).bind fun r1 ↦
          (lddAuxPMF G deg d (Aout \ Ain)).map fun r2 ↦
            ⟨E_in ∪ E_out ∪ r1.cutEdges ∪ r2.cutEdges,
              r1.blocks ++ [W \ (Ain ∪ Aout)] ++ r2.blocks,
              ParCost.seq localCost (ParCost.par r1.cost r2.cost)⟩
        else
          PMF.pure ⟨(G.restrict W).edgeSet, W.toList.map (fun v ↦ {v}), localCost⟩
termination_by W.card

/-- Top-level Algorithm 1 (`LowDiameterDecomposition`, Lemma 3.5, `main.tex:451-460`) on `G` with
polynomial confidence exponent `deg` and diameter parameter `d`. -/
noncomputable def lddPMF [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) (deg d : ℕ) : PMF (LddOut V) :=
  lddAuxPMF G deg d Finset.univ

/-- Semantic unfolding of `lddPMF` into `lddAuxPMF` on `Finset.univ`. -/
theorem lddPMF_eq [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) (deg d : ℕ) :
    lddPMF G deg d = lddAuxPMF G deg d Finset.univ := by
  rfl

/-- Base-case unfolding of `lddAuxPMF` when `W.card ≤ 1`. -/
theorem lddAuxPMF_of_card_le_one [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) (deg d : ℕ) {W : Finset V} (hW1 : W.card ≤ 1) :
    lddAuxPMF G deg d W =
      PMF.pure ⟨∅, if W.Nonempty then [W] else [],
        ParCost.localOp (4 * lddSampleCount (Fintype.card V) deg *
          ((G.restrict W).edgeCount + W.card)) (d + 1)⟩ := by
  rw [lddAuxPMF.eq_def]
  dsimp only
  exact dite_eq_left hW1

/-- Recursive unfolding of `lddAuxPMF` when `2 ≤ W.card` and `4 ≤ d`. -/
theorem lddAuxPMF_of_ge_two [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) (deg d : ℕ) {W : Finset V} [Nonempty W]
    (hW2 : 2 ≤ W.card) (hd4 : 4 ≤ d) :
    let n := Fintype.card V
    let s := lddSampleCount n deg
    let localCost : ParCost :=
      ParCost.localOp (4 * s * ((G.restrict W).edgeCount + W.card)) (d + 1)
    let p := lddGeomParam n deg d
    lddAuxPMF G deg d W =
      (iid (uniformOfFintype W) s).bind fun S ↦
        let vsIn := (vInSet G W d S).toList
        let vsOut := (vOutSet G W d S).toList
        (findBalancedSetOutPMF G.reverse W vsIn p (lddGeomParam_nonneg Fintype.card_pos deg d)
            (lddGeomParam_le_one n deg d) (d / 4)).bind fun Ain ↦
        (findBalancedSetOutPMF G W vsOut p (lddGeomParam_nonneg Fintype.card_pos deg d)
            (lddGeomParam_le_one n deg d) (d / 4)).bind fun Aout ↦
          if Ain ⊆ W ∧ W.card < 10 * Ain.card ∧ 10 * Ain.card ≤ 9 * W.card then
            (lddAuxPMF G deg d Ain).bind fun r1 ↦
            (lddAuxPMF G deg d (W \ Ain)).map fun r2 ↦
              ⟨(G.restrict W).inCut Ain ∪ r1.cutEdges ∪ r2.cutEdges, r1.blocks ++ r2.blocks,
                ParCost.seq localCost (ParCost.par r1.cost r2.cost)⟩
          else if Aout ⊆ W ∧ W.card < 10 * Aout.card ∧ 10 * Aout.card ≤ 9 * W.card then
            (lddAuxPMF G deg d Aout).bind fun r1 ↦
            (lddAuxPMF G deg d (W \ Aout)).map fun r2 ↦
              ⟨(G.restrict W).outCut Aout ∪ r1.cutEdges ∪ r2.cutEdges, r2.blocks ++ r1.blocks,
                ParCost.seq localCost (ParCost.par r1.cost r2.cost)⟩
          else @ite _ (Ain ⊆ W ∧ Aout ⊆ W ∧ lddCleanupOk G W Ain Aout d)
              (Classical.propDecidable _)
            ((lddAuxPMF G deg d Ain).bind fun r1 ↦
             (lddAuxPMF G deg d (Aout \ Ain)).map fun r2 ↦
               ⟨(G.restrict W).inCut Ain ∪ (G.restrict W).outCut Aout ∪ r1.cutEdges ∪ r2.cutEdges,
                 r1.blocks ++ [W \ (Ain ∪ Aout)] ++ r2.blocks,
                 ParCost.seq localCost (ParCost.par r1.cost r2.cost)⟩)
            (PMF.pure ⟨(G.restrict W).edgeSet, W.toList.map (fun v ↦ {v}), localCost⟩) := by
  classical
  dsimp only
  rw [lddAuxPMF.eq_def]
  dsimp only
  rw [dite_eq_right (by omega : ¬W.card ≤ 1), dite_eq_right (by omega : ¬d < 4)]
  congr 1; funext S; congr 1; funext Ain; congr 1; funext Aout
  by_cases h1 : Ain ⊆ W ∧ W.card < 10 * Ain.card ∧ 10 * Ain.card ≤ 9 * W.card
  · rw [dite_eq_left h1, ite_eq_left h1]
  · rw [dite_eq_right h1, ite_eq_right h1]
    by_cases h2 : Aout ⊆ W ∧ W.card < 10 * Aout.card ∧ 10 * Aout.card ≤ 9 * W.card
    · rw [dite_eq_left h2, ite_eq_left h2]
    · rw [dite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Ain ⊆ W ∧ Aout ⊆ W ∧ lddCleanupOk G W Ain Aout d
      · rw [dite_eq_left h3, ite_eq_left h3]
      · rw [dite_eq_right h3, ite_eq_right h3]

/-! ### Deterministic Support Invariants of Algorithm 1 -/

/-- Structural invariants satisfied by every output `out` in the support of
`lddAuxPMF G deg d W`. -/
structure LddValid [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (deg d : ℕ)
    (W : Finset V) (out : LddOut V) : Prop where
  /-- Every cut edge belongs to `G[W]`. -/
  cut_sub : out.cutEdges ⊆ (G.restrict W).edgeSet
  /-- Every output block is nonempty. -/
  blocks_nonempty : ∀ C ∈ out.blocks, C.Nonempty
  /-- Every output block is contained in `W`. -/
  blocks_sub : ∀ C ∈ out.blocks, C ⊆ W
  /-- Output blocks are pairwise disjoint. -/
  blocks_disj : out.blocks.Pairwise Disjoint
  /-- Output blocks cover `W`. -/
  blocks_cover : ∀ v ∈ W, ∃ C ∈ out.blocks, v ∈ C
  /-- Every surviving edge in `G[W] - cutEdges` points weakly forward in `out.blocks`. -/
  blocks_topo : ∀ (i j : Fin out.blocks.length) {u v : V},
    u ∈ out.blocks[i] → v ∈ out.blocks[j] →
    ((G.restrict W).deleteEdges out.cutEdges).Adj u v → i.1 ≤ j.1
  /-- Every output block has weak diameter at most `d` in `G[W]`. -/
  blocks_wdiam : ∀ C ∈ out.blocks, (G.restrict W).HasWeakDiameter C d
  /-- LDD makes zero shallow-graph oracle calls. -/
  oracle_zero : out.cost.seqOracleCalls = 0
  /-- LDD has zero oracle-input edge count. -/
  oracle_edges_zero : out.cost.maxOracleEdges = 0
  /-- Worst-case work bound across all recursion levels. -/
  work_le : out.cost.addWork ≤
    (lddLevels W.card + 1) *
      (4 * lddSampleCount (Fintype.card V) deg * ((G.restrict W).edgeCount + W.card))
  /-- Worst-case parallel depth bound across all recursion levels. -/
  depth_le : out.cost.addDepth ≤ (lddLevels W.card + 1) * (d + 1)

/-- Disjoint vertex subsets have disjoint restricted edge sets. -/
private theorem edgeCount_restrict_disjoint_add_le [Fintype V] [DecidableEq V]
    (G : WeightedDigraph V) {W₁ W₂ W : Finset V} (h1 : W₁ ⊆ W) (h2 : W₂ ⊆ W)
    (hdisj : Disjoint W₁ W₂) :
    (G.restrict W₁).edgeCount + (G.restrict W₂).edgeCount ≤ (G.restrict W).edgeCount := by
  have hsub1 : (G.restrict W₁).edgeSet ⊆ (G.restrict W).edgeSet := by
    intro e he
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff] at he ⊢
    exact ⟨h1 he.1, h1 he.2.1, he.2.2⟩
  have hsub2 : (G.restrict W₂).edgeSet ⊆ (G.restrict W).edgeSet := by
    intro e he
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff] at he ⊢
    exact ⟨h2 he.1, h2 he.2.1, he.2.2⟩
  have hdj : Disjoint (G.restrict W₁).edgeSet (G.restrict W₂).edgeSet := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff] at he1 he2
    exact Finset.disjoint_left.mp hdisj he1.1 he2.1
  calc (G.restrict W₁).edgeCount + (G.restrict W₂).edgeCount
      = ((G.restrict W₁).edgeSet ∪ (G.restrict W₂).edgeSet).card :=
        (Finset.card_union_of_disjoint hdj).symm
    _ ≤ (G.restrict W).edgeSet.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)

/-- `HasWeakDiameter` lifts monotonically from `G.restrict S` to `G.restrict W` when `S ⊆ W`. -/
private theorem hasWeakDiameter_restrict_mono [DecidableEq V] {G : WeightedDigraph V}
    {S W C : Finset V} {d : ℕ} (hSW : S ⊆ W) (h : (G.restrict S).HasWeakDiameter C d) :
    (G.restrict W).HasWeakDiameter C d := by
  rw [hasWeakDiameter_iff] at h ⊢
  intro u hu v hv
  exact le_trans (dist_restrict_mono hSW u v) (h u hu v hv)

/-- Helper: combining two valid disjoint sub-decompositions in a 2-way partition `W = W₁ ⊔ W₂`
where all edges from `W₂` to `W₁` are cut. -/
private theorem lddValid_combine_two [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {deg d : ℕ} {W W₁ W₂ : Finset V} {Ecut : Finset (V × V)} {r1 r2 : LddOut V}
    (hW2 : 2 ≤ W.card)
    (h1sub : W₁ ⊆ W) (h2sub : W₂ ⊆ W) (hdisj : Disjoint W₁ W₂)
    (hcov : ∀ v ∈ W, v ∈ W₁ ∨ v ∈ W₂)
    (h1sz : W₁.card ≤ 9 * W.card / 10) (h2sz : W₂.card ≤ 9 * W.card / 10)
    (hEcut_sub : Ecut ⊆ (G.restrict W).edgeSet)
    (hno_back : ∀ u v, u ∈ W₂ → v ∈ W₁ → (G.restrict W).Adj u v → (u, v) ∈ Ecut)
    (hr1 : LddValid G deg d W₁ r1) (hr2 : LddValid G deg d W₂ r2) :
    LddValid G deg d W
      ⟨Ecut ∪ r1.cutEdges ∪ r2.cutEdges, r1.blocks ++ r2.blocks,
        ParCost.seq
          (ParCost.localOp (4 * lddSampleCount (Fintype.card V) deg *
            ((G.restrict W).edgeCount + W.card)) (d + 1))
          (ParCost.par r1.cost r2.cost)⟩ := by
  have hsubE1 : (G.restrict W₁).edgeSet ⊆ (G.restrict W).edgeSet := fun e he ↦ by
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff] at he ⊢
    exact ⟨h1sub he.1, h1sub he.2.1, he.2.2⟩
  have hsubE2 : (G.restrict W₂).edgeSet ⊆ (G.restrict W).edgeSet := fun e he ↦ by
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff] at he ⊢
    exact ⟨h2sub he.1, h2sub he.2.1, he.2.2⟩
  have hlev_eq : lddLevels W.card = 1 + lddLevels (9 * W.card / 10) := by
    rw [lddLevels.eq_def]; simp [show ¬W.card ≤ 1 by omega]
  have hl1 : lddLevels W₁.card ≤ lddLevels (9 * W.card / 10) := lddLevels_mono h1sz
  have hl2 : lddLevels W₂.card ≤ lddLevels (9 * W.card / 10) := lddLevels_mono h2sz
  refine
    { cut_sub := Finset.union_subset (Finset.union_subset hEcut_sub (hr1.cut_sub.trans hsubE1))
        (hr2.cut_sub.trans hsubE2)
      blocks_nonempty := fun C hC ↦ by
        rcases List.mem_append.mp hC with h | h
        · exact hr1.blocks_nonempty C h
        · exact hr2.blocks_nonempty C h
      blocks_sub := fun C hC ↦ by
        rcases List.mem_append.mp hC with h | h
        · exact (hr1.blocks_sub C h).trans h1sub
        · exact (hr2.blocks_sub C h).trans h2sub
      blocks_disj := by
        rw [List.pairwise_append]
        refine ⟨hr1.blocks_disj, hr2.blocks_disj, fun A hA B hB ↦ ?_⟩
        exact Disjoint.mono (hr1.blocks_sub A hA) (hr2.blocks_sub B hB) hdisj
      blocks_cover := fun v hv ↦ by
        rcases hcov v hv with h1 | h2
        · obtain ⟨C, hC, hvC⟩ := hr1.blocks_cover v h1
          exact ⟨C, List.mem_append_left _ hC, hvC⟩
        · obtain ⟨C, hC, hvC⟩ := hr2.blocks_cover v h2
          exact ⟨C, List.mem_append_right _ hC, hvC⟩
      blocks_topo := fun i j {u v} hu hv hadj ↦ by
        rw [adj_deleteEdges_iff] at hadj
        rcases hadj with ⟨hnotcut, hadjW⟩
        have hi_app : i.1 < r1.blocks.length + r2.blocks.length := by
          simpa [List.length_append] using i.2
        have hj_app : j.1 < r1.blocks.length + r2.blocks.length := by
          simpa [List.length_append] using j.2
        by_cases hi : i.1 < r1.blocks.length
        · by_cases hj : j.1 < r1.blocks.length
          · have hu1 : u ∈ r1.blocks[i.1]'hi := by
              simpa [List.getElem_append_left hi] using hu
            have hv1 : v ∈ r1.blocks[j.1]'hj := by
              simpa [List.getElem_append_left hj] using hv
            have huW1 : u ∈ W₁ := hr1.blocks_sub _ (List.getElem_mem hi) hu1
            have hvW1 : v ∈ W₁ := hr1.blocks_sub _ (List.getElem_mem hj) hv1
            have hadj1 : ((G.restrict W₁).deleteEdges r1.cutEdges).Adj u v := by
              rw [adj_deleteEdges_iff, adj_restrict_iff]
              exact ⟨fun hmem ↦ hnotcut (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)),
                huW1, hvW1, ((adj_restrict_iff G W u v).mp hadjW).2.2⟩
            exact hr1.blocks_topo ⟨i.1, hi⟩ ⟨j.1, hj⟩ hu1 hv1 hadj1
          · omega
        · by_cases hj : j.1 < r1.blocks.length
          · exfalso
            have hi2 : i.1 - r1.blocks.length < r2.blocks.length := by omega
            have hu2 : u ∈ r2.blocks[i.1 - r1.blocks.length]'hi2 := by
              simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using hu
            have hv1 : v ∈ r1.blocks[j.1]'hj := by
              simpa [List.getElem_append_left hj] using hv
            have huW2 : u ∈ W₂ := hr2.blocks_sub _ (List.getElem_mem hi2) hu2
            have hvW1 : v ∈ W₁ := hr1.blocks_sub _ (List.getElem_mem hj) hv1
            exact hnotcut (Finset.mem_union_left _
              (Finset.mem_union_left _ (hno_back u v huW2 hvW1 hadjW)))
          · have hi2 : i.1 - r1.blocks.length < r2.blocks.length := by omega
            have hj2 : j.1 - r1.blocks.length < r2.blocks.length := by omega
            have hu2 : u ∈ r2.blocks[i.1 - r1.blocks.length]'hi2 := by
              simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using hu
            have hv2 : v ∈ r2.blocks[j.1 - r1.blocks.length]'hj2 := by
              simpa [List.getElem_append_right (Nat.le_of_not_lt hj)] using hv
            have huW2 : u ∈ W₂ := hr2.blocks_sub _ (List.getElem_mem hi2) hu2
            have hvW2 : v ∈ W₂ := hr2.blocks_sub _ (List.getElem_mem hj2) hv2
            have hadj2 : ((G.restrict W₂).deleteEdges r2.cutEdges).Adj u v := by
              rw [adj_deleteEdges_iff, adj_restrict_iff]
              exact ⟨fun hmem ↦ hnotcut (Finset.mem_union_right _ hmem),
                huW2, hvW2, ((adj_restrict_iff G W u v).mp hadjW).2.2⟩
            have hle := hr2.blocks_topo ⟨i.1 - r1.blocks.length, hi2⟩
              ⟨j.1 - r1.blocks.length, hj2⟩ hu2 hv2 hadj2
            dsimp only at hle
            omega
      blocks_wdiam := fun C hC ↦ by
        rcases List.mem_append.mp hC with h | h
        · exact hasWeakDiameter_restrict_mono h1sub (hr1.blocks_wdiam C h)
        · exact hasWeakDiameter_restrict_mono h2sub (hr2.blocks_wdiam C h)
      oracle_zero := by simp [ParCost.seq, ParCost.par, ParCost.localOp, hr1.oracle_zero,
        hr2.oracle_zero]
      oracle_edges_zero := by simp [ParCost.seq, ParCost.par, ParCost.localOp,
        hr1.oracle_edges_zero, hr2.oracle_edges_zero]
      work_le := by
        simp only [ParCost.seq, ParCost.par, ParCost.localOp]
        set c := 4 * lddSampleCount (Fintype.card V) deg
        have hcards : W₁.card + W₂.card ≤ W.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset h1sub h2sub)
        have hedges := edgeCount_restrict_disjoint_add_le G h1sub h2sub hdisj
        have hw1 : r1.cost.addWork ≤
            (lddLevels (9 * W.card / 10) + 1) * (c * ((G.restrict W₁).edgeCount + W₁.card)) :=
          le_trans hr1.work_le (Nat.mul_le_mul_right _ (by omega))
        have hw2 : r2.cost.addWork ≤
            (lddLevels (9 * W.card / 10) + 1) * (c * ((G.restrict W₂).edgeCount + W₂.card)) :=
          le_trans hr2.work_le (Nat.mul_le_mul_right _ (by omega))
        have hsum_rec : r1.cost.addWork + r2.cost.addWork ≤
            (lddLevels (9 * W.card / 10) + 1) * (c * ((G.restrict W).edgeCount + W.card)) := by
          calc r1.cost.addWork + r2.cost.addWork
              ≤ (lddLevels (9 * W.card / 10) + 1) *
                  (c * ((G.restrict W₁).edgeCount + W₁.card) +
                    c * ((G.restrict W₂).edgeCount + W₂.card)) := by
                have := Nat.add_le_add hw1 hw2
                rw [← Nat.mul_add] at this
                exact this
            _ = (lddLevels (9 * W.card / 10) + 1) *
                  (c * (((G.restrict W₁).edgeCount + (G.restrict W₂).edgeCount) +
                    (W₁.card + W₂.card))) := by ring
            _ ≤ (lddLevels (9 * W.card / 10) + 1) *
                  (c * ((G.restrict W).edgeCount + W.card)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hedges hcards))
        rw [hlev_eq]
        calc c * ((G.restrict W).edgeCount + W.card) + (r1.cost.addWork + r2.cost.addWork)
            ≤ c * ((G.restrict W).edgeCount + W.card) +
                (lddLevels (9 * W.card / 10) + 1) * (c * ((G.restrict W).edgeCount + W.card)) :=
              Nat.add_le_add_left hsum_rec _
          _ = (1 + lddLevels (9 * W.card / 10) + 1) *
                (c * ((G.restrict W).edgeCount + W.card)) := by ring
      depth_le := by
        simp only [ParCost.seq, ParCost.par, ParCost.localOp]
        have hd1 : r1.cost.addDepth ≤ (lddLevels (9 * W.card / 10) + 1) * (d + 1) :=
          le_trans hr1.depth_le (Nat.mul_le_mul_right _ (by omega))
        have hd2 : r2.cost.addDepth ≤ (lddLevels (9 * W.card / 10) + 1) * (d + 1) :=
          le_trans hr2.depth_le (Nat.mul_le_mul_right _ (by omega))
        rw [hlev_eq]
        have hmax : max r1.cost.addDepth r2.cost.addDepth ≤
            (lddLevels (9 * W.card / 10) + 1) * (d + 1) := max_le hd1 hd2
        calc d + 1 + max r1.cost.addDepth r2.cost.addDepth
            ≤ d + 1 + (lddLevels (9 * W.card / 10) + 1) * (d + 1) := Nat.add_le_add_left hmax _
          _ = (1 + lddLevels (9 * W.card / 10) + 1) * (d + 1) := by ring }

/-- Singleton fallback satisfies `LddValid`. -/
private theorem lddValid_singletons [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (deg d : ℕ) (W : Finset V) :
    LddValid G deg d W
      ⟨(G.restrict W).edgeSet, W.toList.map (fun v ↦ {v}),
        ParCost.localOp (4 * lddSampleCount (Fintype.card V) deg *
          ((G.restrict W).edgeCount + W.card)) (d + 1)⟩ := by
  refine
    { cut_sub := Finset.Subset.refl _
      blocks_nonempty := fun C hC ↦ by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC
        exact Finset.singleton_nonempty v
      blocks_sub := fun C hC ↦ by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hC
        exact Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hv)
      blocks_disj := by
        rw [List.pairwise_map]
        exact (Finset.nodup_toList W).imp fun hab ↦ Finset.disjoint_singleton.mpr hab
      blocks_cover := fun v hv ↦
        ⟨{v}, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, Finset.mem_singleton_self v⟩
      blocks_topo := fun i j {u v} _ _ hadj ↦ by
        rw [adj_deleteEdges_iff] at hadj
        exfalso
        apply hadj.1
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hadj.2
      blocks_wdiam := fun C hC ↦ by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC
        rw [hasWeakDiameter_iff]
        intro x hx y hy
        rw [Finset.mem_singleton] at hx hy
        subst hx; subst hy; simp
      oracle_zero := by simp [ParCost.localOp]
      oracle_edges_zero := by simp [ParCost.localOp]
      work_le := by
        simp only [ParCost.localOp]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      depth_le := by
        simp only [ParCost.localOp]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _) }

/-- Every output in the support of `lddAuxPMF G deg d W` satisfies `LddValid G deg d W`. -/
theorem lddAuxPMF_support_valid [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedDigraph V) (deg d : ℕ) :
    ∀ (W : Finset V) (out : LddOut V), out ∈ (lddAuxPMF G deg d W).support →
      LddValid G deg d W out := by
  intro W
  suffices ∀ m (W : Finset V), W.card = m → ∀ out ∈ (lddAuxPMF G deg d W).support,
      LddValid G deg d W out from this W.card W rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W hWcard out hout
    rw [lddAuxPMF.eq_def] at hout
    dsimp only at hout
    by_cases hW1 : W.card ≤ 1
    · rw [dite_eq_left hW1, PMF.mem_support_pure_iff] at hout
      subst hout
      refine
        { cut_sub := Finset.empty_subset _
          blocks_nonempty := fun C hC ↦ by
            by_cases hne : W.Nonempty
            · simp only [hne, ↓reduceIte, List.mem_singleton] at hC; rwa [hC]
            · simp only [hne, ↓reduceIte, List.not_mem_nil] at hC
          blocks_sub := fun C hC ↦ by
            by_cases hne : W.Nonempty
            · simp only [hne, ↓reduceIte, List.mem_singleton] at hC; rw [hC]
            · simp only [hne, ↓reduceIte, List.not_mem_nil] at hC
          blocks_disj := by
            by_cases hne : W.Nonempty <;> simp [hne]
          blocks_cover := fun v hv ↦ by
            have hne : W.Nonempty := ⟨v, hv⟩
            simp [hne, hv]
          blocks_topo := fun i j _ _ _ ↦ by
            have hlen : (if W.Nonempty then [W] else []).length ≤ 1 := by
              by_cases hne : W.Nonempty <;> simp [hne]
            have hi := i.2
            have hj := j.2
            change i.1 < (if W.Nonempty then [W] else []).length at hi
            change j.1 < (if W.Nonempty then [W] else []).length at hj
            omega
          blocks_wdiam := fun C hC ↦ by
            have hCeq : C = W := by
              by_cases hne : W.Nonempty
              · simp only [hne, ↓reduceIte, List.mem_singleton] at hC; exact hC
              · simp only [hne, ↓reduceIte, List.not_mem_nil] at hC
            subst hCeq
            rw [hasWeakDiameter_iff]
            intro u hu v hv
            have huv : u = v := Finset.card_le_one.mp hW1 u hu v hv
            subst huv; simp
          oracle_zero := by simp [ParCost.localOp]
          oracle_edges_zero := by simp [ParCost.localOp]
          work_le := by
            simp only [ParCost.localOp]
            exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          depth_le := by
            simp only [ParCost.localOp]
            exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _) }
    · by_cases hd4 : d < 4
      · rw [dite_eq_right hW1, dite_eq_left hd4, PMF.mem_support_pure_iff] at hout
        subst hout
        exact lddValid_singletons G deg d W
      · rw [dite_eq_right hW1, dite_eq_right hd4] at hout
        simp only [PMF.mem_support_bind_iff] at hout
        rcases hout with ⟨S, _, Ain, _, Aout, _, hbr⟩
        have hW2 : 2 ≤ W.card := by omega
        by_cases hbalIn : Ain ⊆ W ∧ W.card < 10 * Ain.card ∧ 10 * Ain.card ≤ 9 * W.card
        · rw [dite_eq_left hbalIn] at hbr
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hbr
          rcases hbr with ⟨r1, hr1, r2, hr2, rfl⟩
          have h1sz : Ain.card ≤ 9 * W.card / 10 := by omega
          have h2sz : (W \ Ain).card ≤ 9 * W.card / 10 := by
            rw [Finset.card_sdiff_of_subset hbalIn.1]; omega
          have hv1 := ih Ain.card (by omega) Ain rfl r1 hr1
          have hv2 := ih (W \ Ain).card (by omega) (W \ Ain) rfl r2 hr2
          refine lddValid_combine_two hW2 hbalIn.1 Finset.sdiff_subset disjoint_sdiff_self_right
            (fun v hv ↦ by by_cases h : v ∈ Ain <;> simp [h, hv]) h1sz h2sz
            (Finset.filter_subset _ _) (fun u v hu hv hadj ↦ ?_) hv1 hv2
          simp only [inCut, Finset.mem_filter, edgeSet, Finset.mem_univ, true_and]
          exact ⟨hadj, (Finset.mem_sdiff.mp hu).2, hv⟩
        · by_cases hbalOut : Aout ⊆ W ∧ W.card < 10 * Aout.card ∧ 10 * Aout.card ≤ 9 * W.card
          · rw [dite_eq_right hbalIn, dite_eq_left hbalOut] at hbr
            simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hbr
            rcases hbr with ⟨r1, hr1, r2, hr2, rfl⟩
            have h1sz : Aout.card ≤ 9 * W.card / 10 := by omega
            have h2sz : (W \ Aout).card ≤ 9 * W.card / 10 := by
              rw [Finset.card_sdiff_of_subset hbalOut.1]; omega
            have hv1 := ih Aout.card (by omega) Aout rfl r1 hr1
            have hv2 := ih (W \ Aout).card (by omega) (W \ Aout) rfl r2 hr2
            have hcomb := lddValid_combine_two (Ecut := (G.restrict W).outCut Aout) hW2
              Finset.sdiff_subset hbalOut.1 disjoint_sdiff_self_left
              (fun v hv ↦ by by_cases h : v ∈ Aout <;> simp [h, hv]) h2sz h1sz
              (Finset.filter_subset _ _) (fun u v hu hv hadj ↦ ?_) hv2 hv1
            · have hcut_eq : (G.restrict W).outCut Aout ∪ r2.cutEdges ∪ r1.cutEdges =
                  (G.restrict W).outCut Aout ∪ r1.cutEdges ∪ r2.cutEdges := by
                ext e; simp [or_comm]
              have hpar_eq : ParCost.par r2.cost r1.cost = ParCost.par r1.cost r2.cost := by
                simp only [ParCost.par, add_comm, max_comm]
              rw [hcut_eq, hpar_eq] at hcomb
              exact hcomb
            · simp only [outCut, Finset.mem_filter, edgeSet, Finset.mem_univ, true_and]
              exact ⟨hadj, hu, (Finset.mem_sdiff.mp hv).2⟩
          · by_cases hok : Ain ⊆ W ∧ Aout ⊆ W ∧ lddCleanupOk G W Ain Aout d
            · rw [dite_eq_right hbalIn, dite_eq_right hbalOut, dite_eq_left hok] at hbr
              simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hbr
              rcases hbr with ⟨r1, hr1, r2, hr2, rfl⟩
              have hcup : 2 * (Ain ∪ Aout).card < W.card := hok.2.2.1
              have h1sz : Ain.card ≤ 9 * W.card / 10 := by
                have := Finset.card_le_card (Finset.subset_union_left (s₁ := Ain) (s₂ := Aout))
                omega
              have h2sz : (Aout \ Ain).card ≤ 9 * W.card / 10 := by
                have hle1 : (Aout \ Ain).card ≤ Aout.card :=
                  Finset.card_le_card Finset.sdiff_subset
                have hle2 : Aout.card ≤ (Ain ∪ Aout).card :=
                  Finset.card_le_card Finset.subset_union_right
                omega
              have hv1 := ih Ain.card (by omega) Ain rfl r1 hr1
              have hv2 := ih (Aout \ Ain).card (by omega) (Aout \ Ain) rfl r2 hr2
              set M := W \ (Ain ∪ Aout)
              have hM_ne : M.Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have hsub : W ⊆ Ain ∪ Aout := Finset.sdiff_eq_empty_iff_subset.mp hemp
                have := Finset.card_le_card hsub
                omega
              have hM_wdiam : (G.restrict W).HasWeakDiameter M d := by
                obtain ⟨u₀, _, hu₀⟩ := hok.2.2.2
                rw [hasWeakDiameter_iff]
                intro x hx y hy
                have hx' := hu₀ hx
                have hy' := hu₀ hy
                rw [Finset.mem_inter, mem_inBall_iff, mem_outBall_iff] at hx' hy'
                calc (G.restrict W).dist x y
                    ≤ (G.restrict W).dist x u₀ + (G.restrict W).dist u₀ y := dist_triangle _ _ _ _
                  _ ≤ (d / 2 : ℕ) + (d / 2 : ℕ) := add_le_add hx'.1 hy'.2
                  _ = ((d / 2 + d / 2 : ℕ) : ℕ∞) := by simp
                  _ ≤ (d : ℕ) := Nat.cast_le.mpr (by omega)
              have hsubE1 : (G.restrict Ain).edgeSet ⊆ (G.restrict W).edgeSet := fun e he ↦ by
                simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff]
                  at he ⊢
                exact ⟨hok.1 he.1, hok.1 he.2.1, he.2.2⟩
              have hsubE2 :
                  (G.restrict (Aout \ Ain)).edgeSet ⊆ (G.restrict W).edgeSet := fun e he ↦ by
                simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, adj_restrict_iff]
                  at he ⊢
                exact ⟨hok.2.1 (Finset.sdiff_subset he.1), hok.2.1 (Finset.sdiff_subset he.2.1),
                  he.2.2⟩
              have hlev_eq : lddLevels W.card = 1 + lddLevels (9 * W.card / 10) := by
                rw [lddLevels.eq_def]; simp [hW1]
              refine
                { cut_sub := Finset.union_subset
                    (Finset.union_subset
                      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                      (hv1.cut_sub.trans hsubE1))
                    (hv2.cut_sub.trans hsubE2)
                  blocks_nonempty := fun C hC ↦ by
                    simp only [List.mem_append, List.mem_singleton] at hC
                    rcases hC with (h | rfl) | h
                    · exact hv1.blocks_nonempty C h
                    · exact hM_ne
                    · exact hv2.blocks_nonempty C h
                  blocks_sub := fun C hC ↦ by
                    simp only [List.mem_append, List.mem_singleton] at hC
                    rcases hC with (h | rfl) | h
                    · exact (hv1.blocks_sub C h).trans hok.1
                    · exact Finset.sdiff_subset
                    · exact (hv2.blocks_sub C h).trans (Finset.sdiff_subset.trans hok.2.1)
                  blocks_disj := by
                    rw [List.pairwise_append, List.pairwise_append]
                    refine ⟨⟨hv1.blocks_disj, List.pairwise_singleton _ _, fun A hA B hB ↦ ?_⟩,
                      hv2.blocks_disj, fun A hA B hB ↦ ?_⟩
                    · rw [List.mem_singleton.mp hB]
                      exact Disjoint.mono (hv1.blocks_sub A hA) le_rfl
                        (Finset.disjoint_left.mpr fun x hx1 hxM ↦
                          (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ hx1))
                    · simp only [List.mem_append, List.mem_singleton] at hA
                      rcases hA with hA1 | rfl
                      · exact Disjoint.mono (hv1.blocks_sub A hA1) (hv2.blocks_sub B hB)
                          disjoint_sdiff_self_right
                      · exact Disjoint.mono le_rfl (hv2.blocks_sub B hB)
                          (Finset.disjoint_left.mpr fun x hxM hx2 ↦
                            (Finset.mem_sdiff.mp hxM).2
                              (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx2).1))
                  blocks_cover := fun v hv ↦ by
                    by_cases h1 : v ∈ Ain
                    · obtain ⟨C, hC, hvC⟩ := hv1.blocks_cover v h1
                      exact ⟨C, by simp [hC], hvC⟩
                    · by_cases h2 : v ∈ Aout
                      · obtain ⟨C, hC, hvC⟩ := hv2.blocks_cover v (Finset.mem_sdiff.mpr ⟨h2, h1⟩)
                        exact ⟨C, by simp [hC], hvC⟩
                      · exact ⟨M, by simp, Finset.mem_sdiff.mpr ⟨hv, by simp [h1, h2]⟩⟩
                  blocks_topo := fun i j {u v} hu hv hadj ↦ by
                    rw [adj_deleteEdges_iff] at hadj
                    rcases hadj with ⟨hnotcut, hadjW⟩
                    set n1 := r1.blocks.length
                    have hi_len : i.1 < n1 + 1 + r2.blocks.length := by
                      have h := i.2
                      simp only [List.length_append, List.length_singleton] at h
                      omega
                    have hj_len : j.1 < n1 + 1 + r2.blocks.length := by
                      have h := j.2
                      simp only [List.length_append, List.length_singleton] at h
                      omega
                    have hmem1 : ∀ (k : ℕ) (hk : k < n1)
                        (hkl : k < (r1.blocks ++ [M] ++ r2.blocks).length),
                        (r1.blocks ++ [M] ++ r2.blocks)[k]'hkl = r1.blocks[k]'hk :=
                      fun k hk hkl ↦ by
                        rw [List.getElem_append_left (by simp; omega),
                          List.getElem_append_left hk]
                    have hmemM : ∀ (k : ℕ) (hk : k = n1)
                        (hkl : k < (r1.blocks ++ [M] ++ r2.blocks).length),
                        (r1.blocks ++ [M] ++ r2.blocks)[k]'hkl = M :=
                      fun k hk hkl ↦ by
                        rw [List.getElem_append_left (by simp; omega),
                          List.getElem_append_right (by omega)]
                        simp [hk, n1]
                    have hmem2 : ∀ (k : ℕ) (hk : n1 + 1 ≤ k)
                        (hkl : k < (r1.blocks ++ [M] ++ r2.blocks).length)
                        (hk2 : k - (n1 + 1) < r2.blocks.length),
                        (r1.blocks ++ [M] ++ r2.blocks)[k]'hkl = r2.blocks[k - (n1 + 1)]'hk2 :=
                      fun k hk hkl _ ↦ by
                        rw [List.getElem_append_right (by simp; omega)]
                        simp [n1]
                    by_cases hi1 : i.1 < n1
                    · by_cases hj1 : j.1 < n1
                      · have hu1 : u ∈ r1.blocks[i.1]'hi1 := by
                          simpa only [Fin.getElem_fin, hmem1 i.1 hi1 i.2] using hu
                        have hv1' : v ∈ r1.blocks[j.1]'hj1 := by
                          simpa only [Fin.getElem_fin, hmem1 j.1 hj1 j.2] using hv
                        have hadj1 : ((G.restrict Ain).deleteEdges r1.cutEdges).Adj u v := by
                          rw [adj_deleteEdges_iff, adj_restrict_iff]
                          exact ⟨fun hm ↦ hnotcut (Finset.mem_union_left _
                            (Finset.mem_union_right _ hm)),
                            hv1.blocks_sub _ (List.getElem_mem hi1) hu1,
                            hv1.blocks_sub _ (List.getElem_mem hj1) hv1',
                            ((adj_restrict_iff G W u v).mp hadjW).2.2⟩
                        exact hv1.blocks_topo ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ hu1 hv1' hadj1
                      · omega
                    · by_cases hiM : i.1 = n1
                      · by_cases hj1 : j.1 < n1
                        · exfalso
                          have huM : u ∈ M := by
                            simpa only [Fin.getElem_fin, hmemM i.1 hiM i.2] using hu
                          have hv1' : v ∈ Ain := hv1.blocks_sub _ (List.getElem_mem hj1)
                            (by simpa only [Fin.getElem_fin, hmem1 j.1 hj1 j.2] using hv)
                          have hu_not : u ∉ Ain := fun h ↦
                            (Finset.mem_sdiff.mp huM).2 (Finset.mem_union_left _ h)
                          apply hnotcut
                          refine Finset.mem_union_left _ (Finset.mem_union_left _
                            (Finset.mem_union_left _ ?_))
                          simp only [inCut, Finset.mem_filter, edgeSet, Finset.mem_univ, true_and]
                          exact ⟨hadjW, hu_not, hv1'⟩
                        · omega
                      · have hi2 : n1 + 1 ≤ i.1 := by omega
                        have hi2lt : i.1 - (n1 + 1) < r2.blocks.length := by omega
                        have hu2 : u ∈ r2.blocks[i.1 - (n1 + 1)]'hi2lt := by
                          simpa only [Fin.getElem_fin, hmem2 i.1 hi2 i.2 hi2lt] using hu
                        have huA : u ∈ Aout \ Ain := hv2.blocks_sub _ (List.getElem_mem hi2lt) hu2
                        by_cases hj1 : j.1 < n1
                        · exfalso
                          have hv1' : v ∈ Ain := hv1.blocks_sub _ (List.getElem_mem hj1)
                            (by simpa only [Fin.getElem_fin, hmem1 j.1 hj1 j.2] using hv)
                          apply hnotcut
                          refine Finset.mem_union_left _ (Finset.mem_union_left _
                            (Finset.mem_union_left _ ?_))
                          simp only [inCut, Finset.mem_filter, edgeSet, Finset.mem_univ, true_and]
                          exact ⟨hadjW, (Finset.mem_sdiff.mp huA).2, hv1'⟩
                        · by_cases hjM : j.1 = n1
                          · exfalso
                            have hvM : v ∈ M := by
                              simpa only [Fin.getElem_fin, hmemM j.1 hjM j.2] using hv
                            have hv_not : v ∉ Aout := fun h ↦
                              (Finset.mem_sdiff.mp hvM).2 (Finset.mem_union_right _ h)
                            apply hnotcut
                            refine Finset.mem_union_left _ (Finset.mem_union_left _
                              (Finset.mem_union_right _ ?_))
                            simp only [outCut, Finset.mem_filter, edgeSet, Finset.mem_univ,
                              true_and]
                            exact ⟨hadjW, (Finset.mem_sdiff.mp huA).1, hv_not⟩
                          · have hj2 : n1 + 1 ≤ j.1 := by omega
                            have hj2lt : j.1 - (n1 + 1) < r2.blocks.length := by omega
                            have hv2' : v ∈ r2.blocks[j.1 - (n1 + 1)]'hj2lt := by
                              simpa only [Fin.getElem_fin, hmem2 j.1 hj2 j.2 hj2lt] using hv
                            have hadj2 :
                                ((G.restrict (Aout \ Ain)).deleteEdges r2.cutEdges).Adj u v := by
                              rw [adj_deleteEdges_iff, adj_restrict_iff]
                              exact ⟨fun hm ↦ hnotcut (Finset.mem_union_right _ hm),
                                huA, hv2.blocks_sub _ (List.getElem_mem hj2lt) hv2',
                                ((adj_restrict_iff G W u v).mp hadjW).2.2⟩
                            have hle := hv2.blocks_topo ⟨i.1 - (n1 + 1), hi2lt⟩
                              ⟨j.1 - (n1 + 1), hj2lt⟩ hu2 hv2' hadj2
                            dsimp only at hle
                            omega
                  blocks_wdiam := fun C hC ↦ by
                    simp only [List.mem_append, List.mem_singleton] at hC
                    rcases hC with (h | rfl) | h
                    · exact hasWeakDiameter_restrict_mono hok.1 (hv1.blocks_wdiam C h)
                    · exact hM_wdiam
                    · exact hasWeakDiameter_restrict_mono
                        (Finset.sdiff_subset.trans hok.2.1) (hv2.blocks_wdiam C h)
                  oracle_zero := by simp [ParCost.seq, ParCost.par, ParCost.localOp,
                    hv1.oracle_zero, hv2.oracle_zero]
                  oracle_edges_zero := by simp [ParCost.seq, ParCost.par, ParCost.localOp,
                    hv1.oracle_edges_zero, hv2.oracle_edges_zero]
                  work_le := by
                    simp only [ParCost.seq, ParCost.par, ParCost.localOp]
                    set c := 4 * lddSampleCount (Fintype.card V) deg
                    have hdisj12 : Disjoint Ain (Aout \ Ain) := disjoint_sdiff_self_right
                    have hsub2W : Aout \ Ain ⊆ W := Finset.sdiff_subset.trans hok.2.1
                    have hcards : Ain.card + (Aout \ Ain).card ≤ W.card := by
                      rw [← Finset.card_union_of_disjoint hdisj12]
                      exact Finset.card_le_card (Finset.union_subset hok.1 hsub2W)
                    have hedges := edgeCount_restrict_disjoint_add_le G hok.1 hsub2W hdisj12
                    have hl1 : lddLevels Ain.card ≤ lddLevels (9 * W.card / 10) :=
                      lddLevels_mono h1sz
                    have hl2 : lddLevels (Aout \ Ain).card ≤ lddLevels (9 * W.card / 10) :=
                      lddLevels_mono h2sz
                    have hw1 : r1.cost.addWork ≤ (lddLevels (9 * W.card / 10) + 1) *
                        (c * ((G.restrict Ain).edgeCount + Ain.card)) :=
                      le_trans hv1.work_le (Nat.mul_le_mul_right _ (by omega))
                    have hw2 : r2.cost.addWork ≤ (lddLevels (9 * W.card / 10) + 1) *
                        (c * ((G.restrict (Aout \ Ain)).edgeCount + (Aout \ Ain).card)) :=
                      le_trans hv2.work_le (Nat.mul_le_mul_right _ (by omega))
                    have hsum_rec : r1.cost.addWork + r2.cost.addWork ≤
                        (lddLevels (9 * W.card / 10) + 1) *
                          (c * ((G.restrict W).edgeCount + W.card)) :=
                      calc r1.cost.addWork + r2.cost.addWork
                          ≤ (lddLevels (9 * W.card / 10) + 1) *
                              (c * ((G.restrict Ain).edgeCount + Ain.card) +
                                c * ((G.restrict (Aout \ Ain)).edgeCount +
                                  (Aout \ Ain).card)) := by
                            have := Nat.add_le_add hw1 hw2
                            rw [← Nat.mul_add] at this
                            exact this
                        _ = (lddLevels (9 * W.card / 10) + 1) *
                              (c * (((G.restrict Ain).edgeCount +
                                (G.restrict (Aout \ Ain)).edgeCount) +
                                (Ain.card + (Aout \ Ain).card))) := by ring
                        _ ≤ (lddLevels (9 * W.card / 10) + 1) *
                              (c * ((G.restrict W).edgeCount + W.card)) :=
                            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                              (Nat.add_le_add hedges hcards))
                    rw [hlev_eq]
                    calc c * ((G.restrict W).edgeCount + W.card) +
                          (r1.cost.addWork + r2.cost.addWork)
                        ≤ c * ((G.restrict W).edgeCount + W.card) +
                            (lddLevels (9 * W.card / 10) + 1) *
                              (c * ((G.restrict W).edgeCount + W.card)) :=
                          Nat.add_le_add_left hsum_rec _
                      _ = (1 + lddLevels (9 * W.card / 10) + 1) *
                            (c * ((G.restrict W).edgeCount + W.card)) := by ring
                  depth_le := by
                    simp only [ParCost.seq, ParCost.par, ParCost.localOp]
                    have hl1 : lddLevels Ain.card ≤ lddLevels (9 * W.card / 10) :=
                      lddLevels_mono h1sz
                    have hl2 : lddLevels (Aout \ Ain).card ≤ lddLevels (9 * W.card / 10) :=
                      lddLevels_mono h2sz
                    have hd1 : r1.cost.addDepth ≤ (lddLevels (9 * W.card / 10) + 1) * (d + 1) :=
                      le_trans hv1.depth_le (Nat.mul_le_mul_right _ (by omega))
                    have hd2 : r2.cost.addDepth ≤ (lddLevels (9 * W.card / 10) + 1) * (d + 1) :=
                      le_trans hv2.depth_le (Nat.mul_le_mul_right _ (by omega))
                    rw [hlev_eq]
                    have hmax := max_le hd1 hd2
                    calc d + 1 + max r1.cost.addDepth r2.cost.addDepth
                        ≤ d + 1 + (lddLevels (9 * W.card / 10) + 1) * (d + 1) :=
                          Nat.add_le_add_left hmax _
                      _ = (1 + lddLevels (9 * W.card / 10) + 1) * (d + 1) := by ring }
            · rw [dite_eq_right hbalIn, dite_eq_right hbalOut, dite_eq_right hok,
                PMF.mem_support_pure_iff] at hbr
              subst hbr
              exact lddValid_singletons G deg d W

end WeightedDigraph

end Papers.arxiv_2508_20302
