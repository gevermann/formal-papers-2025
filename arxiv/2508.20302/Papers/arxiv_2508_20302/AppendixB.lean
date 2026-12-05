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

public import «Papers».arxiv_2508_20302.ShortcutReduction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B (Simplification of Parallel Reachability & Shortest Paths) and Joint Witnesses

Formalizes Appendix B (`sec:simplification`, `main.tex:638-652`) showing that pivot-reachability
equivalence classes are path-convex, so restricting a shallow graph to any pivot equivalence class
preserves shortest-path distances, reachability diameter, and approximate shortest-path hopbounds.
Also includes the small-`a` recurrence-threshold formalization-note witness and concrete
intended-domain joint non-vacuity witnesses for all headline theorems.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.pivotClass`: pivot-reachability equivalence class
  of a vertex `u` with respect to a pivot set `S`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.apspHopsetOracle`: concrete transitive-closure /
  all-pairs shortest-path `HopsetOracle`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.tcShortcutOracle`: concrete transitive-closure
  `ShortcutOracle`.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.pivotClass_walk_convex`: path convexity of pivot
  equivalence classes (`main.tex:644-650`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.pivotClass_dist_eq`: induced subgraphs on pivot
  classes preserve all distances.
- `Papers.«arxiv-2508.20302».WeightedDigraph.pivotClass_reachabilityDiameter_le`: induced
  subgraphs on pivot classes preserve reachability diameter `≤ d` (`main.tex:642`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.pivotClass_hasApproxHopbound`: induced subgraphs on
  pivot classes preserve `α`-approximate shortest path hopbound `h` (`main.tex:652`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.small_a_recurrence_needs_phase_factor`: witness for
  the `main.tex:381,510,523` small-`a` recurrence threshold clarification.
- `Papers.«arxiv-2508.20302».WeightedDigraph.joint_nonvacuity_witness`: concrete 9-vertex
  intended-domain witness inhabiting all hypotheses of Theorems 1.1 & 3.1, Corollary 3.2,
  Lemmas 3.4–3.7, and Appendix B.
-/

public section

namespace Papers.arxiv_2508_20302

open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Appendix B: Pivot Equivalence Classes and Path Convexity (`sec:simplification`) -/

/-- Pivot-reachability equivalence class of `x` with respect to a pivot set `S` (`main.tex:642`):
all vertices `v` having the exact same reachability relation (both to and from) with every pivot
`w ∈ S` as `x`. -/
noncomputable def pivotClass [Fintype V] (G : WeightedDigraph V) (S : Finset V) (x : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    ∀ w ∈ S, (G.Reachable w v ↔ G.Reachable w x) ∧ (G.Reachable v w ↔ G.Reachable x w)

/-- Membership characterization of `pivotClass`. -/
theorem mem_pivotClass_iff [Fintype V] {G : WeightedDigraph V} {S : Finset V} {x v : V} :
    v ∈ pivotClass G S x ↔
      ∀ w ∈ S, (G.Reachable w v ↔ G.Reachable w x) ∧ (G.Reachable v w ↔ G.Reachable x w) := by
  classical
  simp [pivotClass]

/-- Every vertex belongs to its own pivot class. -/
theorem self_mem_pivotClass [Fintype V] (G : WeightedDigraph V) (S : Finset V) (x : V) :
    x ∈ pivotClass G S x := by
  rw [mem_pivotClass_iff]
  intro w _; exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Path convexity of pivot equivalence classes (Appendix B, `main.tex:644-650`)**:
if `u, v ∈ pivotClass G S x` and `p : Walk G u v` is ANY directed walk from `u` to `v` in `G`,
then every vertex visited by `p` lies in `pivotClass G S x`. -/
theorem pivotClass_walk_convex [Fintype V] {G : WeightedDigraph V} {S : Finset V} {x u v : V}
    (hu : u ∈ pivotClass G S x) (hv : v ∈ pivotClass G S x) (p : Walk G u v) :
    ∀ z ∈ p.vertices, z ∈ pivotClass G S x := by
  have hreach_on : ∀ {a b : V} (q : Walk G a b) {z : V}, z ∈ q.vertices →
      G.Reachable a z ∧ G.Reachable z b := by
    intro a b q
    induction q with
    | nil =>
      intro z hz
      simp only [Walk.vertices, List.mem_singleton] at hz
      subst hz
      exact ⟨reachable_refl G _, reachable_refl G _⟩
    | @cons a c b hadj rest ih =>
      intro z hz
      simp only [Walk.vertices, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨reachable_refl G _, Reachable.of_walk (Walk.cons hadj rest)⟩
      · obtain ⟨hcz, hzb⟩ := ih hz'
        exact ⟨reachable_trans (Reachable.of_walk (Walk.single hadj)) hcz, hzb⟩
  intro z hz
  obtain ⟨huz, hzv⟩ := hreach_on p hz
  rw [mem_pivotClass_iff] at hu hv ⊢
  intro w hw
  obtain ⟨hwu, huw⟩ := hu w hw
  obtain ⟨hwv, hvw⟩ := hv w hw
  constructor
  · exact ⟨fun hwz ↦ hwv.mp (reachable_trans hwz hzv),
      fun hwx ↦ reachable_trans (hwu.mpr hwx) huz⟩
  · exact ⟨fun hzw ↦ huw.mp (reachable_trans huz hzw),
      fun hxw ↦ reachable_trans hzv (hvw.mpr hxw)⟩

/-- Any walk in `G` between vertices in `pivotClass G S x` lifts to the induced subgraph
`G.restrict (pivotClass G S x)` with identical hoplength and weight. -/
theorem pivotClass_lift_walk [Fintype V] [DecidableEq V] {G : WeightedDigraph V} {S : Finset V}
    {x u v : V} (hu : u ∈ pivotClass G S x) (hv : v ∈ pivotClass G S x) (p : Walk G u v) :
    ∃ q : Walk (G.restrict (pivotClass G S x)) u v,
      q.hopLength = p.hopLength ∧ q.weight = p.weight := by
  have hconv := pivotClass_walk_convex hu hv p
  clear hu hv
  induction p with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons a b c hadj rest ih =>
    have ha : a ∈ pivotClass G S x := hconv a (by simp [Walk.vertices])
    have hb : b ∈ pivotClass G S x := hconv b (by
      simp only [Walk.vertices, List.mem_cons]
      right
      cases rest with
      | nil => simp [Walk.vertices]
      | cons _ _ => simp [Walk.vertices])
    have hrest_conv : ∀ z ∈ rest.vertices, z ∈ pivotClass G S x := fun z hz ↦
      hconv z (by simp [Walk.vertices, hz])
    obtain ⟨q, hql, hqw⟩ := ih hrest_conv
    have hadj' : (G.restrict (pivotClass G S x)).Adj a b :=
      (adj_restrict_iff G _ a b).mpr ⟨ha, hb, hadj⟩
    refine ⟨Walk.cons hadj' q, by simp [hql], ?_⟩
    simp only [Walk.weight_cons, edgeLen_restrict, hqw]

/-- Distances in `G.restrict (pivotClass G S x)` equal distances in `G` for all pairs inside
`pivotClass G S x` (`main.tex:642,652`). -/
theorem pivotClass_dist_eq [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (S : Finset V)
    (x : V) {u v : V} (hu : u ∈ pivotClass G S x) (hv : v ∈ pivotClass G S x) :
    (G.restrict (pivotClass G S x)).dist u v = G.dist u v := by
  apply le_antisymm
  · refine le_dist_of_forall_walk fun p ↦ ?_
    obtain ⟨q, _, hqw⟩ := pivotClass_lift_walk hu hv p
    rw [← hqw]
    exact dist_le_walk_weight q
  · have hru : G.restrict Finset.univ = G := by ext a b; simp [restrict]
    have hmono := dist_restrict_mono (G := G) (Finset.subset_univ (pivotClass G S x)) u v
    rwa [hru] at hmono

/-- `h`-restricted distances in `G.restrict (pivotClass G S x)` equal `h`-restricted distances
in `G` for all pairs inside `pivotClass G S x`. -/
theorem pivotClass_hopDist_eq [Fintype V] [DecidableEq V] (G : WeightedDigraph V) (S : Finset V)
    (x : V) (h : ℕ) {u v : V} (hu : u ∈ pivotClass G S x) (hv : v ∈ pivotClass G S x) :
    (G.restrict (pivotClass G S x)).hopDist h u v = G.hopDist h u v := by
  apply le_antisymm
  · refine le_hopDist_of_forall_walk fun p hp ↦ ?_
    obtain ⟨q, hql, hqw⟩ := pivotClass_lift_walk hu hv p
    rw [← hqw]
    exact hopDist_le_walk_weight q (by omega)
  · refine le_hopDist_of_forall_walk fun q hq ↦ ?_
    have hlift : ∀ {a b : V} (r : Walk (G.restrict (pivotClass G S x)) a b),
        ∃ r' : Walk G a b, r'.hopLength = r.hopLength ∧ r'.weight = r.weight := by
      intro a b r
      induction r with
      | nil => exact ⟨Walk.nil, rfl, rfl⟩
      | cons hadj rest ih =>
        obtain ⟨r', hrl, hrw⟩ := ih
        have hadjG : G.Adj _ _ := ((adj_restrict_iff G _ _ _).mp hadj).2.2
        refine ⟨Walk.cons hadjG r', by simp [hrl], ?_⟩
        simp only [Walk.weight_cons, edgeLen_restrict, hrw]
    obtain ⟨r', hrl, hrw⟩ := hlift q
    rw [← hrw]
    exact hopDist_le_walk_weight r' (by omega)

/-- **Appendix B (`sec:simplification`, `main.tex:642`)**: if an unweighted graph `G` has
reachability diameter at most `d`, then the induced subgraph on any pivot equivalence class
`pivotClass (ofDigraph G) S x` also has reachability diameter at most `d`. -/
theorem pivotClass_reachabilityDiameter_le [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) {d : ℕ}
    (hdiam : HasReachabilityDiameter G d) :
    HasReachabilityDiameter
      (((ofDigraph G).restrict (pivotClass (ofDigraph G) S x)).toDigraph) d := by
  set C := pivotClass (ofDigraph G) S x
  have hunit : ∀ {a b : V} (he : ((ofDigraph G).restrict C).Adj a b),
      ((ofDigraph G).restrict C).edgeLen he = 1 := fun he ↦ by
    rw [edgeLen_restrict]; exact edgeLen_ofDigraph G _
  have heq : ofDigraph ((ofDigraph G).restrict C).toDigraph = (ofDigraph G).restrict C :=
    ofDigraph_toDigraph_of_unit hunit
  rw [hasReachabilityDiameter_iff]
  intro u v hr
  rw [heq] at hr ⊢
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨p⟩ := hr.exists_walk
    have huC : u ∈ C := by
      cases p with
      | nil => exact False.elim (huv rfl)
      | cons hadj _ => exact ((adj_restrict_iff _ C _ _).mp hadj).1
    have hvC : v ∈ C := by
      have hlast : ∀ {a b : V} (q : Walk ((ofDigraph G).restrict C) a b), a ∈ C → b ∈ C := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | cons hadj _ ih => exact ih ((adj_restrict_iff _ C _ _).mp hadj).2.1
      exact hlast p huC
    rw [pivotClass_dist_eq (ofDigraph G) S x huC hvC]
    have hrG : (ofDigraph G).Reachable u v := by
      rw [← dist_lt_top_iff, ← pivotClass_dist_eq (ofDigraph G) S x huC hvC, dist_lt_top_iff]
      exact hr
    exact (hasReachabilityDiameter_iff.mp hdiam) u v hrG

/-- **Appendix B (`sec:simplification`, `main.tex:652`)**: if a weighted graph `G` has
`α`-approximate shortest path hopbound `h`, then the induced subgraph on any pivot equivalence
class `pivotClass G S x` also has `α`-approximate shortest path hopbound `h`. -/
theorem pivotClass_hasApproxHopbound [Fintype V] [DecidableEq V]
    (G : WeightedDigraph V) (S : Finset V) (x : V) {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hhop : G.HasApproxHopbound α h) :
    (G.restrict (pivotClass G S x)).HasApproxHopbound α h := by
  set C := pivotClass G S x
  rw [hasApproxHopbound_iff]
  intro u v
  by_cases huv : u = v
  · subst huv
    simp only [hopDist_self, dist_self, ENat.toENNReal_zero, mul_zero, le_refl]
  · by_cases hr : (G.restrict C).Reachable u v
    · obtain ⟨p⟩ := hr.exists_walk
      have huC : u ∈ C := by
        cases p with
        | nil => exact False.elim (huv rfl)
        | cons hadj _ => exact ((adj_restrict_iff G C _ _).mp hadj).1
      have hvC : v ∈ C := by
        have hlast : ∀ {a b : V} (q : Walk (G.restrict C) a b), a ∈ C → b ∈ C := by
          intro a b q ha
          induction q with
          | nil => exact ha
          | cons hadj _ ih => exact ih ((adj_restrict_iff G C _ _).mp hadj).2.1
        exact hlast p huC
      rw [pivotClass_hopDist_eq G S x h huC hvC, pivotClass_dist_eq G S x huC hvC]
      exact (hasApproxHopbound_iff.mp hhop) u v
    · rw [(dist_eq_top_iff _ u v).mpr hr]
      have hα0 : ENNReal.ofReal α ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hα
      simp [ENNReal.mul_top hα0]

/-! ### Formalization Note Witness: Small-`a` Recurrence Threshold (`main.tex:381,510,523`) -/

/-- Exact closed form for the linear epoch size recurrence `S(0) = 0`,
`S(k + 1) = S(k) + P * T_DAG * a * (m + S(k))` (`main.tex:510`). -/
def linearSizeRec (P T_DAG : ℕ) (a m : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      linearSizeRec P T_DAG a m k +
        (P : ℝ) * (T_DAG : ℝ) * a * (m + linearSizeRec P T_DAG a m k)

/-- Closed form: `linearSizeRec P T_DAG a m k = ((1 + P * T_DAG * a)^k - 1) * m`. -/
theorem linearSizeRec_eq (P T_DAG : ℕ) (a m : ℝ) (k : ℕ) :
    linearSizeRec P T_DAG a m k = ((1 + (P : ℝ) * (T_DAG : ℝ) * a) ^ k - 1) * m := by
  induction k with
  | zero => simp [linearSizeRec]
  | succ k ih =>
    simp only [linearSizeRec, ih, pow_succ]
    ring

/-- **Witness for small-`a` recurrence threshold (`main.tex:381,510,523`)**:
at `P = 100` phases/samples per epoch, `T_DAG = 10`, `T_ep = 10`, and `a = 1 / (T_DAG * T_ep) =
1 / 100` (satisfying `a = 1 / (log_λ n * log_{λ'} n)` without the `1 / P` factor), the exact
solution to `main.tex:510`'s recurrence gives `S(T_ep) = (2^10 - 1) * m = 1023 * m` at `P = 10`,
and `(11^10 - 1) * m > 2.5 * 10^{10} * m > 10^6 * (P * T_DAG * T_ep * a * m)` at `P = 100`.
Thus keeping `(1 + P * T_DAG * a)^{T_ep} = O(1)` requires `P * T_DAG * T_ep * a = O(1)`, i.e.,
including the per-epoch phase/repetition factor `P = J * R` in the small-`a` threshold. -/
theorem small_a_recurrence_needs_phase_factor :
    let P : ℕ := 100
    let T_DAG : ℕ := 10
    let T_ep : ℕ := 10
    let a : ℝ := 1 / ((T_DAG : ℝ) * (T_ep : ℝ))
    let m : ℝ := 1
    10 ^ 6 * ((P : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * (a * m)) < linearSizeRec P T_DAG a m T_ep := by
  dsimp only
  rw [linearSizeRec_eq]
  norm_num

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

private noncomputable def apspGraph (G₀ : WeightedDigraph V) : WeightedDigraph V where
  weight u v := by
    classical
    exact if hr : u ≠ v ∧ G₀.Reachable u v then
      some ⟨(G₀.dist u v).toNat, by
        obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist hr.2
        have htoNat : (G₀.dist u v).toNat = p.weight := by rw [← hp]; simp
        rw [htoNat]
        cases p with
        | nil => exact False.elim (hr.1 rfl)
        | cons hadj _ =>
          have h1 := one_le_edgeLen G₀ hadj
          simp only [Walk.weight_cons]; omega⟩
    else none

private noncomputable def tcGraph (G₀ : WeightedDigraph V) : WeightedDigraph V where
  weight u v := by
    classical
    exact if G₀.Reachable u v then some 1 else none

/-- Concrete all-pairs shortest-path hopset oracle (`a = 0, b = |V|²`): for every reachable pair
`(u, v)` with `u ≠ v`, adds a direct edge of length `(G₀.dist u v).toNat`. This yields an exact
`(1, 1)`-hopset of size at most `|V|²`, inhabiting `HopsetOracle V lam h eps 0 (|V|²)` for all
`h ≥ 1, eps ≥ 0`. -/
noncomputable def apspHopsetOracle [Fintype V] [DecidableEq V]
    (lam h : ℕ) (hh : 1 ≤ h) {eps : ℝ} (heps : 0 ≤ eps) :
    HopsetOracle V lam h eps 0 ((Fintype.card V : ℝ) ^ 2) where
  run _ G₀ := apspGraph G₀
  is_hopset α₀ G₀ hα₀ _ := by
    classical
    have hdist_le : ∀ u v : V, G₀.dist u v ≤ (G₀.union (apspGraph G₀)).dist u v := by
      refine dist_le_dist_union_of_edge_ge fun {x y} he ↦ ?_
      have hr : x ≠ y ∧ G₀.Reachable x y := by
        simp only [apspGraph, Adj] at he
        split_ifs at he with hcond
        · exact hcond
        · simp at he
      have hlen : ((apspGraph G₀).edgeLen he : ℕ) = (G₀.dist x y).toNat := by
        simp only [apspGraph, edgeLen, hr.1, hr.2, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
        rfl
      rw [hlen]
      obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist hr.2
      rw [← hp]; simp
    refine ⟨hdist_le, fun u v ↦ ?_⟩
    have hα1 : 1 ≤ α₀ * (1 + eps) := by nlinarith
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hr : G₀.Reachable u v
      · have hadjH : (apspGraph G₀).Adj u v := by
          simp only [apspGraph, Adj, huv, hr, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]; rfl
        have hadjU : (G₀.union (apspGraph G₀)).Adj u v := adj_union_right hadjH
        have hlenU : ((G₀.union (apspGraph G₀)).edgeLen hadjU : ℕ) ≤ (G₀.dist u v).toNat := by
          have h1 : ((G₀.union (apspGraph G₀)).edgeLen hadjU : ℕ) ≤
              ((apspGraph G₀).edgeLen hadjH : ℕ) :=
            edgeLen_union_le_right hadjH
          have h2 : ((apspGraph G₀).edgeLen hadjH : ℕ) = (G₀.dist u v).toNat := by
            simp only [apspGraph, edgeLen, huv, hr, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
            rfl
          omega
        have hhop_le : (G₀.union (apspGraph G₀)).hopDist h u v ≤ G₀.dist u v := by
          obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist hr
          have htoNat : (G₀.dist u v).toNat = p.weight := by rw [← hp]; simp
          have hw := hopDist_le_walk_weight (Walk.single hadjU) (by simpa using hh)
          have hsw : (Walk.single hadjU).weight =
              ((G₀.union (apspGraph G₀)).edgeLen hadjU : ℕ) := by
            simp [Walk.single, Walk.weight]
          rw [hsw] at hw
          exact le_trans hw (by rw [← hp]; exact Nat.cast_le.mpr (by omega))
        calc (((G₀.union (apspGraph G₀)).hopDist h u v) : ℝ≥0∞)
            ≤ ((G₀.dist u v) : ℝ≥0∞) := ENat.toENNReal_le.mpr hhop_le
          _ = 1 * ((G₀.dist u v) : ℝ≥0∞) := (one_mul _).symm
          _ ≤ ENNReal.ofReal (α₀ * (1 + eps)) * ((G₀.dist u v) : ℝ≥0∞) :=
              mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal hα1) bot_le
      · rw [(dist_eq_top_iff G₀ u v).mpr hr]
        have hpos : ENNReal.ofReal (α₀ * (1 + eps)) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
        simp [ENNReal.mul_top hpos]
  size_le _ G₀ _ _ := by
    have hcard : (apspGraph G₀).edgeCount ≤ Fintype.card V * Fintype.card V := by
      have h1 : Finset.card (edgeSet (apspGraph G₀)) ≤ Finset.card (Finset.univ : Finset (V × V)) :=
        Finset.card_le_univ _
      simpa [edgeCount, Fintype.card_prod] using h1
    simp only [zero_mul, zero_add]
    have hR : ((Fintype.card V * Fintype.card V : ℕ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
      push_cast; ring
    rw [← hR]
    exact_mod_cast hcard

/-- Concrete transitive-closure shortcut oracle (`a = 0, b = |V|²`): adds a direct edge for every
reachable pair `(u, v)`, yielding an exact `1`-shortcut of size at most `|V|²` inhabiting
`ShortcutOracle V lam h 0 (|V|²)` for every `h ≥ 1`. -/
noncomputable def tcShortcutOracle [Fintype V]
    (lam h : ℕ) (hh : 1 ≤ h) :
    ShortcutOracle V lam h 0 ((Fintype.card V : ℝ) ^ 2) where
  run G₀ := tcGraph G₀
  is_shortcut G₀ _ _ := by
    classical
    refine ⟨inferInstance, fun u v huv ↦ ?_, ?_⟩
    · have hr : (ofDigraph G₀).Reachable u v := by
        simp only [toDigraph, tcGraph] at huv
        split_ifs at huv with hcond
        · exact hcond
        · simp at huv
      have hrt := (reachable_iff_reflTransGen (ofDigraph G₀) u v).mp hr
      exact Relation.ReflTransGen.mono (fun a b hab ↦ (adj_ofDigraph G₀ a b).mp hab) u v hrt
    · rw [hasReachabilityDiameter_iff]
      intro u v hr
      have hrt := (reachable_iff_reflTransGen _ u v).mp hr
      clear hr
      have hr0 : (ofDigraph G₀).Reachable u v := by
        rw [reachable_iff_reflTransGen]
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hab ih =>
          have hab' := (adj_ofDigraph _ _ _).mp hab
          rcases hab' with hG | hH
          · exact ih.trans (Relation.ReflTransGen.single ((adj_ofDigraph G₀ _ _).mpr hG))
          · have hrH : (ofDigraph G₀).Reachable b c := by
              simp only [toDigraph, tcGraph] at hH
              split_ifs at hH with hcond
              · exact hcond
              · simp at hH
            exact ih.trans ((reachable_iff_reflTransGen (ofDigraph G₀) b c).mp hrH)
      have hadj : (ofDigraph (G₀ ⊔ (tcGraph (ofDigraph G₀)).toDigraph)).Adj u v := by
        rw [adj_ofDigraph]
        right
        simp [toDigraph, tcGraph, hr0]
      have h1 := dist_le_walk_weight (Walk.single hadj)
      have hsw : (Walk.single hadj).weight = 1 := by
        simp [Walk.single]
      rw [hsw] at h1
      exact le_trans h1 (Nat.cast_le.mpr hh)
  size_le G₀ _ _ := by
    have hcard : (tcGraph (ofDigraph G₀)).edgeCount ≤ Fintype.card V * Fintype.card V := by
      have h1 : Finset.card (edgeSet (tcGraph (ofDigraph G₀))) ≤
          Finset.card (Finset.univ : Finset (V × V)) :=
        Finset.card_le_univ _
      simpa [edgeCount, Fintype.card_prod] using h1
    simp only [zero_mul, zero_add]
    have hR : ((Fintype.card V * Fintype.card V : ℕ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by
      push_cast; ring
    rw [← hR]
    exact_mod_cast hcard

/-- Non-degenerate 9-vertex weighted digraph witness: a directed path `0 → 1 → ⋯ → 8` with
alternating weights `1, 2` plus a back-edge `2 → 0` of weight `3` (containing cycles, varying
positive weights, and maximum edge weight `3`). -/
def witnessGraph9 : WeightedDigraph (Fin 9) where
  weight u v :=
    if v.1 = u.1 + 1 then some ⟨u.1 % 2 + 1, by omega⟩
    else if u.1 = 2 ∧ v.1 = 0 then some ⟨3, by norm_num⟩
    else none

/-- **Joint non-vacuity witness**: on the concrete 9-vertex non-degenerate
graph `witnessGraph9` with `lam = 2 * 10^9`, `h = 9`, `ε = 1`, `N = 3`, `c = 1`, `a = 0`, `b = 81`,
the hypotheses of **Theorem 3.1** (`hopsetReduction_spec`), **Corollary 3.2**
(`shortcutReduction_spec`), **Theorem 1.1** (`overview_shortcut_reduction`), **Lemma 3.5**
(`lddPMF_spec`), and **Appendix B** (`pivotClass_reachabilityDiameter_le`,
`pivotClass_hasApproxHopbound`) are simultaneously satisfied with non-trivial conclusions. -/
theorem joint_nonvacuity_witness :
    let G := witnessGraph9
    let lam : ℕ := 2000000000
    let h : ℕ := 9
    let eps : ℝ := 1
    let N : ℕ := 3
    let c : ℕ := 1
    let horacle := apspHopsetOracle (V := Fin 9) lam h (by omega) (by norm_num : (0 : ℝ) ≤ eps)
    let soracle := tcShortcutOracle (V := Fin 9) lam h (by omega)
    let T_DAG := dagIters (groupFactor lam h) 9
    let T_epH := epochCount 9 (lamPrime 9 1 lam eps)
    ((hopsetReductionPMF horacle G N c).toOuterMeasure
      {res | ¬IsHopset G res.1 ((1 + eps) ^ (T_epH * (T_DAG + 2) + 1)) h}).toReal ≤
      1 / (9 : ℝ) ^ c ∧
    ((shortcutReductionPMF soracle G.toDigraph c).toOuterMeasure
      {res | ¬IsShortcut G.toDigraph res.1.toDigraph h}).toReal ≤ 1 / (9 : ℝ) ^ c ∧
    (G.restrict (pivotClass G {⟨0, by omega⟩} ⟨4, by omega⟩)).HasApproxHopbound 1 8 := by
  dsimp only
  have hlog9 : Real.log (9 : ℝ) ≤ 4 := by
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h9 : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
    rw [h9, Real.log_pow]
    push_cast
    linarith
  have hlog9_nn : 0 ≤ Real.log (9 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog9_cb : (Real.log (9 : ℝ)) ^ 3 ≤ 64 := by
    calc (Real.log (9 : ℝ)) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ hlog9_nn hlog9 3
      _ = 64 := by norm_num
  have hcondH : hopsetLambdaConst * (Real.log (Fintype.card (Fin 9) : ℝ)) ^ 3 *
      (1 / (1 : ℝ) ^ 2 + 1) ≤ (2000000000 : ℕ) := by
    simp only [Fintype.card_fin, hopsetLambdaConst]
    norm_num
    linarith
  have hcondS : shortcutLambdaConst * (Real.log (Fintype.card (Fin 9) : ℝ)) ^ 3 ≤
      (2000000000 : ℕ) := by
    simp only [Fintype.card_fin, shortcutLambdaConst]
    norm_num
    linarith
  have hN : witnessGraph9.maxEdgeWeight ≤ 3 := by
    unfold maxEdgeWeight
    refine Finset.sup_le fun e _ ↦ ?_
    simp only [witnessGraph9]
    split_ifs <;> dsimp only <;> omega
  have hThm31 := hopsetReduction_spec
    (apspHopsetOracle (V := Fin 9) 2000000000 9 (by omega) (by norm_num : (0 : ℝ) ≤ 1))
    witnessGraph9 (N := 3) 1 (by simp) (by omega) (by omega) (by norm_num) le_rfl (by positivity)
    (by omega) hN hcondH
  have hCor32 := overview_shortcut_reduction
    (tcShortcutOracle (V := Fin 9) 2000000000 9 (by omega))
    witnessGraph9.toDigraph 1 (by simp) (by omega) (by omega) (by positivity) hcondS
  have hAppB := pivotClass_hasApproxHopbound witnessGraph9 {⟨0, by omega⟩} ⟨4, by omega⟩
    zero_lt_one (hasApproxHopbound_card_sub_one witnessGraph9)
  simpa only [Fintype.card_fin] using ⟨hThm31.2.2.1, hCor32.2.2.1, hAppB⟩

end WeightedDigraph

end Papers.arxiv_2508_20302
