module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2502_14813.CanonicalAmalgam
public import Papers.arxiv_2502_14813.MarkedFraisseLimit

/-!
# Universal-Homogeneous $\delta$-Hyperbolic Graphs and Cycle Gate Counterexample

Formalizes graph metrics, the universal and $\le_\delta$-homogeneous countable $\delta$-hyperbolic
graph $\Gamma_\delta$, and the cycle non-gatedness
example of Katrin Tent, *On universal-homogeneous hyperbolic graphs and
spaces and their isometry groups* (`arXiv:2502.14813`):

1. **Graph metrics & characterization**: `graphMetricSpace`, `discreteTopology_of_dist_ge_one`,
   `unitGraph`, `IsGraphMetric`, `isGraphMetricSpace_iff`, `isGraphMetric_nonempty_iff`,
   preservation under convex, gated, and $\delta$-closed subspaces and `CanonicalAmalgam`, and
   `not_isGraphMetric_rat`.
2. **Universal $\delta$-hyperbolic graph**:
   `finiteDeltaHyperbolicGraphMarkedClass`, `isMarkedFraisse_finiteDeltaHyperbolicGraphMarkedClass`,
   `universalHyperbolicGraphSpace`, `discreteTopology_universalHyperbolicGraphSpace`,
   `universalHyperbolicGraph` ($\Gamma_\delta$), and
   `exists_universal_homogeneous_deltaHyperbolic_graph`.
3. **Cycle example**: `cycleGraph n` on `ZMod n`, connectedness,
   `not_isGated_compl_zero_cycleGraph` for `3 ≤ n`, and sharpness at `n = 2`
   (`isGated_compl_zero_cycleGraph_two`).

## Main declarations

- `graphMetricSpace`, `discreteTopology_of_dist_ge_one`, `unitGraph`, `IsGraphMetric`,
  `isGraphMetricSpace_iff`, `isGraphMetric_nonempty_iff`,
  `isGraphMetric_subtype_of_isMetricConvex`, `induce_connected_and_dist_eq_of_isDeltaClosed`,
  `isGraphMetric_canonicalAmalgam`, `not_isGraphMetric_rat`
- `finiteDeltaHyperbolicGraphMarkedClass`,
  `isMarkedFraisse_finiteDeltaHyperbolicGraphMarkedClass`,
  `universalHyperbolicGraphSpace`, `discreteTopology_universalHyperbolicGraphSpace`,
  `universalHyperbolicGraph`, `mem_universalHyperbolicGraphSpace_distinguished_iff`,
  `exists_universal_homogeneous_deltaHyperbolic_graph`
- `cycleGraph`, `cycleGraph_connected`, `not_isGated_compl_zero_cycleGraph`,
  `isGated_compl_zero_cycleGraph_two`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{ex:cycle}`, `\label{cor: finite hyperbolic graphs}`.

## Formalization Notes

None (in `\label{ex:cycle}`, $X = \{x_1, \dots, x_{n-1}\}$ is a typographical shorthand for the
vertex-deleted subset $X \setminus \{x_0\}$).
-/

public section

open Function Set
open Metric (IsDeltaHyperbolic IsGate IsGated IsMetricConvex gate gate_mem
  isDeltaHyperbolic_iff_four_point isDeltaHyperbolic_of_diam_le isGate_self_of_mem
  isGated_singleton isGated_univ isGeodeticTriple_iff isMetricConvex_iff)

namespace Papers.arxiv_2502_14813

universe u

/-! ### Graph Metrics and Characterization -/

section GraphMetric

/-- Canonical discrete `MetricSpace` on a connected graph with `dist u v = ((G.dist u v : ℕ) : ℝ)`.
-/
@[expose, instance_reducible]
noncomputable def graphMetricSpace {V : Type*} (G : SimpleGraph V) (hG : G.Connected) :
    MetricSpace V :=
  let _ : TopologicalSpace V := ⊥; let _ : DiscreteTopology V := ⟨rfl⟩
  MetricSpace.ofDistTopology (fun u v : V ↦ (G.dist u v : ℝ))
    (fun _ ↦ by simp) (fun _ _ ↦ by simp [SimpleGraph.dist_comm])
    (fun u v w ↦ by exact_mod_cast hG.dist_triangle (u := u) (v := v) (w := w))
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
        have h0 : G.dist x y = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hy)
        exact (hG.dist_eq_zero_iff.mp h0) ▸ hx⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun _ _ h ↦ hG.dist_eq_zero_iff.mp (by exact_mod_cast h))

lemma graphMetricSpace_dist {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (u v : V) :
    @dist V (graphMetricSpace G hG).toPseudoMetricSpace.toDist u v = (G.dist u v : ℝ) := rfl

/-- Any metric space in which distinct points have distance at least `1` carries the discrete
topology. -/
theorem discreteTopology_of_dist_ge_one {X : Type*} [MetricSpace X]
    (h : ∀ x y : X, x ≠ y → 1 ≤ dist x y) : DiscreteTopology X :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦ Metric.isOpen_singleton_iff.mpr
    ⟨1, zero_lt_one, fun y hy ↦ by by_contra hne; linarith [h y x hne]⟩

/-- The unit-distance graph on a metric space `X`, joining `u` and `v` iff `dist u v = 1`. -/
@[expose] def unitGraph (X : Type*) [MetricSpace X] : SimpleGraph X where
  Adj u v := dist u v = 1; symm.symm _ _ h := by rw [dist_comm, h]
  loopless := ⟨fun _ h ↦ by simp at h⟩

@[simp, grind =] lemma unitGraph_adj {X : Type*} [MetricSpace X] {u v : X} :
    (unitGraph X).Adj u v ↔ dist u v = 1 := Iff.rfl

/-- The unit-distance graph of `graphMetricSpace G hG` recovers `G`. -/
@[simp] theorem unitGraph_graphMetricSpace {V : Type*} (G : SimpleGraph V) (hG : G.Connected) :
    @unitGraph V (graphMetricSpace G hG) = G := by
  let _ : MetricSpace V := graphMetricSpace G hG
  ext u v; rw [unitGraph_adj, graphMetricSpace_dist]
  exact_mod_cast SimpleGraph.dist_eq_one_iff_adj

/-- A metric space `(X, d)` is a *graph metric space* if all distances are natural numbers and
every pair at distance `> 1` admits a unit-distance step decreasing distance by `1`. -/
@[expose] def IsGraphMetric (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ n : ℕ, dist x y = n) ∧
  (∀ x y : X, 1 < dist x y → ∃ z : X, dist x z = 1 ∧ dist x y = 1 + dist z y)

lemma isGraphMetric_def (X : Type*) [MetricSpace X] :
    IsGraphMetric X = ((∀ x y : X, ∃ n : ℕ, dist x y = n) ∧
      (∀ x y : X, 1 < dist x y → ∃ z : X, dist x z = 1 ∧ dist x y = 1 + dist z y)) := rfl

@[simp, grind =] lemma isGraphMetric_iff {X : Type*} [MetricSpace X] :
    IsGraphMetric X ↔ (∀ x y : X, ∃ n : ℕ, dist x y = n) ∧
      (∀ x y : X, 1 < dist x y → ∃ z : X, dist x z = 1 ∧ dist x y = 1 + dist z y) := Iff.rfl

lemma IsGraphMetric.nat_dist {X : Type*} [MetricSpace X] (hX : IsGraphMetric X) (x y : X) :
    ∃ n : ℕ, dist x y = n := hX.1 x y

lemma IsGraphMetric.exists_unit_step {X : Type*} [MetricSpace X] (hX : IsGraphMetric X)
    {x y : X} (h : 1 < dist x y) : ∃ z : X, dist x z = 1 ∧ dist x y = 1 + dist z y := hX.2 x y h

/-- Distinct points in a graph metric space have distance at least `1`. -/
theorem IsGraphMetric.one_le_dist_of_ne {X : Type*} [MetricSpace X] (hX : IsGraphMetric X)
    {x y : X} (hne : x ≠ y) : 1 ≤ dist x y := by
  obtain ⟨n, hn⟩ := hX.nat_dist x y
  have hn0 : n ≠ 0 := fun h0 ↦ hne (eq_of_dist_eq_zero (by simpa [h0] using hn))
  rw [hn]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)

/-- Every graph metric space has discrete topology. -/
theorem IsGraphMetric.discreteTopology {X : Type*} [MetricSpace X] (hX : IsGraphMetric X) :
    DiscreteTopology X := discreteTopology_of_dist_ge_one fun _ _ ↦ hX.one_le_dist_of_ne

private lemma isGraphMetric_of_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (hX : IsGraphMetric X) : IsGraphMetric Y := by
  refine ⟨fun y₁ y₂ ↦ by simpa only [← e.symm.dist_eq] using hX.nat_dist _ _, fun y₁ y₂ hy ↦ ?_⟩
  rw [← e.symm.dist_eq] at hy; obtain ⟨z, hz1, hz2⟩ := hX.exists_unit_step hy
  exact ⟨e z, by simpa only [← e.symm.dist_eq, e.symm_apply_apply] using hz1,
    by simpa only [← e.symm.dist_eq, e.symm_apply_apply] using hz2⟩

/-- Being a graph metric space is invariant under isometric equivalences. -/
theorem IsGraphMetric.isometryEquiv_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) : IsGraphMetric X ↔ IsGraphMetric Y :=
  ⟨isGraphMetric_of_isometryEquiv e, isGraphMetric_of_isometryEquiv e.symm⟩

private lemma dist_le_walk_length_unitGraph {X : Type*} [MetricSpace X] {x y : X}
    (p : (unitGraph X).Walk x y) : dist x y ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons u v w huv _ ih =>
    have huv' : dist u v = 1 := unitGraph_adj.mp huv; have ht := dist_triangle u v w
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith

private lemma reachable_and_dist_le_of_isGraphMetric {X : Type*} [MetricSpace X]
    (hX : IsGraphMetric X) : ∀ (n : ℕ) (x y : X), dist x y = n →
      (unitGraph X).Reachable x y ∧ ((unitGraph X).dist x y : ℝ) ≤ dist x y := by
  intro n; induction n with
  | zero => intro x y hxy; obtain rfl := eq_of_dist_eq_zero (by simpa using hxy); simp
  | succ m ih =>
    intro x y hxy; rcases m with _ | m
    · have hadj : (unitGraph X).Adj x y := unitGraph_adj.mpr (by simpa using hxy)
      exact ⟨hadj.reachable, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, hxy]⟩
    · obtain ⟨z, hxz, hzy⟩ :=
        hX.exists_unit_step (by rw [hxy]; exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos m))
      have hzy_nat : dist z y = ((m + 1 : ℕ) : ℝ) := by
        have : ((m + 2 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        linarith
      obtain ⟨hz, hdz⟩ := ih z y hzy_nat
      have hadj : (unitGraph X).Adj x z := unitGraph_adj.mpr hxz
      have htri : ((unitGraph X).dist x y : ℝ) ≤
          ((unitGraph X).dist x z : ℝ) + ((unitGraph X).dist z y : ℝ) := by
        exact_mod_cast hadj.reachable.dist_triangle_left y
      have hdxz : ((unitGraph X).dist x z : ℝ) = 1 := by
        exact_mod_cast SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      exact ⟨hadj.reachable.trans hz, by linarith⟩

/-- **Graph-metric characterization**: `IsGraphMetric X` holds iff `unitGraph X` is preconnected
and its graph distance equals `dist` on `X`. -/
theorem isGraphMetricSpace_iff {X : Type*} [MetricSpace X] :
    IsGraphMetric X ↔
      (unitGraph X).Preconnected ∧ ∀ x y : X, ((unitGraph X).dist x y : ℝ) = dist x y := by
  constructor
  · intro hX
    have hstep : ∀ x y : X,
        (unitGraph X).Reachable x y ∧ ((unitGraph X).dist x y : ℝ) ≤ dist x y :=
      fun x y ↦ let ⟨n, hn⟩ := hX.nat_dist x y; reachable_and_dist_le_of_isGraphMetric hX n x y hn
    refine ⟨fun x y ↦ (hstep x y).1, fun x y ↦ le_antisymm (hstep x y).2 ?_⟩
    obtain ⟨p, hp⟩ := (hstep x y).1.exists_walk_length_eq_dist
    exact hp ▸ dist_le_walk_length_unitGraph p
  · rintro ⟨hconn, hdist⟩
    refine ⟨fun x y ↦ ⟨(unitGraph X).dist x y, (hdist x y).symm⟩, fun x y hxy ↦ ?_⟩
    have hlt : 1 < (unitGraph X).dist x y := by exact_mod_cast hdist x y ▸ hxy
    obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
    cases p with
    | nil => simp only [SimpleGraph.Walk.length_nil] at hp; omega
    | @cons _ z _ hadj q =>
      have hxz : dist x z = 1 := unitGraph_adj.mp hadj
      have htri : dist x y ≤ 1 + dist z y := by linarith [dist_triangle x z y]
      have hle : ((unitGraph X).dist z y : ℝ) ≤ (q.length : ℝ) := by
        exact_mod_cast SimpleGraph.dist_le q
      have hge : 1 + dist z y ≤ dist x y := by
        rw [← hdist x y, ← hdist z y, ← hp, SimpleGraph.Walk.length_cons, Nat.cast_add,
          Nat.cast_one, add_comm (q.length : ℝ) 1]; linarith
      exact ⟨z, hxz, le_antisymm htri hge⟩

/-- Nonempty graph-metric characterization using `SimpleGraph.Connected`. -/
theorem isGraphMetric_nonempty_iff {X : Type*} [MetricSpace X] :
    Nonempty X ∧ IsGraphMetric X ↔
      (unitGraph X).Connected ∧ ∀ x y : X, ((unitGraph X).dist x y : ℝ) = dist x y := by
  rw [isGraphMetricSpace_iff, SimpleGraph.connected_iff]; tauto

/-- Every connected simple graph equipped with `graphMetricSpace` satisfies `IsGraphMetric`. -/
theorem isGraphMetric_graphMetricSpace {V : Type*} (G : SimpleGraph V) (hG : G.Connected) :
    @IsGraphMetric V (graphMetricSpace G hG) := by
  let _ : MetricSpace V := graphMetricSpace G hG
  exact isGraphMetricSpace_iff.mpr ⟨by simpa [unitGraph_graphMetricSpace] using hG.preconnected,
    fun u v ↦ by simp [unitGraph_graphMetricSpace, graphMetricSpace_dist]⟩

/-- A metric structure `m` on a nonempty type `X` coincides with `graphMetricSpace (unitGraph X)`
for some connectedness witness iff `IsGraphMetric X`. -/
theorem exists_graphMetricSpace_eq_iff {X : Type*} [m : MetricSpace X] [Nonempty X] :
    (∃ hconn : (unitGraph X).Connected, graphMetricSpace (unitGraph X) hconn = m) ↔
      IsGraphMetric X := by
  refine ⟨fun ⟨hconn, hEq⟩ ↦ ?_, fun hX ↦ ?_⟩
  · have hgm := isGraphMetric_graphMetricSpace (unitGraph X) hconn; rwa [hEq] at hgm
  · obtain ⟨hconn, hdist⟩ := isGraphMetric_nonempty_iff.mp ⟨‹_›, hX⟩
    exact ⟨hconn, MetricSpace.ext (Dist.ext (funext₂ hdist))⟩

/-- The unit-distance graph on a metric subtype coincides with the induced unit-distance graph. -/
@[simp] theorem unitGraph_subtype_eq_induce {X : Type*} [MetricSpace X] (S : Set X) :
    unitGraph S = (unitGraph X).induce S := by ext u v; rfl

/-- Metrically convex subsets of graph metric spaces remain graph metric spaces. -/
theorem isGraphMetric_subtype_of_isMetricConvex {X : Type*} [MetricSpace X]
    (hX : IsGraphMetric X) {S : Set X} (hS : IsMetricConvex S) : IsGraphMetric S := by
  refine ⟨fun x y ↦ hX.nat_dist x.1 y.1, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hxz, hzy⟩ := hX.exists_unit_step (x := x.1) (y := y.1) hxy
  exact ⟨⟨z, isMetricConvex_iff.mp hS x.2 y.2 (by rw [isGeodeticTriple_iff, hzy, hxz])⟩, hxz, hzy⟩

/-- Gated subsets of graph metric spaces remain graph metric spaces. -/
theorem isGraphMetric_subtype_of_isGated {X : Type*} [MetricSpace X]
    (hX : IsGraphMetric X) {S : Set X} (hS : IsGated S) : IsGraphMetric S :=
  isGraphMetric_subtype_of_isMetricConvex hX hS.isMetricConvex

/-- $\delta$-closed subsets of graph metric spaces remain graph metric spaces. -/
theorem isGraphMetric_subtype_of_isDeltaClosed {X : Type*} [MetricSpace X]
    (hX : IsGraphMetric X) {δ : ℝ} {S : Set X} (hS : IsDeltaClosed δ S) : IsGraphMetric S :=
  isGraphMetric_subtype_of_isGated hX hS.isGated

/-- On any nonempty metrically convex subset `S` of a graph metric space `X`, `(unitGraph X).induce
S` is connected and its graph distance agrees with the ambient graph distance. -/
theorem induce_connected_and_dist_eq_of_isMetricConvex {X : Type*} [MetricSpace X]
    (hX : IsGraphMetric X) {S : Set X} (hSne : S.Nonempty) (hS : IsMetricConvex S) :
    ((unitGraph X).induce S).Connected ∧
      ∀ u v : S, ((unitGraph X).induce S).dist u v = (unitGraph X).dist u.1 v.1 := by
  have _ : Nonempty S := hSne.to_subtype
  obtain ⟨hconn, hdistS⟩ :=
    isGraphMetric_nonempty_iff.mp ⟨‹_›, isGraphMetric_subtype_of_isMetricConvex hX hS⟩
  have hdistX := (isGraphMetricSpace_iff.mp hX).2
  rw [unitGraph_subtype_eq_induce] at hconn hdistS
  exact ⟨hconn, fun u v ↦ by exact_mod_cast (hdistS u v).trans (hdistX u.1 v.1).symm⟩

/-- Since $\delta$-closed sets are convex, the induced subgraph on any $\delta$-closed subset of a
connected graph `G` is connected and its graph distance agrees with the ambient graph distance. -/
theorem induce_connected_and_dist_eq_of_isDeltaClosed {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {δ : ℝ} {S : Set V}
    (hS : @IsDeltaClosed V (graphMetricSpace G hG).toPseudoMetricSpace δ S) :
    (G.induce S).Connected ∧ ∀ u v : S, (G.induce S).dist u v = G.dist u.1 v.1 := by
  let _ : MetricSpace V := graphMetricSpace G hG
  simpa only [unitGraph_graphMetricSpace] using induce_connected_and_dist_eq_of_isMetricConvex
    (isGraphMetric_graphMetricSpace G hG) hS.nonempty hS.isMetricConvex

section Amalgam
open CanonicalAmalgam (inl inr inr_of_notMem inl_eq_inr dist_inl_inr dist_inr_inl
  dist_inr_inr crossDist_def crossDist_eq_dist_add_left swap swap_inl swap_inr)

private lemma canonicalAmalgam_step_inl_inr {B₁ B₂ : Type*} [MetricSpace B₁] [MetricSpace B₂]
    (hB₁ : IsGraphMetric B₁) (hB₂ : IsGraphMetric B₂) {A₁ : Set B₁} {A₂ : Set B₂}
    (hA₁ : IsGated A₁) (hA₂ : IsGated A₂) (e : A₁ ≃ᵢ A₂) (x : B₁) (y : B₂)
    (hgt : 1 < dist (inl x : CanonicalAmalgam hA₁ hA₂ e) (inr hA₁ hA₂ e y)) :
    ∃ r : CanonicalAmalgam hA₁ hA₂ e, dist (inl x : CanonicalAmalgam hA₁ hA₂ e) r = 1 ∧
      dist (inl x : CanonicalAmalgam hA₁ hA₂ e) (inr hA₁ hA₂ e y) =
        1 + dist r (inr hA₁ hA₂ e y) := by
  let g₂ := gate A₂ hA₂ y; let a := (e.symm ⟨g₂, gate_mem A₂ hA₂ y⟩).1
  have hdist_eq : dist (inl x : CanonicalAmalgam hA₁ hA₂ e) (inr hA₁ hA₂ e y) =
      dist x a + dist g₂ y := by rw [dist_inl_inr, crossDist_eq_dist_add_left]
  obtain ⟨n, hn⟩ := hB₁.nat_dist x a; rcases n with _ | _ | n
  · have hxa0 : dist x a = 0 := by simpa using hn
    have hinl : (inl x : CanonicalAmalgam hA₁ hA₂ e) = inr hA₁ hA₂ e g₂ := by
      rw [eq_of_dist_eq_zero hxa0]; simpa only [e.apply_symm_apply] using
        inl_eq_inr hA₁ hA₂ e (e.symm ⟨g₂, gate_mem A₂ hA₂ y⟩)
    obtain ⟨w, hgw, hwy⟩ := hB₂.exists_unit_step (by linarith : 1 < dist g₂ y)
    exact ⟨inr hA₁ hA₂ e w, by rw [hinl, dist_inr_inr, hgw],
      by rw [hinl, dist_inr_inr, dist_inr_inr, hwy]⟩
  · have hxa1 : dist x a = 1 := by simpa using hn
    refine ⟨inl a, by simpa using hxa1, ?_⟩
    simp only [dist_inl_inr, crossDist_eq_dist_add_left]
    change dist x a + dist g₂ y = 1 + (dist a a + dist g₂ y); rw [dist_self, zero_add, hxa1]
  · obtain ⟨z, hxz, hza⟩ := hB₁.exists_unit_step
      (by rw [hn]; exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos n) : 1 < dist x a)
    refine ⟨inl z, by simpa using hxz, ?_⟩
    simp only [dist_inl_inr, crossDist_eq_dist_add_left]
    change dist x a + dist g₂ y = 1 + (dist z a + dist g₂ y); linarith

/-- The canonical amalgam `CanonicalAmalgam hA₁ hA₂ e` of graph metric spaces along gated
subsets is again a graph metric space. -/
theorem isGraphMetric_canonicalAmalgam {B₁ B₂ : Type*} [MetricSpace B₁] [MetricSpace B₂]
    (hB₁ : IsGraphMetric B₁) (hB₂ : IsGraphMetric B₂) {A₁ : Set B₁} {A₂ : Set B₂}
    (hA₁ : IsGated A₁) (hA₂ : IsGated A₂) (e : A₁ ≃ᵢ A₂) :
    IsGraphMetric (CanonicalAmalgam hA₁ hA₂ e) := by
  refine ⟨fun p q ↦ ?_, fun p q hpq ↦ ?_⟩
  · have hcross : ∀ (x : B₁) (y : B₂), ∃ n : ℕ,
        CanonicalAmalgam.crossDist hA₁ hA₂ e x y = n := fun x y ↦ by
      obtain ⟨n₁, hn₁⟩ := hB₁.nat_dist x (gate A₁ hA₁ x)
      obtain ⟨n₂, hn₂⟩ := hB₂.nat_dist (e ⟨gate A₁ hA₁ x, gate_mem A₁ hA₁ x⟩).1 (gate A₂ hA₂ y)
      obtain ⟨n₃, hn₃⟩ := hB₂.nat_dist (gate A₂ hA₂ y) y
      exact ⟨n₁ + n₂ + n₃, by rw [crossDist_def, hn₁, hn₂, hn₃]; push_cast; ring⟩
    cases p <;> cases q
    · exact hB₁.nat_dist _ _
    · rw [← inr_of_notMem hA₁ hA₂ e _, dist_inl_inr]; exact hcross _ _
    · rw [← inr_of_notMem hA₁ hA₂ e _, dist_inr_inl]; exact hcross _ _
    · simp only [← inr_of_notMem hA₁ hA₂ e _, dist_inr_inr]; exact hB₂.nat_dist _ _
  · cases p with
    | inl x₁ => cases q with
      | inl _ =>
        obtain ⟨z, h1, h2⟩ := hB₁.exists_unit_step (by simpa using hpq); exact ⟨.inl z, h1, h2⟩
      | inrRest y₂ => rw [← inr_of_notMem hA₁ hA₂ e y₂.2] at hpq ⊢
                      exact canonicalAmalgam_step_inl_inr hB₁ hB₂ hA₁ hA₂ e x₁ y₂.1 hpq
    | inrRest y₁ =>
      rw [← inr_of_notMem hA₁ hA₂ e y₁.2] at hpq ⊢; cases q with
      | inl x₂ =>
        let sw := swap hA₁ hA₂ e
        have hswap_gt : 1 < dist (inl y₁.1 : CanonicalAmalgam hA₂ hA₁ e.symm)
            (inr hA₂ hA₁ e.symm x₂) := by
          rw [← swap_inr hA₁ hA₂ e y₁.1, ← swap_inl hA₁ hA₂ e x₂, sw.dist_eq]; exact hpq
        obtain ⟨r', hr'1, hr'2⟩ :=
          canonicalAmalgam_step_inl_inr hB₂ hB₁ hA₂ hA₁ e.symm y₁.1 x₂ hswap_gt
        refine ⟨sw.symm r', ?_, ?_⟩
        · rw [← sw.dist_eq, sw.apply_symm_apply, swap_inr]; exact hr'1
        · have hR : dist (sw.symm r') (inl x₂) = dist r' (inr hA₂ hA₁ e.symm x₂) := by
            rw [← sw.dist_eq, sw.apply_symm_apply, swap_inl]
          rw [← sw.dist_eq, swap_inr, swap_inl, hR]; exact hr'2
      | inrRest y₂ =>
        rw [← inr_of_notMem hA₁ hA₂ e y₂.2] at hpq ⊢; rw [dist_inr_inr] at hpq
        obtain ⟨z, h1, h2⟩ := hB₂.exists_unit_step hpq
        exact ⟨inr hA₁ hA₂ e z, (dist_inr_inr _ _ _ _ _).trans h1,
          (dist_inr_inr _ _ _ _ _).trans
            (h2.trans (congrArg (1 + ·) (dist_inr_inr _ _ _ _ _).symm))⟩
end Amalgam

/-- Negative witness: `ℚ` is not a graph metric space (`dist 0 (1 / 2) = 1 / 2 ∉ ℕ`). -/
theorem not_isGraphMetric_rat : ¬ IsGraphMetric ℚ := by
  intro h; obtain ⟨n, hn⟩ := h.nat_dist 0 (1 / 2 : ℚ); norm_num [Rat.dist_eq] at hn
  have hn0 : n = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (by linarith : (n : ℝ) < 1))
  subst hn0; norm_num at hn

end GraphMetric

/-! ### Finite $\delta$-Hyperbolic Graphs and $\Gamma_\delta$ -/

section FiniteHyperbolicGraphs

private def deltaClosedIso {M N : MarkedMetricSpace.{0}} {δ : ℝ}
    (hM : M.distinguished = {S : Set M | IsDeltaClosed δ S})
    (hN : N.distinguished = {T : Set N | IsDeltaClosed δ T}) (e : M ≃ᵢ N) :
    MarkedMetricIso M N where
  toIsometryEquiv := e
  map_distinguished_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; exact isDeltaClosed_image_isometryEquiv_iff e

private def deltaClosedEmb {M N : MarkedMetricSpace.{0}} {δ : ℝ}
    (hM : M.distinguished = {S : Set M | IsDeltaClosed δ S})
    (hN : N.distinguished = {T : Set N | IsDeltaClosed δ T})
    (f : M → N) (hf : Isometry f) (hrange : IsDeltaClosed δ (Set.range f)) :
    MarkedMetricEmb M N where
  toFun := f; isometry' := hf; range_mem := hN ▸ hrange
  image_mem_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; let e := hf.isometryEquivOnRange
    have himg : ((↑) : Set.range f → N) '' (e '' S) = f '' S := by
      ext z; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
        by rintro ⟨x, hx, rfl⟩; exact ⟨⟨f x, ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
    have hpre : ((↑) : Set.range f → N) ⁻¹' (f '' S) = e '' S := by
      rw [← himg, Set.preimage_image_eq _ Subtype.val_injective]
    exact ⟨fun hS ↦ (isDeltaClosed_image_isometryEquiv_iff e).mp
        (by rw [← hpre]; exact hS.of_subset (Set.image_subset_range f S)),
      fun hS ↦ by have h1 := hS.image_isometryEquiv e; rw [← hpre] at h1
                  exact h1.trans (Set.image_subset_range f S) hrange⟩

private lemma restrict_deltaClosed_distinguished {M : MarkedMetricSpace.{0}} {δ : ℝ}
    (hM : M.distinguished = {A : Set M | IsDeltaClosed δ A})
    {S : Set M} (hS : S ∈ M.distinguished) (hS_dc : IsDeltaClosed δ S) :
    (M.restrict S hS).distinguished = {T : Set (M.restrict S hS) | IsDeltaClosed δ T} := by
  have hiff : ∀ T : Set S, T ∈ (M.restrict S hS).distinguished ↔ IsDeltaClosed δ T := fun T ↦ by
    rw [MarkedMetricSpace.mem_restrict_distinguished_iff M hS, hM, Set.mem_ofPred_eq]
    have hsub := Subtype.coe_image_subset S T
    have hpre : ((↑) : S → M) ⁻¹' (((↑) : S → M) '' T) = T :=
      Set.preimage_image_eq T Subtype.val_injective
    exact ⟨fun himg ↦ by simpa only [hpre] using himg.of_subset hsub,
      fun hT ↦ (by simpa only [hpre] using hT : IsDeltaClosed δ _).trans hsub hS_dc⟩
  ext T; exact hiff T

/-- The marked class of finite nonempty $\delta$-hyperbolic graph metric spaces, with all
$\delta$-closed subsets distinguished. -/
@[expose] def finiteDeltaHyperbolicGraphMarkedClass (δ : ℝ) : Set MarkedMetricSpace.{0} :=
  {M : MarkedMetricSpace.{0} | Finite M ∧ Nonempty M ∧ IsDeltaHyperbolic M δ ∧ IsGraphMetric M ∧
    M.distinguished = {S : Set M | IsDeltaClosed δ S}}

lemma finiteDeltaHyperbolicGraphMarkedClass_def (δ : ℝ) :
    finiteDeltaHyperbolicGraphMarkedClass δ =
      {M : MarkedMetricSpace.{0} |
        Finite M ∧ Nonempty M ∧ IsDeltaHyperbolic M δ ∧ IsGraphMetric M ∧
          M.distinguished = {S : Set M | IsDeltaClosed δ S}} := rfl

@[simp, grind =] lemma mem_finiteDeltaHyperbolicGraphMarkedClass_iff {δ : ℝ}
    {M : MarkedMetricSpace.{0}} :
    M ∈ finiteDeltaHyperbolicGraphMarkedClass δ ↔
      Finite M ∧ Nonempty M ∧ IsDeltaHyperbolic M δ ∧ IsGraphMetric M ∧
      M.distinguished = {S : Set M | IsDeltaClosed δ S} := Iff.rfl

private noncomputable def mkFiniteGraphSpace {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) (δ : ℝ) : MarkedMetricSpace.{0} where
  carrier := V; metricSpace := graphMetricSpace G hG
  distinguished := {S : Set V | @IsDeltaClosed V (graphMetricSpace G hG).toPseudoMetricSpace δ S}
  countable_distinguished := Set.to_countable _
  inter_mem _ _ hA hB hne := @IsDeltaClosed.inter V (graphMetricSpace G hG) δ _ _ hA hB hne

private def boolGraph {n : ℕ} (adj : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj i j = true ∨ adj j i = true)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma finiteDeltaHyperbolicGraphMarkedClass_essentiallyCountable (δ : ℝ) :
    MarkedMetricClass.IsEssentiallyCountable (finiteDeltaHyperbolicGraphMarkedClass δ) := by
  classical
  let valid := {p : Σ n : ℕ, (Fin n → Fin n → Bool) // ∃ (hconn : (boolGraph p.2).Connected),
    @IsDeltaHyperbolic (Fin p.1) (graphMetricSpace (boolGraph p.2) hconn).toPseudoMetricSpace δ}
  let rep : valid → MarkedMetricSpace.{0} :=
    fun v ↦ mkFiniteGraphSpace (boolGraph v.1.2) v.2.choose δ
  refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨inferInstanceAs (Finite (Fin v.1.1)), v.2.choose.nonempty, v.2.choose_spec,
      isGraphMetric_graphMetricSpace (boolGraph v.1.2) v.2.choose, rfl⟩
  · rintro M ⟨hfin, hne, hhyp, hgraph, hdist⟩
    have _ : Finite M := hfin; have _ : Nonempty M := hne; have _ : Fintype M := Fintype.ofFinite M
    let n := Fintype.card M; let e : M ≃ Fin n := Fintype.equivFin M
    let adj : Fin n → Fin n → Bool := fun i j ↦ decide ((unitGraph M).Adj (e.symm i) (e.symm j))
    let giso : unitGraph M ≃g boolGraph adj := ⟨e, fun {x y} ↦
      ⟨by rintro ⟨-, h | h⟩ <;> simpa [adj, unitGraph_adj, dist_comm] using h,
       fun h ↦ ⟨fun hij ↦ h.ne (e.injective hij), Or.inl (by simpa [adj] using h)⟩⟩⟩
    obtain ⟨hconnM, hdistM⟩ := isGraphMetric_nonempty_iff.mp ⟨hne, hgraph⟩
    have hconn : (boolGraph adj).Connected := giso.connected_iff.mp hconnM
    let _ : MetricSpace (Fin n) := graphMetricSpace (boolGraph adj) hconn
    let hiso : M ≃ᵢ Fin n :=
      { toEquiv := e
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
          change ((boolGraph adj).dist (e x) (e y) : ℝ) = dist x y
          rw [← hdistM x y]; exact congrArg Nat.cast (giso.dist_eq x y) }
    let v : valid := ⟨⟨n, adj⟩, hconn, hiso.symm.isometry.isDeltaHyperbolic hhyp⟩
    let _ : MetricSpace (rep v) := (rep v).metricSpace; let _ : MetricSpace M := M.metricSpace
    exact ⟨rep v, ⟨v, rfl⟩, ⟨deltaClosedIso hdist rfl hiso⟩⟩

private noncomputable def amalgamMarkedSpace {B₁ B₂ : Type} [Finite B₁] [Finite B₂]
    [MetricSpace B₁] [MetricSpace B₂] {A₁ : Set B₁} {A₂ : Set B₂}
    (hA₁ : IsGated A₁) (hA₂ : IsGated A₂) (e : A₁ ≃ᵢ A₂) (δ : ℝ) : MarkedMetricSpace.{0} where
  carrier := CanonicalAmalgam hA₁ hA₂ e; metricSpace := inferInstance
  distinguished := {S : Set (CanonicalAmalgam hA₁ hA₂ e) | IsDeltaClosed δ S}
  countable_distinguished := Set.to_countable _; inter_mem _ _ h1 h2 hne := h1.inter h2 hne

/-- For every $\delta \ge 0$, `finiteDeltaHyperbolicGraphMarkedClass δ` is a marked Fraïssé
class. -/
theorem isMarkedFraisse_finiteDeltaHyperbolicGraphMarkedClass {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMarkedFraisse (finiteDeltaHyperbolicGraphMarkedClass δ) := by
  classical
  refine IsMarkedFraisse.of_finite ?_ ?_
    (finiteDeltaHyperbolicGraphMarkedClass_essentiallyCountable δ) (fun M hM ↦ hM.1) ?_ ?_ ?_
  · have hconn1 : (⊥ : SimpleGraph (Fin 1)).Connected := SimpleGraph.Connected.of_subsingleton
    let _ : MetricSpace (Fin 1) := graphMetricSpace (⊥ : SimpleGraph (Fin 1)) hconn1
    have hhyp : IsDeltaHyperbolic (Fin 1) δ := isDeltaHyperbolic_of_diam_le hδ
      fun x y ↦ by rw [Subsingleton.elim x y, dist_self]; exact hδ
    exact ⟨mkFiniteGraphSpace (⊥ : SimpleGraph (Fin 1)) hconn1 δ,
      ⟨inferInstanceAs (Finite (Fin 1)), inferInstanceAs (Nonempty (Fin 1)), hhyp,
        isGraphMetric_graphMetricSpace (⊥ : SimpleGraph (Fin 1)) hconn1, rfl⟩⟩
  · rintro M ⟨_, _, _, _, hdist⟩; rw [hdist]; exact isDeltaClosed_univ δ
  · rintro M ⟨hfin, -, hhyp, hgraph, hdist⟩ S hS
    have hS_dc : IsDeltaClosed δ S := by rwa [hdist] at hS
    have _ : Finite M := hfin
    exact ⟨M.restrict S hS, ⟨inferInstanceAs (Finite S), hS_dc.nonempty.to_subtype, hhyp.subtype S,
      isGraphMetric_subtype_of_isDeltaClosed hgraph hS_dc,
      restrict_deltaClosed_distinguished hdist hS hS_dc⟩, ⟨MarkedMetricIso.refl _⟩⟩
  · rintro A ⟨hfinA, hneA, hhypA, hgraphA, hdistA⟩ B ⟨hfinB, hneB, hhypB, hgraphB, hdistB⟩
    have _ : Finite A := hfinA; have _ : Finite B := hfinB
    have _ : Nonempty A := hneA; have _ : Nonempty B := hneB
    let a₀ : A := Classical.arbitrary A; let b₀ : B := Classical.arbitrary B
    have ha₀ := isDeltaClosed_singleton hδ a₀; have hb₀ := isDeltaClosed_singleton hδ b₀
    let e : ({a₀} : Set A) ≃ᵢ ({b₀} : Set B) :=
      { toFun := fun _ ↦ ⟨b₀, rfl⟩, invFun := fun _ ↦ ⟨a₀, rfl⟩,
        left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm,
        right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm,
        isometry_toFun := Isometry.of_dist_eq fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by
          cases Set.mem_singleton_iff.mp hx; cases Set.mem_singleton_iff.mp hy; simp }
    let D := amalgamMarkedSpace ha₀.isGated hb₀.isGated e δ
    have hD : D.distinguished = {S : Set D | IsDeltaClosed δ S} := rfl
    refine ⟨D, ⟨inferInstanceAs (Finite (CanonicalAmalgam ha₀.isGated hb₀.isGated e)),
        inferInstanceAs (Nonempty (CanonicalAmalgam ha₀.isGated hb₀.isGated e)),
        isDeltaHyperbolic_canonicalAmalgam hhypA hhypB ha₀ hb₀,
        isGraphMetric_canonicalAmalgam hgraphA hgraphB ha₀.isGated hb₀.isGated e, rfl⟩,
      ⟨deltaClosedEmb hdistA hD CanonicalAmalgam.inl
        (CanonicalAmalgam.isometry_inl ha₀.isGated hb₀.isGated e)
        (CanonicalAmalgam.isDeltaClosed_range_inl ha₀.isGated hb₀.isGated e hb₀)⟩,
      ⟨deltaClosedEmb hdistB hD (CanonicalAmalgam.inr ha₀.isGated hb₀.isGated e)
        (CanonicalAmalgam.isometry_inr ha₀.isGated hb₀.isGated e)
        (CanonicalAmalgam.isDeltaClosed_range_inr ha₀.isGated hb₀.isGated e ha₀)⟩⟩
  · rintro A _ B₁ ⟨hfin₁, _, hhyp₁, hgraph₁, hdist₁⟩ B₂ ⟨hfin₂, _, hhyp₂, hgraph₂, hdist₂⟩ i₁ i₂
    have _ : Finite B₁ := hfin₁; have _ : Finite B₂ := hfin₂
    have hA₁ : IsDeltaClosed δ (Set.range i₁) := by simpa [hdist₁] using i₁.range_mem_distinguished
    have hA₂ : IsDeltaClosed δ (Set.range i₂) := by simpa [hdist₂] using i₂.range_mem_distinguished
    let e : Set.range i₁ ≃ᵢ Set.range i₂ :=
      (i₁.toIsoRestrict.symm.trans i₂.toIsoRestrict).toIsometryEquiv
    let D := amalgamMarkedSpace hA₁.isGated hA₂.isGated e δ
    have hD : D.distinguished = {S : Set D | IsDeltaClosed δ S} := rfl
    refine ⟨D, ⟨inferInstanceAs (Finite (CanonicalAmalgam hA₁.isGated hA₂.isGated e)),
        inferInstanceAs (Nonempty (CanonicalAmalgam hA₁.isGated hA₂.isGated e)),
        isDeltaHyperbolic_canonicalAmalgam hhyp₁ hhyp₂ hA₁ hA₂,
        isGraphMetric_canonicalAmalgam hgraph₁ hgraph₂ hA₁.isGated hA₂.isGated e, rfl⟩,
      deltaClosedEmb hdist₁ hD CanonicalAmalgam.inl
        (CanonicalAmalgam.isometry_inl hA₁.isGated hA₂.isGated e)
        (CanonicalAmalgam.isDeltaClosed_range_inl hA₁.isGated hA₂.isGated e hA₂),
      deltaClosedEmb hdist₂ hD (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e)
        (CanonicalAmalgam.isometry_inr hA₁.isGated hA₂.isGated e)
        (CanonicalAmalgam.isDeltaClosed_range_inr hA₁.isGated hA₂.isGated e hA₁),
      MarkedMetricEmb.ext fun a ↦ ?_⟩
    have ha : (e ⟨i₁ a, ⟨a, rfl⟩⟩).1 = i₂ a := by
      change (i₂.toIsoRestrict (i₁.toIsoRestrict.symm ⟨i₁ a, ⟨a, rfl⟩⟩)).1 = i₂ a
      have hsym : i₁.toIsoRestrict.symm ⟨i₁ a, ⟨a, rfl⟩⟩ = a :=
        i₁.toIsoRestrict.injective (Subtype.ext (i₁.apply_toIsoRestrict_symm ⟨i₁ a, ⟨a, rfl⟩⟩))
      rw [hsym]; rfl
    change CanonicalAmalgam.inl (i₁ a) = CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e (i₂ a)
    rw [← ha]; exact CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated e ⟨i₁ a, ⟨a, rfl⟩⟩

/-- The marked Fraïssé limit of `finiteDeltaHyperbolicGraphMarkedClass δ` ($\delta \ge 0$). -/
noncomputable def universalHyperbolicGraphSpace (δ : ℝ) (hδ : 0 ≤ δ) : MarkedMetricSpace.{0} :=
  (isMarkedFraisse_finiteDeltaHyperbolicGraphMarkedClass hδ).exists_limit.choose

/-- `universalHyperbolicGraphSpace δ hδ` is a marked Fraïssé limit of
`finiteDeltaHyperbolicGraphMarkedClass δ`. -/
theorem isMarkedFraisseLimit_universalHyperbolicGraphSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    IsMarkedFraisseLimit (finiteDeltaHyperbolicGraphMarkedClass δ)
      (universalHyperbolicGraphSpace δ hδ) :=
  (isMarkedFraisse_finiteDeltaHyperbolicGraphMarkedClass hδ).exists_limit.choose_spec

/-- The universal $\le_\delta$-homogeneous $\delta$-hyperbolic simple graph $\Gamma_\delta$
for $\delta \ge 0$, defined on `universalHyperbolicGraphSpace δ hδ` by unit-distance adjacency. -/
@[expose] noncomputable def universalHyperbolicGraph (δ : ℝ) (hδ : 0 ≤ δ) :
    SimpleGraph (universalHyperbolicGraphSpace δ hδ) :=
  unitGraph (universalHyperbolicGraphSpace δ hδ)

private lemma exists_mem_chain_of_finite {X : Type*} {chain : ℕ → Set X}
    (hmono : Monotone chain) (hunion : (⋃ n, chain n) = Set.univ)
    {F : Set X} (hF : F.Finite) : ∃ n : ℕ, F ⊆ chain n := by
  classical
  have _ : Fintype F := hF.fintype
  choose idx hidx using fun x : F ↦ Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x.1)
  exact ⟨Finset.univ.sup idx, fun x hx ↦
    hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)⟩

/-- In `universalHyperbolicGraphSpace δ hδ`, the distinguished subsets are precisely the finite
$\delta$-closed subsets. -/
theorem mem_universalHyperbolicGraphSpace_distinguished_iff {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Set (universalHyperbolicGraphSpace δ hδ)} :
    S ∈ (universalHyperbolicGraphSpace δ hδ).distinguished ↔ S.Finite ∧ IsDeltaClosed δ S := by
  let L := universalHyperbolicGraphSpace δ hδ
  have hL := isMarkedFraisseLimit_universalHyperbolicGraphSpace δ hδ
  obtain ⟨chain, hchain_mem, hchain_mono, hchain_univ, hchain_cof⟩ := hL.cofinal
  constructor
  · intro hS; obtain ⟨A, hA, ⟨φA⟩⟩ := hL.age S hS; have hfinA : Finite A := hA.1
    have hS_fin : S.Finite :=
      Set.finite_coe_iff.mp (Finite.of_equiv A φA.toIsometryEquiv.toEquiv.symm)
    have hsub_dc : ∀ n, S ⊆ chain n →
        IsDeltaClosed δ (((↑) : chain n → L) ⁻¹' S) := fun n hSn ↦ by
      obtain ⟨B, hB, ⟨φB⟩⟩ := hL.age (chain n) (hchain_mem n)
      have himg := (φB.image_mem_distinguished_iff _).mpr
        (L.preimage_mem_restrict_distinguished (hchain_mem n) hS hSn)
      rw [hB.2.2.2.2, Set.mem_ofPred_eq] at himg
      exact (isDeltaClosed_image_isometryEquiv_iff φB.toIsometryEquiv).mp himg
    obtain ⟨n₀, hn₀⟩ := hchain_cof S hS
    have hgate_in : ∀ b : L, ∃ g : L, IsGate S b g := fun b ↦ by
      obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ b)
      exact ((isDeltaClosed_subtype_iff (hn₀.trans (hchain_mono (le_max_left n₀ nb)))).mp
        (hsub_dc (max n₀ nb) (hn₀.trans (hchain_mono (le_max_left n₀ nb))))).1.2 b
        (hchain_mono (le_max_right n₀ nb) hnb)
    have hne : S.Nonempty := by
      obtain ⟨A0, hA0, ⟨φ0⟩⟩ := hL.age (chain 0) (hchain_mem 0)
      exact ⟨_, (hgate_in (φ0.symm hA0.2.1.some).1).choose_spec.mem⟩
    refine ⟨hS_fin, isDeltaClosed_iff.mpr
      ⟨⟨hne, hgate_in⟩, fun b₁ b₂ g₁ g₂ hb₁ hb₂ hg₁ hg₂ hgt ↦ ?_⟩⟩
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ b₁)
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ b₂)
    have hSn := hn₀.trans (hchain_mono (le_max_left n₀ (max n₁ n₂)))
    exact ((isDeltaClosed_subtype_iff hSn).mp (hsub_dc (max n₀ (max n₁ n₂)) hSn)).2
      (hchain_mono ((le_max_left n₁ n₂).trans (le_max_right _ _)) hn₁)
      (hchain_mono ((le_max_right n₁ n₂).trans (le_max_right _ _)) hn₂) hb₁ hb₂ hg₁ hg₂ hgt
  · rintro ⟨hS_fin, hS_dc⟩
    obtain ⟨n, hSn⟩ := exists_mem_chain_of_finite hchain_mono hchain_univ hS_fin
    obtain ⟨B, hB, ⟨φB⟩⟩ := hL.age (chain n) (hchain_mem n)
    have himg_mem : φB '' (((↑) : chain n → L) ⁻¹' S) ∈ B.distinguished := by
      rw [hB.2.2.2.2]; exact (hS_dc.of_subset hSn).image_isometryEquiv φB.toIsometryEquiv
    have hpre_mem := (φB.image_mem_distinguished_iff _).mp himg_mem
    have himg_eq : ((↑) : chain n → L) '' (((↑) : chain n → L) ⁻¹' S) = S :=
      Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hSn)
    exact himg_eq ▸ (MarkedMetricSpace.mem_restrict_distinguished_iff _ (hchain_mem n)).mp hpre_mem

/-- `universalHyperbolicGraphSpace δ hδ` is nonempty and satisfies `IsGraphMetric`. -/
theorem isGraphMetric_universalHyperbolicGraphSpace {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (universalHyperbolicGraphSpace δ hδ) ∧
      IsGraphMetric (universalHyperbolicGraphSpace δ hδ) := by
  have hL := isMarkedFraisseLimit_universalHyperbolicGraphSpace δ hδ
  obtain ⟨chain, hchain_mem, hchain_mono, hchain_univ, -⟩ := hL.cofinal
  obtain ⟨A0, hA0, ⟨φ0⟩⟩ := hL.age (chain 0) (hchain_mem 0)
  have hpair : ∀ x y : universalHyperbolicGraphSpace δ hδ, ∃ n : ℕ, x ∈ chain n ∧ y ∈ chain n :=
    fun x y ↦ by
      obtain ⟨nx, hnx⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ x)
      obtain ⟨ny, hny⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ y)
      exact ⟨max nx ny, hchain_mono (le_max_left nx ny) hnx, hchain_mono (le_max_right nx ny) hny⟩
  refine ⟨⟨(φ0.symm hA0.2.1.some).1⟩, fun x y ↦ ?_, fun x y hgt ↦ ?_⟩
  · obtain ⟨n, hx, hy⟩ := hpair x y; obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age (chain n) (hchain_mem n)
    obtain ⟨k, hk⟩ := hA.2.2.2.1.nat_dist (φ ⟨x, hx⟩) (φ ⟨y, hy⟩)
    exact ⟨k, (φ.dist_eq ⟨x, hx⟩ ⟨y, hy⟩).symm.trans hk⟩
  · obtain ⟨n, hx, hy⟩ := hpair x y; obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age (chain n) (hchain_mem n)
    let x' : (universalHyperbolicGraphSpace δ hδ).restrict (chain n) (hchain_mem n) := ⟨x, hx⟩
    let y' : (universalHyperbolicGraphSpace δ hδ).restrict (chain n) (hchain_mem n) := ⟨y, hy⟩
    have hgt' : 1 < dist (φ x') (φ y') := by rw [φ.dist_eq]; exact hgt
    obtain ⟨z, hz1, hz2⟩ := hA.2.2.2.1.exists_unit_step hgt'; let z' := φ.symm z
    refine ⟨z'.1, ?_, ?_⟩
    · have h1 := φ.dist_eq x' z'; rw [φ.apply_symm_apply] at h1; exact h1.symm.trans hz1
    · have h1 := φ.dist_eq x' y'; have h2 := φ.dist_eq z' y'; rw [φ.apply_symm_apply] at h2
      change dist x' y' = 1 + dist z' y'; rw [← h1, ← h2]; exact hz2

/-- Distinct vertices of `universalHyperbolicGraphSpace δ hδ` have distance at least `1`, so
`universalHyperbolicGraphSpace δ hδ` carries the discrete metric topology. -/
theorem discreteTopology_universalHyperbolicGraphSpace {δ : ℝ} (hδ : 0 ≤ δ) :
    DiscreteTopology (universalHyperbolicGraphSpace δ hδ) :=
  (isGraphMetric_universalHyperbolicGraphSpace hδ).2.discreteTopology

/-- **Existence of universal and $\le_\delta$-homogeneous $\delta$-hyperbolic graphs**: for
every $\delta \ge 0$,
$\Gamma_\delta := \mathrm{universalHyperbolicGraph}\ \delta\ h_\delta$ is a countable, discrete,
connected, $\delta$-hyperbolic simple graph universal for finite nonempty connected
$\delta$-hyperbolic simple graphs and homogeneous for graph isomorphisms between finite
$\delta$-closed induced subgraphs. -/
theorem exists_universal_homogeneous_deltaHyperbolic_graph (δ : ℝ) (hδ : 0 ≤ δ) :
    let L := universalHyperbolicGraphSpace δ hδ
    let Γ := universalHyperbolicGraph δ hδ
    ∃ hΓ : Γ.Connected,
      Countable L ∧ DiscreteTopology L ∧ graphMetricSpace Γ hΓ = L.metricSpace ∧
      (∀ u v : L, (Γ.dist u v : ℝ) = dist u v) ∧ IsDeltaHyperbolic L δ ∧
      (∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V) (hG : G.Connected),
        @IsDeltaHyperbolic V (graphMetricSpace G hG).toPseudoMetricSpace δ →
        ∃ f : G ↪g Γ, (∀ u v : V, Γ.dist (f u) (f v) = G.dist u v) ∧
          IsDeltaClosed δ (Set.range f)) ∧
      (∀ (S T : Set L), S.Finite → IsDeltaClosed δ S → T.Finite → IsDeltaClosed δ T →
        ∀ ψ : Γ.induce S ≃g Γ.induce T,
        ∃ (φ : Γ ≃g Γ) (Φ : L ≃ᵢ L), (∀ x : L, φ x = Φ x) ∧ ∀ s : S, φ s.1 = (ψ s).1) := by
  classical
  let L := universalHyperbolicGraphSpace δ hδ; let Γ := universalHyperbolicGraph δ hδ
  have hL := isMarkedFraisseLimit_universalHyperbolicGraphSpace δ hδ
  obtain ⟨hneL, hgraphL⟩ := isGraphMetric_universalHyperbolicGraphSpace hδ
  obtain ⟨hΓ, hdistΓ⟩ := isGraphMetric_nonempty_iff.mp ⟨hneL, hgraphL⟩
  have hhypL : IsDeltaHyperbolic L δ := by
    rw [isDeltaHyperbolic_iff_four_point]; refine ⟨hδ, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
    obtain ⟨chain, hchain_mem, hchain_mono, hchain_univ, -⟩ := hL.cofinal
    obtain ⟨n, hn⟩ := exists_mem_chain_of_finite hchain_mono hchain_univ
      (Set.toFinite ({x₁, x₂, x₃, x₄} : Set L))
    obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age (chain n) (hchain_mem n)
    let p₁ : L.restrict (chain n) (hchain_mem n) := ⟨x₁, hn (by simp)⟩
    let p₂ : L.restrict (chain n) (hchain_mem n) := ⟨x₂, hn (by simp)⟩
    let p₃ : L.restrict (chain n) (hchain_mem n) := ⟨x₃, hn (by simp)⟩
    let p₄ : L.restrict (chain n) (hchain_mem n) := ⟨x₄, hn (by simp)⟩
    have hfp := hA.2.2.1.four_point (φ p₁) (φ p₂) (φ p₃) (φ p₄)
    rw [φ.dist_eq p₁ p₃, φ.dist_eq p₂ p₄, φ.dist_eq p₁ p₂, φ.dist_eq p₃ p₄,
      φ.dist_eq p₁ p₄, φ.dist_eq p₂ p₃] at hfp; exact hfp
  refine ⟨hΓ, hL.countable_of_finite fun _ hA ↦ hA.1, hgraphL.discreteTopology,
    MetricSpace.ext (Dist.ext (funext₂ hdistΓ)), hdistΓ, hhypL, ?_, ?_⟩
  · intro V hfinV hneV G hG hGhyp
    have _ : Fintype V := Fintype.ofFinite V; let eV := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
    let giso : G ≃g G' := ⟨eV, by simp [G']⟩; have hG' : G'.Connected := giso.connected_iff.mp hG
    have _ : Nonempty (Fin (Fintype.card V)) := hG'.nonempty
    let _ : MetricSpace V := graphMetricSpace G hG
    let _ : MetricSpace (Fin (Fintype.card V)) := graphMetricSpace G' hG'
    have hiso_metric : Fin (Fintype.card V) ≃ᵢ V :=
      { toEquiv := eV.symm, isometry_toFun := Isometry.of_dist_eq fun i j ↦ by
          dsimp; exact congrArg Nat.cast (by simpa [giso] using giso.symm.dist_eq i j) }
    obtain ⟨emb⟩ := hL.universal (mkFiniteGraphSpace G' hG' δ)
      ⟨inferInstanceAs (Finite (Fin (Fintype.card V))), ‹_›,
        hiso_metric.isometry.isDeltaHyperbolic hGhyp, isGraphMetric_graphMetricSpace G' hG', rfl⟩
    let f : G ↪g Γ :=
      { toFun := fun v ↦ emb (eV v), inj' := fun _ _ h ↦ eV.injective (emb.injective h)
        map_rel_iff' := fun {u v} ↦ by
          change dist (emb (eV u)) (emb (eV v)) = 1 ↔ G.Adj u v
          rw [emb.dist_eq (eV u) (eV v)]; change (G'.dist (eV u) (eV v) : ℝ) = 1 ↔ G.Adj u v
          have h1 : (G'.dist (eV u) (eV v) : ℝ) = 1 ↔ G'.Adj (eV u) (eV v) := by
            exact_mod_cast SimpleGraph.dist_eq_one_iff_adj
          rw [h1]; exact giso.map_rel_iff }
    refine ⟨f, fun u v ↦ ?_, ?_⟩
    · have hdeq : dist (f u) (f v) = (G'.dist (eV u) (eV v) : ℝ) := emb.dist_eq (eV u) (eV v)
      have hd1 : (Γ.dist (f u) (f v) : ℝ) = (G'.dist (eV u) (eV v) : ℝ) :=
        (hdistΓ (f u) (f v)).trans hdeq
      exact (by exact_mod_cast hd1 : Γ.dist (f u) (f v) = G'.dist (eV u) (eV v)).trans
        (giso.dist_eq u v)
    · have hrange : Set.range f = Set.range emb := by
        ext z; refine ⟨by rintro ⟨u, rfl⟩; exact ⟨eV u, rfl⟩, fun ⟨i, hi⟩ ↦ ?_⟩
        let i' : Fin (Fintype.card V) := i; refine ⟨eV.symm i', ?_⟩
        rw [← hi]; exact congrArg emb (eV.apply_symm_apply i')
      rw [hrange]; exact ((mem_universalHyperbolicGraphSpace_distinguished_iff hδ).mp
        emb.range_mem_distinguished).2
  · intro S T hS_fin hS_dc hT_fin hT_dc ψ
    have hS_mem := (mem_universalHyperbolicGraphSpace_distinguished_iff hδ).mpr ⟨hS_fin, hS_dc⟩
    have hT_mem := (mem_universalHyperbolicGraphSpace_distinguished_iff hδ).mpr ⟨hT_fin, hT_dc⟩
    obtain ⟨-, hdistS⟩ := induce_connected_and_dist_eq_of_isMetricConvex hgraphL
      hS_dc.nonempty hS_dc.isMetricConvex
    obtain ⟨-, hdistT⟩ := induce_connected_and_dist_eq_of_isMetricConvex hgraphL
      hT_dc.nonempty hT_dc.isMetricConvex
    let eψ : (L.restrict S hS_mem) ≃ᵢ (L.restrict T hT_mem) :=
      { toEquiv := ψ.toEquiv, isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
          change dist (ψ u).1 (ψ v).1 = dist u.1 v.1
          have h1 := hdistT (ψ u) (ψ v); have h2 := hdistS u v; have h3 := ψ.dist_eq u v
          have h4 := hdistΓ (ψ u).1 (ψ v).1; have h5 := hdistΓ u.1 v.1
          change ((unitGraph L).induce T).dist (ψ u) (ψ v) =
            (unitGraph L).dist (ψ u).1 (ψ v).1 at h1
          change ((unitGraph L).induce S).dist u v = (unitGraph L).dist u.1 v.1 at h2
          change ((unitGraph L).induce T).dist (ψ u) (ψ v) =
            ((unitGraph L).induce S).dist u v at h3
          rw [← h4, ← h5, ← h1, ← h2, h3] }
    have hrestr : ∀ (R : Set L) (hR : R ∈ L.distinguished), R.Finite → IsDeltaClosed δ R →
        (L.restrict R hR).distinguished = {U : Set (L.restrict R hR) | IsDeltaClosed δ U} :=
      fun R hR hR_fin hR_dc ↦ by
        have hiff : ∀ U : Set R,
            U ∈ (L.restrict R hR).distinguished ↔ IsDeltaClosed δ U := fun U ↦ by
          rw [MarkedMetricSpace.mem_restrict_distinguished_iff L hR,
            mem_universalHyperbolicGraphSpace_distinguished_iff hδ]
          have hsub := Subtype.coe_image_subset R U
          have hpre : ((↑) : R → L) ⁻¹' (((↑) : R → L) '' U) = U :=
            Set.preimage_image_eq U Subtype.val_injective
          refine ⟨fun ⟨_, himg⟩ ↦ hpre ▸ himg.of_subset hsub, fun hU ↦ ⟨hR_fin.subset hsub, ?_⟩⟩
          exact (show IsDeltaClosed δ (((↑) : R → L) ⁻¹' (((↑) : R → L) '' U)) from
            hpre.symm ▸ hU).trans hsub hR_dc
        ext U; exact hiff U
    let φ₀ := deltaClosedIso (hrestr S hS_mem hS_fin hS_dc) (hrestr T hT_mem hT_fin hT_dc) eψ
    obtain ⟨Φ, hΦ⟩ := hL.homogeneous S T hS_mem hT_mem φ₀
    exact ⟨⟨Φ.toIsometryEquiv.toEquiv, fun {u v} ↦ by
      change dist (Φ u) (Φ v) = 1 ↔ dist u v = 1; rw [Φ.dist_eq]⟩,
      Φ.toIsometryEquiv, fun _ ↦ rfl, hΦ⟩

end FiniteHyperbolicGraphs

/-! ### Non-Gated Complement of a Vertex in an $n$-Cycle -/

section CycleExample

/-- The cycle graph on `ZMod n`, joining `i` and `j` iff `i ≠ j` and `i - j = 1` or `j - i = 1`. -/
@[expose] def cycleGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj i j := i ≠ j ∧ (i - j = 1 ∨ j - i = 1)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma cycleGraph_adj_iff {n : ℕ} {i j : ZMod n} :
    (cycleGraph n).Adj i j ↔ i ≠ j ∧ (i - j = 1 ∨ j - i = 1) := Iff.rfl

/-- For every `n : ℕ`, `cycleGraph n` is connected. -/
theorem cycleGraph_connected (n : ℕ) : (cycleGraph n).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ x : ZMod n, (cycleGraph n).Reachable 0 x from (h0 u).symm.trans (h0 v)
  match n with
  | 0 =>
    intro x; refine Int.induction_on x (SimpleGraph.Reachable.refl 0) ?_ ?_
    · intro k hk; refine hk.trans (SimpleGraph.Adj.reachable ?_)
      change (k : ℤ) ≠ (k : ℤ) + 1 ∧ ((k : ℤ) - ((k : ℤ) + 1) = 1 ∨ ((k : ℤ) + 1) - (k : ℤ) = 1)
      exact ⟨by omega, Or.inr (by omega)⟩
    · intro k hk; refine hk.trans (SimpleGraph.Adj.reachable ?_)
      change -(k : ℤ) ≠ -(k : ℤ) - 1 ∧
        (-(k : ℤ) - (-(k : ℤ) - 1) = 1 ∨ (-(k : ℤ) - 1) - -(k : ℤ) = 1)
      exact ⟨by omega, Or.inl (by omega)⟩
  | 1 => intro x; let _ : Unique (ZMod 1) := ZMod.instUnique; rw [Subsingleton.elim x 0]
  | m + 2 =>
    have hstep : ∀ k : ℕ, (cycleGraph (m + 2)).Reachable 0 (k : ZMod (m + 2)) := fun k ↦ by
      induction k with
      | zero => exact SimpleGraph.Reachable.refl 0
      | succ k ih =>
        have hne : ((k + 1 : ℕ) : ZMod (m + 2)) ≠ (k : ZMod (m + 2)) := fun h ↦ by
          have h1 : (1 : ZMod (m + 2)) = 0 := by
            simpa [Nat.cast_add] using congrArg (· - (k : ZMod (m + 2))) h
          have hv := congrArg (Fin.val : Fin (m + 2) → ℕ) h1
          change 1 % (m + 2) = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        exact ih.trans (SimpleGraph.Adj.reachable ⟨hne.symm, Or.inr (by push_cast; ring)⟩)
    intro x; have hx : ((x.val : ℕ) : ZMod (m + 2)) = x := by apply Fin.ext; simp
    exact hx ▸ hstep x.val

/-- **Cycle gate counterexample**: for `n ≥ 3`, `{i : ZMod n | i ≠ 0}` is not
gated in the graph metric of `cycleGraph n`. -/
theorem not_isGated_compl_zero_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ @IsGated (ZMod n)
      (graphMetricSpace (cycleGraph n) (cycleGraph_connected n)).toPseudoMetricSpace
      {i : ZMod n | i ≠ 0} := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  let _ : MetricSpace (ZMod (m + 3)) :=
    graphMetricSpace (cycleGraph (m + 3)) (cycleGraph_connected (m + 3))
  have h10 : (1 : ZMod (m + 3)) ≠ 0 := fun h ↦ by
    have hv := congrArg (Fin.val : Fin (m + 3) → ℕ) h
    change 1 % (m + 3) = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hm10 : (-1 : ZMod (m + 3)) ≠ 0 := fun h ↦ h10 (neg_eq_zero.mp h)
  have h1m1 : (1 : ZMod (m + 3)) ≠ -1 := fun h ↦ by
    have h2 : (2 : ZMod (m + 3)) = 0 := by
      simpa [one_add_one_eq_two] using congrArg (· + (1 : ZMod (m + 3))) h
    have hv := congrArg (Fin.val : Fin (m + 3) → ℕ) h2
    change 2 % (m + 3) = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  intro hgated; obtain ⟨g, hg⟩ := hgated.2 (0 : ZMod (m + 3))
  have hgm := isGraphMetric_graphMetricSpace (cycleGraph (m + 3)) (cycleGraph_connected (m + 3))
  have hd0g := hgm.one_le_dist_of_ne (Ne.symm hg.mem)
  have hd01 : dist (0 : ZMod (m + 3)) 1 = 1 := by
    rw [graphMetricSpace_dist]; exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr
      (⟨h10.symm, Or.inr (by ring)⟩ : (cycleGraph (m + 3)).Adj 0 1))
  have hd0m1 : dist (0 : ZMod (m + 3)) (-1) = 1 := by
    rw [graphMetricSpace_dist]; exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr
      (⟨hm10.symm, Or.inl (by ring)⟩ : (cycleGraph (m + 3)).Adj 0 (-1)))
  have hg1 : g = 1 := by
    by_contra hne; linarith [hg.dist_lt_of_ne (a := (1 : ZMod (m + 3))) h10 (Ne.symm hne)]
  have hgm1 : g = -1 := by
    by_contra hne; linarith [hg.dist_lt_of_ne (a := (-1 : ZMod (m + 3))) hm10 (Ne.symm hne)]
  exact h1m1 (hg1.symm.trans hgm1)

/-- Sharpness at `n = 2`: in `cycleGraph 2`, `{i : ZMod 2 | i ≠ 0} = {1}` is gated. -/
theorem isGated_compl_zero_cycleGraph_two :
    @IsGated (ZMod 2) (graphMetricSpace (cycleGraph 2) (cycleGraph_connected 2)).toPseudoMetricSpace
      {i : ZMod 2 | i ≠ 0} := by
  let _ : MetricSpace (ZMod 2) := graphMetricSpace (cycleGraph 2) (cycleGraph_connected 2)
  have heq : {i : ZMod 2 | i ≠ 0} = ({1} : Set (ZMod 2)) := by
    ext ⟨i, hi⟩; have hi2 : i < 2 := hi; constructor
    · intro hx; have hv0 : i ≠ 0 := fun h ↦ hx (Fin.ext h)
      exact Fin.ext (show i = (1 : Fin 2).val from by change i = 1; omega)
    · rintro h1 h0; exact absurd (congrArg (Fin.val : Fin 2 → ℕ) (h1.symm.trans h0)) (by decide)
  rw [heq]; exact isGated_singleton 1

end CycleExample

end Papers.arxiv_2502_14813
