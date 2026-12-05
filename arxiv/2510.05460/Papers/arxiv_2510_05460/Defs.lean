module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Metric Distortion for Matching with Preferences: Core Definitions

Core mathematical definitions from Section 2 (Preliminaries) of *Fair metric distortion for
matching with preferences* (`arXiv:2510.05460`) by Jabari Hastings and Prasanna Ramakrishnan.

## Main definitions

* `Papers.arxiv_2510_05460.agentDist`: distance between an agent and an item in a shared
  pseudometric space `PseudoMetricSpace (Fin n ⊕ Fin n)`.
* `Papers.arxiv_2510_05460.IsConsistent`: consistency of a pseudometric with an ordinal
  matching problem instance `σ : Cslib.GameTheory.RandomAssignment.Profile n`.
* `Papers.arxiv_2510_05460.topItems`: an agent's favorite `t` items under `σ`.
* `Papers.arxiv_2510_05460.topKCostOfVec`, `topKCost`, `restrictedTopKCost`, `normCost`:
  top-`k` and norm-based matching costs.
* `Papers.arxiv_2510_05460.optTopKCost`, `optNormCost`: optimal matching costs over all
  perfect matchings `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2510_05460.topKDistortion`, `normDistortion`, `worstCaseTopKDistortion`,
  `worstCaseNormDistortion`, `fairnessRatio`, `worstCaseFairnessRatio`: distortion and
  fairness ratios valued in `ℝ≥0∞` so zero-cost denominators and unbounded suprema are
  handled faithfully without real-division or `sSup` totalization artifacts.
* `Papers.arxiv_2510_05460.IsMonotoneSymmetric`: monotone symmetric seminorms on `Fin n → ℝ`.
-/

public section

namespace Papers.arxiv_2510_05460

open Finset
open scoped ENNReal

/-- An ordinal matching problem instance for `n` agents and `n` items, reusing
`Cslib.GameTheory.RandomAssignment.Profile`. Agent `a`'s `r`-th favorite item is `σ a r`,
and `(σ a).symm b` is the rank of item `b` in agent `a`'s preference list (`0` is favorite). -/
abbrev Profile (n : ℕ) : Type := Cslib.GameTheory.RandomAssignment.Profile n

/-- Distance between agent `a` (`Sum.inl a`) and item `b` (`Sum.inr b`) in a pseudometric
space on `Fin n ⊕ Fin n`. -/
def agentDist {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a b : Fin n) : ℝ :=
  @dist (Fin n ⊕ Fin n) d.toDist (Sum.inl a) (Sum.inr b)

/-- Evaluation of `agentDist` as `@dist`. -/
theorem agentDist_eq_dist {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a b : Fin n) :
    agentDist d a b = @dist (Fin n ⊕ Fin n) d.toDist (Sum.inl a) (Sum.inr b) := by
  rfl

/-- Distance in an induced pseudometric `PseudoMetricSpace.induced f inferInstance`. -/
theorem agentDist_induced {n : ℕ} {β : Type*} [PseudoMetricSpace β]
    (f : Fin n ⊕ Fin n → β) (a b : Fin n) :
    agentDist (PseudoMetricSpace.induced f inferInstance) a b =
      dist (f (Sum.inl a)) (f (Sum.inr b)) := by
  rfl

/-- Nonnegativity of agent-item distances. -/
theorem agentDist_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a b : Fin n) :
    0 ≤ agentDist d a b :=
  @dist_nonneg (Fin n ⊕ Fin n) d (Sum.inl a) (Sum.inr b)

/-- Distance between two agents in a pseudometric space on `Fin n ⊕ Fin n`. -/
def agentAgentDist {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a₁ a₂ : Fin n) : ℝ :=
  @dist (Fin n ⊕ Fin n) d.toDist (Sum.inl a₁) (Sum.inl a₂)

/-- Distance between two items in a pseudometric space on `Fin n ⊕ Fin n`. -/
def itemItemDist {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (b₁ b₂ : Fin n) : ℝ :=
  @dist (Fin n ⊕ Fin n) d.toDist (Sum.inr b₁) (Sum.inr b₂)

/-- Self-distance between agents is `0`. -/
theorem agentAgentDist_self {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a : Fin n) :
    agentAgentDist d a a = 0 :=
  @dist_self (Fin n ⊕ Fin n) d (Sum.inl a)

/-- Symmetry of agent-agent distance. -/
theorem agentAgentDist_comm {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a₁ a₂ : Fin n) :
    agentAgentDist d a₁ a₂ = agentAgentDist d a₂ a₁ :=
  @dist_comm (Fin n ⊕ Fin n) d (Sum.inl a₁) (Sum.inl a₂)

/-- Triangle inequality for three agents. -/
theorem agentAgentDist_triangle {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (a₁ a₂ a₃ : Fin n) :
    agentAgentDist d a₁ a₃ ≤ agentAgentDist d a₁ a₂ + agentAgentDist d a₂ a₃ :=
  @dist_triangle (Fin n ⊕ Fin n) d (Sum.inl a₁) (Sum.inl a₂) (Sum.inl a₃)

/-- Triangle inequality `d(a₁, b) ≤ d(a₁, a₂) + d(a₂, b)`. -/
theorem agentDist_le_agentAgent_add {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (a₁ a₂ b : Fin n) :
    agentDist d a₁ b ≤ agentAgentDist d a₁ a₂ + agentDist d a₂ b :=
  @dist_triangle (Fin n ⊕ Fin n) d (Sum.inl a₁) (Sum.inl a₂) (Sum.inr b)

/-- Triangle inequality `d(a₁, a₂) ≤ d(a₁, b) + d(a₂, b)`. -/
theorem agentAgentDist_le_add_item {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (a₁ b a₂ : Fin n) :
    agentAgentDist d a₁ a₂ ≤ agentDist d a₁ b + agentDist d a₂ b := by
  have h1 := @dist_triangle (Fin n ⊕ Fin n) d (Sum.inl a₁) (Sum.inr b) (Sum.inl a₂)
  have h2 := @dist_comm (Fin n ⊕ Fin n) d (Sum.inr b) (Sum.inl a₂)
  unfold agentAgentDist agentDist
  linarith

/-- Symmetry of item-item distance. -/
theorem itemItemDist_comm {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (b₁ b₂ : Fin n) :
    itemItemDist d b₁ b₂ = itemItemDist d b₂ b₁ :=
  @dist_comm (Fin n ⊕ Fin n) d (Sum.inr b₁) (Sum.inr b₂)

/-- Triangle inequality for three items. -/
theorem itemItemDist_triangle {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (b₁ b₂ b₃ : Fin n) :
    itemItemDist d b₁ b₃ ≤ itemItemDist d b₁ b₂ + itemItemDist d b₂ b₃ :=
  @dist_triangle (Fin n ⊕ Fin n) d (Sum.inr b₁) (Sum.inr b₂) (Sum.inr b₃)

/-- Triangle inequality `d(b₁, b₂) ≤ d(a, b₁) + d(a, b₂)`. -/
theorem itemItemDist_le_add_agent {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (b₁ a b₂ : Fin n) :
    itemItemDist d b₁ b₂ ≤ agentDist d a b₁ + agentDist d a b₂ := by
  have h1 := @dist_triangle (Fin n ⊕ Fin n) d (Sum.inr b₁) (Sum.inl a) (Sum.inr b₂)
  have h2 := @dist_comm (Fin n ⊕ Fin n) d (Sum.inr b₁) (Sum.inl a)
  unfold itemItemDist agentDist
  linarith

/-- Triangle inequality `d(a, b₂) ≤ d(a, b₁) + d(b₁, b₂)`. -/
theorem agentDist_le_add_itemItem {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (a b₁ b₂ : Fin n) :
    agentDist d a b₂ ≤ agentDist d a b₁ + itemItemDist d b₁ b₂ :=
  @dist_triangle (Fin n ⊕ Fin n) d (Sum.inl a) (Sum.inr b₁) (Sum.inr b₂)

/-- A pseudometric on `Fin n ⊕ Fin n` induced by real-line positions `pos : Fin n ⊕ Fin n → ℝ`. -/
@[instance_reducible]
def linePseudoMetric {n : ℕ} (pos : Fin n ⊕ Fin n → ℝ) :
    PseudoMetricSpace (Fin n ⊕ Fin n) :=
  PseudoMetricSpace.induced pos inferInstance

/-- Distance in `linePseudoMetric pos` is the absolute difference of coordinates. -/
@[simp]
theorem agentDist_linePseudoMetric {n : ℕ} (pos : Fin n ⊕ Fin n → ℝ) (a b : Fin n) :
    agentDist (linePseudoMetric pos) a b = |pos (Sum.inl a) - pos (Sum.inr b)| := by
  change |pos (Sum.inl a) - pos (Sum.inr b)| = _
  rfl

/-- Construct a `PseudoMetricSpace` directly from a symmetric nonnegative distance function
satisfying `dist_self` and `dist_triangle`. -/
@[instance_reducible]
def mkPseudoMetricSpace {α : Type*} (distFn : α → α → ℝ)
    (hself : ∀ x, distFn x x = 0)
    (hcomm : ∀ x y, distFn x y = distFn y x)
    (htri : ∀ x y z, distFn x z ≤ distFn x y + distFn y z) :
    PseudoMetricSpace α :=
  { dist := distFn
    dist_self := hself
    dist_comm := hcomm
    dist_triangle := htri }

/-- Distance in `mkPseudoMetricSpace` equals the given distance function. -/
@[simp]
theorem agentDist_mkPseudoMetricSpace {n : ℕ}
    (distFn : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ)
    (hself : ∀ x, distFn x x = 0)
    (hcomm : ∀ x y, distFn x y = distFn y x)
    (htri : ∀ x y z, distFn x z ≤ distFn x y + distFn y z)
    (a b : Fin n) :
    agentDist (mkPseudoMetricSpace distFn hself hcomm htri) a b =
      distFn (Sum.inl a) (Sum.inr b) := by
  rfl

/-- A pseudometric `d` on `Fin n ⊕ Fin n` is *consistent* with an ordinal matching instance
`σ` if whenever agent `a` prefers item `b` over item `c` (`(σ a).symm b < (σ a).symm c`),
we have `d(a, b) ≤ d(a, c)`. -/
def IsConsistent {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (σ : Profile n) : Prop :=
  ∀ (a b c : Fin n), (σ a).symm b < (σ a).symm c → agentDist d a b ≤ agentDist d a c

/-- Characterization of `IsConsistent`. -/
theorem isConsistent_iff {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (σ : Profile n) :
    IsConsistent d σ ↔
      ∀ (a b c : Fin n), (σ a).symm b < (σ a).symm c → agentDist d a b ≤ agentDist d a c := by
  rfl

/-- Consistency holds iff each agent's distance list along her preference ranking is monotone. -/
theorem isConsistent_iff_monotone {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (σ : Profile n) :
    IsConsistent d σ ↔ ∀ a : Fin n, Monotone (fun r : Fin n ↦ agentDist d a (σ a r)) := by
  constructor
  · intro h a r₁ r₂ hr
    rcases hr.eq_or_lt with rfl | hlt
    · exact le_rfl
    · apply h a (σ a r₁) (σ a r₂)
      simpa using hlt
  · intro h a b c hlt
    have := h a hlt.le
    simpa using this

/-- Under a consistent pseudometric, weakly preferred items have weakly smaller distance. -/
theorem IsConsistent.le_of_rank_le {n : ℕ} {d : PseudoMetricSpace (Fin n ⊕ Fin n)}
    {σ : Profile n} (hd : IsConsistent d σ) {a b c : Fin n}
    (h : (σ a).symm b ≤ (σ a).symm c) :
    agentDist d a b ≤ agentDist d a c := by
  rcases h.eq_or_lt with heq | hlt
  · have hbc : b = c := (σ a).symm.injective heq
    rw [hbc]
  · exact hd a b c hlt

/-- The discrete unit metric (distance `1` between distinct points) on `Fin n ⊕ Fin n`. -/
@[instance_reducible]
def discreteUnitMetric (n : ℕ) : PseudoMetricSpace (Fin n ⊕ Fin n) :=
  mkPseudoMetricSpace
    (fun x y ↦ if x = y then 0 else 1)
    (fun x ↦ by simp)
    (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxz : x = z
      · subst hxz; simp; split_ifs <;> linarith
      · by_cases hxy : x = y
        · subst hxy; simp [hxz]
        · by_cases hyz : y = z
          · subst hyz; simp [hxy]
          · simp [hxz, hxy, hyz])

/-- In `discreteUnitMetric n`, every agent-item distance is `1`. -/
@[simp]
theorem agentDist_discreteUnitMetric {n : ℕ} (a b : Fin n) :
    agentDist (discreteUnitMetric n) a b = 1 := by
  change (if (Sum.inl a : Fin n ⊕ Fin n) = Sum.inr b then (0 : ℝ) else 1) = 1
  simp

/-- The discrete unit metric is consistent with every ordinal preference profile `σ`. -/
theorem isConsistent_discreteUnitMetric {n : ℕ} (σ : Profile n) :
    IsConsistent (discreteUnitMetric n) σ := by
  intro a b c _
  simp

/-- Agent `a`'s favorite `t` items under preference profile `σ`: the items of rank `< t`. -/
def topItems {n : ℕ} (σ : Profile n) (a : Fin n) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun b : Fin n ↦ ((σ a).symm b : ℕ) < t)

/-- Membership characterization for `topItems`. -/
theorem mem_topItems_iff {n : ℕ} {σ : Profile n} {a b : Fin n} {t : ℕ} :
    b ∈ topItems σ a t ↔ ((σ a).symm b : ℕ) < t := by
  simp [topItems]

/-- Monotonicity of `topItems` in the threshold `t`. -/
theorem topItems_mono {n : ℕ} (σ : Profile n) (a : Fin n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    topItems σ a t₁ ⊆ topItems σ a t₂ := by
  intro b hb
  rw [mem_topItems_iff] at hb ⊢
  exact lt_of_lt_of_le hb h

private theorem card_filter_fin_lt (n t : ℕ) :
    (Finset.univ.filter (fun r : Fin n ↦ r.val < t)).card = min t n := by
  have hcard : (Finset.univ.filter (fun r : Fin n ↦ r.val < t)).card =
      (Finset.range (min t n)).card := by
    refine Finset.card_nbij (fun r : Fin n ↦ r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, lt_min_iff] at hr ⊢
      exact ⟨hr, r.isLt⟩
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range, lt_min_iff] at hm
      exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
  rw [hcard, Finset.card_range]

/-- Cardinality of `topItems σ a t` equals `min t n`. -/
theorem card_topItems {n : ℕ} (σ : Profile n) (a : Fin n) (t : ℕ) :
    (topItems σ a t).card = min t n := by
  have hbij : (topItems σ a t).card =
      (Finset.univ.filter (fun r : Fin n ↦ r.val < t)).card := by
    refine Finset.card_nbij' (fun b ↦ (σ a).symm b) (fun r ↦ σ a r) ?_ ?_ ?_ ?_
    · intro b hb
      simpa [topItems] using hb
    · intro r hr
      simpa [topItems] using hr
    · intro b _
      simp
    · intro r _
      simp
  rw [hbij, card_filter_fin_lt]

/-- When `t ≤ n`, agent `a` has exactly `t` favorite items. -/
theorem card_topItems_of_le {n : ℕ} (σ : Profile n) (a : Fin n) {t : ℕ} (ht : t ≤ n) :
    (topItems σ a t).card = t := by
  rw [card_topItems, min_eq_left ht]

/-- When `n ≤ t`, `topItems σ a t` is all of `Finset.univ`. -/
theorem topItems_eq_univ_of_le {n : ℕ} (σ : Profile n) (a : Fin n) {t : ℕ} (ht : n ≤ t) :
    topItems σ a t = Finset.univ := by
  ext b
  simp only [mem_topItems_iff, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le ((σ a).symm b).isLt ht

/-- Pigeonhole bound for top items: if at least `t` distinct items lie within distance `B` of
agent `a` in a consistent metric `d`, then every item in `topItems σ a t` has distance `≤ B`
from `a`. -/
theorem agentDist_le_of_mem_topItems {n : ℕ} {d : PseudoMetricSpace (Fin n ⊕ Fin n)}
    {σ : Profile n} (hd : IsConsistent d σ) {a b : Fin n} {t : ℕ}
    {S : Finset (Fin n)} {B : ℝ}
    (hb : b ∈ topItems σ a t) (hcard : t ≤ S.card)
    (hS : ∀ x ∈ S, agentDist d a x ≤ B) :
    agentDist d a b ≤ B := by
  classical
  have hlt : ((σ a).symm b : ℕ) < t := mem_topItems_iff.mp hb
  have hex : ∃ x ∈ S, (σ a).symm b ≤ (σ a).symm x := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ topItems σ a ((σ a).symm b : ℕ) := by
      intro x hx
      rw [mem_topItems_iff]
      exact hno x hx
    have hle := Finset.card_le_card hsub
    rw [card_topItems] at hle
    have hmin : min ((σ a).symm b : ℕ) n ≤ ((σ a).symm b : ℕ) := min_le_left _ _
    omega
  rcases hex with ⟨x, hxS, hrank⟩
  exact (hd.le_of_rank_le hrank).trans (hS x hxS)

/-! ### Matching cost vectors, norm costs, and top-`k` costs -/

/-- The cost vector `(d(a_1, M(a_1)), ..., d(a_n, M(a_n)))` of a perfect matching `M`. -/
def costVec {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) :
    Fin n → ℝ :=
  fun a ↦ agentDist d a (M a)

/-- Coordinatewise value of `costVec`. -/
theorem costVec_apply {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) (a : Fin n) :
    costVec d M a = agentDist d a (M a) := by
  rfl

/-- Coordinatewise nonnegativity of `costVec`. -/
theorem costVec_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) (a : Fin n) :
    0 ≤ costVec d M a :=
  agentDist_nonneg d a (M a)

/-- The restricted cost vector of `M|_S`: equals `d(a, M(a))` for `a ∈ S` and `0` otherwise
(corresponding to `M|_S(a) = a` for `a ∉ S`). -/
def restrictedCostVec {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Fin n → ℝ :=
  fun a ↦ if a ∈ S then agentDist d a (M a) else 0

/-- Coordinatewise nonnegativity of `restrictedCostVec`. -/
theorem restrictedCostVec_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    0 ≤ restrictedCostVec d M S a := by
  unfold restrictedCostVec
  split_ifs
  · exact agentDist_nonneg d a (M a)
  · exact le_rfl

/-- Norm cost `cost_f(M, d) = f(d(a_1, M(a_1)), ..., d(a_n, M(a_n)))`. -/
def normCost {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) : ℝ :=
  f (costVec d M)

/-- Evaluation of `normCost` in terms of `costVec`. -/
theorem normCost_eq {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) :
    normCost f d M = f (costVec d M) := by
  rfl

/-- Nonnegativity of `normCost`. -/
theorem normCost_nonneg {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) :
    0 ≤ normCost f d M :=
  apply_nonneg f (costVec d M)

private theorem powersetCard_min_nonempty (n k : ℕ) :
    (Finset.powersetCard (min k n) (Finset.univ : Finset (Fin n))).Nonempty := by
  rw [Finset.powersetCard_nonempty]
  simp

/-- The top-`k` cost of a vector `v : Fin n → ℝ`: the maximum sum of `min k n` entries of `v`.
When `k ≤ n`, this is `max_{|S| = k} ∑_{i ∈ S} v i`. -/
def topKCostOfVec {n : ℕ} (k : ℕ) (v : Fin n → ℝ) : ℝ :=
  (Finset.powersetCard (min k n) (Finset.univ : Finset (Fin n))).sup'
    (powersetCard_min_nonempty n k)
    (fun S ↦ ∑ i ∈ S, v i)

/-- Every subset of size `min k n` has sum at most `topKCostOfVec k v`. -/
theorem sum_le_topKCostOfVec {n : ℕ} {k : ℕ} {v : Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.card = min k n) :
    ∑ i ∈ S, v i ≤ topKCostOfVec k v := by
  refine Finset.le_sup' (f := fun T : Finset (Fin n) ↦ ∑ i ∈ T, v i) ?_
  simp [Finset.mem_powersetCard, hS]

/-- When `v` is nonnegative, any subset of size `≤ k` has sum at most `topKCostOfVec k v`. -/
theorem sum_le_topKCostOfVec_of_card_le {n : ℕ} {k : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) {S : Finset (Fin n)} (hS : S.card ≤ k) :
    ∑ i ∈ S, v i ≤ topKCostOfVec k v := by
  have hS_le_min : S.card ≤ min k n := le_min hS (by simpa using Finset.card_le_univ S)
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS_le_min (by simp)
  calc
    ∑ i ∈ S, v i ≤ ∑ i ∈ T, v i :=
      Finset.sum_le_sum_of_subset_of_nonneg hST (fun i _ _ ↦ hv i)
    _ ≤ topKCostOfVec k v := sum_le_topKCostOfVec hTcard

/-- `topKCostOfVec k v ≤ B` iff every subset of size `min k n` has sum `≤ B`. -/
theorem topKCostOfVec_le_iff {n : ℕ} {k : ℕ} {v : Fin n → ℝ} {B : ℝ} :
    topKCostOfVec k v ≤ B ↔ ∀ S : Finset (Fin n), S.card = min k n → ∑ i ∈ S, v i ≤ B := by
  simp [topKCostOfVec, Finset.sup'_le_iff, Finset.mem_powersetCard]

/-- There exists a subset of size `min k n` achieving `topKCostOfVec k v`. -/
theorem exists_card_eq_topKCostOfVec {n : ℕ} (k : ℕ) (v : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card = min k n ∧ ∑ i ∈ S, v i = topKCostOfVec k v := by
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup' (powersetCard_min_nonempty n k)
    (fun T : Finset (Fin n) ↦ ∑ i ∈ T, v i)
  rw [Finset.mem_powersetCard] at hSmem
  exact ⟨S, hSmem.2, hSeq.symm⟩

/-- Nonnegativity of `topKCostOfVec` for nonnegative vectors. -/
theorem topKCostOfVec_nonneg {n : ℕ} {k : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ topKCostOfVec k v := by
  obtain ⟨S, _, hSeq⟩ := exists_card_eq_topKCostOfVec k v
  rw [← hSeq]
  exact Finset.sum_nonneg (fun i _ ↦ hv i)

/-- Coordinatewise monotonicity of `topKCostOfVec`. -/
theorem topKCostOfVec_mono {n : ℕ} (k : ℕ) {u v : Fin n → ℝ} (huv : ∀ i, u i ≤ v i) :
    topKCostOfVec k u ≤ topKCostOfVec k v := by
  rw [topKCostOfVec_le_iff]
  intro S hS
  exact (Finset.sum_le_sum (fun i _ ↦ huv i)).trans (sum_le_topKCostOfVec hS)

/-- Positive homogeneity of `topKCostOfVec` for `c ≥ 0`. -/
theorem topKCostOfVec_smul {n : ℕ} (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (v : Fin n → ℝ) :
    topKCostOfVec k (c • v) = c * topKCostOfVec k v := by
  apply le_antisymm
  · rw [topKCostOfVec_le_iff]
    intro S hS
    calc
      ∑ i ∈ S, (c • v) i = c * ∑ i ∈ S, v i := by
        simp [Finset.mul_sum]
      _ ≤ c * topKCostOfVec k v :=
        mul_le_mul_of_nonneg_left (sum_le_topKCostOfVec hS) hc
  · obtain ⟨S, hS, hSeq⟩ := exists_card_eq_topKCostOfVec k v
    rw [← hSeq]
    calc
      c * ∑ i ∈ S, v i = ∑ i ∈ S, (c • v) i := by simp [Finset.mul_sum]
      _ ≤ topKCostOfVec k (c • v) := sum_le_topKCostOfVec hS

/-- Monotonicity of `topKCostOfVec` in `k` for nonnegative vectors. -/
theorem topKCostOfVec_mono_k {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    topKCostOfVec k₁ v ≤ topKCostOfVec k₂ v := by
  rw [topKCostOfVec_le_iff]
  intro S hS
  exact sum_le_topKCostOfVec_of_card_le hv (hS.le.trans ((min_le_left _ _).trans hk))

/-- For `n ≥ 1`, `topKCostOfVec 1 v` is the maximum entry of `v`. -/
theorem topKCostOfVec_one_eq_sup' {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) :
    topKCostOfVec 1 v =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) v := by
  apply le_antisymm
  · rw [topKCostOfVec_le_iff]
    intro S hS
    rw [min_eq_left hn, Finset.card_eq_one] at hS
    rcases hS with ⟨a, rfl⟩
    rw [Finset.sum_singleton]
    exact Finset.le_sup' v (Finset.mem_univ a)
  · rw [Finset.sup'_le_iff]
    intro a _
    have hcard : ({a} : Finset (Fin n)).card = min 1 n := by
      rw [Finset.card_singleton, min_eq_left hn]
    simpa using sum_le_topKCostOfVec (v := v) hcard

/-- Every entry `v a` is at most `topKCostOfVec 1 v` (when `1 ≤ n`). -/
theorem apply_le_topKCostOfVec_one {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (a : Fin n) :
    v a ≤ topKCostOfVec 1 v := by
  rw [topKCostOfVec_one_eq_sup' hn]
  exact Finset.le_sup' v (Finset.mem_univ a)

/-- `topKCostOfVec n v` is the sum of all entries of `v`. -/
theorem topKCostOfVec_self_eq_sum {n : ℕ} (v : Fin n → ℝ) :
    topKCostOfVec n v = ∑ i : Fin n, v i := by
  apply le_antisymm
  · rw [topKCostOfVec_le_iff]
    intro S hS
    rw [min_self] at hS
    have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    rw [hSu]
  · exact sum_le_topKCostOfVec (by simp)

/-- `topKCostOfVec k v ≤ k * topKCostOfVec 1 v` for `1 ≤ n`. -/
theorem topKCostOfVec_le_mul_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    topKCostOfVec k v ≤ (k : ℝ) * topKCostOfVec 1 v := by
  rw [topKCostOfVec_le_iff]
  intro S hS
  calc
    ∑ i ∈ S, v i ≤ ∑ _i ∈ S, topKCostOfVec 1 v :=
      Finset.sum_le_sum (fun i _ ↦ apply_le_topKCostOfVec_one hn v i)
    _ = (S.card : ℝ) * topKCostOfVec 1 v := by simp
    _ ≤ (k : ℝ) * topKCostOfVec 1 v := by
      rw [hS]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left k n))
        (topKCostOfVec_nonneg hv)

/-- `topKCostOfVec k v` equals the `k`-th prefix sum of the nonincreasing rearrangement
`v ∘ Tuple.sortDesc v`. -/
theorem topKCostOfVec_eq_prefixSum_sortDesc {n : ℕ} (k : ℕ) (v : Fin n → ℝ) :
    topKCostOfVec k v = TauCeti.prefixSum k (v ∘ Tuple.sortDesc v) := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc v
  have hanti : Antitone (v ∘ σ) := Tuple.antitone_sortDesc v
  have hpref : TauCeti.prefixSum k (v ∘ σ) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < min k n), v (σ r) := by
    rw [← TauCeti.prefixSum_min, TauCeti.prefixSum_def]
    rfl
  let T₀ : Finset (Fin n) := (Finset.univ.filter (fun r : Fin n ↦ r.val < min k n)).image σ
  have hT₀_card : T₀.card = min k n := by
    rw [Finset.card_image_of_injective _ σ.injective, card_filter_fin_lt,
      min_eq_left (min_le_right k n)]
  have hT₀_sum : ∑ i ∈ T₀, v i = TauCeti.prefixSum k (v ∘ σ) := by
    rw [hpref, Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)]
  apply le_antisymm
  · rw [topKCostOfVec_le_iff]
    intro S hS
    rw [← hT₀_sum]
    have hS_split : ∑ i ∈ S, v i = ∑ i ∈ S \ T₀, v i + ∑ i ∈ S ∩ T₀, v i := by
      have hsub : S ∩ T₀ ⊆ S := Finset.inter_subset_left
      have hsdiff : S \ (S ∩ T₀) = S \ T₀ := by ext x; simp
      rw [← hsdiff, Finset.sum_sdiff hsub]
    have hT₀_split : ∑ i ∈ T₀, v i = ∑ i ∈ T₀ \ S, v i + ∑ i ∈ T₀ ∩ S, v i := by
      have hsub : T₀ ∩ S ⊆ T₀ := Finset.inter_subset_left
      have hsdiff : T₀ \ (T₀ ∩ S) = T₀ \ S := by ext x; simp
      rw [← hsdiff, Finset.sum_sdiff hsub]
    rw [hS_split, hT₀_split, Finset.inter_comm T₀ S]
    have hcard_eq : (S \ T₀).card = (T₀ \ S).card := by
      have h1 := Finset.card_inter_add_card_sdiff S T₀
      have h2 := Finset.card_inter_add_card_sdiff T₀ S
      rw [Finset.inter_comm T₀ S] at h2
      omega
    rcases (S \ T₀).eq_empty_or_nonempty with hemp | hne
    · have hemp' : T₀ \ S = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_eq, hemp]; rfl)
      simp [hemp, hemp']
    · have hne' : (T₀ \ S).Nonempty := Finset.card_pos.mp (by rw [← hcard_eq]; exact hne.card_pos)
      have hbound : ∀ x ∈ S \ T₀, ∀ y ∈ T₀ \ S, v x ≤ v y := by
        intro x hx y hy
        simp only [Finset.mem_sdiff] at hx hy
        have hy_lt : (σ.symm y).val < min k n := by
          rcases Finset.mem_image.mp hy.1 with ⟨r, hr, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simpa using hr
        have hx_ge : min k n ≤ (σ.symm x).val := by
          by_contra hlt
          push Not at hlt
          apply hx.2
          refine Finset.mem_image.mpr ⟨σ.symm x, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hlt
        have hle : σ.symm y ≤ σ.symm x := Fin.le_def.mpr (le_trans hy_lt.le hx_ge)
        have := hanti hle
        simpa using this
      have hmax : ∀ x ∈ S \ T₀, v x ≤ (T₀ \ S).inf' hne' v := by
        intro x hx
        rw [Finset.le_inf'_iff]
        exact fun y hy ↦ hbound x hx y hy
      have h1 : ∑ x ∈ S \ T₀, v x ≤ ((S \ T₀).card : ℝ) * (T₀ \ S).inf' hne' v := by
        calc
          ∑ x ∈ S \ T₀, v x ≤ ∑ _x ∈ S \ T₀, (T₀ \ S).inf' hne' v :=
            Finset.sum_le_sum hmax
          _ = ((S \ T₀).card : ℝ) * (T₀ \ S).inf' hne' v := by simp
      have h2 : ((T₀ \ S).card : ℝ) * (T₀ \ S).inf' hne' v ≤ ∑ y ∈ T₀ \ S, v y := by
        calc
          ((T₀ \ S).card : ℝ) * (T₀ \ S).inf' hne' v = ∑ _y ∈ T₀ \ S, (T₀ \ S).inf' hne' v := by
            simp
          _ ≤ ∑ y ∈ T₀ \ S, v y := Finset.sum_le_sum (fun y hy ↦ Finset.inf'_le v hy)
      rw [hcard_eq] at h1
      linarith
  · rw [← hT₀_sum]
    exact sum_le_topKCostOfVec hT₀_card

/-- The top-`k` cost of a perfect matching `M` under pseudometric `d`. -/
def topKCost {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) : ℝ :=
  topKCostOfVec k (costVec d M)

/-- Characterization of `topKCost` in terms of `topKCostOfVec`. -/
theorem topKCost_eq {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) :
    topKCost k d M = topKCostOfVec k (costVec d M) := by
  rfl

/-- For `n ≥ 1`, `topKCost 1 d M` is the maximum agent-item distance under `M`. -/
theorem topKCost_one_eq_sup' {n : ℕ} (hn : 1 ≤ n)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) :
    topKCost 1 d M =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun a ↦ agentDist d a (M a)) :=
  topKCostOfVec_one_eq_sup' hn (costVec d M)

/-- Every matched pair distance is bounded above by `topKCost 1 d M` (for `n ≥ 1`). -/
theorem agentDist_le_topKCost_one {n : ℕ} (hn : 1 ≤ n)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) (a : Fin n) :
    agentDist d a (M a) ≤ topKCost 1 d M :=
  apply_le_topKCostOfVec_one hn (costVec d M) a

/-- `topKCost 1 d M ≤ B` iff `d(a, M(a)) ≤ B` for every agent `a` (for `n ≥ 1`). -/
theorem topKCost_one_le_iff {n : ℕ} (hn : 1 ≤ n)
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {M : Equiv.Perm (Fin n)} {B : ℝ} :
    topKCost 1 d M ≤ B ↔ ∀ a : Fin n, agentDist d a (M a) ≤ B := by
  rw [topKCost_one_eq_sup' hn, Finset.sup'_le_iff]
  simp

/-- `topKCost n d M` is the sum of all matched pair distances. -/
theorem topKCost_self_eq_sum {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) :
    topKCost n d M = ∑ a : Fin n, agentDist d a (M a) :=
  topKCostOfVec_self_eq_sum (costVec d M)

/-- Monotonicity of `topKCost` in `k`. -/
theorem topKCost_mono_k {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) :
    topKCost k₁ d M ≤ topKCost k₂ d M :=
  topKCostOfVec_mono_k hk (costVec_nonneg d M)

/-- `topKCost k d M ≤ k * topKCost 1 d M` for `n ≥ 1`. -/
theorem topKCost_le_mul_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) :
    topKCost k d M ≤ (k : ℝ) * topKCost 1 d M :=
  topKCostOfVec_le_mul_one hn k (costVec d M) (costVec_nonneg d M)

/-- Any subset of agents of size `≤ k` has total distance at most `topKCost k d M`. -/
theorem sum_agentDist_le_topKCost {n : ℕ} {k : ℕ}
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (hS : S.card ≤ k) :
    ∑ a ∈ S, agentDist d a (M a) ≤ topKCost k d M :=
  sum_le_topKCostOfVec_of_card_le (costVec_nonneg d M) hS

/-- The top-`k` cost of the restricted matching `M|_S` under pseudometric `d`. -/
def restrictedTopKCost {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℝ :=
  topKCostOfVec k (restrictedCostVec d M S)

/-- Nonnegativity of `topKCost`. -/
theorem topKCost_nonneg {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) :
    0 ≤ topKCost k d M :=
  topKCostOfVec_nonneg (costVec_nonneg d M)

/-- Nonnegativity of `restrictedTopKCost`. -/
theorem restrictedTopKCost_nonneg {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    0 ≤ restrictedTopKCost k d M S :=
  topKCostOfVec_nonneg (restrictedCostVec_nonneg d M S)

/-- Monotonicity of `restrictedTopKCost` in the agent subset `S`. -/
theorem restrictedTopKCost_mono {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    restrictedTopKCost k d M S ≤ restrictedTopKCost k d M T := by
  refine topKCostOfVec_mono k (fun a ↦ ?_)
  unfold restrictedCostVec
  by_cases ha : a ∈ S
  · simp [ha, hST ha]
  · simp only [ha, ↓reduceIte]
    split_ifs
    · exact agentDist_nonneg d a (M a)
    · exact le_rfl

/-- Restricted top-`k` cost is bounded above by the full top-`k` cost. -/
theorem restrictedTopKCost_le_topKCost {n : ℕ} (k : ℕ)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    restrictedTopKCost k d M S ≤ topKCost k d M := by
  refine topKCostOfVec_mono k (fun a ↦ ?_)
  unfold restrictedCostVec costVec
  split_ifs
  · exact le_rfl
  · exact agentDist_nonneg d a (M a)

/-- When `|S| ≤ k`, `restrictedTopKCost k d M S` equals the sum of distances over `S`. -/
theorem restrictedTopKCost_eq_sum_of_card_le {n : ℕ} {k : ℕ}
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (hS : S.card ≤ k) :
    restrictedTopKCost k d M S = ∑ a ∈ S, agentDist d a (M a) := by
  apply le_antisymm
  · rw [restrictedTopKCost, topKCostOfVec_le_iff]
    intro T _
    calc
      ∑ a ∈ T, restrictedCostVec d M S a
          ≤ ∑ a ∈ Finset.univ, restrictedCostVec d M S a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
              (fun a _ _ ↦ restrictedCostVec_nonneg d M S a)
      _ = ∑ a ∈ S, agentDist d a (M a) := by
            simp [restrictedCostVec]
  · have hsum : ∑ a ∈ S, agentDist d a (M a) = ∑ a ∈ S, restrictedCostVec d M S a := by
      refine Finset.sum_congr rfl (fun a ha ↦ ?_)
      simp [restrictedCostVec, ha]
    rw [hsum]
    exact sum_le_topKCostOfVec_of_card_le (restrictedCostVec_nonneg d M S) hS

/-- For a singleton `{a}` and `1 ≤ k`, `restrictedTopKCost k d M {a} = d(a, M(a))`. -/
theorem restrictedTopKCost_singleton {n : ℕ} {k : ℕ} (hk : 1 ≤ k)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) (a : Fin n) :
    restrictedTopKCost k d M {a} = agentDist d a (M a) := by
  rw [restrictedTopKCost_eq_sum_of_card_le d M (by simpa using hk)]
  simp

/-- For disjoint `S₁, S₂` with `|S₁ ∪ S₂| ≤ k`, `restrictedTopKCost` is additive. -/
theorem restrictedTopKCost_union_of_card_le {n : ℕ} {k : ℕ}
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n))
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (hcard : (S₁ ∪ S₂).card ≤ k) :
    restrictedTopKCost k d M (S₁ ∪ S₂) =
      restrictedTopKCost k d M S₁ + restrictedTopKCost k d M S₂ := by
  have h1 : S₁.card ≤ k := (Finset.card_le_card Finset.subset_union_left).trans hcard
  have h2 : S₂.card ≤ k := (Finset.card_le_card Finset.subset_union_right).trans hcard
  rw [restrictedTopKCost_eq_sum_of_card_le d M hcard,
    restrictedTopKCost_eq_sum_of_card_le d M h1,
    restrictedTopKCost_eq_sum_of_card_le d M h2,
    Finset.sum_union hdisj]

/-! ### Optimal costs, distortion, and fairness ratio in `ℝ≥0∞` -/

private theorem perm_univ_nonempty (n : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
  ⟨1, Finset.mem_univ 1⟩

/-- Minimum norm cost over all perfect matchings `Equiv.Perm (Fin n)`. -/
def optNormCost {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' (perm_univ_nonempty n) (normCost f d)

/-- Minimum top-`k` cost over all perfect matchings `Equiv.Perm (Fin n)`. -/
def optTopKCost {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' (perm_univ_nonempty n) (topKCost k d)

/-- Optimality of `optNormCost`. -/
theorem optNormCost_le {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)) :
    optNormCost f d ≤ normCost f d M :=
  Finset.inf'_le (normCost f d) (Finset.mem_univ M)

/-- Lower bound characterization of `optNormCost`. -/
theorem le_optNormCost_iff {n : ℕ} {f : Seminorm ℝ (Fin n → ℝ)}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {c : ℝ} :
    c ≤ optNormCost f d ↔ ∀ M : Equiv.Perm (Fin n), c ≤ normCost f d M := by
  simp [optNormCost, Finset.le_inf'_iff]

/-- Nonnegativity of `optNormCost`. -/
theorem optNormCost_nonneg {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    0 ≤ optNormCost f d :=
  le_optNormCost_iff.mpr (fun M ↦ normCost_nonneg f d M)

/-- Existence of an optimal matching attaining `optNormCost`. -/
theorem exists_optNormCost {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    ∃ M : Equiv.Perm (Fin n), normCost f d M = optNormCost f d := by
  obtain ⟨M, _, hM⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (perm_univ_nonempty n) (normCost f d)
  exact ⟨M, hM.symm⟩

/-- Optimality of `optTopKCost`. -/
theorem optTopKCost_le {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Equiv.Perm (Fin n)) :
    optTopKCost k d ≤ topKCost k d M :=
  Finset.inf'_le (topKCost k d) (Finset.mem_univ M)

/-- Lower bound characterization of `optTopKCost`. -/
theorem le_optTopKCost_iff {n : ℕ} {k : ℕ}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {c : ℝ} :
    c ≤ optTopKCost k d ↔ ∀ M : Equiv.Perm (Fin n), c ≤ topKCost k d M := by
  simp [optTopKCost, Finset.le_inf'_iff]

/-- Nonnegativity of `optTopKCost`. -/
theorem optTopKCost_nonneg {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    0 ≤ optTopKCost k d :=
  le_optTopKCost_iff.mpr (fun M ↦ topKCost_nonneg k d M)

/-- Existence of an optimal matching attaining `optTopKCost`. -/
theorem exists_optTopKCost {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    ∃ M : Equiv.Perm (Fin n), topKCost k d M = optTopKCost k d := by
  obtain ⟨M, _, hM⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (perm_univ_nonempty n) (topKCost k d)
  exact ⟨M, hM.symm⟩

/-- `f`-distortion of a perfect matching `M` under pseudometric `d`, valued in `ℝ≥0∞`. -/
noncomputable def normDistortion {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (M : Equiv.Perm (Fin n)) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (normCost f d M) / ENNReal.ofReal (optNormCost f d)

/-- Top-`k` distortion of a perfect matching `M` under pseudometric `d`, valued in `ℝ≥0∞`. -/
noncomputable def topKDistortion {n : ℕ} (k : ℕ) (M : Equiv.Perm (Fin n))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (topKCost k d M) / ENNReal.ofReal (optTopKCost k d)

/-- Worst-case `f`-distortion of a perfect matching `M` on an ordinal instance `σ`. -/
noncomputable def worstCaseNormDistortion {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (M : Equiv.Perm (Fin n)) (σ : Profile n) : ℝ≥0∞ :=
  ⨆ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (_ : IsConsistent d σ), normDistortion f M d

/-- Worst-case top-`k` distortion of a perfect matching `M` on an ordinal instance `σ`. -/
noncomputable def worstCaseTopKDistortion {n : ℕ} (k : ℕ) (M : Equiv.Perm (Fin n))
    (σ : Profile n) : ℝ≥0∞ :=
  ⨆ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (_ : IsConsistent d σ), topKDistortion k M d

/-- Fairness ratio of a perfect matching `M` under pseudometric `d`:
`max_{1 ≤ k ≤ n} distortion_k(M, d)`. -/
noncomputable def fairnessRatio {n : ℕ} (M : Equiv.Perm (Fin n))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n), topKDistortion k M d

/-- Worst-case fairness ratio of a perfect matching `M` on an ordinal instance `σ`. -/
noncomputable def worstCaseFairnessRatio {n : ℕ} (M : Equiv.Perm (Fin n))
    (σ : Profile n) : ℝ≥0∞ :=
  ⨆ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (_ : IsConsistent d σ), fairnessRatio M d

/-- Helper relating `ENNReal.ofReal x / ENNReal.ofReal y ≤ ENNReal.ofReal c` to `x ≤ c * y`
for nonnegative reals `x, y, c` (without zero-denominator caveats). -/
theorem ofReal_div_ofReal_le_ofReal_iff {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    ENNReal.ofReal x / ENNReal.ofReal y ≤ ENNReal.ofReal c ↔ x ≤ c * y := by
  rcases hy.eq_or_lt with rfl | hypos
  · simp only [ENNReal.ofReal_zero, mul_zero]
    rcases hx.eq_or_lt with rfl | hxpos
    · simp
    · have hne : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.mpr hxpos).ne'
      rw [ENNReal.div_zero hne, top_le_iff]
      constructor
      · intro htop
        exact absurd htop ENNReal.ofReal_ne_top
      · intro hle
        linarith
  · have hyne : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.mpr hypos).ne'
    rw [ENNReal.div_le_iff_le_mul (Or.inl hyne) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hy)]

/-- Characterization of `topKDistortion k M d ≤ ENNReal.ofReal c` for `0 ≤ c`. -/
theorem topKDistortion_le_ofReal_iff {n : ℕ} {k : ℕ} {M : Equiv.Perm (Fin n)}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {c : ℝ} (hc : 0 ≤ c) :
    topKDistortion k M d ≤ ENNReal.ofReal c ↔ topKCost k d M ≤ c * optTopKCost k d :=
  ofReal_div_ofReal_le_ofReal_iff (topKCost_nonneg k d M) (optTopKCost_nonneg k d) hc

/-- Characterization of `normDistortion f M d ≤ ENNReal.ofReal c` for `0 ≤ c`. -/
theorem normDistortion_le_ofReal_iff {n : ℕ} {f : Seminorm ℝ (Fin n → ℝ)}
    {M : Equiv.Perm (Fin n)} {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {c : ℝ} (hc : 0 ≤ c) :
    normDistortion f M d ≤ ENNReal.ofReal c ↔ normCost f d M ≤ c * optNormCost f d :=
  ofReal_div_ofReal_le_ofReal_iff (normCost_nonneg f d M) (optNormCost_nonneg f d) hc

/-- Exact value of `topKDistortion k M d` when `0 < optTopKCost k d`. -/
theorem topKDistortion_eq_ofReal_div {n : ℕ} {k : ℕ} {M : Equiv.Perm (Fin n)}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hpos : 0 < optTopKCost k d) :
    topKDistortion k M d = ENNReal.ofReal (topKCost k d M / optTopKCost k d) := by
  unfold topKDistortion
  rw [ENNReal.ofReal_div_of_pos hpos]

/-- Bound on `worstCaseTopKDistortion k M σ` by a finite real `c ≥ 0`. -/
theorem worstCaseTopKDistortion_le_ofReal_iff {n : ℕ} {k : ℕ} {M : Equiv.Perm (Fin n)}
    {σ : Profile n} {c : ℝ} (hc : 0 ≤ c) :
    worstCaseTopKDistortion k M σ ≤ ENNReal.ofReal c ↔
      ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), IsConsistent d σ →
        topKCost k d M ≤ c * optTopKCost k d := by
  simp only [worstCaseTopKDistortion, iSup_le_iff, topKDistortion_le_ofReal_iff hc]

/-- Witnessing a lower bound on `worstCaseTopKDistortion` from one consistent metric `d`. -/
theorem le_worstCaseTopKDistortion {n : ℕ} {k : ℕ} {M : Equiv.Perm (Fin n)}
    {σ : Profile n} {d : PseudoMetricSpace (Fin n ⊕ Fin n)}
    (hd : IsConsistent d σ) :
    topKDistortion k M d ≤ worstCaseTopKDistortion k M σ :=
  le_iSup₂_of_le d hd le_rfl

/-- Lower bound on `topKDistortion` from `optTopKCost k d ≤ B` and `A ≤ topKCost k d M`. -/
theorem ofReal_div_le_topKDistortion {n : ℕ} {k : ℕ} {M : Equiv.Perm (Fin n)}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {A B : ℝ}
    (hB : 0 < B) (hA : A ≤ topKCost k d M) (hopt : optTopKCost k d ≤ B) :
    ENNReal.ofReal (A / B) ≤ topKDistortion k M d := by
  rw [topKDistortion, ENNReal.ofReal_div_of_pos hB]
  exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hopt)

/-- For `1 ≤ k ≤ n`, `topKDistortion k M d ≤ fairnessRatio M d`. -/
theorem topKDistortion_le_fairnessRatio {n : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (M : Equiv.Perm (Fin n)) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    topKDistortion k M d ≤ fairnessRatio M d :=
  le_iSup_of_le k (le_iSup_of_le hk1 (le_iSup_of_le hkn le_rfl))

/-- For `1 ≤ k ≤ n`, `worstCaseTopKDistortion k M σ ≤ worstCaseFairnessRatio M σ`. -/
theorem worstCaseTopKDistortion_le_worstCaseFairnessRatio {n : ℕ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (M : Equiv.Perm (Fin n)) (σ : Profile n) :
    worstCaseTopKDistortion k M σ ≤ worstCaseFairnessRatio M σ :=
  iSup₂_mono (fun d _ ↦ topKDistortion_le_fairnessRatio hk1 hkn M d)

/-- `fairnessRatio M d ≤ α` iff `topKDistortion k M d ≤ α` for all `1 ≤ k ≤ n`. -/
theorem fairnessRatio_le_iff {n : ℕ} {M : Equiv.Perm (Fin n)}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {α : ℝ≥0∞} :
    fairnessRatio M d ≤ α ↔ ∀ k, 1 ≤ k → k ≤ n → topKDistortion k M d ≤ α := by
  simp [fairnessRatio]

/-- `worstCaseNormDistortion f M σ ≤ α` iff `normDistortion f M d ≤ α` for all consistent `d`. -/
theorem worstCaseNormDistortion_le_iff {n : ℕ} {f : Seminorm ℝ (Fin n → ℝ)}
    {M : Equiv.Perm (Fin n)} {σ : Profile n} {α : ℝ≥0∞} :
    worstCaseNormDistortion f M σ ≤ α ↔
      ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), IsConsistent d σ → normDistortion f M d ≤ α := by
  simp [worstCaseNormDistortion]

/-- `worstCaseTopKDistortion k M σ ≤ α` iff `topKDistortion k M d ≤ α` for all consistent `d`. -/
theorem worstCaseTopKDistortion_le_iff {n : ℕ} {k : ℕ} {M : Equiv.Perm (Fin n)}
    {σ : Profile n} {α : ℝ≥0∞} :
    worstCaseTopKDistortion k M σ ≤ α ↔
      ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), IsConsistent d σ → topKDistortion k M d ≤ α := by
  simp [worstCaseTopKDistortion]

/-- `fairnessRatio M d ≤ worstCaseFairnessRatio M σ` for any consistent `d`. -/
theorem fairnessRatio_le_worstCaseFairnessRatio {n : ℕ} {M : Equiv.Perm (Fin n)}
    {σ : Profile n} {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hd : IsConsistent d σ) :
    fairnessRatio M d ≤ worstCaseFairnessRatio M σ :=
  le_iSup₂_of_le d hd le_rfl

/-- `worstCaseFairnessRatio M σ ≤ α` iff `fairnessRatio M d ≤ α` for every consistent `d`. -/
theorem worstCaseFairnessRatio_le_iff {n : ℕ} {M : Equiv.Perm (Fin n)}
    {σ : Profile n} {α : ℝ≥0∞} :
    worstCaseFairnessRatio M σ ≤ α ↔
      ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), IsConsistent d σ → fairnessRatio M d ≤ α := by
  simp [worstCaseFairnessRatio]

/-- For every `1 ≤ k ≤ n`, every matching has worst-case top-`k` distortion at least `1`
(witnessed by `discreteUnitMetric n`). -/
theorem one_le_worstCaseTopKDistortion {n : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (M : Equiv.Perm (Fin n)) (σ : Profile n) :
    (1 : ℝ≥0∞) ≤ worstCaseTopKDistortion k M σ := by
  have hd := isConsistent_discreteUnitMetric σ
  refine le_trans ?_ (le_worstCaseTopKDistortion hd)
  have hcost : ∀ M' : Equiv.Perm (Fin n), topKCost k (discreteUnitMetric n) M' = k := by
    intro M'
    apply le_antisymm
    · rw [topKCost, topKCostOfVec_le_iff]
      intro S hS
      rw [min_eq_left hkn] at hS
      simp [costVec, hS]
    · obtain ⟨S, hS, hSeq⟩ := exists_card_eq_topKCostOfVec k (costVec (discreteUnitMetric n) M')
      rw [topKCost, ← hSeq, min_eq_left hkn] at *
      simp [costVec, hS]
  have hopt : optTopKCost k (discreteUnitMetric n) = k := by
    apply le_antisymm
    · exact (optTopKCost_le k (discreteUnitMetric n) 1).trans (le_of_eq (hcost 1))
    · rw [le_optTopKCost_iff]
      intro M'
      rw [hcost M']
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [topKDistortion_eq_ofReal_div (by rw [hopt]; exact hkpos), hcost M, hopt,
    div_self hkpos.ne', ENNReal.ofReal_one]

/-- A seminorm `f : Seminorm ℝ (Fin n → ℝ)` is *monotone symmetric* if it is monotone on
the nonnegative orthant (`0 ≤ x ≤ y → f x ≤ f y`) and invariant under coordinate
permutations (`f (x ∘ σ) = f x`). -/
structure IsMonotoneSymmetric {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ)) : Prop where
  /-- Coordinatewise monotonicity on nonnegative vectors. -/
  monotone_nonneg : ∀ ⦃x y : Fin n → ℝ⦄, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ y i) → f x ≤ f y
  /-- Invariance under permutations of coordinates. -/
  map_comp_perm : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ π) = f x

end Papers.arxiv_2510_05460
