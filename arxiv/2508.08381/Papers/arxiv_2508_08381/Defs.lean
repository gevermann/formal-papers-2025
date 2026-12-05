module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Benjamin Moseley, Kirk
   Pruhs, Marc Uetz, "Competitive Online Transportation Simplified", arXiv:2508.08381,
   https://arxiv.org/abs/2508.08381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Online Transportation and Itinerant Car Problems

Core definitions for the Online Transportation Problem (Section 1), the Kalyanasundaram–Pruhs
Conjecture (`conj:2m-1`), the Most Preferred Free Servers (MPFS) property, and the Itinerant Car
Problem (Section 1.2) from Arndt, Moseley, Pruhs, and Uetz,
*Competitive Online Transportation Simplified* (`arXiv:2508.08381`).

## Main definitions

* `Papers.arxiv_2508_08381.GarageConfig`: locations and positive integer capacities of `m`
  parking garages in a metric space.
* `Papers.arxiv_2508_08381.IsFeasibleAssignment`, `assignmentCost`, `optCost`: offline
  capacity-respecting car-to-garage assignments and minimum aggregate movement cost.
* `Papers.arxiv_2508_08381.OnlineTransportationAlg`: deterministic, non-clairvoyant (causal)
  online algorithms for the Online Transportation Problem, feasibility, competitiveness, and
  the MPFS property (`HasMPFS`).
* `Papers.arxiv_2508_08381.KalyanasundaramPruhsConjecture`: Conjecture 1 (`conj:2m-1`,
  Kalyanasundaram–Pruhs 1998) asserting a `(2m - 1)`-competitive deterministic online algorithm.
* `Papers.arxiv_2508_08381.ItinerantCarAlg`: deterministic online algorithms for the relaxed
  Itinerant Car Problem where previously arrived cars may be moved upon each new arrival.

## Main results

* `Papers.arxiv_2508_08381.exists_feasibleAssignment`: every arrival sequence of length at most
  the total capacity admits a feasible assignment.
* `Papers.arxiv_2508_08381.exists_optAssignment`: every such arrival sequence admits an optimal
  offline assignment achieving `optCost`.
* `Papers.arxiv_2508_08381.ItinerantCarAlg.optCost_le_cost`: the total movement cost of any
  feasible itinerant car execution is at least `optCost` (confirming Section 1.2's observation
  that offline optimal costs coincide for online transportation and itinerant cars).
-/

public section

namespace Papers.arxiv_2508_08381

universe u

/-- A configuration of `m` parking garages in a space `X`, each with a location and a positive
integer capacity (`main.tex`, Section 1). -/
@[ext]
structure GarageConfig (X : Type u) (m : ℕ) where
  /-- Location `g_i ∈ X` of garage `i`. -/
  garage : Fin m → X
  /-- Positive integer capacity `c_i` of garage `i`. -/
  cap : Fin m → ℕ
  /-- Every garage has strictly positive capacity. -/
  cap_pos : ∀ i : Fin m, 0 < cap i

namespace GarageConfig

variable {X : Type u} {m : ℕ}

/-- Total parking capacity `∑ i, c_i` across all garages. -/
@[expose] def totalCap (cfg : GarageConfig X m) : ℕ :=
  ∑ i : Fin m, cfg.cap i

lemma totalCap_eq_sum (cfg : GarageConfig X m) :
    cfg.totalCap = ∑ i : Fin m, cfg.cap i := rfl

lemma totalCap_pos (cfg : GarageConfig X m) (hm : 0 < m) : 0 < cfg.totalCap := by
  let i₀ : Fin m := ⟨0, hm⟩
  calc
    0 < cfg.cap i₀ := cfg.cap_pos i₀
    _ ≤ ∑ i : Fin m, cfg.cap i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)

end GarageConfig

/-! ### Offline Feasibility and Optimal Cost -/

/-- Number of cars assigned to garage `g` by `assign`. -/
def assignedCount {k m : ℕ} (assign : Fin k → Fin m) (g : Fin m) : ℕ :=
  (Finset.univ.filter (fun t : Fin k ↦ assign t = g)).card

lemma assignedCount_eq_card_filter {k m : ℕ} (assign : Fin k → Fin m) (g : Fin m) :
    assignedCount assign g = (Finset.univ.filter (fun t : Fin k ↦ assign t = g)).card := by
  rfl

lemma assignedCount_comp_cast {k₁ k₂ m : ℕ} (h : k₁ = k₂)
    (assign : Fin k₂ → Fin m) (g : Fin m) :
    assignedCount (fun t : Fin k₁ ↦ assign (Fin.cast h t)) g = assignedCount assign g := by
  subst h
  rfl

lemma sum_assignedCount {k m : ℕ} (assign : Fin k → Fin m) :
    ∑ g : Fin m, assignedCount assign g = k := by
  classical
  simp only [assignedCount]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun g : Fin m ↦
        Finset.univ.filter (fun t : Fin k ↦ assign t = g)) = Finset.univ := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨assign t, rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro g₁ _ g₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact hne (ht₁.symm.trans ht₂)

/-- An assignment of `k` cars to `m` garages is capacity-feasible if each garage `g` receives
at most `cap g` cars. -/
def IsCapFeasible {k m : ℕ} (cap : Fin m → ℕ) (assign : Fin k → Fin m) : Prop :=
  ∀ g : Fin m, assignedCount assign g ≤ cap g

lemma isCapFeasible_iff {k m : ℕ} (cap : Fin m → ℕ) (assign : Fin k → Fin m) :
    IsCapFeasible cap assign ↔ ∀ g : Fin m, assignedCount assign g ≤ cap g := by
  rfl

/-- Capacity-feasibility of an assignment for an arrival sequence under `cfg`. -/
def IsFeasibleAssignment {X : Type u} {m : ℕ} (cfg : GarageConfig X m)
    (arrivals : List X) (assign : Fin arrivals.length → Fin m) : Prop :=
  IsCapFeasible cfg.cap assign

lemma isFeasibleAssignment_iff {X : Type u} {m : ℕ} (cfg : GarageConfig X m)
    (arrivals : List X) (assign : Fin arrivals.length → Fin m) :
    IsFeasibleAssignment cfg arrivals assign ↔ ∀ g : Fin m, assignedCount assign g ≤ cfg.cap g := by
  rfl

/-- Every sequence of `k ≤ ∑ i, cap i` cars admits a capacity-feasible assignment. -/
theorem exists_isCapFeasible {k m : ℕ} (cap : Fin m → ℕ) (hk : k ≤ ∑ i : Fin m, cap i) :
    ∃ assign : Fin k → Fin m, IsCapFeasible cap assign := by
  classical
  induction k with
  | zero =>
    refine ⟨fun t ↦ Fin.elim0 t, fun g ↦ ?_⟩
    simp [assignedCount]
  | succ k ih =>
    have hk' : k ≤ ∑ i : Fin m, cap i := Nat.le_of_succ_le hk
    obtain ⟨assign, hfeas⟩ := ih hk'
    have hlt : ∑ g : Fin m, assignedCount assign g < ∑ g : Fin m, cap g := by
      rw [sum_assignedCount]
      exact hk
    have hex : ∃ g : Fin m, assignedCount assign g < cap g := by
      by_contra hno
      push Not at hno
      exact Nat.not_lt.mpr (Finset.sum_le_sum fun g _ ↦ hno g) hlt
    obtain ⟨g₀, hg₀⟩ := hex
    let assign' : Fin (k + 1) → Fin m := Fin.snoc (α := fun _ ↦ Fin m) assign g₀
    refine ⟨assign', fun g ↦ ?_⟩
    have hcard : assignedCount assign' g =
        assignedCount assign g + if g₀ = g then 1 else 0 := by
      simp only [assignedCount, assign']
      have hpart : Finset.univ.filter
            (fun t : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ Fin m) assign g₀ t = g) =
          (Finset.univ.filter (fun t : Fin k ↦ assign t = g)).map
            ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ∪
          (if g₀ = g then {Fin.last k} else ∅) := by
        ext t
        refine Fin.lastCases ?_ ?_ t
        · simp only [Finset.mem_filter, Finset.mem_univ, Fin.snoc_last, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro h
            right
            simp [h]
          · rintro (⟨s, _, hs⟩ | h)
            · exact absurd hs (Fin.castSucc_ne_last s)
            · split_ifs at h with heq
              · exact heq
              · simp at h
        · intro s
          simp only [Finset.mem_filter, Finset.mem_univ, Fin.snoc_castSucc, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro h
            left
            exact ⟨s, h, rfl⟩
          · rintro (⟨s', hs', heq⟩ | h)
            · have := Fin.castSucc_injective k heq
              subst this
              exact hs'
            · split_ifs at h with heq
              · simp only [Finset.mem_singleton] at h
                exact absurd h (Fin.castSucc_ne_last s)
              · simp at h
      rw [hpart, Finset.card_union_of_disjoint, Finset.card_map]
      · split_ifs <;> simp
      · rw [Finset.disjoint_right]
        intro t ht
        split_ifs at ht with heq
        · simp only [Finset.mem_singleton] at ht
          subst ht
          simp [Fin.castSucc_ne_last]
        · simp at ht
    rw [hcard]
    split_ifs with heq
    · subst heq
      exact Nat.succ_le_of_lt hg₀
    · simpa using hfeas g

/-- Every arrival sequence of length at most `cfg.totalCap` admits a feasible assignment. -/
theorem exists_feasibleAssignment {X : Type u} {m : ℕ} (cfg : GarageConfig X m)
    (arrivals : List X) (hlen : arrivals.length ≤ cfg.totalCap) :
    ∃ assign : Fin arrivals.length → Fin m, IsFeasibleAssignment cfg arrivals assign :=
  exists_isCapFeasible cfg.cap hlen

/-- Total movement cost `∑ t, d(x_t, g_{assign(t)})` of an assignment in a metric space `X`. -/
noncomputable def assignmentCost {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arrivals : List X) (assign : Fin arrivals.length → Fin m) : ℝ :=
  ∑ t : Fin arrivals.length, dist (arrivals.get t) (cfg.garage (assign t))

lemma assignmentCost_eq_sum {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arrivals : List X) (assign : Fin arrivals.length → Fin m) :
    assignmentCost cfg arrivals assign =
      ∑ t : Fin arrivals.length, dist (arrivals.get t) (cfg.garage (assign t)) := by
  rfl

lemma assignmentCost_nonneg {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arrivals : List X) (assign : Fin arrivals.length → Fin m) :
    0 ≤ assignmentCost cfg arrivals assign :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Optimal offline matching cost `Opt(I, M)` for an instance `(cfg, arrivals)` in metric space
`X` (`main.tex`, Section 2.2). -/
noncomputable def optCost {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arrivals : List X) : ℝ :=
  sInf { c : ℝ | ∃ assign : Fin arrivals.length → Fin m,
    IsFeasibleAssignment cfg arrivals assign ∧ c = assignmentCost cfg arrivals assign }

lemma optCost_le {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arrivals : List X)
    {assign : Fin arrivals.length → Fin m} (hfeas : IsFeasibleAssignment cfg arrivals assign) :
    optCost cfg arrivals ≤ assignmentCost cfg arrivals assign := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨a, _, rfl⟩
    exact assignmentCost_nonneg cfg arrivals a
  · exact ⟨assign, hfeas, rfl⟩

lemma optCost_nonneg {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arrivals : List X) :
    0 ≤ optCost cfg arrivals := by
  by_cases hne : { c : ℝ | ∃ assign : Fin arrivals.length → Fin m,
      IsFeasibleAssignment cfg arrivals assign ∧ c = assignmentCost cfg arrivals assign }.Nonempty
  · exact le_csInf hne fun c ⟨a, _, hc⟩ ↦ hc ▸ assignmentCost_nonneg cfg arrivals a
  · rw [optCost, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Every arrival sequence with `arrivals.length ≤ cfg.totalCap` admits an optimal offline
assignment achieving `optCost cfg arrivals`. -/
theorem exists_optAssignment {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arrivals : List X) (hlen : arrivals.length ≤ cfg.totalCap) :
    ∃ assign : Fin arrivals.length → Fin m,
      IsFeasibleAssignment cfg arrivals assign ∧
      assignmentCost cfg arrivals assign = optCost cfg arrivals := by
  classical
  let S : Finset (Fin arrivals.length → Fin m) :=
    Finset.univ.filter (IsFeasibleAssignment cfg arrivals)
  obtain ⟨a₀, ha₀⟩ := exists_feasibleAssignment cfg arrivals hlen
  have hne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image S (assignmentCost cfg arrivals) hne
  have ha_feas : IsFeasibleAssignment cfg arrivals a := (Finset.mem_filter.mp haS).2
  refine ⟨a, ha_feas, le_antisymm ?_ (optCost_le cfg arrivals ha_feas)⟩
  apply le_csInf
  · exact ⟨assignmentCost cfg arrivals a, a, ha_feas, rfl⟩
  · rintro c ⟨b, hb_feas, rfl⟩
    exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_feas⟩)

/-! ### Online Transportation Problem Algorithms and Conjecture 1 -/

/-- A deterministic, causal (non-clairvoyant) online algorithm for the Online Transportation
Problem on a fixed garage configuration `cfg`. Upon arrival of a car at `cur : X` following
the prefix `prev : List X`, `choose prev cur` irrevocably selects a parking garage. -/
@[ext]
structure OnlineTransportationAlg {X : Type u} {m : ℕ} (cfg : GarageConfig X m) where
  /-- Causal online decision rule seeing only past arrivals `prev` and current arrival `cur`. -/
  choose : List X → X → Fin m

namespace OnlineTransportationAlg

variable {X : Type u} {m : ℕ} {cfg : GarageConfig X m}

/-- Assignment vector produced by running `alg` sequentially on `arrivals`. -/
def run (alg : OnlineTransportationAlg cfg) (arrivals : List X) : Fin arrivals.length → Fin m :=
  fun t ↦ alg.choose (arrivals.take t.val) (arrivals.get t)

lemma run_apply (alg : OnlineTransportationAlg cfg) (arrivals : List X)
    (t : Fin arrivals.length) :
    alg.run arrivals t = alg.choose (arrivals.take t.val) (arrivals.get t) := by
  rfl

/-- Number of cars assigned by `alg` to garage `g` during arrival sequence `arrivals`. -/
def occupancy (alg : OnlineTransportationAlg cfg) (arrivals : List X) (g : Fin m) : ℕ :=
  assignedCount (alg.run arrivals) g

lemma occupancy_eq (alg : OnlineTransportationAlg cfg) (arrivals : List X) (g : Fin m) :
    alg.occupancy arrivals g = assignedCount (alg.run arrivals) g := by
  rfl

/-- Set of garages strictly below capacity after `alg` processes `arrivals`. -/
def unfullGarages (alg : OnlineTransportationAlg cfg) (arrivals : List X) : Set (Fin m) :=
  { g : Fin m | alg.occupancy arrivals g < cfg.cap g }

lemma mem_unfullGarages_iff (alg : OnlineTransportationAlg cfg) (arrivals : List X) (g : Fin m) :
    g ∈ alg.unfullGarages arrivals ↔ alg.occupancy arrivals g < cfg.cap g := by
  rfl

/-- Feasibility of `alg`: every arrival sequence of length at most `cfg.totalCap` respects
all garage capacities. -/
def IsFeasible (alg : OnlineTransportationAlg cfg) : Prop :=
  ∀ arrivals : List X, arrivals.length ≤ cfg.totalCap →
    IsFeasibleAssignment cfg arrivals (alg.run arrivals)

lemma isFeasible_iff (alg : OnlineTransportationAlg cfg) :
    alg.IsFeasible ↔
      ∀ arrivals : List X, arrivals.length ≤ cfg.totalCap →
        IsFeasibleAssignment cfg arrivals (alg.run arrivals) := by
  rfl

/-- Total movement cost of `alg` on `arrivals` in a metric space `X`. -/
noncomputable def cost [MetricSpace X] (alg : OnlineTransportationAlg cfg)
    (arrivals : List X) : ℝ :=
  assignmentCost cfg arrivals (alg.run arrivals)

lemma cost_eq [MetricSpace X] (alg : OnlineTransportationAlg cfg) (arrivals : List X) :
    alg.cost arrivals = assignmentCost cfg arrivals (alg.run arrivals) := by
  rfl

/-- `alg` is `α`-competitive for the Online Transportation Problem if it is feasible and its
movement cost is at most `α * optCost` on every valid arrival sequence. -/
def IsCompetitive [MetricSpace X] (alg : OnlineTransportationAlg cfg) (α : ℝ) : Prop :=
  alg.IsFeasible ∧
    ∀ arrivals : List X, arrivals.length ≤ cfg.totalCap →
      alg.cost arrivals ≤ α * optCost cfg arrivals

lemma isCompetitive_iff [MetricSpace X] (alg : OnlineTransportationAlg cfg) (α : ℝ) :
    alg.IsCompetitive α ↔
      alg.IsFeasible ∧
        ∀ arrivals : List X, arrivals.length ≤ cfg.totalCap →
          alg.cost arrivals ≤ α * optCost cfg arrivals := by
  rfl

/-- Most Preferred Free Servers (MPFS) property (`main.tex`, Sections 1.1 and 3): the garage
chosen for a newly arriving car at `x` depends only on `x` and the set of currently unfull
garages, not on past arrival history or parking configuration. -/
def HasMPFS (alg : OnlineTransportationAlg cfg) : Prop :=
  ∀ (prev₁ prev₂ : List X),
    prev₁.length < cfg.totalCap →
    prev₂.length < cfg.totalCap →
    alg.unfullGarages prev₁ = alg.unfullGarages prev₂ →
    ∀ x : X, alg.choose prev₁ x = alg.choose prev₂ x

lemma hasMPFS_iff (alg : OnlineTransportationAlg cfg) :
    alg.HasMPFS ↔
      ∀ (prev₁ prev₂ : List X),
        prev₁.length < cfg.totalCap →
        prev₂.length < cfg.totalCap →
        alg.unfullGarages prev₁ = alg.unfullGarages prev₂ →
        ∀ x : X, alg.choose prev₁ x = alg.choose prev₂ x := by
  rfl

end OnlineTransportationAlg

/-- **Conjecture 1** (`conj:2m-1`, Kalyanasundaram and Pruhs 1998): there exists a
`(2m - 1)`-competitive deterministic online algorithm for the Online Transportation Problem
on every metric space with `m ≥ 1` garages. -/
def KalyanasundaramPruhsConjecture : Prop :=
  ∀ (X : Type u) [MetricSpace X] (m : ℕ) (_ : 0 < m) (cfg : GarageConfig X m),
    ∃ alg : OnlineTransportationAlg cfg,
      alg.IsCompetitive (2 * (m : ℝ) - 1)

lemma kalyanasundaramPruhsConjecture_iff :
    KalyanasundaramPruhsConjecture.{u} ↔
      ∀ (X : Type u) [MetricSpace X] (m : ℕ) (_ : 0 < m) (cfg : GarageConfig X m),
        ∃ alg : OnlineTransportationAlg cfg,
          alg.IsCompetitive (2 * (m : ℝ) - 1) := by
  rfl

/-! ### Itinerant Car Problem -/

/-- Execute a finite list of atomic car moves `(car, destGarage)` starting from current car
locations `loc` and accumulating metric travel distance. -/
noncomputable def applyMoves {X : Type u} [MetricSpace X] {n m : ℕ}
    (cfg : GarageConfig X m) :
    (Fin n → X) → List (Fin n × Fin m) → (Fin n → X) × ℝ
  | loc, [] => (loc, 0)
  | loc, (u, g) :: ms =>
    let stepCost := dist (loc u) (cfg.garage g)
    let loc' := Function.update loc u (cfg.garage g)
    let res := applyMoves cfg loc' ms
    (res.1, stepCost + res.2)

@[simp]
lemma applyMoves_nil {X : Type u} [MetricSpace X] {n m : ℕ}
    (cfg : GarageConfig X m) (loc : Fin n → X) :
    applyMoves cfg loc [] = (loc, 0) := by
  rfl

@[simp]
lemma applyMoves_cons {X : Type u} [MetricSpace X] {n m : ℕ}
    (cfg : GarageConfig X m) (loc : Fin n → X) (u : Fin n) (g : Fin m)
    (ms : List (Fin n × Fin m)) :
    applyMoves cfg loc ((u, g) :: ms) =
      let res := applyMoves cfg (Function.update loc u (cfg.garage g)) ms
      (res.1, dist (loc u) (cfg.garage g) + res.2) := by
  rfl

lemma applyMoves_cost_nonneg {X : Type u} [MetricSpace X] {n m : ℕ}
    (cfg : GarageConfig X m) (loc : Fin n → X) (ms : List (Fin n × Fin m)) :
    0 ≤ (applyMoves cfg loc ms).2 := by
  induction ms generalizing loc with
  | nil => simp [applyMoves]
  | cons mv ms ih =>
    rcases mv with ⟨u, g⟩
    simp only [applyMoves]
    exact add_nonneg dist_nonneg (ih _)

lemma applyMoves_append {X : Type u} [MetricSpace X] {n m : ℕ}
    (cfg : GarageConfig X m) (loc : Fin n → X) (ms₁ ms₂ : List (Fin n × Fin m)) :
    applyMoves cfg loc (ms₁ ++ ms₂) =
      let r₁ := applyMoves cfg loc ms₁
      let r₂ := applyMoves cfg r₁.1 ms₂
      (r₂.1, r₁.2 + r₂.2) := by
  induction ms₁ generalizing loc with
  | nil => simp [applyMoves]
  | cons mv ms₁ ih =>
    rcases mv with ⟨u, g⟩
    simp only [List.cons_append, applyMoves, ih]
    ext
    · rfl
    · ring

/-- Sum of direct distances moved by each car during `applyMoves` is bounded by the total
accumulated movement cost (by the triangle inequality). -/
theorem sum_dist_le_applyMoves_cost {X : Type u} [MetricSpace X] {n m : ℕ}
    (cfg : GarageConfig X m) (loc : Fin n → X) (ms : List (Fin n × Fin m)) :
    ∑ u : Fin n, dist (loc u) ((applyMoves cfg loc ms).1 u) ≤
      (applyMoves cfg loc ms).2 := by
  classical
  induction ms generalizing loc with
  | nil =>
    simp [applyMoves]
  | cons mv ms ih =>
    rcases mv with ⟨u₀, g₀⟩
    let loc' := Function.update loc u₀ (cfg.garage g₀)
    have hih := ih loc'
    simp only [applyMoves]
    have hterm : ∀ u : Fin n,
        dist (loc u) ((applyMoves cfg loc' ms).1 u) ≤
          (if u = u₀ then dist (loc u₀) (cfg.garage g₀) else 0) +
          dist (loc' u) ((applyMoves cfg loc' ms).1 u) := by
      intro u
      by_cases hu : u = u₀
      · subst hu
        simp only [ite_true, loc', Function.update_self]
        exact dist_triangle _ _ _
      · simp only [hu, ite_false, zero_add, loc', Function.update_of_ne hu]
        exact le_rfl
    calc
      ∑ u : Fin n, dist (loc u) ((applyMoves cfg loc' ms).1 u)
          ≤ ∑ u : Fin n, ((if u = u₀ then dist (loc u₀) (cfg.garage g₀) else 0) +
              dist (loc' u) ((applyMoves cfg loc' ms).1 u)) :=
            Finset.sum_le_sum fun u _ ↦ hterm u
      _ = dist (loc u₀) (cfg.garage g₀) +
            ∑ u : Fin n, dist (loc' u) ((applyMoves cfg loc' ms).1 u) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u₀]
            simp
      _ ≤ dist (loc u₀) (cfg.garage g₀) + (applyMoves cfg loc' ms).2 := by
            gcongr

/-- A deterministic, causal (non-clairvoyant) online algorithm for the Itinerant Car Problem
(`main.tex`, Section 1.2). On arrival of car `prev.length` at `cur : X`, the algorithm outputs a
finite sequence of atomic car moves `(u, g)` relocating any arrived cars `u : Fin (prev.length + 1)`
and ending in a new garage assignment `pos`. -/
@[ext]
structure ItinerantCarAlg {X : Type u} {m : ℕ} (cfg : GarageConfig X m) where
  /-- Atomic move sequence executed when a new car arrives at `cur` after prefix `prev`. -/
  moves : (prev : List X) → (cur : X) → List (Fin (prev.length + 1) × Fin m)
  /-- Resulting parking garage of every arrived car after the moves at this step. -/
  pos : (prev : List X) → (cur : X) → Fin (prev.length + 1) → Fin m

namespace ItinerantCarAlg

variable {X : Type u} {m : ℕ} {cfg : GarageConfig X m}

/-- Final garage assignment of `alg` after processing `arrivals`. -/
def finalAssign (alg : ItinerantCarAlg cfg) : (arrivals : List X) → Fin arrivals.length → Fin m
  | [] => fun t ↦ Fin.elim0 t
  | a :: l =>
    let init := (a :: l).dropLast
    let last := (a :: l).getLast (List.cons_ne_nil a l)
    let hlen : init.length + 1 = (a :: l).length := by
      simp [init, List.length_dropLast]
    fun t ↦ alg.pos init last (Fin.cast hlen.symm t)

/-- Current locations of cars `0, ..., prev.length` immediately upon arrival of `cur` (prior cars
are at their garages from the previous step, while the new car starts at `cur`). -/
def startLoc (alg : ItinerantCarAlg cfg) (prev : List X) (cur : X) :
    Fin (prev.length + 1) → X :=
  Fin.snoc (α := fun _ ↦ X) (fun t : Fin prev.length ↦ cfg.garage (alg.finalAssign prev t)) cur

@[simp]
lemma startLoc_castSucc (alg : ItinerantCarAlg cfg) (prev : List X) (cur : X)
    (t : Fin prev.length) :
    alg.startLoc prev cur (Fin.castSucc t) = cfg.garage (alg.finalAssign prev t) := by
  simp [startLoc]

@[simp]
lemma startLoc_last (alg : ItinerantCarAlg cfg) (prev : List X) (cur : X) :
    alg.startLoc prev cur (Fin.last prev.length) = cur := by
  simp [startLoc]

private lemma finalAssign_eq_of_eq (alg : ItinerantCarAlg cfg) {l₁ l₂ : List X}
    (h : l₁ = l₂) (t : Fin l₁.length) :
    alg.finalAssign l₁ t = alg.finalAssign l₂ (Fin.cast (congrArg List.length h) t) := by
  subst h
  rfl

lemma finalAssign_concat (alg : ItinerantCarAlg cfg) (prev : List X) (cur : X)
    (t : Fin (prev ++ [cur]).length) :
    alg.finalAssign (prev ++ [cur]) t =
      alg.pos prev cur (Fin.cast (by simp) t) := by
  have hne : prev ++ [cur] ≠ [] := by simp
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  rw [finalAssign_eq_of_eq alg hal t]
  have hdrop : (a :: l).dropLast = prev := by
    rw [← hal, List.dropLast_concat]
  have hlast : (a :: l).getLast (List.cons_ne_nil a l) = cur := by
    have : (prev ++ [cur]).getLast hne = cur := List.getLast_concat
    simpa [hal] using this
  have hpos_cast : ∀ {p₁ p₂ : List X} {c₁ c₂ : X} (hp : p₁ = p₂) (hc : c₁ = c₂)
      (u : Fin (p₁.length + 1)),
      alg.pos p₁ c₁ u = alg.pos p₂ c₂ (Fin.cast (by rw [hp]) u) := by
    rintro _ _ _ _ rfl rfl u
    rfl
  simp only [finalAssign]
  rw [hpos_cast hdrop hlast]
  congr 1

section Metric

variable [MetricSpace X]

/-- Movement cost incurred by `alg` at the single arrival step `(prev, cur)`. -/
noncomputable def stepCost (alg : ItinerantCarAlg cfg) (prev : List X) (cur : X) : ℝ :=
  (applyMoves cfg (alg.startLoc prev cur) (alg.moves prev cur)).2

lemma stepCost_eq (alg : ItinerantCarAlg cfg) (prev : List X) (cur : X) :
    alg.stepCost prev cur = (applyMoves cfg (alg.startLoc prev cur) (alg.moves prev cur)).2 := by
  rfl

/-- Cumulative movement cost of `alg` across the entire arrival sequence `arrivals`. -/
noncomputable def cost (alg : ItinerantCarAlg cfg) (arrivals : List X) : ℝ :=
  ∑ t : Fin arrivals.length, alg.stepCost (arrivals.take t.val) (arrivals.get t)

@[simp]
lemma cost_nil (alg : ItinerantCarAlg cfg) : alg.cost [] = 0 := by
  simp [cost]

lemma cost_concat (alg : ItinerantCarAlg cfg) (prev : List X) (cur : X) :
    alg.cost (prev ++ [cur]) = alg.cost prev + alg.stepCost prev cur := by
  simp only [cost]
  let e : Fin (prev ++ [cur]).length ≃ Fin (prev.length + 1) :=
    finCongr (by simp)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    have hval : (e.symm (Fin.castSucc t)).val = t.val := rfl
    have htake : (prev ++ [cur]).take (e.symm (Fin.castSucc t)).val = prev.take t.val := by
      rw [hval]
      exact List.take_append_of_le_length (Nat.le_of_lt t.isLt)
    have hget : (prev ++ [cur]).get (e.symm (Fin.castSucc t)) = prev.get t := by
      simp [e, List.get_eq_getElem, List.getElem_append_left t.isLt]
    rw [htake, hget]
  · have hval : (e.symm (Fin.last prev.length)).val = prev.length := rfl
    have htake : (prev ++ [cur]).take (e.symm (Fin.last prev.length)).val = prev := by
      rw [hval]
      simp
    have hget : (prev ++ [cur]).get (e.symm (Fin.last prev.length)) = cur := by
      simp [e, List.get_eq_getElem]
    rw [htake, hget]

/-- Validity of an itinerant car algorithm: on every valid arrival prefix, executing `moves`
leaves every car at its declared garage `pos`, and `pos` respects garage capacities. -/
def IsValid (alg : ItinerantCarAlg cfg) : Prop :=
  ∀ (prev : List X) (cur : X), prev.length + 1 ≤ cfg.totalCap →
    (applyMoves cfg (alg.startLoc prev cur) (alg.moves prev cur)).1 =
      (fun u ↦ cfg.garage (alg.pos prev cur u)) ∧
    IsCapFeasible cfg.cap (alg.pos prev cur)

lemma isValid_iff (alg : ItinerantCarAlg cfg) :
    alg.IsValid ↔
      ∀ (prev : List X) (cur : X), prev.length + 1 ≤ cfg.totalCap →
        (applyMoves cfg (alg.startLoc prev cur) (alg.moves prev cur)).1 =
          (fun u ↦ cfg.garage (alg.pos prev cur u)) ∧
        IsCapFeasible cfg.cap (alg.pos prev cur) := by
  rfl

/-- `alg` is `α`-competitive for the Itinerant Car Problem. -/
def IsCompetitive (alg : ItinerantCarAlg cfg) (α : ℝ) : Prop :=
  alg.IsValid ∧
    ∀ arrivals : List X, arrivals.length ≤ cfg.totalCap →
      alg.cost arrivals ≤ α * optCost cfg arrivals

lemma isCompetitive_iff (alg : ItinerantCarAlg cfg) (α : ℝ) :
    alg.IsCompetitive α ↔
      alg.IsValid ∧
        ∀ arrivals : List X, arrivals.length ≤ cfg.totalCap →
          alg.cost arrivals ≤ α * optCost cfg arrivals := by
  rfl

/-- Triangle-inequality lower bound: after any valid prefix `arrivals`, the total cost spent by
an itinerant car algorithm is at least the direct assignment cost of its final configuration. -/
theorem assignmentCost_finalAssign_le_cost (alg : ItinerantCarAlg cfg) (hval : alg.IsValid)
    (arrivals : List X) (hlen : arrivals.length ≤ cfg.totalCap) :
    assignmentCost cfg arrivals (alg.finalAssign arrivals) ≤ alg.cost arrivals := by
  induction arrivals using List.reverseRecOn with
  | nil =>
    simp [assignmentCost, cost]
  | append_singleton prev cur ih =>
    have hlen_prev : prev.length ≤ cfg.totalCap := by
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    have hlen_step : prev.length + 1 ≤ cfg.totalCap := by
      simpa using hlen
    have hih := ih hlen_prev
    obtain ⟨hloc, _⟩ := hval prev cur hlen_step
    have htri := sum_dist_le_applyMoves_cost cfg (alg.startLoc prev cur) (alg.moves prev cur)
    have hstep : ∑ u : Fin (prev.length + 1),
        dist (alg.startLoc prev cur u) (cfg.garage (alg.pos prev cur u)) ≤
          alg.stepCost prev cur := by
      simpa [stepCost, hloc] using htri
    rw [Fin.sum_univ_castSucc] at hstep
    simp only [startLoc, Fin.snoc_castSucc, Fin.snoc_last] at hstep
    rw [cost_concat]
    have hrew : assignmentCost cfg (prev ++ [cur]) (alg.finalAssign (prev ++ [cur])) =
        ∑ t : Fin prev.length,
          dist (prev.get t) (cfg.garage (alg.pos prev cur (Fin.castSucc t))) +
        dist cur (cfg.garage (alg.pos prev cur (Fin.last prev.length))) := by
      simp only [assignmentCost]
      let e : Fin (prev ++ [cur]).length ≃ Fin (prev.length + 1) :=
        finCongr (by simp)
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro t _
        have hget : (prev ++ [cur]).get (e.symm (Fin.castSucc t)) = prev.get t := by
          simp [e, List.get_eq_getElem, List.getElem_append_left t.isLt]
        have hpos : alg.finalAssign (prev ++ [cur]) (e.symm (Fin.castSucc t)) =
            alg.pos prev cur (Fin.castSucc t) := by
          rw [finalAssign_concat]
          congr 1
        rw [hget, hpos]
      · have hget : (prev ++ [cur]).get (e.symm (Fin.last prev.length)) = cur := by
          simp [e, List.get_eq_getElem]
        have hpos : alg.finalAssign (prev ++ [cur]) (e.symm (Fin.last prev.length)) =
            alg.pos prev cur (Fin.last prev.length) := by
          rw [finalAssign_concat]
          congr 1
        rw [hget, hpos]
    rw [hrew]
    have hsum_tri : ∑ t : Fin prev.length,
        dist (prev.get t) (cfg.garage (alg.pos prev cur (Fin.castSucc t))) ≤
        assignmentCost cfg prev (alg.finalAssign prev) +
        ∑ t : Fin prev.length,
          dist (cfg.garage (alg.finalAssign prev t))
            (cfg.garage (alg.pos prev cur (Fin.castSucc t))) := by
      rw [assignmentCost, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ ↦ dist_triangle _ _ _
    linarith

/-- Any valid itinerant car algorithm incurs total movement cost at least `optCost cfg arrivals`
(`main.tex`, Section 1.2: offline optimal costs for OTP and ICP coincide). -/
theorem optCost_le_cost (alg : ItinerantCarAlg cfg) (hval : alg.IsValid)
    (arrivals : List X) (hlen : arrivals.length ≤ cfg.totalCap) :
    optCost cfg arrivals ≤ alg.cost arrivals := by
  have hfeas : IsFeasibleAssignment cfg arrivals (alg.finalAssign arrivals) := by
    cases arrivals using List.reverseRecOn with
    | nil =>
      intro g
      simp [assignedCount]
    | append_singleton prev cur =>
      have hlen_step : prev.length + 1 ≤ cfg.totalCap := by simpa using hlen
      have hcap := (hval prev cur hlen_step).2
      intro g
      have hcard : assignedCount (alg.finalAssign (prev ++ [cur])) g =
          assignedCount (alg.pos prev cur) g := by
        simp only [assignedCount]
        let e : Fin (prev ++ [cur]).length ≃ Fin (prev.length + 1) := finCongr (by simp)
        refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rw [← ht, finalAssign_concat]
          rfl
        · intro t₁ _ t₂ _ h
          exact e.injective h
        · intro s hs
          refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          rw [finalAssign_concat]
          simpa [e] using hs
      rw [hcard]
      exact hcap g
  exact (optCost_le cfg arrivals hfeas).trans
    (alg.assignmentCost_finalAssign_le_cost hval arrivals hlen)

/-- Every deterministic online transportation algorithm embeds as an itinerant car algorithm
with identical movement cost (`main.tex`, Section 1.2). -/
def ofOnlineTransportation (alg : OnlineTransportationAlg cfg) : ItinerantCarAlg cfg where
  moves prev cur := [(Fin.last prev.length, alg.choose prev cur)]
  pos prev cur := alg.run (prev ++ [cur]) ∘ Fin.cast (by simp)

lemma ofOnlineTransportation_isValid (alg : OnlineTransportationAlg cfg)
    (hfeas : alg.IsFeasible) :
    (ofOnlineTransportation alg).IsValid := by
  intro prev cur hlen
  have hlen' : (prev ++ [cur]).length ≤ cfg.totalCap := by simpa using hlen
  have hrun_feas := hfeas (prev ++ [cur]) hlen'
  have hpos_eq : ∀ t : Fin prev.length,
      (ofOnlineTransportation alg).finalAssign prev t =
        (ofOnlineTransportation alg).pos prev cur (Fin.castSucc t) := by
    intro t
    cases prev using List.reverseRecOn with
    | nil => exact Fin.elim0 t
    | append_singleton p a =>
      rw [finalAssign_concat]
      simp only [ofOnlineTransportation, Function.comp_apply, OnlineTransportationAlg.run]
      have htake₁ : (p ++ [a]).take t.val = ((p ++ [a]) ++ [cur]).take t.val :=
        (List.take_append_of_le_length (Nat.le_of_lt t.isLt)).symm
      have hget₁ : (p ++ [a]).get t =
          ((p ++ [a]) ++ [cur]).get (Fin.cast (by simp) (Fin.castSucc t)) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact (List.getElem_append_left t.isLt).symm
      have hcast_eq :
          Fin.cast (by simp : p.length + 1 = (p ++ [a]).length)
            (Fin.cast (by simp : (p ++ [a]).length = p.length + 1) t) = t := by
        ext
        rfl
      rw [hcast_eq]
      simp only [Fin.val_cast, Fin.val_castSucc, htake₁, hget₁]
  constructor
  · simp only [ofOnlineTransportation, applyMoves, startLoc]
    funext u
    refine Fin.lastCases ?_ ?_ u
    · simp only [Function.update_self, Function.comp_apply, OnlineTransportationAlg.run]
      have htake : (prev ++ [cur]).take prev.length = prev := by simp
      simp [htake, List.get_eq_getElem]
    · intro t
      rw [Function.update_of_ne (Fin.castSucc_ne_last t), Fin.snoc_castSucc]
      exact congrArg cfg.garage (hpos_eq t)
  · intro g
    have hcard : assignedCount ((ofOnlineTransportation alg).pos prev cur) g =
        assignedCount (alg.run (prev ++ [cur])) g :=
      assignedCount_comp_cast (by simp : prev.length + 1 = (prev ++ [cur]).length)
        (alg.run (prev ++ [cur])) g
    rw [hcard]
    exact hrun_feas g

lemma ofOnlineTransportation_cost (alg : OnlineTransportationAlg cfg) (arrivals : List X) :
    (ofOnlineTransportation alg).cost arrivals = alg.cost arrivals := by
  simp only [cost, stepCost, ofOnlineTransportation, applyMoves, add_zero,
    OnlineTransportationAlg.cost, assignmentCost, OnlineTransportationAlg.run, startLoc,
    Fin.snoc_last]

end Metric

end ItinerantCarAlg

end Papers.arxiv_2508_08381
