module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring Temporal Graphs
   with Frequent and Regular Edges", arXiv:2505.14046, https://arxiv.org/abs/2505.14046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Temporal Graph Exploration with Frequent and Regular Edges

This module formalizes Section 2 (`sec:prelims`) of Duncan Adamson, *"Exploring Temporal Graphs
with Frequent and Regular Edges"* (`arXiv:2505.14046`).

## Main definitions

- `TemporalGraph`, `DirTemporalGraph`: undirected and directed temporal graphs with lifetime `T`
  and snapshots indexed by `Fin T` (where `i : Fin T` represents 1-indexed timestep `i.val + 1`).
- `TemporalGraph.underlyingGraph`, `DirTemporalGraph.underlyingGraph`,
  `DirTemporalGraph.underlyingSimpleGraph`: static underlying graphs.
- `TemporalGraph.IsEdgeFrequent`, `TemporalGraph.edgeFrequency`, `TemporalGraph.IsFrequent` and
  directed counterparts: edge frequency `f_e` and `f`-frequent temporal graphs.
- `TemporalGraph.IsEdgeRegular`, `TemporalGraph.edgeRegularity`, `TemporalGraph.IsRegular`,
  `TemporalGraph.IsLocalThreePointRegular` and directed counterparts: edge regularity `r_e` and
  `r`-regular temporal graphs.
- `TemporalStep`, `TemporalWalk`, `DirTemporalWalk`: strict-time temporal walks, arrival-time
  length `|W|`, and vertex exploration.
- `TemporalExplorationDecide`, `HasExplorationWithin`, `IsFastestExploration`: Problem 1
  (`prob:exploration_problem_decide`) and Problem 2 (`prob:exploration_problem_optimise`).
- `TemporalGraph.IsFrequencyMST`: frequency-weighted minimum spanning trees via
  `SimpleGraph.IsMST`.

## Main results

- `TemporalGraph.edgeFrequency_le_edgeRegularity`, `TemporalGraph.IsRegular.isFrequent`: every
  `r`-regular temporal graph is `r`-frequent (with directed counterparts).
- `TemporalGraph.isLocalThreePointRegular_iff_isEdgeRegular`: equivalence of the Section 1 and
  Section 2 regularity definitions whenever `3 * r ≤ T`.
-/

public section

namespace Papers.arxiv_2505_14046

/-! ### Generic Window-Coverage and Periodicity Helpers -/

/-- A Boolean/propositional schedule `P : Fin T → Prop` has an inactive run of length `k` if
there exist `k` consecutive timesteps in `[0, T)` on which `P` never holds. -/
@[expose] def HasInactiveRun {T : ℕ} (P : Fin T → Prop) (k : ℕ) : Prop :=
  ∃ t : ℕ, t + k ≤ T ∧ ∀ i : Fin T, t ≤ i.val → i.val < t + k → ¬ P i

/-- A schedule `P : Fin T → Prop` is `f`-frequent if `1 ≤ f` and every window of `f` consecutive
timesteps contains at least one timestep satisfying `P`. -/
@[expose] def IsScheduleFrequent {T : ℕ} (P : Fin T → Prop) (f : ℕ) : Prop :=
  1 ≤ f ∧ ∀ t : ℕ, t + f ≤ T → ∃ i : Fin T, t ≤ i.val ∧ i.val < t + f ∧ P i

/-- Equivalence between window coverage and absence of an inactive run of length `f`. -/
theorem isScheduleFrequent_iff_not_hasInactiveRun {T : ℕ} {P : Fin T → Prop} {f : ℕ} :
    IsScheduleFrequent P f ↔ 1 ≤ f ∧ ¬ HasInactiveRun P f := by
  classical
  constructor
  · rintro ⟨hf, hcov⟩
    refine ⟨hf, ?_⟩
    rintro ⟨t, ht, hrun⟩
    obtain ⟨i, hti, hit, hPi⟩ := hcov t ht
    exact hrun i hti hit hPi
  · rintro ⟨hf, hno⟩
    refine ⟨hf, fun t ht => ?_⟩
    by_contra h
    push Not at h
    exact hno ⟨t, ht, h⟩

/-- Monotonicity of `IsScheduleFrequent` in the window bound `f`. -/
theorem IsScheduleFrequent.mono {T : ℕ} {P : Fin T → Prop} {f₁ f₂ : ℕ}
    (h : IsScheduleFrequent P f₁) (hle : f₁ ≤ f₂) : IsScheduleFrequent P f₂ := by
  refine ⟨le_trans h.1 hle, fun t ht => ?_⟩
  obtain ⟨i, hti, hit, hPi⟩ := h.2 t (by omega)
  exact ⟨i, hti, by omega, hPi⟩

/-- Any schedule that holds at least once is `T`-frequent. -/
theorem isScheduleFrequent_lifetime {T : ℕ} {P : Fin T → Prop} (h : ∃ i : Fin T, P i) :
    IsScheduleFrequent P T := by
  obtain ⟨i, hPi⟩ := h
  refine ⟨Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i), fun t ht => ?_⟩
  have ht0 : t = 0 := by omega
  subst ht0
  exact ⟨i, Nat.zero_le _, by simp, hPi⟩

/-- A schedule `P : Fin T → Prop` is `r`-regular (periodic of period `r`) if `1 ≤ r` and `P`
repeats every `r` timesteps across `[0, T)`. -/
@[expose] def IsScheduleRegular {T : ℕ} (P : Fin T → Prop) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∀ i j : Fin T, i.val + r = j.val → (P i ↔ P j)

/-- The three-point local regularity predicate from Section 2 (`t ∈ [r + 1, T - r]`). -/
@[expose] def IsScheduleThreePointRegular {T : ℕ} (P : Fin T → Prop) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∀ i j k : Fin T, i.val + r = j.val → j.val + r = k.val →
    ((P i ↔ P j) ∧ (P j ↔ P k))

/-- Regularity implies three-point local regularity unconditionally. -/
theorem IsScheduleRegular.toThreePoint {T : ℕ} {P : Fin T → Prop} {r : ℕ}
    (h : IsScheduleRegular P r) : IsScheduleThreePointRegular P r :=
  ⟨h.1, fun i j k hij hjk => ⟨h.2 i j hij, h.2 j k hjk⟩⟩

/-- When `3 * r ≤ T`, three-point local regularity is equivalent to full `r`-regularity. -/
theorem isScheduleThreePointRegular_iff_isScheduleRegular {T : ℕ} {P : Fin T → Prop} {r : ℕ}
    (hT : 3 * r ≤ T) :
    IsScheduleThreePointRegular P r ↔ IsScheduleRegular P r := by
  constructor
  · rintro ⟨hr, h3⟩
    refine ⟨hr, fun i j hij => ?_⟩
    by_cases hhi : j.val + r < T
    · exact (h3 i j ⟨j.val + r, hhi⟩ hij rfl).1
    · have hlo : r ≤ i.val := by omega
      exact (h3 ⟨i.val - r, by omega⟩ i j (by dsimp; omega) hij).2
  · exact IsScheduleRegular.toThreePoint

/-- In an `r`-regular schedule, truth depends only on the residue class modulo `r`. -/
theorem IsScheduleRegular.iff_of_mod_eq {T : ℕ} {P : Fin T → Prop} {r : ℕ}
    (hreg : IsScheduleRegular P r) {i j : Fin T} (hmod : i.val % r = j.val % r) :
    P i ↔ P j := by
  have hstep : ∀ q (a : Fin T) (ha : a.val + q * r < T), P a ↔ P ⟨a.val + q * r, ha⟩ := by
    intro q
    induction q with
    | zero => intro a ha; simp
    | succ q ih =>
      intro a ha
      have ha' : a.val + q * r < T := by
        rw [Nat.add_mul, Nat.one_mul] at ha
        omega
      have h1 := ih a ha'
      have h2 := hreg.2 ⟨a.val + q * r, ha'⟩ ⟨a.val + (q + 1) * r, ha⟩ (by dsimp; ring)
      exact h1.trans h2
  have hlt_or_ge := le_total i.val j.val
  rcases hlt_or_ge with hle | hle
  · have hdiv : r ∣ (j.val - i.val) := (Nat.modEq_iff_dvd' hle).mp hmod
    obtain ⟨q, hq⟩ := hdiv
    have hqr : i.val + q * r = j.val := by
      have : r * q = q * r := Nat.mul_comm r q
      omega
    have hj : j = ⟨i.val + q * r, hqr ▸ j.isLt⟩ := by
      ext; exact hqr.symm
    rw [hj]
    exact hstep q i (hqr ▸ j.isLt)
  · have hdiv : r ∣ (i.val - j.val) := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    obtain ⟨q, hq⟩ := hdiv
    have hqr : j.val + q * r = i.val := by
      have : r * q = q * r := Nat.mul_comm r q
      omega
    have hi : i = ⟨j.val + q * r, hqr ▸ i.isLt⟩ := by
      ext; exact hqr.symm
    rw [hi]
    exact (hstep q j (hqr ▸ i.isLt)).symm

/-- Every `r`-regular schedule that holds at least once is `r`-frequent. -/
theorem IsScheduleRegular.isScheduleFrequent {T : ℕ} {P : Fin T → Prop} {r : ℕ}
    (hreg : IsScheduleRegular P r) (hne : ∃ i₀ : Fin T, P i₀) :
    IsScheduleFrequent P r := by
  obtain ⟨i₀, hPi₀⟩ := hne
  refine ⟨hreg.1, fun t ht => ?_⟩
  have hrpos : 0 < r := hreg.1
  let d : ℕ := (i₀.val % r + r - t % r) % r
  have hd_lt : d < r := Nat.mod_lt _ hrpos
  have htd_lt : t + d < T := by omega
  refine ⟨⟨t + d, htd_lt⟩, Nat.le_add_right t d, Nat.add_lt_add_left hd_lt t, ?_⟩
  apply (hreg.iff_of_mod_eq _).mp hPi₀
  have ht_lt : t % r < r := Nat.mod_lt t hrpos
  have hi_lt : i₀.val % r < r := Nat.mod_lt i₀.val hrpos
  have hmod : (t + d) % r = (t % r + (i₀.val % r + r - t % r)) % r := by
    simp [d, Nat.add_mod]
  have h3 : t % r + (i₀.val % r + r - t % r) = i₀.val % r + r := by omega
  change i₀.val % r = (t + d) % r
  rw [hmod, h3, Nat.add_mod_right, Nat.mod_mod]

/-- Minimum frequency of a schedule `P : Fin T → Prop` (or `0` if `P` never holds). -/
noncomputable def scheduleFrequency {T : ℕ} (P : Fin T → Prop) : ℕ := by
  classical
  exact if h : ∃ i : Fin T, P i then Nat.find ⟨T, isScheduleFrequent_lifetime h⟩ else 0

/-- If `P` holds at some timestep, `scheduleFrequency P` satisfies `IsScheduleFrequent`. -/
theorem isScheduleFrequent_scheduleFrequency {T : ℕ} {P : Fin T → Prop} (h : ∃ i : Fin T, P i) :
    IsScheduleFrequent P (scheduleFrequency P) := by
  classical
  unfold scheduleFrequency
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec ⟨T, isScheduleFrequent_lifetime h⟩

/-- If `P` holds at some timestep, `1 ≤ scheduleFrequency P`. -/
theorem one_le_scheduleFrequency {T : ℕ} {P : Fin T → Prop} (h : ∃ i : Fin T, P i) :
    1 ≤ scheduleFrequency P :=
  (isScheduleFrequent_scheduleFrequency h).1

/-- If `P` holds at some timestep, `scheduleFrequency P ≤ T`. -/
theorem scheduleFrequency_le_lifetime {T : ℕ} {P : Fin T → Prop} (h : ∃ i : Fin T, P i) :
    scheduleFrequency P ≤ T := by
  classical
  unfold scheduleFrequency
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_min' ⟨T, isScheduleFrequent_lifetime h⟩ (isScheduleFrequent_lifetime h)

/-- Minimality: if `IsScheduleFrequent P f` and `P` holds at some timestep, then
`scheduleFrequency P ≤ f`. -/
theorem scheduleFrequency_le_of_isScheduleFrequent {T : ℕ} {P : Fin T → Prop} {f : ℕ}
    (h : ∃ i : Fin T, P i) (hf : IsScheduleFrequent P f) :
    scheduleFrequency P ≤ f := by
  classical
  unfold scheduleFrequency
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_min' ⟨T, isScheduleFrequent_lifetime h⟩ hf

/-- No smaller positive integer than `scheduleFrequency P` satisfies `IsScheduleFrequent`. -/
theorem not_isScheduleFrequent_of_lt_scheduleFrequency {T : ℕ} {P : Fin T → Prop} {f : ℕ}
    (h : ∃ i : Fin T, P i) (hlt : f < scheduleFrequency P) :
    ¬ IsScheduleFrequent P f := by
  classical
  unfold scheduleFrequency at hlt
  rw [dite_eq_left_of_eq_true (eq_true h)] at hlt
  exact Nat.find_min ⟨T, isScheduleFrequent_lifetime h⟩ hlt

/-- Characterization: when `P` holds at least once, `scheduleFrequency P ≤ f` iff
`IsScheduleFrequent P f`. -/
theorem scheduleFrequency_le_iff {T : ℕ} {P : Fin T → Prop} {f : ℕ} (h : ∃ i : Fin T, P i) :
    scheduleFrequency P ≤ f ↔ IsScheduleFrequent P f :=
  ⟨fun hle => (isScheduleFrequent_scheduleFrequency h).mono hle,
   scheduleFrequency_le_of_isScheduleFrequent h⟩

/-- If `P` holds at least once and has an inactive run of length `k`, then
`k + 1 ≤ scheduleFrequency P`. -/
theorem add_one_le_scheduleFrequency_of_hasInactiveRun {T : ℕ} {P : Fin T → Prop} {k : ℕ}
    (h : ∃ i : Fin T, P i) (hrun : HasInactiveRun P k) :
    k + 1 ≤ scheduleFrequency P := by
  by_contra hlt
  have hle : scheduleFrequency P ≤ k := by omega
  have hf := (isScheduleFrequent_scheduleFrequency h).mono hle
  exact (isScheduleFrequent_iff_not_hasInactiveRun.mp hf).2 hrun

private theorem isScheduleRegular_lifetime {T : ℕ} {P : Fin T → Prop} (hT : 1 ≤ T) :
    IsScheduleRegular P T :=
  ⟨hT, fun i j hij => absurd j.isLt (by omega)⟩

/-- Minimum regularity of a schedule `P : Fin T → Prop` (or `0` if `T = 0`). -/
noncomputable def scheduleRegularity {T : ℕ} (P : Fin T → Prop) : ℕ := by
  classical
  exact if h : 1 ≤ T then Nat.find ⟨T, isScheduleRegular_lifetime (P := P) h⟩ else 0

/-- When `1 ≤ T`, `scheduleRegularity P` satisfies `IsScheduleRegular`. -/
theorem isScheduleRegular_scheduleRegularity {T : ℕ} {P : Fin T → Prop} (hT : 1 ≤ T) :
    IsScheduleRegular P (scheduleRegularity P) := by
  classical
  unfold scheduleRegularity
  rw [dite_eq_left_of_eq_true (eq_true hT)]
  exact Nat.find_spec ⟨T, isScheduleRegular_lifetime (P := P) hT⟩

/-- Minimality of `scheduleRegularity`. -/
theorem scheduleRegularity_le_of_isScheduleRegular {T : ℕ} {P : Fin T → Prop} {r : ℕ}
    (hT : 1 ≤ T) (hr : IsScheduleRegular P r) :
    scheduleRegularity P ≤ r := by
  classical
  unfold scheduleRegularity
  rw [dite_eq_left_of_eq_true (eq_true hT)]
  exact Nat.find_min' ⟨T, isScheduleRegular_lifetime (P := P) hT⟩ hr

/-- Every schedule that holds at least once has `scheduleFrequency P ≤ scheduleRegularity P`. -/
theorem scheduleFrequency_le_scheduleRegularity {T : ℕ} {P : Fin T → Prop}
    (h : ∃ i : Fin T, P i) :
    scheduleFrequency P ≤ scheduleRegularity P := by
  obtain ⟨i₀, hi₀⟩ := h
  have hT : 1 ≤ T := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i₀)
  exact scheduleFrequency_le_of_isScheduleFrequent ⟨i₀, hi₀⟩
    ((isScheduleRegular_scheduleRegularity hT).isScheduleFrequent ⟨i₀, hi₀⟩)

/-! ### Undirected Temporal Graphs -/

/-- An undirected temporal graph `G = (V, E_1, ..., E_T)` with shared vertex set `V` and
lifetime `T`, where `snapshot i` is the undirected simple graph active at 1-indexed timestep
`i.val + 1`. -/
@[ext]
structure TemporalGraph (V : Type*) where
  /-- The number of timesteps `T`. -/
  lifetime : ℕ
  /-- The active simple graph at timestep `i.val + 1`. -/
  snapshot : Fin lifetime → SimpleGraph V

namespace TemporalGraph

variable {V : Type*} (G : TemporalGraph V)

/-- Standing assumption (Section 2): every timestep contains at least one active edge. -/
@[expose] def HasNonemptySnapshots : Prop :=
  ∀ t : Fin G.lifetime, (G.snapshot t).edgeSet.Nonempty

/-- The static underlying graph `U(G) = (V, ⋃_{t} E_t)`. -/
@[expose] def underlyingGraph : SimpleGraph V where
  Adj u v := ∃ t : Fin G.lifetime, (G.snapshot t).Adj u v
  symm := ⟨fun _ _ ⟨t, h⟩ => ⟨t, h.symm⟩⟩
  loopless := ⟨fun v ⟨t, h⟩ => (G.snapshot t).loopless.irrefl v h⟩

/-- Adjacency in `U(G)` holds iff the pair is adjacent in some snapshot. -/
theorem underlyingGraph_adj_iff (u v : V) :
    G.underlyingGraph.Adj u v ↔ ∃ t : Fin G.lifetime, (G.snapshot t).Adj u v :=
  Iff.rfl

/-- An undirected edge belongs to `U(G)` iff it belongs to some snapshot. -/
theorem mem_underlyingGraph_edgeSet_iff (e : Sym2 V) :
    e ∈ G.underlyingGraph.edgeSet ↔ ∃ t : Fin G.lifetime, e ∈ (G.snapshot t).edgeSet := by
  induction e using Sym2.ind with
  | _ u v => simp [SimpleGraph.mem_edgeSet, underlyingGraph_adj_iff]

/-- Every snapshot is a spanning subgraph of the underlying graph. -/
theorem snapshot_le_underlyingGraph (t : Fin G.lifetime) :
    G.snapshot t ≤ G.underlyingGraph :=
  fun _ _ h => ⟨t, h⟩

/-- A temporal graph is connected if its underlying graph is connected. -/
@[expose] def IsConnected : Prop :=
  G.underlyingGraph.Connected

/-- A temporal graph is always connected if every snapshot is connected. -/
@[expose] def IsAlwaysConnected : Prop :=
  ∀ t : Fin G.lifetime, (G.snapshot t).Connected

/-- Edge `e` is `f`-frequent in `G` if `1 ≤ f` and `e` is active at least once in every window
of `f` consecutive timesteps. -/
@[expose] def IsEdgeFrequent (e : Sym2 V) (f : ℕ) : Prop :=
  IsScheduleFrequent (fun t : Fin G.lifetime => e ∈ (G.snapshot t).edgeSet) f

/-- The frequency `f_e` of an edge `e` in `G` (minimum `f ≥ 1` such that `e` is active in every
window of `f` consecutive timesteps, or `0` if `e ∉ U(G)`). -/
noncomputable def edgeFrequency (e : Sym2 V) : ℕ :=
  scheduleFrequency (fun t : Fin G.lifetime => e ∈ (G.snapshot t).edgeSet)

/-- `G.edgeFrequency e` equals `scheduleFrequency` of `e`'s activity schedule. -/
theorem edgeFrequency_eq_scheduleFrequency (e : Sym2 V) :
    G.edgeFrequency e =
      scheduleFrequency (fun t : Fin G.lifetime => e ∈ (G.snapshot t).edgeSet) := by
  unfold edgeFrequency
  rfl

/-- For `e ∈ U(G)`, `G.edgeFrequency e` is a valid frequency bound for `e`. -/
theorem isEdgeFrequent_edgeFrequency {e : Sym2 V} (he : e ∈ G.underlyingGraph.edgeSet) :
    G.IsEdgeFrequent e (G.edgeFrequency e) :=
  isScheduleFrequent_scheduleFrequency ((G.mem_underlyingGraph_edgeSet_iff e).mp he)

/-- For `e ∈ U(G)`, `1 ≤ G.edgeFrequency e`. -/
theorem one_le_edgeFrequency {e : Sym2 V} (he : e ∈ G.underlyingGraph.edgeSet) :
    1 ≤ G.edgeFrequency e :=
  one_le_scheduleFrequency ((G.mem_underlyingGraph_edgeSet_iff e).mp he)

/-- For `e ∈ U(G)`, `G.edgeFrequency e ≤ G.lifetime`. -/
theorem edgeFrequency_le_lifetime {e : Sym2 V} (he : e ∈ G.underlyingGraph.edgeSet) :
    G.edgeFrequency e ≤ G.lifetime :=
  scheduleFrequency_le_lifetime ((G.mem_underlyingGraph_edgeSet_iff e).mp he)

/-- Minimality of `edgeFrequency`. -/
theorem edgeFrequency_le_of_isEdgeFrequent {e : Sym2 V} {f : ℕ}
    (he : e ∈ G.underlyingGraph.edgeSet) (hf : G.IsEdgeFrequent e f) :
    G.edgeFrequency e ≤ f :=
  scheduleFrequency_le_of_isScheduleFrequent ((G.mem_underlyingGraph_edgeSet_iff e).mp he) hf

/-- A temporal graph is `f`-frequent if every edge of `U(G)` has frequency at most `f`. -/
@[expose] def IsFrequent (f : ℕ) : Prop :=
  ∀ e ∈ G.underlyingGraph.edgeSet, G.edgeFrequency e ≤ f

/-- Equivalent window-coverage characterization of `IsFrequent`. -/
theorem isFrequent_iff_forall_isEdgeFrequent {f : ℕ} :
    G.IsFrequent f ↔ ∀ e ∈ G.underlyingGraph.edgeSet, G.IsEdgeFrequent e f := by
  constructor
  · intro h e he
    exact (scheduleFrequency_le_iff ((G.mem_underlyingGraph_edgeSet_iff e).mp he)).mp (h e he)
  · intro h e he
    exact G.edgeFrequency_le_of_isEdgeFrequent he (h e he)

/-- Edge `e` is `r`-regular in `G` (Introduction, Section 1): `1 ≤ r` and for all `t`,
`e ∈ E_t ↔ e ∈ E_{t + r}`. -/
@[expose] def IsEdgeRegular (e : Sym2 V) (r : ℕ) : Prop :=
  IsScheduleRegular (fun t : Fin G.lifetime => e ∈ (G.snapshot t).edgeSet) r

/-- The three-point local regularity predicate from Section 2 (`t ∈ [r + 1, T - r]`). -/
@[expose] def IsLocalThreePointRegular (e : Sym2 V) (r : ℕ) : Prop :=
  IsScheduleThreePointRegular (fun t : Fin G.lifetime => e ∈ (G.snapshot t).edgeSet) r

/-- When `3 * r ≤ G.lifetime`, three-point local regularity agrees with full `r`-regularity. -/
theorem isLocalThreePointRegular_iff_isEdgeRegular {e : Sym2 V} {r : ℕ}
    (hT : 3 * r ≤ G.lifetime) :
    G.IsLocalThreePointRegular e r ↔ G.IsEdgeRegular e r :=
  isScheduleThreePointRegular_iff_isScheduleRegular hT

/-- The regularity `r_e` of an edge `e` in `G`. -/
noncomputable def edgeRegularity (e : Sym2 V) : ℕ :=
  scheduleRegularity (fun t : Fin G.lifetime => e ∈ (G.snapshot t).edgeSet)

/-- Minimality of `edgeRegularity`. -/
theorem edgeRegularity_le_of_isEdgeRegular {e : Sym2 V} {r : ℕ}
    (he : e ∈ G.underlyingGraph.edgeSet) (hr : G.IsEdgeRegular e r) :
    G.edgeRegularity e ≤ r := by
  obtain ⟨t, _⟩ := (G.mem_underlyingGraph_edgeSet_iff e).mp he
  exact scheduleRegularity_le_of_isScheduleRegular
    (Nat.pos_of_ne_zero (by have := t.isLt; omega)) hr

/-- A temporal graph is `r`-regular if every edge of `U(G)` has regularity at most `r`. -/
@[expose] def IsRegular (r : ℕ) : Prop :=
  ∀ e ∈ G.underlyingGraph.edgeSet, G.edgeRegularity e ≤ r

/-- Observation (Section 2): for every edge `e ∈ U(G)`, `f_e ≤ r_e`. -/
theorem edgeFrequency_le_edgeRegularity {e : Sym2 V} (he : e ∈ G.underlyingGraph.edgeSet) :
    G.edgeFrequency e ≤ G.edgeRegularity e :=
  scheduleFrequency_le_scheduleRegularity ((G.mem_underlyingGraph_edgeSet_iff e).mp he)

/-- Every `r`-regular temporal graph is `r`-frequent. -/
theorem IsRegular.isFrequent {G : TemporalGraph V} {r : ℕ} (h : G.IsRegular r) :
    G.IsFrequent r :=
  fun e he => le_trans (G.edgeFrequency_le_edgeRegularity he) (h e he)

/-- `T` is a minimum-weight spanning tree of the frequency-weighted underlying graph `FW(G)`. -/
@[expose] def IsFrequencyMST (T : SimpleGraph V) : Prop :=
  G.underlyingGraph.IsMST G.edgeFrequency T

/-- Total frequency weight `∑_{e ∈ E(T)} f_e` of a spanning subgraph `T`. -/
noncomputable def frequencyWeightSum (T : SimpleGraph V) : ℕ :=
  T.edgeWeightSum G.edgeFrequency

end TemporalGraph

/-! ### Directed Temporal Graphs -/

/-- A directed temporal graph `G = (V, E_1, ..., E_T)` with shared vertex set `V` and lifetime
`T`, where `snapshot i : Digraph V` is the directed snapshot at 1-indexed timestep `i.val + 1`. -/
@[ext]
structure DirTemporalGraph (V : Type*) where
  /-- The number of timesteps `T`. -/
  lifetime : ℕ
  /-- The active directed graph at timestep `i.val + 1`. -/
  snapshot : Fin lifetime → Digraph V

namespace DirTemporalGraph

variable {V : Type*} (G : DirTemporalGraph V)

/-- Standing assumption (Section 2): every timestep contains at least one active directed edge. -/
@[expose] def HasNonemptySnapshots : Prop :=
  ∀ t : Fin G.lifetime, ∃ u v : V, (G.snapshot t).Adj u v

/-- A directed temporal graph is loopless if no snapshot contains a self-loop. -/
@[expose] def IsLoopless : Prop :=
  ∀ (t : Fin G.lifetime) (v : V), ¬ (G.snapshot t).Adj v v

/-- The static directed underlying graph `U(G) = (V, ⋃_{t} E_t)`. -/
@[expose] def underlyingGraph : Digraph V where
  Adj u v := ∃ t : Fin G.lifetime, (G.snapshot t).Adj u v

/-- Adjacency in `U(G)` holds iff the directed arc is active in some snapshot. -/
theorem underlyingGraph_adj_iff (u v : V) :
    G.underlyingGraph.Adj u v ↔ ∃ t : Fin G.lifetime, (G.snapshot t).Adj u v :=
  Iff.rfl

/-- A directed temporal graph is symmetric if `U(G)` is a symmetric directed graph
(`(u, v) ∈ U(G) ↔ (v, u) ∈ U(G)`). -/
@[expose] def IsSymmetric : Prop :=
  ∀ u v : V, G.underlyingGraph.Adj u v ↔ G.underlyingGraph.Adj v u

/-- The undirected simple graph obtained from a symmetric directed temporal graph `G` by pairing
opposite arcs between distinct vertices. -/
@[expose] def underlyingSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.underlyingGraph.Adj u v ∧ G.underlyingGraph.Adj v u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- On a loopless symmetric directed temporal graph, adjacency in `underlyingSimpleGraph` coincides
with adjacency in `underlyingGraph`. -/
theorem underlyingSimpleGraph_adj_iff (hsymm : G.IsSymmetric) (hloop : G.IsLoopless) (u v : V) :
    G.underlyingSimpleGraph.Adj u v ↔ G.underlyingGraph.Adj u v := by
  constructor
  · exact fun h => h.2.1
  · intro huv
    refine ⟨?_, huv, (hsymm u v).mp huv⟩
    rintro rfl
    obtain ⟨t, ht⟩ := huv
    exact hloop t u ht

/-- The undirected (weak) simple graph associated with snapshot `t`. -/
@[expose] def weakSnapshot (t : Fin G.lifetime) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((G.snapshot t).Adj u v ∨ (G.snapshot t).Adj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every weak snapshot is a subgraph of `underlyingSimpleGraph` when `G` is symmetric. -/
theorem weakSnapshot_le_underlyingSimpleGraph (hsymm : G.IsSymmetric) (t : Fin G.lifetime) :
    G.weakSnapshot t ≤ G.underlyingSimpleGraph := by
  intro u v ⟨hne, h⟩
  rcases h with huv | hvu
  · have h' : G.underlyingGraph.Adj u v := ⟨t, huv⟩
    exact ⟨hne, h', (hsymm u v).mp h'⟩
  · have h' : G.underlyingGraph.Adj v u := ⟨t, hvu⟩
    exact ⟨hne, (hsymm v u).mp h', h'⟩

/-- A directed temporal graph is always weakly connected if every snapshot is weakly connected. -/
@[expose] def IsAlwaysWeaklyConnected : Prop :=
  ∀ t : Fin G.lifetime, (G.weakSnapshot t).Connected

/-- Directed arc `(u, v)` is `f`-frequent in `G`. -/
@[expose] def IsArcFrequent (u v : V) (f : ℕ) : Prop :=
  IsScheduleFrequent (fun t : Fin G.lifetime => (G.snapshot t).Adj u v) f

/-- Characterization of `IsArcFrequent` via absence of inactive runs of length `f`. -/
theorem isArcFrequent_iff_not_hasInactiveRun {u v : V} {f : ℕ} :
    G.IsArcFrequent u v f ↔
      1 ≤ f ∧ ¬ HasInactiveRun (fun t : Fin G.lifetime => (G.snapshot t).Adj u v) f :=
  isScheduleFrequent_iff_not_hasInactiveRun

/-- Frequency `f_{(u, v)}` of directed arc `(u, v)` in `G`. -/
noncomputable def arcFrequency (u v : V) : ℕ :=
  scheduleFrequency (fun t : Fin G.lifetime => (G.snapshot t).Adj u v)

/-- `G.arcFrequency u v` equals `scheduleFrequency` of `(u, v)`'s activity schedule. -/
theorem arcFrequency_eq_scheduleFrequency (u v : V) :
    G.arcFrequency u v = scheduleFrequency (fun t : Fin G.lifetime => (G.snapshot t).Adj u v) := by
  unfold arcFrequency
  rfl

/-- For `(u, v) ∈ U(G)`, `G.arcFrequency u v` satisfies `IsArcFrequent`. -/
theorem isArcFrequent_arcFrequency {u v : V} (h : G.underlyingGraph.Adj u v) :
    G.IsArcFrequent u v (G.arcFrequency u v) :=
  isScheduleFrequent_scheduleFrequency h

/-- Minimality of `arcFrequency`. -/
theorem arcFrequency_le_of_isArcFrequent {u v : V} {f : ℕ}
    (h : G.underlyingGraph.Adj u v) (hf : G.IsArcFrequent u v f) :
    G.arcFrequency u v ≤ f :=
  scheduleFrequency_le_of_isScheduleFrequent h hf

/-- A directed temporal graph is `f`-frequent if every arc of `U(G)` has frequency at most `f`. -/
@[expose] def IsFrequent (f : ℕ) : Prop :=
  ∀ u v : V, G.underlyingGraph.Adj u v → G.arcFrequency u v ≤ f

/-- Equivalent window-coverage characterization of `DirTemporalGraph.IsFrequent`. -/
theorem isFrequent_iff_forall_isArcFrequent {f : ℕ} :
    G.IsFrequent f ↔ ∀ u v : V, G.underlyingGraph.Adj u v → G.IsArcFrequent u v f := by
  constructor
  · intro h u v huv
    exact (scheduleFrequency_le_iff huv).mp (h u v huv)
  · intro h u v huv
    exact G.arcFrequency_le_of_isArcFrequent huv (h u v huv)

/-- Directed arc `(u, v)` is `r`-regular in `G`. -/
@[expose] def IsArcRegular (u v : V) (r : ℕ) : Prop :=
  IsScheduleRegular (fun t : Fin G.lifetime => (G.snapshot t).Adj u v) r

/-- Regularity `r_{(u, v)}` of directed arc `(u, v)` in `G`. -/
noncomputable def arcRegularity (u v : V) : ℕ :=
  scheduleRegularity (fun t : Fin G.lifetime => (G.snapshot t).Adj u v)

/-- A directed temporal graph is `r`-regular if every arc of `U(G)` has regularity at most `r`. -/
@[expose] def IsRegular (r : ℕ) : Prop :=
  ∀ u v : V, G.underlyingGraph.Adj u v → G.arcRegularity u v ≤ r

/-- For every arc `(u, v) ∈ U(G)`, `f_{(u, v)} ≤ r_{(u, v)}`. -/
theorem arcFrequency_le_arcRegularity {u v : V} (h : G.underlyingGraph.Adj u v) :
    G.arcFrequency u v ≤ G.arcRegularity u v :=
  scheduleFrequency_le_scheduleRegularity h

/-- Every `r`-regular directed temporal graph is `r`-frequent. -/
theorem IsRegular.isFrequent {G : DirTemporalGraph V} {r : ℕ} (h : G.IsRegular r) :
    G.IsFrequent r :=
  fun u v huv => le_trans (G.arcFrequency_le_arcRegularity huv) (h u v huv)

end DirTemporalGraph

/-! ### Temporal Walks and Exploration Problems -/

/-- A single step `((src, dst), time)` in a temporal walk on a graph of lifetime `T`. -/
@[ext]
structure TemporalStep (V : Type*) (T : ℕ) where
  /-- Starting vertex of the step. -/
  src : V
  /-- Ending vertex of the step. -/
  dst : V
  /-- Zero-based timestep index (representing 1-indexed timestep `time.val + 1`). -/
  time : Fin T

/-- A strict-time temporal walk in an undirected temporal graph `G` starting at `start`. -/
@[ext]
structure TemporalWalk {V : Type*} (G : TemporalGraph V) (start : V) where
  /-- Sequence of edge-timestep steps. -/
  steps : List (TemporalStep V G.lifetime)
  /-- Consecutive steps match endpoints and strictly increase in time. -/
  chain : steps.IsChain (fun s₁ s₂ => s₁.dst = s₂.src ∧ s₁.time < s₂.time)
  /-- If nonempty, the first step starts at `start`. -/
  start_eq : ∀ s ∈ steps.head?, s.src = start
  /-- Every step traverses an edge active at its timestep. -/
  active : ∀ s ∈ steps, (G.snapshot s.time).Adj s.src s.dst

namespace TemporalWalk

variable {V : Type*} {G : TemporalGraph V} {start : V}

/-- The length `|W|` of a temporal walk (Section 2): the 1-indexed timestep `t_{m-1}` of the
final edge, or `0` for the empty walk. -/
@[expose] def length (w : TemporalWalk G start) : ℕ :=
  match w.steps.getLast? with
  | none => 0
  | some s => s.time.val + 1

/-- The empty temporal walk at `start`. -/
@[expose] def nil (G : TemporalGraph V) (start : V) : TemporalWalk G start where
  steps := []
  chain := List.isChain_nil
  start_eq := by simp
  active := by simp

@[simp]
theorem length_nil : (TemporalWalk.nil G start).length = 0 := by
  simp [nil, length]

/-- The length of any temporal walk is at most the graph's lifetime. -/
theorem length_le_lifetime (w : TemporalWalk G start) : w.length ≤ G.lifetime := by
  unfold length
  cases h : w.steps.getLast? with
  | none => exact Nat.zero_le _
  | some s => exact s.time.isLt

/-- A temporal walk with no last step has length `0`. -/
theorem length_eq_zero_of_getLast?_eq_none {w : TemporalWalk G start}
    (h : w.steps.getLast? = none) : w.length = 0 := by
  unfold length
  rw [h]

/-- A temporal walk with last step `s` has length `s.time.val + 1`. -/
theorem length_eq_of_getLast?_eq_some {w : TemporalWalk G start} {s : TemporalStep V G.lifetime}
    (h : w.steps.getLast? = some s) : w.length = s.time.val + 1 := by
  unfold length
  rw [h]

/-- If every step of `w` has timestamp strictly below `t`, then `w.length ≤ t`. -/
theorem length_le_of_forall_time_lt {w : TemporalWalk G start} {t : ℕ}
    (h : ∀ s ∈ w.steps, s.time.val < t) : w.length ≤ t := by
  cases hgl : w.steps.getLast? with
  | none => rw [w.length_eq_zero_of_getLast?_eq_none hgl]; exact Nat.zero_le _
  | some s =>
    rw [w.length_eq_of_getLast?_eq_some hgl]
    exact h s (List.mem_of_getLast? hgl)

/-- Vertex `v` is visited by the temporal walk `w`. -/
@[expose] def Visited (w : TemporalWalk G start) (v : V) : Prop :=
  v = start ∨ ∃ s ∈ w.steps, s.src = v ∨ s.dst = v

/-- When `w` is nonempty, `v` is visited iff `v` is an endpoint of some edge in `w`. -/
theorem visited_iff_exists_step {w : TemporalWalk G start} (hne : w.steps ≠ []) (v : V) :
    w.Visited v ↔ ∃ s ∈ w.steps, s.src = v ∨ s.dst = v := by
  constructor
  · rintro (rfl | h)
    · cases hs : w.steps with
      | nil => exact absurd hs hne
      | cons s tl =>
        refine ⟨s, by simp, Or.inl ?_⟩
        exact w.start_eq s (by simp [hs])
    · exact h
  · exact Or.inr

/-- `w` explores `G` if it visits every vertex `v : V`. -/
@[expose] def Explores (w : TemporalWalk G start) : Prop :=
  ∀ v : V, w.Visited v

/-- Timestamps in `w.steps` are strictly increasing pairwise. -/
theorem pairwise_time_lt (w : TemporalWalk G start) :
    w.steps.Pairwise (fun s₁ s₂ => s₁.time < s₂.time) := by
  have hchain : w.steps.IsChain (fun s₁ s₂ => s₁.time < s₂.time) :=
    w.chain.imp (fun _ _ h => h.2)
  exact hchain.pairwise

/-- Every step in `w` has 1-indexed timestamp at most `w.length`. -/
theorem time_succ_le_length (w : TemporalWalk G start) {s : TemporalStep V G.lifetime}
    (hs : s ∈ w.steps) : s.time.val + 1 ≤ w.length := by
  have hne : w.steps ≠ [] := List.ne_nil_of_mem hs
  have hlast : w.steps.getLast? = some (w.steps.getLast hne) :=
    List.getLast?_eq_getLast_of_ne_nil hne
  unfold length
  rw [hlast]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hpos : 0 < w.steps.length :=
    Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
  have hlast_eq : w.steps.getLast hne = w.steps[w.steps.length - 1]'(Nat.sub_lt hpos Nat.one_pos) :=
    List.getLast_eq_getElem hne
  rw [hlast_eq]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
  · simp [heq]
  · have hlt_time := List.pairwise_iff_getElem.mp w.pairwise_time_lt i (w.steps.length - 1)
      hi (Nat.sub_lt (by omega) Nat.one_pos) hlt
    exact Nat.succ_le_succ (le_of_lt hlt_time)

end TemporalWalk

/-- A strict-time temporal walk in a directed temporal graph `G` starting at `start`. -/
@[ext]
structure DirTemporalWalk {V : Type*} (G : DirTemporalGraph V) (start : V) where
  /-- Sequence of directed edge-timestep steps. -/
  steps : List (TemporalStep V G.lifetime)
  /-- Consecutive steps match endpoints and strictly increase in time. -/
  chain : steps.IsChain (fun s₁ s₂ => s₁.dst = s₂.src ∧ s₁.time < s₂.time)
  /-- If nonempty, the first step starts at `start`. -/
  start_eq : ∀ s ∈ steps.head?, s.src = start
  /-- Every step traverses a directed arc active at its timestep. -/
  active : ∀ s ∈ steps, (G.snapshot s.time).Adj s.src s.dst

namespace DirTemporalWalk

variable {V : Type*} {G : DirTemporalGraph V} {start : V}

/-- The length `|W|` of a directed temporal walk: 1-indexed final timestep, or `0` if empty. -/
@[expose] def length (w : DirTemporalWalk G start) : ℕ :=
  match w.steps.getLast? with
  | none => 0
  | some s => s.time.val + 1

/-- The empty directed temporal walk at `start`. -/
@[expose] def nil (G : DirTemporalGraph V) (start : V) : DirTemporalWalk G start where
  steps := []
  chain := List.isChain_nil
  start_eq := by simp
  active := by simp

@[simp]
theorem length_nil : (DirTemporalWalk.nil G start).length = 0 := by
  simp [nil, length]

/-- The length of any directed temporal walk is at most the graph's lifetime. -/
theorem length_le_lifetime (w : DirTemporalWalk G start) : w.length ≤ G.lifetime := by
  unfold length
  cases h : w.steps.getLast? with
  | none => exact Nat.zero_le _
  | some s => exact s.time.isLt

/-- A directed temporal walk with no last step has length `0`. -/
theorem length_eq_zero_of_getLast?_eq_none {w : DirTemporalWalk G start}
    (h : w.steps.getLast? = none) : w.length = 0 := by
  unfold length
  rw [h]

/-- A directed temporal walk with last step `s` has length `s.time.val + 1`. -/
theorem length_eq_of_getLast?_eq_some {w : DirTemporalWalk G start} {s : TemporalStep V G.lifetime}
    (h : w.steps.getLast? = some s) : w.length = s.time.val + 1 := by
  unfold length
  rw [h]

/-- If every step of `w` has timestamp strictly below `t`, then `w.length ≤ t`. -/
theorem length_le_of_forall_time_lt {w : DirTemporalWalk G start} {t : ℕ}
    (h : ∀ s ∈ w.steps, s.time.val < t) : w.length ≤ t := by
  cases hgl : w.steps.getLast? with
  | none => rw [w.length_eq_zero_of_getLast?_eq_none hgl]; exact Nat.zero_le _
  | some s =>
    rw [w.length_eq_of_getLast?_eq_some hgl]
    exact h s (List.mem_of_getLast? hgl)

/-- Vertex `v` is visited by the directed temporal walk `w`. -/
@[expose] def Visited (w : DirTemporalWalk G start) (v : V) : Prop :=
  v = start ∨ ∃ s ∈ w.steps, s.src = v ∨ s.dst = v

/-- `w` explores `G` if it visits every vertex `v : V`. -/
@[expose] def Explores (w : DirTemporalWalk G start) : Prop :=
  ∀ v : V, w.Visited v

/-- Timestamps in `w.steps` are strictly increasing pairwise. -/
theorem pairwise_time_lt (w : DirTemporalWalk G start) :
    w.steps.Pairwise (fun s₁ s₂ => s₁.time < s₂.time) :=
  (w.chain.imp (fun _ _ h => h.2)).pairwise

/-- Every step in `w` has 1-indexed timestamp at most `w.length`. -/
theorem time_succ_le_length (w : DirTemporalWalk G start) {s : TemporalStep V G.lifetime}
    (hs : s ∈ w.steps) : s.time.val + 1 ≤ w.length := by
  have hne : w.steps ≠ [] := List.ne_nil_of_mem hs
  have hlast : w.steps.getLast? = some (w.steps.getLast hne) :=
    List.getLast?_eq_getLast_of_ne_nil hne
  unfold length
  rw [hlast]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hpos : 0 < w.steps.length :=
    Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
  have hlast_eq : w.steps.getLast hne = w.steps[w.steps.length - 1]'(Nat.sub_lt hpos Nat.one_pos) :=
    List.getLast_eq_getElem hne
  rw [hlast_eq]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
  · simp [heq]
  · have hlt_time := List.pairwise_iff_getElem.mp w.pairwise_time_lt i (w.steps.length - 1)
      hi (Nat.sub_lt (by omega) Nat.one_pos) hlt
    exact Nat.succ_le_succ (le_of_lt hlt_time)

end DirTemporalWalk

/-! ### Exploration Decision and Optimization Problems (Problems 1 and 2) -/

/-- Problem 1 (`prob:exploration_problem_decide`, Temporal Graph Exploration Problem):
does there exist a temporal walk starting at `v` exploring `G` with length strictly less than
`ℓ`? -/
@[expose] def TemporalExplorationDecide {V : Type*} (G : TemporalGraph V) (v : V) (ℓ : ℕ) : Prop :=
  ∃ w : TemporalWalk G v, w.Explores ∧ w.length < ℓ

/-- Non-strict exploration within `ℓ` timesteps (used throughout the paper's upper bounds). -/
@[expose] def HasExplorationWithin {V : Type*} (G : TemporalGraph V) (v : V) (ℓ : ℕ) : Prop :=
  ∃ w : TemporalWalk G v, w.Explores ∧ w.length ≤ ℓ

/-- Directed non-strict exploration within `ℓ` timesteps. -/
@[expose] def DirHasExplorationWithin {V : Type*} (G : DirTemporalGraph V) (v : V) (ℓ : ℕ) : Prop :=
  ∃ w : DirTemporalWalk G v, w.Explores ∧ w.length ≤ ℓ

/-- Problem 2 (`prob:exploration_problem_optimise`, Fastest Temporal Graph Exploration Problem):
`w` is a minimum-length temporal walk starting at `v` exploring `G`. -/
@[expose] def IsFastestExploration {V : Type*} (G : TemporalGraph V) (v : V)
    (w : TemporalWalk G v) : Prop :=
  w.Explores ∧ ∀ w' : TemporalWalk G v, w'.Explores → w.length ≤ w'.length

/-- Directed version of Problem 2 (`prob:exploration_problem_optimise`). -/
@[expose] def DirIsFastestExploration {V : Type*} (G : DirTemporalGraph V) (v : V)
    (w : DirTemporalWalk G v) : Prop :=
  w.Explores ∧ ∀ w' : DirTemporalWalk G v, w'.Explores → w.length ≤ w'.length

/-- Whenever a temporal graph is explorable from `v`, a fastest exploration walk exists. -/
theorem exists_isFastestExploration {V : Type*} {G : TemporalGraph V} {v : V}
    (hex : ∃ w : TemporalWalk G v, w.Explores) :
    ∃ w : TemporalWalk G v, IsFastestExploration G v w := by
  classical
  have hne : ∃ k : ℕ, ∃ w : TemporalWalk G v, w.Explores ∧ w.length = k := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w.length, w, hw, rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hne
  refine ⟨w, hw, fun w' hw' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hne ⟨w', hw', rfl⟩

/-- Whenever a directed temporal graph is explorable from `v`, a fastest directed exploration
exists. -/
theorem exists_dirIsFastestExploration {V : Type*} {G : DirTemporalGraph V} {v : V}
    (hex : ∃ w : DirTemporalWalk G v, w.Explores) :
    ∃ w : DirTemporalWalk G v, DirIsFastestExploration G v w := by
  classical
  have hne : ∃ k : ℕ, ∃ w : DirTemporalWalk G v, w.Explores ∧ w.length = k := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w.length, w, hw, rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hne
  refine ⟨w, hw, fun w' hw' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hne ⟨w', hw', rfl⟩

end Papers.arxiv_2505_14046
