module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Daniel Delahaye, "A Sequential
   Planning Framework for the Operational Reality of Interacting Air Traffic Flow Regulations
   and Traffic Flow Programs", arXiv:2510.23402, https://arxiv.org/abs/2510.23402v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ATFM Time Grid, Traffic Schedules, Rolling-Hour Demand, and Hotspot Segments

Core domain definitions and foundational properties for Section 3.3.1 of Hoang and Delahaye
(`arXiv:2510.23402v1`), modeling the 96-bin planning horizon (`Δ = 15` minutes), continuous flight
traversal schedules across finite traffic volumes, within-bin and rolling-hour entry demands, and
maximal contiguous overload hotspot segments (see `Regulations.lean` for Lebesgue bin occupancy and
ATFM regulation structures).

## Main declarations

- `Papers.arxiv_2510_23402.binWidth`, `Papers.arxiv_2510_23402.planningHorizon`,
  `Papers.arxiv_2510_23402.planningBins`, `Papers.arxiv_2510_23402.entryBin`,
  `Papers.arxiv_2510_23402.binInterval`, `Papers.arxiv_2510_23402.rollingWindowInterval`:
  15-minute bin grid $\mathcal{T} = \{0,\dots,95\}$, bin map $b(u) = \lfloor u / \Delta \rfloor$,
  and continuous 15-minute and 60-minute half-open intervals.
- `Papers.arxiv_2510_23402.TrafficSchedule`,
  `Papers.arxiv_2510_23402.TrafficSchedule.footprint`,
  `Papers.arxiv_2510_23402.TrafficSchedule.IsInitialDaySchedule`,
  `Papers.arxiv_2510_23402.TrafficSchedule.shiftDelays`: flight route sequences $L_f$, entry/exit
  times $(e_{v,f}, x_{v,f})$, footprints $\mathcal{V}(f)$, and ground-delay trajectory shifts.
- `Papers.arxiv_2510_23402.TrafficSchedule.binEntryCount`,
  `Papers.arxiv_2510_23402.TrafficSchedule.rollingDemand`,
  `Papers.arxiv_2510_23402.TrafficSchedule.rollingDemand_eq_card_rollingWindowInterval`,
  `Papers.arxiv_2510_23402.TrafficSchedule.excessDemand`: within-bin count $E_{v,t}$, sliding
  60-minute demand $D_{v,t}$ (with continuous-window equivalence), and overload $G_{v,t}$.
- `Papers.arxiv_2510_23402.Hotspot`,
  `Papers.arxiv_2510_23402.TrafficSchedule.IsHotspotSegment`,
  `Papers.arxiv_2510_23402.TrafficSchedule.activeHotspots`,
  `Papers.arxiv_2510_23402.TrafficSchedule.existsUnique_hotspot_of_excess_pos`: maximal
  contiguous overloaded segments $h = (v, t_i, t_f)$ and unique hotspot decomposition.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.23402v1`), Section 3.3.1
("Definitions", lines 185–219) and Section 3.4.2 (lines 366–370).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_23402

open Set

/-! ### 1. Time Discretization Grid and Bin Map -/

/-- Nominal time-bin width $\Delta = 15$ minutes. -/
def binWidth : ℝ := 15

lemma binWidth_def : binWidth = 15 := rfl

@[simp]
lemma binWidth_pos : 0 < binWidth := by norm_num [binWidth]

@[simp]
lemma binWidth_ne_zero : binWidth ≠ 0 := by norm_num [binWidth]

/-- Planning-day duration $24\mathrm{h} = 1440$ minutes ($96$ bins of $15$ minutes). -/
def planningHorizon : ℝ := 1440

lemma planningHorizon_def : planningHorizon = 1440 := rfl

lemma planningHorizon_eq_mul_binWidth : planningHorizon = 96 * binWidth := by
  norm_num [planningHorizon, binWidth]

/-- Discrete planning-day bin index set $\mathcal{T} = \{0, 1, \dots, 95\} \subseteq \mathbb{Z}$. -/
def planningBins : Finset ℤ := Finset.Icc 0 95

lemma planningBins_def : planningBins = Finset.Icc 0 95 := rfl

@[simp, grind =]
lemma mem_planningBins_iff {t : ℤ} : t ∈ planningBins ↔ 0 ≤ t ∧ t ≤ 95 := by
  simp [planningBins]

@[simp, grind =]
lemma card_planningBins : planningBins.card = 96 := by
  decide

/-- Entry-bin map $b(u) = \lfloor u / \Delta \rfloor$ assigning a continuous timestamp $u$ (minutes
after midnight) to its $15$-minute integer bin index. -/
def entryBin (u : ℝ) : ℤ := ⌊u / binWidth⌋

lemma entryBin_def (u : ℝ) : entryBin u = ⌊u / binWidth⌋ := rfl

/-- Half-open continuous time interval $[t\Delta, (t + 1)\Delta)$ corresponding to bin $t$. -/
def binInterval (t : ℤ) : Set ℝ :=
  Set.Ico ((t : ℝ) * binWidth) (((t + 1 : ℤ) : ℝ) * binWidth)

lemma binInterval_def (t : ℤ) :
    binInterval t = Set.Ico ((t : ℝ) * binWidth) (((t + 1 : ℤ) : ℝ) * binWidth) := rfl

/-- Half-open $60$-minute rolling-hour interval $[t\Delta, (t + 4)\Delta)$ starting at bin $t$. -/
def rollingWindowInterval (t : ℤ) : Set ℝ :=
  Set.Ico ((t : ℝ) * binWidth) (((t + 4 : ℤ) : ℝ) * binWidth)

lemma rollingWindowInterval_def (t : ℤ) :
    rollingWindowInterval t = Set.Ico ((t : ℝ) * binWidth) (((t + 4 : ℤ) : ℝ) * binWidth) := rfl

/-- A timestamp $u$ lies in $[t\Delta, (t + 1)\Delta)$ if and only if $b(u) = t$. -/
@[simp, grind =]
theorem mem_binInterval_iff_entryBin_eq {u : ℝ} {t : ℤ} :
    u ∈ binInterval t ↔ entryBin u = t := by
  rw [binInterval_def, entryBin_def, Set.mem_Ico, Int.floor_eq_iff]
  have hbw : (0 : ℝ) < binWidth := binWidth_pos
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(le_div_iff₀ hbw).mpr h1, (div_lt_iff₀ hbw).mpr h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(le_div_iff₀ hbw).mp h1, (div_lt_iff₀ hbw).mp h2⟩

/-- Entry bin $b(u)$ lies in $\mathcal{T} = \{0, \dots, 95\}$ iff $u \in [0, 1440)$. -/
theorem entryBin_mem_planningBins_iff {u : ℝ} :
    entryBin u ∈ planningBins ↔ u ∈ Set.Ico 0 planningHorizon := by
  rw [mem_planningBins_iff, entryBin_def, Set.mem_Ico, planningHorizon_eq_mul_binWidth]
  have hbw : (0 : ℝ) < binWidth := binWidth_pos
  constructor
  · rintro ⟨h0, h95⟩
    refine ⟨?_, ?_⟩
    · have h0' : (0 : ℝ) ≤ u / binWidth := by
        have hfl : (0 : ℝ) ≤ (⌊u / binWidth⌋ : ℝ) := by exact_mod_cast h0
        exact hfl.trans (Int.floor_le (u / binWidth))
      have hmul := mul_nonneg h0' hbw.le
      rwa [div_mul_cancel₀ _ hbw.ne'] at hmul
    · have hlt : ⌊u / binWidth⌋ + 1 ≤ 96 := by omega
      have h96 : u / binWidth < 96 :=
        (Int.lt_floor_add_one (u / binWidth)).trans_le (by exact_mod_cast hlt)
      exact (div_lt_iff₀ hbw).mp h96
  · rintro ⟨h0, h96⟩
    refine ⟨Int.floor_nonneg.mpr (div_nonneg h0 hbw.le), ?_⟩
    have hlt : u / binWidth < 96 := (div_lt_iff₀ hbw).mpr h96
    have hfl : (⌊u / binWidth⌋ : ℝ) < 96 := (Int.floor_le _).trans_lt hlt
    have hflZ : ⌊u / binWidth⌋ < 96 := by exact_mod_cast hfl
    omega

/-- A timestamp $u$ belongs to the rolling-hour interval $[t\Delta, (t + 4)\Delta)$ iff its entry
bin $b(u)$ is one of $t, t + 1, t + 2, t + 3$. -/
theorem mem_rollingWindowInterval_iff {u : ℝ} {t : ℤ} :
    u ∈ rollingWindowInterval t ↔ ∃ k ∈ Finset.range 4, entryBin u = t + (k : ℤ) := by
  rw [rollingWindowInterval_def, Set.mem_Ico]
  have hbw : (0 : ℝ) < binWidth := binWidth_pos
  constructor
  · rintro ⟨hlo, hhi⟩
    have hb_ge : t ≤ entryBin u := by
      rw [entryBin_def, Int.le_floor]
      exact (le_div_iff₀ hbw).mpr hlo
    have hb_lt : entryBin u < t + 4 := by
      rw [entryBin_def]
      have hdiv : u / binWidth < ((t + 4 : ℤ) : ℝ) := (div_lt_iff₀ hbw).mpr hhi
      have hfl : (⌊u / binWidth⌋ : ℝ) < ((t + 4 : ℤ) : ℝ) := (Int.floor_le _).trans_lt hdiv
      exact_mod_cast hfl
    refine ⟨(entryBin u - t).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega
  · rintro ⟨k, hk, hbin⟩
    rw [Finset.mem_range] at hk
    have hmem : u ∈ binInterval (t + (k : ℤ)) := mem_binInterval_iff_entryBin_eq.mpr hbin
    rw [binInterval_def, Set.mem_Ico] at hmem
    refine ⟨?_, ?_⟩
    · have hk0 : (t : ℝ) ≤ ((t + (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast (by omega : t ≤ t + k)
      exact (mul_le_mul_of_nonneg_right hk0 hbw.le).trans hmem.1
    · have hk4 : ((t + (k : ℤ) + 1 : ℤ) : ℝ) ≤ ((t + 4 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : t + k + 1 ≤ t + 4)
      exact hmem.2.trans_le (mul_le_mul_of_nonneg_right hk4 hbw.le)

/-! ### 2. Continuous Flight Traversal Schedules and Delay Shifts -/

/-- A continuous air-traffic schedule over traffic volumes `V` and flights `F`, assigning each
flight $f$ an ordered route sequence $L_f = (v_1(f),\dots,v_{K_f}(f))$ of traversed volumes together
with continuous entry times $e_{v,f}$ and exit times $x_{v,f}$ satisfying $e_{v,f} < x_{v,f}$ on all
traversed volumes and strict entry-time ordering along $L_f$. -/
@[ext]
structure TrafficSchedule (V F : Type*) where
  /-- Ordered route sequence $L_f$ of traffic volumes traversed by flight $f$. -/
  route : F → List V
  /-- Continuous entry time $e_{v,f}$ (in minutes after midnight) of flight $f$ into volume $v$. -/
  entryTime : V → F → ℝ
  /-- Continuous exit time $x_{v,f}$ (in minutes after midnight) of flight $f$ from volume $v$. -/
  exitTime : V → F → ℝ
  /-- Every traversed volume has strictly positive dwell duration ($e_{v,f} < x_{v,f}$). -/
  lt_exit : ∀ f : F, ∀ v ∈ route f, entryTime v f < exitTime v f
  /-- Volumes along $L_f$ are ordered by strictly increasing entry times. -/
  route_chain : ∀ f : F, (route f).IsChain (fun u v ↦ entryTime u f < entryTime v f)

namespace TrafficSchedule

section Basic

variable {V F : Type*}

/-- Every flight route $L_f$ has no duplicate traffic volumes, since entry times strictly increase
along $L_f$. -/
theorem route_nodup (S : TrafficSchedule V F) (f : F) : (S.route f).Nodup := by
  have hpw : (S.route f).Pairwise (fun u v ↦ S.entryTime u f < S.entryTime v f) :=
    List.isChain_iff_pairwise.mp (S.route_chain f)
  exact hpw.imp fun hlt hEq ↦ (hEq ▸ hlt).false

/-- Traffic-volume footprint $\mathcal{V}(f) \subseteq \mathcal{V}$ of flight $f$. -/
def footprint [DecidableEq V] (S : TrafficSchedule V F) (f : F) : Finset V :=
  (S.route f).toFinset

lemma footprint_def [DecidableEq V] (S : TrafficSchedule V F) (f : F) :
    S.footprint f = (S.route f).toFinset := rfl

@[simp, grind =]
lemma mem_footprint_iff [DecidableEq V] (S : TrafficSchedule V F) (f : F) (v : V) :
    v ∈ S.footprint f ↔ v ∈ S.route f :=
  List.mem_toFinset

lemma entryTime_lt_exitTime [DecidableEq V] (S : TrafficSchedule V F) {f : F} {v : V}
    (hv : v ∈ S.footprint f) : S.entryTime v f < S.exitTime v f :=
  S.lt_exit f v (List.mem_toFinset.mp hv)

/-- Standing planning-day horizon condition for an unregulated baseline schedule: every traversed
volume has entry and exit times within $[0, 24\mathrm{h}]$ (hence $e_{v,f} \in [0, 1440)$ and
$x_{v,f} \in (0, 1440]$). -/
def IsInitialDaySchedule [DecidableEq V] (S : TrafficSchedule V F) : Prop :=
  ∀ f : F, ∀ v ∈ S.footprint f, 0 ≤ S.entryTime v f ∧ S.exitTime v f ≤ planningHorizon

lemma isInitialDaySchedule_def [DecidableEq V] (S : TrafficSchedule V F) :
    S.IsInitialDaySchedule ↔
      ∀ f : F, ∀ v ∈ S.footprint f, 0 ≤ S.entryTime v f ∧ S.exitTime v f ≤ planningHorizon :=
  Iff.rfl

lemma entryTime_mem_planningDay [DecidableEq V] {S : TrafficSchedule V F}
    (hS : S.IsInitialDaySchedule) {f : F} {v : V} (hv : v ∈ S.footprint f) :
    S.entryTime v f ∈ Set.Ico 0 planningHorizon :=
  ⟨(hS f v hv).1, (S.entryTime_lt_exitTime hv).trans_le (hS f v hv).2⟩

/-- Ground-delay shift applying per-flight delay $d_f$ uniformly across each flight's trajectory
while keeping route footprints, dwell durations, and inter-volume transit times unchanged. -/
def shiftDelays (S : TrafficSchedule V F) (d : F → ℝ) : TrafficSchedule V F where
  route := S.route
  entryTime v f := S.entryTime v f + d f
  exitTime v f := S.exitTime v f + d f
  lt_exit f v hv := by linarith [S.lt_exit f v hv]
  route_chain f := by
    have hpw : (S.route f).Pairwise (fun u v ↦ S.entryTime u f < S.entryTime v f) :=
      List.isChain_iff_pairwise.mp (S.route_chain f)
    exact List.isChain_iff_pairwise.mpr (hpw.imp fun hlt ↦ by linarith)

lemma shiftDelays_def (S : TrafficSchedule V F) (d : F → ℝ) :
    S.shiftDelays d =
      { route := S.route
        entryTime := fun v f ↦ S.entryTime v f + d f
        exitTime := fun v f ↦ S.exitTime v f + d f
        lt_exit := (S.shiftDelays d).lt_exit
        route_chain := (S.shiftDelays d).route_chain } := rfl

@[simp, grind =]
lemma shiftDelays_route (S : TrafficSchedule V F) (d : F → ℝ) :
    (S.shiftDelays d).route = S.route := rfl

@[simp, grind =]
lemma shiftDelays_footprint [DecidableEq V] (S : TrafficSchedule V F) (d : F → ℝ) (f : F) :
    (S.shiftDelays d).footprint f = S.footprint f := rfl

@[simp, grind =]
lemma shiftDelays_entryTime (S : TrafficSchedule V F) (d : F → ℝ) (v : V) (f : F) :
    (S.shiftDelays d).entryTime v f = S.entryTime v f + d f := rfl

@[simp, grind =]
lemma shiftDelays_exitTime (S : TrafficSchedule V F) (d : F → ℝ) (v : V) (f : F) :
    (S.shiftDelays d).exitTime v f = S.exitTime v f + d f := rfl

@[simp]
lemma shiftDelays_zero (S : TrafficSchedule V F) :
    S.shiftDelays (fun _ ↦ 0) = S := by
  ext <;> simp

lemma shiftDelays_shiftDelays (S : TrafficSchedule V F) (d₁ d₂ : F → ℝ) :
    (S.shiftDelays d₁).shiftDelays d₂ = S.shiftDelays (fun f ↦ d₁ f + d₂ f) := by
  ext <;> simp [add_assoc]

end Basic

/-! ### 3. Within-Bin Entry Counts, Rolling-Hour Demand, Excess, and Hotspots -/

section DemandAndHotspots

variable {V F : Type*} [DecidableEq V] [Fintype F]

/-- Subset of flights traversing volume $v$ whose entry bin $b(e_{v,f})$ equals $t$. -/
def flightsEnteringBin (S : TrafficSchedule V F) (v : V) (t : ℤ) : Finset F :=
  by classical exact {f : F | v ∈ S.footprint f ∧ entryBin (S.entryTime v f) = t}

lemma flightsEnteringBin_def (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.flightsEnteringBin v t =
      by classical exact {f : F | v ∈ S.footprint f ∧ entryBin (S.entryTime v f) = t} := rfl

@[simp, grind =]
lemma mem_flightsEnteringBin_iff (S : TrafficSchedule V F) (v : V) (t : ℤ) (f : F) :
    f ∈ S.flightsEnteringBin v t ↔ v ∈ S.footprint f ∧ entryBin (S.entryTime v f) = t := by
  classical simp [flightsEnteringBin]

/-- Within-bin entry count $E_{v,t} = |\{f \in \mathcal{F} : v \in \mathcal{V}(f) \wedge
b(e_{v,f}) = t\}|$. -/
def binEntryCount (S : TrafficSchedule V F) (v : V) (t : ℤ) : ℕ :=
  (S.flightsEnteringBin v t).card

lemma binEntryCount_def (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.binEntryCount v t = (S.flightsEnteringBin v t).card := rfl

/-- Rolling-hour ($60$-minute sliding window) entry demand
$D_{v,t} = \sum_{k=0}^{3} E_{v, t + k}$ starting at bin $t$. -/
def rollingDemand (S : TrafficSchedule V F) (v : V) (t : ℤ) : ℕ :=
  ∑ k ∈ Finset.range 4, S.binEntryCount v (t + (k : ℤ))

lemma rollingDemand_def (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.rollingDemand v t = ∑ k ∈ Finset.range 4, S.binEntryCount v (t + (k : ℤ)) := rfl

/-- Exact equivalence between the discrete $4$-bin sum $D_{v,t} = \sum_{k=0}^3 E_{v,t+k}$ and the
number of flights entering volume $v$ during the continuous $60$-minute window
$[t\Delta, (t + 4)\Delta)$. -/
theorem rollingDemand_eq_card_rollingWindowInterval (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.rollingDemand v t =
      by classical exact
        ({f : F | v ∈ S.footprint f ∧ S.entryTime v f ∈ rollingWindowInterval t} :
          Finset F).card := by
  classical
  rw [rollingDemand_def]
  simp_rw [binEntryCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_flightsEnteringBin_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_rollingWindowInterval_iff]
    constructor
    · rintro ⟨k, hk, hv, hbin⟩
      exact ⟨hv, k, hk, hbin⟩
    · rintro ⟨hv, k, hk, hbin⟩
      exact ⟨k, hk, hv, hbin⟩
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hfi hfj
    rw [mem_flightsEnteringBin_iff] at hfi hfj
    have : (i : ℤ) = (j : ℤ) := by linarith [hfi.2, hfj.2]
    exact hij (Int.ofNat.inj this)

/-- Rolling-hour excess (overload) $G_{v,t} = D_{v,t} - C_{v,t} \in \mathbb{Z}$. -/
def excessDemand (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (v : V) (t : ℤ) : ℤ :=
  (S.rollingDemand v t : ℤ) - (C v t : ℤ)

lemma excessDemand_def (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (v : V) (t : ℤ) :
    S.excessDemand C v t = (S.rollingDemand v t : ℤ) - (C v t : ℤ) := rfl

end DemandAndHotspots

end TrafficSchedule

/-- Candidate hotspot segment $h = (v, t_i, t_f)$ consisting of a traffic volume and discrete start
and end bins. -/
@[ext]
structure Hotspot (V : Type*) where
  /-- Overloaded traffic volume $v_h$. -/
  volume : V
  /-- Inclusive start bin $t_{i,h}$. -/
  tStart : ℤ
  /-- Inclusive end bin $t_{f,h}$. -/
  tEnd : ℤ
  deriving DecidableEq

namespace Hotspot

/-- Discrete bin interval $[t_{i,h}, t_{f,h}]_{\mathbb{Z}}$ of a hotspot segment. -/
def bins {V : Type*} (h : Hotspot V) : Finset ℤ := Finset.Icc h.tStart h.tEnd

lemma bins_def {V : Type*} (h : Hotspot V) : h.bins = Finset.Icc h.tStart h.tEnd := rfl

@[simp, grind =]
lemma mem_bins_iff {V : Type*} (h : Hotspot V) (t : ℤ) :
    t ∈ h.bins ↔ h.tStart ≤ t ∧ t ≤ h.tEnd := Finset.mem_Icc

end Hotspot

namespace TrafficSchedule

section Hotspots

variable {V F : Type*} [DecidableEq V] [Fintype F]

/-- Maximal contiguous overloaded hotspot segment predicate for $h = (v, t_i, t_f)$:
$[t_i, t_f]_{\mathbb{Z}}$ is a nonempty sub-interval of $\mathcal{T} = \{0,\dots,95\}$ on which
$G_{v,t} > 0$, bounded on the left by $t_i = 0$ or $G_{v, t_i - 1} \le 0$ and on the right by
$t_f = 95$ or $G_{v, t_f + 1} \le 0$. -/
def IsHotspotSegment (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) : Prop :=
  h.tStart ≤ h.tEnd ∧
    h.bins ⊆ planningBins ∧
    (∀ t ∈ h.bins, 0 < S.excessDemand C h.volume t) ∧
    (h.tStart = 0 ∨ S.excessDemand C h.volume (h.tStart - 1) ≤ 0) ∧
    (h.tEnd = 95 ∨ S.excessDemand C h.volume (h.tEnd + 1) ≤ 0)

lemma isHotspotSegment_def (S : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) :
    S.IsHotspotSegment C h ↔
      h.tStart ≤ h.tEnd ∧
        h.bins ⊆ planningBins ∧
        (∀ t ∈ h.bins, 0 < S.excessDemand C h.volume t) ∧
        (h.tStart = 0 ∨ S.excessDemand C h.volume (h.tStart - 1) ≤ 0) ∧
        (h.tEnd = 95 ∨ S.excessDemand C h.volume (h.tEnd + 1) ≤ 0) := Iff.rfl

/-- Every overloaded bin $t \in \mathcal{T}$ ($G_{v,t} > 0$) belongs to a unique maximal hotspot
segment $h = (v, t_i, t_f)$. -/
theorem existsUnique_hotspot_of_excess_pos (S : TrafficSchedule V F) (C : V → ℤ → ℕ)
    {v : V} {t : ℤ} (ht : t ∈ planningBins) (hex : 0 < S.excessDemand C v t) :
    ∃! h : Hotspot V, S.IsHotspotSegment C h ∧ h.volume = v ∧ t ∈ h.bins := by
  rw [mem_planningBins_iff] at ht
  let leftValid : Finset ℤ :=
    (Finset.Icc 0 t).filter fun a ↦ ∀ s ∈ Finset.Icc a t, 0 < S.excessDemand C v s
  have ht_left : t ∈ leftValid := by
    simp only [leftValid, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨ht.1, le_rfl⟩, fun s hs ↦ by obtain rfl : s = t := le_antisymm hs.2 hs.1; exact hex⟩
  let ti : ℤ := leftValid.min' ⟨t, ht_left⟩
  have hti_mem : ti ∈ leftValid := Finset.min'_mem leftValid ⟨t, ht_left⟩
  simp only [leftValid, Finset.mem_filter, Finset.mem_Icc] at hti_mem
  let rightValid : Finset ℤ :=
    (Finset.Icc t 95).filter fun b ↦ ∀ s ∈ Finset.Icc t b, 0 < S.excessDemand C v s
  have ht_right : t ∈ rightValid := by
    simp only [rightValid, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, ht.2⟩, fun s hs ↦ by obtain rfl : s = t := le_antisymm hs.2 hs.1; exact hex⟩
  let tf : ℤ := rightValid.max' ⟨t, ht_right⟩
  have htf_mem : tf ∈ rightValid := Finset.max'_mem rightValid ⟨t, ht_right⟩
  simp only [rightValid, Finset.mem_filter, Finset.mem_Icc] at htf_mem
  refine ⟨⟨v, ti, tf⟩, ?_, ?_⟩
  · refine ⟨⟨hti_mem.1.2.trans htf_mem.1.1, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
    · intro s hs
      rw [Hotspot.mem_bins_iff] at hs
      rw [mem_planningBins_iff]
      exact ⟨hti_mem.1.1.trans hs.1, hs.2.trans htf_mem.1.2⟩
    · intro s hs
      rw [Hotspot.mem_bins_iff] at hs
      dsimp only at hs ⊢
      rcases le_total s t with hst | hts
      · exact hti_mem.2 s ⟨hs.1, hst⟩
      · exact htf_mem.2 s ⟨hts, hs.2⟩
    · dsimp only
      by_cases h0 : ti = 0
      · exact Or.inl h0
      · refine Or.inr (le_of_not_gt fun hpos ↦ ?_)
        have hti_pos : 0 < ti := lt_of_le_of_ne hti_mem.1.1 (Ne.symm h0)
        have hmem_prev : ti - 1 ∈ leftValid := by
          simp only [leftValid, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, fun s hs ↦ ?_⟩
          rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · exact hpos
          · exact hti_mem.2 s ⟨by omega, hs.2⟩
        have hle := Finset.min'_le leftValid (ti - 1) hmem_prev
        omega
    · dsimp only
      by_cases h95 : tf = 95
      · exact Or.inl h95
      · refine Or.inr (le_of_not_gt fun hpos ↦ ?_)
        have htf_lt : tf < 95 := lt_of_le_of_ne htf_mem.1.2 h95
        have hmem_next : tf + 1 ∈ rightValid := by
          simp only [rightValid, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, fun s hs ↦ ?_⟩
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact hpos
          · exact htf_mem.2 s ⟨hs.1, by omega⟩
        have hle := Finset.le_max' rightValid (tf + 1) hmem_next
        omega
    · exact Hotspot.mem_bins_iff _ _ |>.mpr ⟨hti_mem.1.2, htf_mem.1.1⟩
  · rintro ⟨v', ti', tf'⟩ ⟨⟨hle', hsub', hpos', hleft', hright'⟩, rfl, ht_in⟩
    rw [Hotspot.mem_bins_iff] at ht_in
    dsimp only at hle' hpos' hleft' hright' ht_in
    have hti'_0 : 0 ≤ ti' :=
      (mem_planningBins_iff.mp (hsub' (Hotspot.mem_bins_iff _ _ |>.mpr ⟨le_rfl, hle'⟩))).1
    have htf'_95 : tf' ≤ 95 :=
      (mem_planningBins_iff.mp (hsub' (Hotspot.mem_bins_iff _ _ |>.mpr ⟨hle', le_rfl⟩))).2
    have hti_le : ti ≤ ti' := by
      refine Finset.min'_le leftValid ti' ?_
      simp only [leftValid, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hti'_0, ht_in.1⟩, fun s hs ↦
        hpos' s (Hotspot.mem_bins_iff _ _ |>.mpr ⟨hs.1, hs.2.trans ht_in.2⟩)⟩
    have hti'_le : ti' ≤ ti := by
      by_contra hlt
      push Not at hlt
      rcases hleft' with h0 | hnonpos
      · linarith [hti_mem.1.1]
      · have hprev_pos := hti_mem.2 (ti' - 1) ⟨by omega, by omega⟩
        linarith
    have htf'_le : tf' ≤ tf := by
      refine Finset.le_max' rightValid tf' ?_
      simp only [rightValid, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ht_in.2, htf'_95⟩, fun s hs ↦
        hpos' s (Hotspot.mem_bins_iff _ _ |>.mpr ⟨ht_in.1.trans hs.1, hs.2⟩)⟩
    have htf_le : tf ≤ tf' := by
      by_contra hlt
      push Not at hlt
      rcases hright' with h95 | hnonpos
      · linarith [htf_mem.1.2]
      · have hnext_pos := htf_mem.2 (tf' + 1) ⟨by omega, by omega⟩
        linarith
    ext
    · rfl
    · exact le_antisymm hti'_le hti_le
    · exact le_antisymm htf'_le htf_le

/-- Finite set $\mathcal{H}(s)$ of all active hotspot segments across all volumes and planning
bins. -/
def activeHotspots [Fintype V] (S : TrafficSchedule V F) (C : V → ℤ → ℕ) : Finset (Hotspot V) := by
  classical
  exact (((Finset.univ : Finset V) ×ˢ (planningBins ×ˢ planningBins)).image
    (fun x : V × ℤ × ℤ ↦ (⟨x.1, x.2.1, x.2.2⟩ : Hotspot V))).filter (S.IsHotspotSegment C)

lemma activeHotspots_def [Fintype V] (S : TrafficSchedule V F) (C : V → ℤ → ℕ) :
    S.activeHotspots C =
      by
        classical
        exact (((Finset.univ : Finset V) ×ˢ (planningBins ×ˢ planningBins)).image
          (fun x : V × ℤ × ℤ ↦ (⟨x.1, x.2.1, x.2.2⟩ : Hotspot V))).filter
          (S.IsHotspotSegment C) := rfl

@[simp, grind =]
lemma mem_activeHotspots_iff [Fintype V] (S : TrafficSchedule V F) (C : V → ℤ → ℕ)
    (h : Hotspot V) :
    h ∈ S.activeHotspots C ↔ S.IsHotspotSegment C h := by
  classical
  rw [activeHotspots_def, Finset.mem_filter]
  refine ⟨fun hp ↦ hp.2, fun hh ↦ ⟨?_, hh⟩⟩
  rw [Finset.mem_image]
  refine ⟨(h.volume, (h.tStart, h.tEnd)), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨hh.2.1 (Hotspot.mem_bins_iff _ _ |>.mpr ⟨le_rfl, hh.1⟩),
    hh.2.1 (Hotspot.mem_bins_iff _ _ |>.mpr ⟨hh.1, le_rfl⟩)⟩

end Hotspots

end TrafficSchedule

end Papers.arxiv_2510_23402

end
