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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_23402.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lebesgue Bin Occupancy, ATFM Regulations, Margins, and Effective Windows

Continuous-time occupancy, Lebesgue interval-integrated bin and rolling-hour average occupancy, and
volume-wide and flow-scoped ATFM regulation tuples with early-activation and post-release margins
for Section 3.3.1 and Section 3.4.3 of Hoang and Delahaye (`arXiv:2510.23402v1`).

## Main declarations

- `Papers.arxiv_2510_23402.TrafficSchedule.instOccupancy`,
  `Papers.arxiv_2510_23402.TrafficSchedule.binAvgOccupancy`,
  `Papers.arxiv_2510_23402.TrafficSchedule.binAvgOccupancy_eq_sum_overlap`,
  `Papers.arxiv_2510_23402.TrafficSchedule.rollingAvgOccupancy`: instantaneous occupancy $n_v(u)$,
  Lebesgue bin average $\bar{n}_{v,t}$ (with closed-form dwell-overlap identity), and rolling-hour
  average occupancy $\sum_{k=0}^{3} \bar{n}_{v,t+k}$.
- `Papers.arxiv_2510_23402.Regulation`, `Papers.arxiv_2510_23402.FlowRegulation`,
  `Papers.arxiv_2510_23402.RegulationMargins`,
  `Papers.arxiv_2510_23402.Regulation.effectiveActiveBins`,
  `Papers.arxiv_2510_23402.Regulation.effectiveWindow`,
  `Papers.arxiv_2510_23402.Regulation.mem_effectiveWindow_iff`: regulation tuples $\rho$, margins
  $(\Delta_e, \Delta_r)$, discrete effective bins $I_c^{\mathrm{eff}}$, and continuous window
  $W_c^{\mathrm{eff}} = [a_c, b_c)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.23402v1`), Section 3.3.1
("Definitions", lines 220–263) and Section 3.4.3 (lines 403–406).

## Formalization Notes

None in the definitions of this module (see `SlotAllocation.lean` and `ProposalEngine.lean` for the
trailing-bin post-regulation demand analysis and the Figure 5 Jaccard example comparison).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_23402

open MeasureTheory Set

namespace TrafficSchedule

/-! ### 1. Instantaneous, Bin-Averaged, and Rolling-Hour Occupancy -/

section Occupancy

variable {V F : Type*} [DecidableEq V] [Fintype F]

/-- Instantaneous occupancy $n_v(u) = |\{f \in \mathcal{F} : v \in \mathcal{V}(f) \wedge
e_{v,f} \le u < x_{v,f}\}|$ of volume $v$ at continuous time $u$. -/
def instOccupancy (S : TrafficSchedule V F) (v : V) (u : ℝ) : ℕ :=
  by classical exact
    ({f : F | v ∈ S.footprint f ∧ S.entryTime v f ≤ u ∧ u < S.exitTime v f} : Finset F).card

lemma instOccupancy_def (S : TrafficSchedule V F) (v : V) (u : ℝ) :
    S.instOccupancy v u =
      by classical exact
        ({f : F | v ∈ S.footprint f ∧ S.entryTime v f ≤ u ∧ u < S.exitTime v f} : Finset F).card :=
  rfl

/-- Instantaneous occupancy expressed as a sum of indicator functions of half-open dwell intervals
$[e_{v,f}, x_{v,f})$. -/
lemma cast_instOccupancy_eq_sum_indicator (S : TrafficSchedule V F) (v : V) (u : ℝ) :
    (S.instOccupancy v u : ℝ) =
      ∑ f ∈ Finset.univ.filter (fun f ↦ v ∈ S.footprint f),
        (Set.Ico (S.entryTime v f) (S.exitTime v f)).indicator (fun _ ↦ (1 : ℝ)) u := by
  classical
  rw [instOccupancy_def]
  have hsum :
      (∑ f ∈ Finset.univ.filter (fun f ↦ v ∈ S.footprint f),
          if S.entryTime v f ≤ u ∧ u < S.exitTime v f then (1 : ℝ) else 0) =
        (({f : F | v ∈ S.footprint f ∧ S.entryTime v f ≤ u ∧ u < S.exitTime v f} :
          Finset F).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
    ext f
    simp
  rw [← hsum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp [Set.indicator_apply, Set.mem_Ico]

/-- Bin-aggregated average occupancy
$\bar{n}_{v,t} = \frac{1}{\Delta} \int_{t\Delta}^{(t+1)\Delta} n_v(u)\,du$. -/
def binAvgOccupancy (S : TrafficSchedule V F) (v : V) (t : ℤ) : ℝ :=
  binWidth⁻¹ *
    ∫ u in ((t : ℝ) * binWidth)..(((t + 1 : ℤ) : ℝ) * binWidth), (S.instOccupancy v u : ℝ)

lemma binAvgOccupancy_def (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.binAvgOccupancy v t =
      binWidth⁻¹ *
        ∫ u in ((t : ℝ) * binWidth)..(((t + 1 : ℤ) : ℝ) * binWidth),
          (S.instOccupancy v u : ℝ) := rfl

/-- Rolling-hour average occupancy $\sum_{k=0}^{3} \bar{n}_{v, t + k}$. -/
def rollingAvgOccupancy (S : TrafficSchedule V F) (v : V) (t : ℤ) : ℝ :=
  ∑ k ∈ Finset.range 4, S.binAvgOccupancy v (t + (k : ℤ))

lemma rollingAvgOccupancy_def (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.rollingAvgOccupancy v t = ∑ k ∈ Finset.range 4, S.binAvgOccupancy v (t + (k : ℤ)) := rfl

/-- Instantaneous occupancy `(S.instOccupancy v · : ℝ)` is interval-integrable on every interval. -/
theorem intervalIntegrable_instOccupancy (S : TrafficSchedule V F) (v : V) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ (S.instOccupancy v u : ℝ)) volume a b := by
  let g : F → ℝ → ℝ := fun f ↦
    (Set.Ico (S.entryTime v f) (S.exitTime v f)).indicator (fun _ ↦ (1 : ℝ))
  have heq : (fun u ↦ (S.instOccupancy v u : ℝ)) =
      ∑ f ∈ Finset.univ.filter (fun f ↦ v ∈ S.footprint f), g f := by
    ext u
    rw [S.cast_instOccupancy_eq_sum_indicator v u, Finset.sum_apply]
  rw [heq]
  refine IntervalIntegrable.sum (Finset.univ.filter fun f ↦ v ∈ S.footprint f) fun f _ ↦ ?_
  exact (integrableOn_const (hs := by simp [Real.volume_Ico])).integrable_indicator
    measurableSet_Ico |>.intervalIntegrable

private lemma setIntegral_sum_indicators {ι : Type*} (s : Finset ι) (e x : ι → ℝ) (a b : ℝ) :
    ∫ u in Set.Ioc a b,
        (∑ i ∈ s, (Set.Ico (e i) (x i)).indicator (fun _ ↦ (1 : ℝ)) u) ∂volume =
      ∑ i ∈ s, ∫ u in Set.Ioc a b,
        (Set.Ico (e i) (x i)).indicator (fun _ ↦ (1 : ℝ)) u ∂volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hint_i : IntegrableOn
        ((Set.Ico (e i) (x i)).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioc a b) volume :=
      ((integrableOn_const (hs := by simp [Real.volume_Ico])).integrable_indicator
        measurableSet_Ico).integrableOn
    have hint_s : IntegrableOn
        (fun u ↦ ∑ j ∈ s, (Set.Ico (e j) (x j)).indicator (fun _ ↦ (1 : ℝ)) u)
        (Set.Ioc a b) volume := by
      have hfn : (fun u ↦ ∑ j ∈ s, (Set.Ico (e j) (x j)).indicator (fun _ ↦ (1 : ℝ)) u) =
          ∑ j ∈ s, (Set.Ico (e j) (x j)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext u; rw [Finset.sum_apply]
      rw [hfn]
      exact MeasureTheory.integrable_finsetSum' s fun j _ ↦
        ((integrableOn_const (hs := by simp [Real.volume_Ico])).integrable_indicator
          measurableSet_Ico).integrableOn
    simp_rw [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add hint_i hint_s, ih]

/-- Closed-form dwell-overlap identity for bin-aggregated average occupancy $\bar{n}_{v,t}$. -/
theorem binAvgOccupancy_eq_sum_overlap (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.binAvgOccupancy v t =
      binWidth⁻¹ *
        ∑ f ∈ Finset.univ.filter (fun f ↦ v ∈ S.footprint f),
          max 0 (min (((t + 1 : ℤ) : ℝ) * binWidth) (S.exitTime v f) -
            max ((t : ℝ) * binWidth) (S.entryTime v f)) := by
  rw [binAvgOccupancy_def]
  congr 1
  set a : ℝ := (t : ℝ) * binWidth
  set b : ℝ := ((t + 1 : ℤ) : ℝ) * binWidth
  have hab : a ≤ b := by
    dsimp [a, b]; push_cast; nlinarith [binWidth_pos]
  rw [intervalIntegral.integral_of_le hab]
  have heq : (fun u ↦ (S.instOccupancy v u : ℝ)) =
      fun u ↦ ∑ f ∈ Finset.univ.filter (fun f ↦ v ∈ S.footprint f),
        (Set.Ico (S.entryTime v f) (S.exitTime v f)).indicator (fun _ ↦ (1 : ℝ)) u := by
    ext u; exact S.cast_instOccupancy_eq_sum_indicator v u
  rw [heq, setIntegral_sum_indicators]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ico]
  simp only [MeasureTheory.integral_const, Measure.restrict_restrict measurableSet_Ico,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  have hIoc_Ico : volume.real (Set.Ico (S.entryTime v f) (S.exitTime v f) ∩ Set.Ioc a b) =
      volume.real (Set.Ioo (max a (S.entryTime v f)) (min b (S.exitTime v f))) := by
    have hsub1 : Set.Ioo (max a (S.entryTime v f)) (min b (S.exitTime v f)) ⊆
        Set.Ico (S.entryTime v f) (S.exitTime v f) ∩ Set.Ioc a b := by
      rintro x ⟨hx1, hx2⟩
      exact ⟨⟨(le_max_right _ _).trans hx1.le, hx2.trans_le (min_le_right _ _)⟩,
        ⟨(le_max_left _ _).trans_lt hx1, hx2.le.trans (min_le_left _ _)⟩⟩
    have hsub2 : Set.Ico (S.entryTime v f) (S.exitTime v f) ∩ Set.Ioc a b ⊆
        Set.Icc (max a (S.entryTime v f)) (min b (S.exitTime v f)) := by
      rintro x ⟨⟨he, hx⟩, ⟨ha, hb⟩⟩
      exact ⟨max_le ha.le he, le_min hb hx.le⟩
    apply le_antisymm
    · exact (measureReal_mono hsub2 (by simp [Real.volume_Icc])).trans_eq
        (by simp [Measure.real, Real.volume_Icc, Real.volume_Ioo])
    · exact measureReal_mono hsub1
        ((by simp [Real.volume_Icc] : volume (Set.Icc _ _) ≠ ⊤) |> fun htop ↦
          ne_top_of_le_ne_top htop (measure_mono hsub2))
  rw [hIoc_Ico]
  simp only [Measure.real, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal', max_comm]

end Occupancy

end TrafficSchedule

/-! ### 2. Regulations, Flow-Scoped Regulations, Margins, and Effective Windows -/

/-- Volume-wide ATFM regulation quadruple $\rho = (v_c, t_{i,c}, t_{f,c}, \tau_c)$. -/
@[ext]
structure Regulation (V : Type*) where
  /-- Controlled traffic volume $v_c \in \mathcal{V}$. -/
  volume : V
  /-- Nominal start bin $t_{i,c}$. -/
  tStart : ℤ
  /-- Nominal end bin $t_{f,c}$. -/
  tEnd : ℤ
  /-- Hourly entry-rate limit $\tau_c \in \mathbb{N}$ (entries per hour). -/
  rate : ℕ
  deriving DecidableEq

/-- Flow-scoped ATFM regulation $\rho(\mathcal{C}, [t_i, t_f], \tau)$ restricting slot metering at
volume $v_c$ to a flight subset `scope` $\subseteq \mathcal{F}$ (recovering volume-wide `Regulation`
when `scope = Finset.univ`). -/
@[ext]
structure FlowRegulation (V F : Type*) where
  /-- Controlled traffic volume $v_c \in \mathcal{V}$. -/
  volume : V
  /-- Regulated flight flow filter $\mathcal{C} \subseteq \mathcal{F}$. -/
  scope : Finset F
  /-- Nominal start bin $t_{i,c}$. -/
  tStart : ℤ
  /-- Nominal end bin $t_{f,c}$. -/
  tEnd : ℤ
  /-- Hourly entry-rate limit $\tau_c \in \mathbb{N}$ (entries per hour). -/
  rate : ℕ
  deriving DecidableEq

/-- Regulation early-activation and post-release margin parameters $(\Delta_e, \Delta_r)$ satisfying
$0 \le \Delta_e \le 3$ and $\Delta_r \ge 1$. -/
@[ext]
structure RegulationMargins where
  /-- Early activation look-back margin $\Delta_e \in \{0, 1, 2, 3\}$. -/
  deltaEarly : ℕ
  /-- Post-regulation release margin $\Delta_r \ge 1$. -/
  deltaRelease : ℕ
  /-- Upper bound $\Delta_e \le 3$ (up to $45$ minutes before nominal start). -/
  early_le_three : deltaEarly ≤ 3
  /-- Lower bound $\Delta_r \ge 1$. -/
  one_le_release : 1 ≤ deltaRelease

namespace Regulation

variable {V F : Type*}

/-- Admissibility of a regulation $\rho = (v_c, t_{i,c}, t_{f,c}, \tau_c)$ with positive slot rate
$\tau_c \ge 1$ and nominal period $[t_{i,c}, t_{f,c}]_{\mathbb{Z}} \subseteq \mathcal{T}$. -/
def IsAdmissible (ρ : Regulation V) : Prop :=
  ρ.tStart ≤ ρ.tEnd ∧ Finset.Icc ρ.tStart ρ.tEnd ⊆ planningBins ∧ 1 ≤ ρ.rate

lemma isAdmissible_def (ρ : Regulation V) :
    ρ.IsAdmissible ↔ ρ.tStart ≤ ρ.tEnd ∧ Finset.Icc ρ.tStart ρ.tEnd ⊆ planningBins ∧ 1 ≤ ρ.rate :=
  Iff.rfl

/-- Canonical embedding of a volume-wide `Regulation V` as a `FlowRegulation V F` capturing all
flights (`scope = Finset.univ`). -/
def toFlowRegulation [Fintype F] (ρ : Regulation V) : FlowRegulation V F where
  volume := ρ.volume
  scope := Finset.univ
  tStart := ρ.tStart
  tEnd := ρ.tEnd
  rate := ρ.rate

lemma toFlowRegulation_def [Fintype F] (ρ : Regulation V) :
    ρ.toFlowRegulation (F := F) =
      ⟨ρ.volume, Finset.univ, ρ.tStart, ρ.tEnd, ρ.rate⟩ := rfl

@[simp, grind =]
lemma toFlowRegulation_volume [Fintype F] (ρ : Regulation V) :
    (ρ.toFlowRegulation (F := F)).volume = ρ.volume := rfl

@[simp, grind =]
lemma toFlowRegulation_scope [Fintype F] (ρ : Regulation V) :
    (ρ.toFlowRegulation (F := F)).scope = Finset.univ := rfl

@[simp, grind =]
lemma toFlowRegulation_tStart [Fintype F] (ρ : Regulation V) :
    (ρ.toFlowRegulation (F := F)).tStart = ρ.tStart := rfl

@[simp, grind =]
lemma toFlowRegulation_tEnd [Fintype F] (ρ : Regulation V) :
    (ρ.toFlowRegulation (F := F)).tEnd = ρ.tEnd := rfl

@[simp, grind =]
lemma toFlowRegulation_rate [Fintype F] (ρ : Regulation V) :
    (ρ.toFlowRegulation (F := F)).rate = ρ.rate := rfl

/-- Effective active discrete bin window
$I_c^{\mathrm{eff}} = [t_{i,c} - \Delta_e, t_{f,c} + \Delta_r]_{\mathbb{Z}} \cap \mathcal{T}$. -/
def effectiveActiveBins (ρ : Regulation V) (m : RegulationMargins) : Finset ℤ :=
  Finset.Icc (ρ.tStart - (m.deltaEarly : ℤ)) (ρ.tEnd + (m.deltaRelease : ℤ)) ∩ planningBins

lemma effectiveActiveBins_def (ρ : Regulation V) (m : RegulationMargins) :
    ρ.effectiveActiveBins m =
      Finset.Icc (ρ.tStart - (m.deltaEarly : ℤ)) (ρ.tEnd + (m.deltaRelease : ℤ)) ∩ planningBins :=
  rfl

@[simp, grind =]
lemma mem_effectiveActiveBins_iff (ρ : Regulation V) (m : RegulationMargins) (t : ℤ) :
    t ∈ ρ.effectiveActiveBins m ↔
      (ρ.tStart - (m.deltaEarly : ℤ) ≤ t ∧ t ≤ ρ.tEnd + (m.deltaRelease : ℤ)) ∧
        (0 ≤ t ∧ t ≤ 95) := by
  simp [effectiveActiveBins]

/-- Continuous effective window start $a_c = (t_{i,c} - \Delta_e)\Delta$. -/
def windowStart (ρ : Regulation V) (m : RegulationMargins) : ℝ :=
  ((ρ.tStart - (m.deltaEarly : ℤ) : ℤ) : ℝ) * binWidth

lemma windowStart_def (ρ : Regulation V) (m : RegulationMargins) :
    ρ.windowStart m = ((ρ.tStart - (m.deltaEarly : ℤ) : ℤ) : ℝ) * binWidth := rfl

/-- Continuous effective window end $b_c = (t_{f,c} + \Delta_r + 1)\Delta$. -/
def windowEnd (ρ : Regulation V) (m : RegulationMargins) : ℝ :=
  ((ρ.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) * binWidth

lemma windowEnd_def (ρ : Regulation V) (m : RegulationMargins) :
    ρ.windowEnd m = ((ρ.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) * binWidth := rfl

/-- Continuous effective regulation window $W_c^{\mathrm{eff}} = [a_c, b_c)$. -/
def effectiveWindow (ρ : Regulation V) (m : RegulationMargins) : Set ℝ :=
  Set.Ico (ρ.windowStart m) (ρ.windowEnd m)

lemma effectiveWindow_def (ρ : Regulation V) (m : RegulationMargins) :
    ρ.effectiveWindow m = Set.Ico (ρ.windowStart m) (ρ.windowEnd m) := rfl

/-- A timestamp $u$ belongs to $W_c^{\mathrm{eff}} = [a_c, b_c)$ iff its entry bin $b(u)$ lies in
$[t_{i,c} - \Delta_e, t_{f,c} + \Delta_r]_{\mathbb{Z}}$. -/
@[simp, grind =]
theorem mem_effectiveWindow_iff (ρ : Regulation V) (m : RegulationMargins) (u : ℝ) :
    u ∈ ρ.effectiveWindow m ↔
      ρ.tStart - (m.deltaEarly : ℤ) ≤ entryBin u ∧
        entryBin u ≤ ρ.tEnd + (m.deltaRelease : ℤ) := by
  rw [effectiveWindow_def, windowStart_def, windowEnd_def, Set.mem_Ico, entryBin_def]
  have hbw : (0 : ℝ) < binWidth := binWidth_pos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Int.le_floor.mpr ((le_div_iff₀ hbw).mpr h1), ?_⟩
    have hdiv : u / binWidth < ((ρ.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) :=
      (div_lt_iff₀ hbw).mpr h2
    have hfl : (⌊u / binWidth⌋ : ℝ) < ((ρ.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) :=
      (Int.floor_le _).trans_lt hdiv
    have hflZ : ⌊u / binWidth⌋ < ρ.tEnd + (m.deltaRelease : ℤ) + 1 := by exact_mod_cast hfl
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(le_div_iff₀ hbw).mp ((Int.cast_le.mpr h1).trans (Int.floor_le _)), ?_⟩
    have hlt : ⌊u / binWidth⌋ + 1 ≤ ρ.tEnd + (m.deltaRelease : ℤ) + 1 := by omega
    have hdiv : u / binWidth < ((ρ.tEnd + (m.deltaRelease : ℤ) + 1 : ℤ) : ℝ) :=
      (Int.lt_floor_add_one (u / binWidth)).trans_le (by exact_mod_cast hlt)
    exact (div_lt_iff₀ hbw).mp hdiv

end Regulation

namespace FlowRegulation

variable {V F : Type*}

/-- Underlying volume-wide `Regulation V` stripping the flow filter `scope`. -/
def toRegulation (ρ : FlowRegulation V F) : Regulation V where
  volume := ρ.volume
  tStart := ρ.tStart
  tEnd := ρ.tEnd
  rate := ρ.rate

lemma toRegulation_def (ρ : FlowRegulation V F) :
    ρ.toRegulation = ⟨ρ.volume, ρ.tStart, ρ.tEnd, ρ.rate⟩ := rfl

@[simp, grind =]
lemma toRegulation_volume (ρ : FlowRegulation V F) : ρ.toRegulation.volume = ρ.volume := rfl

@[simp, grind =]
lemma toRegulation_tStart (ρ : FlowRegulation V F) : ρ.toRegulation.tStart = ρ.tStart := rfl

@[simp, grind =]
lemma toRegulation_tEnd (ρ : FlowRegulation V F) : ρ.toRegulation.tEnd = ρ.tEnd := rfl

@[simp, grind =]
lemma toRegulation_rate (ρ : FlowRegulation V F) : ρ.toRegulation.rate = ρ.rate := rfl

/-- Admissibility of a flow-scoped regulation $\rho$. -/
def IsAdmissible (ρ : FlowRegulation V F) : Prop :=
  ρ.toRegulation.IsAdmissible

lemma isAdmissible_def (ρ : FlowRegulation V F) :
    ρ.IsAdmissible ↔ ρ.toRegulation.IsAdmissible := Iff.rfl

end FlowRegulation

end Papers.arxiv_2510_23402

end
