module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.MarkedCountingHelpers
public import Papers.arxiv_2511_07650.PointProcessQueue

import Mathlib.MeasureTheory.Function.Floor

/-!
# Zero-Buffer Loss Queue Pathwise Simulator and Marked-Counting Integrals

Constructs the pathwise discrete-event dynamics for the zero-buffer $M_t/G/c_n/c_n$ loss queue
with general initial occupancy (`\label{eq:N^n}`, `\label{eq:rho^n1}`, `\label{eq:rhon-init}`):

- Recursive admission predicate `zeroBufferAdmit`, occupancy `zeroBufferCount` (`N_t`), left-limit
  occupancy `zeroBufferLeftCount` (`N_{t-}`), admitted arrivals `zeroBufferAdmitted` (`B_t`),
  new departures `zeroBufferDepartedNew` (`C_t`), total departures `zeroBufferDeparted` (`D_t`), and
  blocked arrivals `zeroBufferBlocked` (`L_t`).
- Pathwise capacity invariants (`0 ≤ N_t ≤ cap`, `0 ≤ N_{t-} ≤ cap`), genuine left-limit property
  `zeroBufferLeftCount_tendsto_nhdsWithin_lt`, and decomposition `N_t = N_init(t) + B_t - C_t`
  (`\label{eq:XBC}`).
- Marked-counting integral representations (`zeroBuffer_eq_markedCountingIntegral`) of `B_t`, `C_t`,
  and `L_t` (`\label{eq:rho^n0}`, `\label{eq:BCsplit}`, `\label{eq:bar-L-*}`).

## Main declarations

- `Papers.«arxiv-2511.07650».zeroBufferAdmit`
- `Papers.«arxiv-2511.07650».zeroBufferCount`, `Papers.«arxiv-2511.07650».zeroBufferLeftCount`
- `Papers.«arxiv-2511.07650».zeroBufferAdmitted`,
  `Papers.«arxiv-2511.07650».zeroBufferDepartedNew`,
  `Papers.«arxiv-2511.07650».zeroBufferDeparted`,
  `Papers.«arxiv-2511.07650».zeroBufferBlocked`
- `Papers.«arxiv-2511.07650».zeroBufferCount_le_cap`,
  `Papers.«arxiv-2511.07650».zeroBufferCount_eq_init_add_admitted_sub`,
  `Papers.«arxiv-2511.07650».zeroBuffer_eq_markedCountingIntegral`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - `\label{eq:N^n}`, `\label{eq:rho^n1}`, `\label{eq:rhon-init}`:
    `zeroBufferAdmit`, `zeroBufferCount`, `zeroBufferLeftCount`
  - `\label{eq:BCsplit}`, `\label{eq:XBC}`: `zeroBufferAdmitted`, `zeroBufferDepartedNew`,
    `zeroBufferCount_eq_init_add_admitted_sub`
  - `\label{eq:rho^n0}`, `\label{eq:bar-L-*}`: `zeroBuffer_eq_markedCountingIntegral`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section PathwiseDynamics

/-- Recursive admission decision for the `i`-th arrival (0-indexed) in a zero-buffer loss queue
with `cap` servers, `N0` initial customers having remaining service times `V0`, arrival measure `μ`,
and arrival service times `V`. An arrival at finite time `T_i` is admitted iff `N_{T_i -} < cap`. -/
def zeroBufferAdmit (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) : ℕ → Bool
  | i =>
    if countingJumpTime μ i = ∞ then false
    else
      let t := (countingJumpTime μ i).toReal
      let initBusy := ∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0
      let newBusy := ∑ j : Fin i,
        if zeroBufferAdmit cap N0 V0 μ V j ∧ t ≤ (countingJumpTime μ j).toReal + V j then 1
        else 0
      decide (initBusy + newBusy < cap)

/-- Unfolding equation for `zeroBufferAdmit`. -/
theorem zeroBufferAdmit_eq (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (i : ℕ) :
    zeroBufferAdmit cap N0 V0 μ V i =
      if countingJumpTime μ i = ∞ then false
      else
        let t := (countingJumpTime μ i).toReal
        let initBusy := ∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0
        let newBusy := ∑ j ∈ Finset.range i,
          if zeroBufferAdmit cap N0 V0 μ V j ∧ t ≤ (countingJumpTime μ j).toReal + V j then 1
          else 0
        decide (initBusy + newBusy < cap) := by
  rw [zeroBufferAdmit.eq_1]
  by_cases hi : countingJumpTime μ i = ∞
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    congr 3
    refine Finset.sum_bij (fun (j : Fin i) _ ↦ (j : ℕ))
      (fun j _ ↦ Finset.mem_range.mpr j.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Number of busy servers `N_t` at time `t` in the zero-buffer loss system (`\label{eq:N^n}`,
`\label{eq:rhon-init}`). -/
def zeroBufferCount (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) : ℕ :=
  (∑ k ∈ Finset.range N0, if t < V0 k then (1 : ℕ) else 0) +
    ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
      if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
          zeroBufferAdmit cap N0 V0 μ V i = true ∧ t < (countingJumpTime μ i).toReal + V i
      then 1 else 0

/-- Defining equation for `zeroBufferCount`. -/
theorem zeroBufferCount_def (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) :
    zeroBufferCount cap N0 V0 μ V t =
      (∑ k ∈ Finset.range N0, if t < V0 k then (1 : ℕ) else 0) +
        ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
          if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
              zeroBufferAdmit cap N0 V0 μ V i = true ∧ t < (countingJumpTime μ i).toReal + V i
          then 1 else 0 := rfl

/-- Left-limit occupancy `N_{t-}` at time `t` in the zero-buffer loss system. -/
def zeroBufferLeftCount (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) : ℕ :=
  (∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0) +
    ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
      if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
          zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i
      then 1 else 0

/-- Defining equation for `zeroBufferLeftCount`. -/
theorem zeroBufferLeftCount_def (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) :
    zeroBufferLeftCount cap N0 V0 μ V t =
      (∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0) +
        ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
          if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
              zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i
          then 1 else 0 := rfl

/-- Cumulative admitted arrivals `B_t` in `(0, t]` (`\label{eq:BCsplit}`). -/
def zeroBufferAdmitted (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) : ℕ :=
  ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
    if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
        zeroBufferAdmit cap N0 V0 μ V i = true then 1 else 0

/-- Defining equation for `zeroBufferAdmitted`. -/
theorem zeroBufferAdmitted_def (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) :
    zeroBufferAdmitted cap N0 V0 μ V t =
      ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
        if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
            zeroBufferAdmit cap N0 V0 μ V i = true then 1 else 0 := rfl

/-- Cumulative completed services `C_t` in `(0, t]` from customers admitted in `(0, t]`
(`\label{eq:BCsplit}`). -/
def zeroBufferDepartedNew (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) : ℕ :=
  ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
    if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
        zeroBufferAdmit cap N0 V0 μ V i = true ∧ (countingJumpTime μ i).toReal + V i ≤ t
    then 1 else 0

/-- Defining equation for `zeroBufferDepartedNew`. -/
theorem zeroBufferDepartedNew_def (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (t : ℝ) :
    zeroBufferDepartedNew cap N0 V0 μ V t =
      ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
        if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
            zeroBufferAdmit cap N0 V0 μ V i = true ∧
            (countingJumpTime μ i).toReal + V i ≤ t
        then 1 else 0 := rfl

/-- Cumulative total departures `D_t` by time `t`, combining initial departures and new
departures. -/
def zeroBufferDeparted (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) : ℕ :=
  (∑ k ∈ Finset.range N0, if V0 k ≤ t then (1 : ℕ) else 0) +
    zeroBufferDepartedNew cap N0 V0 μ V t

/-- Defining equation for `zeroBufferDeparted`. -/
theorem zeroBufferDeparted_def (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) :
    zeroBufferDeparted cap N0 V0 μ V t =
      (∑ k ∈ Finset.range N0, if V0 k ≤ t then (1 : ℕ) else 0) +
        zeroBufferDepartedNew cap N0 V0 μ V t := rfl

/-- Cumulative blocked arrivals `L_t` in `(0, t]` (`\label{cor:accum-block}`). -/
def zeroBufferBlocked (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) : ℕ :=
  ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
    if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
        zeroBufferAdmit cap N0 V0 μ V i = false then 1 else 0

/-- Defining equation for `zeroBufferBlocked`. -/
theorem zeroBufferBlocked_def (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (t : ℝ) :
    zeroBufferBlocked cap N0 V0 μ V t =
      ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (max t 0))⌋₊,
        if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
            zeroBufferAdmit cap N0 V0 μ V i = false then 1 else 0 := rfl

private lemma jump_range_trunc_eq {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (f : ℕ → ℕ)
    (hf : ∀ i, ⌊μ.real (Ioc 0 s)⌋₊ ≤ i → f i = 0) :
    ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 t)⌋₊, f i =
      ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 s)⌋₊, f i := by
  have hs0 := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hs
  have ht0 := restrict_Ioc_shift_jumpTimes hint hfin le_rfl (hs.trans hst)
  have hle : ⌊μ.real (Ioc 0 s)⌋₊ ≤ ⌊μ.real (Ioc 0 t)⌋₊ := by
    refine Nat.floor_mono ?_
    exact measureReal_mono (Ioc_subset_Ioc_right hst) (hfin t (hs.trans hst)).ne
  rw [← Finset.sum_subset (Finset.range_mono hle) fun i _ hi ↦ ?_]
  rw [Finset.mem_range, not_lt] at hi
  exact hf i hi

/-- For an orderly arrival measure `μ`, the `i`-th arrival is admitted iff `T_i < ∞` and
`N_{T_i -} < cap`. -/
theorem zeroBufferAdmit_eq_true_iff (cap N0 : ℕ) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, μ {x} ≤ 1)
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) (V : ℕ → ℝ) (i : ℕ) :
    zeroBufferAdmit cap N0 V0 μ V i = true ↔
      countingJumpTime μ i ≠ ∞ ∧
        zeroBufferLeftCount cap N0 V0 μ V (countingJumpTime μ i).toReal < cap := by
  rw [zeroBufferAdmit_eq]
  by_cases hi : countingJumpTime μ i = ∞
  · simp [hi]
  · have hpos : 0 < (countingJumpTime μ i).toReal :=
      ENNReal.toReal_pos (countingJumpTime_pos hfin i).ne' hi
    have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
    have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hpos.le
    simp only [hq0, zero_add] at hshift
    have hi_range : i < ⌊μ.real (Ioc 0 (countingJumpTime μ i).toReal)⌋₊ :=
      ((hshift.2 i).mp ⟨hi, hpos, le_rfl⟩).2
    have hleft_eq :
        zeroBufferLeftCount cap N0 V0 μ V (countingJumpTime μ i).toReal =
          (∑ k ∈ Finset.range N0, if (countingJumpTime μ i).toReal ≤ V0 k then 1 else 0) +
            ∑ j ∈ Finset.range i,
              if zeroBufferAdmit cap N0 V0 μ V j ∧
                  (countingJumpTime μ i).toReal ≤ (countingJumpTime μ j).toReal + V j then 1
              else 0 := by
      rw [zeroBufferLeftCount_def, max_eq_left hpos.le]
      congr 1
      rw [← Finset.sum_subset (Finset.range_mono hi_range.le) ?_]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j < i := Finset.mem_range.mp hj
        have hlt : countingJumpTime μ j < countingJumpTime μ i :=
          countingJumpTime_strictMono_of_lt_top hint hsimp hfin hji
            (ne_top_of_le_ne_top hi (monotone_countingJumpTime μ hji.le))
        have hj_fin : countingJumpTime μ j ≠ ∞ :=
          ne_top_of_le_ne_top hi (monotone_countingJumpTime μ hji.le)
        have hj_real : (countingJumpTime μ j).toReal < (countingJumpTime μ i).toReal :=
          (ENNReal.toReal_lt_toReal hj_fin hi).mpr hlt
        simp [hj_fin, hj_real]
      · intro j hj1 hj2
        rw [Finset.mem_range, not_lt] at hj2
        have hj_le : countingJumpTime μ i ≤ countingJumpTime μ j := monotone_countingJumpTime μ hj2
        have hnot : ¬ (countingJumpTime μ j ≠ ∞ ∧
            (countingJumpTime μ j).toReal < (countingJumpTime μ i).toReal) := by
          rintro ⟨hfj, hlt⟩
          exact hlt.not_ge ((ENNReal.toReal_le_toReal hi hfj).mpr hj_le)
        have hnot' : ¬ (countingJumpTime μ j ≠ ∞ ∧
            (countingJumpTime μ j).toReal < (countingJumpTime μ i).toReal ∧
            zeroBufferAdmit cap N0 V0 μ V j = true ∧
            (countingJumpTime μ i).toReal ≤ (countingJumpTime μ j).toReal + V j) :=
          fun h ↦ hnot ⟨h.1, h.2.1⟩
        exact ite_eq_right hnot'
    simp [hi, hleft_eq]

/-- For an orderly arrival measure `μ` and any `t > 0`, `zeroBufferCount ... s` is eventually
constant in `𝓝[<] t` and equal to `zeroBufferLeftCount ... t`, and similarly `zeroBufferLeftCount`
is left-continuous (eventually constant in `𝓝[<] t`). -/
theorem zeroBufferLeftCount_eventuallyEq (cap N0 : ℕ) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (V : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    (∀ᶠ s in 𝓝[<] t, zeroBufferCount cap N0 V0 μ V s = zeroBufferLeftCount cap N0 V0 μ V t) ∧
      (∀ᶠ s in 𝓝[<] t,
        zeroBufferLeftCount cap N0 V0 μ V s = zeroBufferLeftCount cap N0 V0 μ V t) := by
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl ht.le
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  let m : ℕ := ⌊μ.real (Ioc 0 t)⌋₊
  have hinit_ev : ∀ k ∈ Finset.range N0,
      ∀ᶠ s in 𝓝[<] t,
        (if s < V0 k then (1 : ℕ) else 0) = (if t ≤ V0 k then (1 : ℕ) else 0) ∧
        (if s ≤ V0 k then (1 : ℕ) else 0) = (if t ≤ V0 k then (1 : ℕ) else 0) := by
    intro k _
    by_cases hk : t ≤ V0 k
    · filter_upwards [eventually_nhdsWithin_of_forall fun s hs ↦ hs] with s hs
      have hs' : s < t := hs
      simp [hk, hs'.trans_le hk, (hs'.trans_le hk).le]
    · push Not at hk
      filter_upwards [Ioo_mem_nhdsLT hk] with s hs
      have hnot1 : ¬ s < V0 k := not_lt.mpr hs.1.le
      have hnot2 : ¬ s ≤ V0 k := not_le.mpr hs.1
      simp [not_le.mpr hk, hnot1, hnot2]
  have hnew_ev : ∀ i ∈ Finset.range m,
      ∀ᶠ s in 𝓝[<] t,
        (if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ s ∧
            zeroBufferAdmit cap N0 V0 μ V i = true ∧ s < (countingJumpTime μ i).toReal + V i
          then (1 : ℕ) else 0) =
          (if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
              zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i
            then 1 else 0) ∧
        (if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < s ∧
            zeroBufferAdmit cap N0 V0 μ V i = true ∧ s ≤ (countingJumpTime μ i).toReal + V i
          then (1 : ℕ) else 0) =
          (if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
              zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i
            then 1 else 0) := by
    intro i hi
    have hmem := (hshift.2 i).mpr ⟨Nat.zero_le i, Finset.mem_range.mp hi⟩
    by_cases hTi : (countingJumpTime μ i).toReal < t
    · have h1 : ∀ᶠ s in 𝓝[<] t, (countingJumpTime μ i).toReal < s :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hTi) fun _ h ↦ h.1
      by_cases hdep : t ≤ (countingJumpTime μ i).toReal + V i
      · filter_upwards [h1, eventually_nhdsWithin_of_forall fun _ h ↦ h] with s hs1 hs2
        have hs2' : s < t := hs2
        simp [hmem.1, hTi, hs1, hs1.le, hdep, hs2'.trans_le hdep, (hs2'.trans_le hdep).le]
      · push Not at hdep
        filter_upwards [h1, Ioo_mem_nhdsLT hdep] with s hs1 hs2
        simp [hmem.1, hTi, hs1, hs1.le, not_le.mpr hdep, not_lt.mpr hs2.1.le, not_le.mpr hs2.1]
    · have heq : (countingJumpTime μ i).toReal = t := le_antisymm hmem.2.2 (not_lt.mp hTi)
      filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h] with s hs
      have hs' : s < t := hs
      simp [heq, hs'.not_ge, not_lt.mpr hs'.le]
  have hall_init := (Filter.eventually_all_finset (Finset.range N0)).mpr hinit_ev
  have hall_new := (Filter.eventually_all_finset (Finset.range m)).mpr hnew_ev
  have hpos_ev : ∀ᶠ s in 𝓝[<] t, 0 ≤ s :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT ht) fun _ h ↦ h.1.le
  suffices hboth : ∀ᶠ s in 𝓝[<] t,
      zeroBufferCount cap N0 V0 μ V s = zeroBufferLeftCount cap N0 V0 μ V t ∧
      zeroBufferLeftCount cap N0 V0 μ V s = zeroBufferLeftCount cap N0 V0 μ V t by
    exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩
  filter_upwards [hall_init, hall_new, hpos_ev,
    eventually_nhdsWithin_of_forall fun _ h ↦ h] with s hi_s hn_s hs0 hst
  have hst' : s < t := hst
  rw [zeroBufferCount_def, zeroBufferLeftCount_def, zeroBufferLeftCount_def,
    max_eq_left hs0, max_eq_left ht.le]
  have hsum_init1 :
      (∑ k ∈ Finset.range N0, if s < V0 k then (1 : ℕ) else 0) =
        ∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun k hk ↦ (hi_s k hk).1
  have hsum_init2 :
      (∑ k ∈ Finset.range N0, if s ≤ V0 k then (1 : ℕ) else 0) =
        ∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun k hk ↦ (hi_s k hk).2
  have hs_shift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hs0
  simp only [hq0, zero_add] at hs_shift
  have hrange1 := jump_range_trunc_eq hint hfin hs0 hst'.le
    (fun i ↦ if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ s ∧
        zeroBufferAdmit cap N0 V0 μ V i = true ∧ s < (countingJumpTime μ i).toReal + V i
      then 1 else 0)
    fun i hi ↦ by
      have hnot : ¬ (countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ s) := by
        rintro ⟨hfi, hle⟩
        have hmem := (hs_shift.2 i).mp ⟨hfi,
          ENNReal.toReal_pos (countingJumpTime_pos hfin i).ne' hfi, hle⟩
        exact hi.not_gt hmem.2
      exact ite_eq_right fun h ↦ hnot ⟨h.1, h.2.1⟩
  have hrange2 := jump_range_trunc_eq hint hfin hs0 hst'.le
    (fun i ↦ if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < s ∧
        zeroBufferAdmit cap N0 V0 μ V i = true ∧ s ≤ (countingJumpTime μ i).toReal + V i
      then 1 else 0)
    fun i hi ↦ by
      have hnot : ¬ (countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < s) := by
        rintro ⟨hfi, hlt⟩
        have hmem := (hs_shift.2 i).mp ⟨hfi,
          ENNReal.toReal_pos (countingJumpTime_pos hfin i).ne' hfi, hlt.le⟩
        exact hi.not_gt hmem.2
      exact ite_eq_right fun h ↦ hnot ⟨h.1, h.2.1⟩
  rw [← hrange1, ← hrange2]
  constructor
  · rw [hsum_init1, Finset.sum_congr rfl fun i hi ↦ (hn_s i hi).1]
  · rw [hsum_init2, Finset.sum_congr rfl fun i hi ↦ (hn_s i hi).2]

/-- True left-limit characterization: `(zeroBufferCount ... s : ℝ) → zeroBufferLeftCount ... t` as
`s ↑ t` for `t > 0`, and `H(s) := 1_{N_{s-} < cap}` is left-continuous at every `t > 0`. -/
theorem zeroBufferLeftCount_tendsto_nhdsWithin_lt (cap N0 : ℕ) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (V : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s ↦ (zeroBufferCount cap N0 V0 μ V s : ℝ)) (𝓝[<] t)
        (𝓝 (zeroBufferLeftCount cap N0 V0 μ V t : ℝ)) ∧
      Tendsto (fun s ↦ if zeroBufferLeftCount cap N0 V0 μ V s < cap then (1 : ℝ) else 0) (𝓝[<] t)
        (𝓝 (if zeroBufferLeftCount cap N0 V0 μ V t < cap then (1 : ℝ) else 0)) := by
  have hev := zeroBufferLeftCount_eventuallyEq cap N0 V0 hint hfin V ht
  refine ⟨tendsto_const_nhds.congr' (hev.1.mono fun s hs ↦ by simp [hs]),
    tendsto_const_nhds.congr' (hev.2.mono fun s hs ↦ by simp [hs])⟩

/-- Pathwise capacity bound: if `N0 ≤ cap` and `μ` is orderly, then `zeroBufferCount ... t ≤ cap`
for all `t ≥ 0` and `zeroBufferLeftCount ... t ≤ cap` for all `t > 0`. -/
theorem zeroBufferCount_le_cap {cap N0 : ℕ} (hN0 : N0 ≤ cap) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, μ {x} ≤ 1)
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) (V : ℕ → ℝ) :
    (∀ t ≥ 0, zeroBufferCount cap N0 V0 μ V t ≤ cap) ∧
      (∀ t > 0, zeroBufferLeftCount cap N0 V0 μ V t ≤ cap) := by
  have hcnt : ∀ t ≥ 0, zeroBufferCount cap N0 V0 μ V t ≤ cap := by
    intro t ht
    let m : ℕ := ⌊μ.real (Ioc 0 t)⌋₊
    let S : Finset ℕ := (Finset.range m).filter (fun i ↦ zeroBufferAdmit cap N0 V0 μ V i = true)
    by_cases hS : S.Nonempty
    · let i₀ : ℕ := S.max' hS
      have hi₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hi₀_m : i₀ < m := Finset.mem_range.mp hi₀_mem.1
      have hadmit := (zeroBufferAdmit_eq_true_iff cap N0 V0 hint hsimp hfin V i₀).mp hi₀_mem.2
      have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
      have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl ht
      simp only [hq0, zero_add] at hshift
      have hi₀_le_t : (countingJumpTime μ i₀).toReal ≤ t :=
        ((hshift.2 i₀).mpr ⟨Nat.zero_le i₀, hi₀_m⟩).2.2
      have hi₀_pos : 0 < (countingJumpTime μ i₀).toReal :=
        ENNReal.toReal_pos (countingJumpTime_pos hfin i₀).ne' hadmit.1
      have hshift0 := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hi₀_pos.le
      simp only [hq0, zero_add] at hshift0
      have hi₀_range : i₀ < ⌊μ.real (Ioc 0 (countingJumpTime μ i₀).toReal)⌋₊ :=
        ((hshift0.2 i₀).mp ⟨hadmit.1, hi₀_pos, le_rfl⟩).2
      have hinit_le :
          (∑ k ∈ Finset.range N0, if t < V0 k then (1 : ℕ) else 0) ≤
            ∑ k ∈ Finset.range N0, if (countingJumpTime μ i₀).toReal ≤ V0 k then 1 else 0 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (hi₀_le_t.trans_lt h1).le)
        · exact zero_le_one
        · exact le_rfl
      have hsub_sum :
          (∑ i ∈ Finset.range m,
            if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
                zeroBufferAdmit cap N0 V0 μ V i = true ∧ t < (countingJumpTime μ i).toReal + V i
            then (1 : ℕ) else 0) ≤
            (∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (countingJumpTime μ i₀).toReal)⌋₊,
              if countingJumpTime μ i ≠ ∞ ∧
                  (countingJumpTime μ i).toReal < (countingJumpTime μ i₀).toReal ∧
                  zeroBufferAdmit cap N0 V0 μ V i = true ∧
                  (countingJumpTime μ i₀).toReal ≤ (countingJumpTime μ i).toReal + V i
              then 1 else 0) + 1 := by
        have hzero_hi :
            ∑ i ∈ Finset.range m \ Finset.range (i₀ + 1),
              (if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
                  zeroBufferAdmit cap N0 V0 μ V i = true ∧
                  t < (countingJumpTime μ i).toReal + V i then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi
          have hfalse : zeroBufferAdmit cap N0 V0 μ V i ≠ true := by
            intro htr
            have hle := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, htr⟩)
            change i ≤ i₀ at hle
            omega
          simp [hfalse]
        have hsplit : ∑ i ∈ Finset.range m,
            (if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
                zeroBufferAdmit cap N0 V0 μ V i = true ∧
                t < (countingJumpTime μ i).toReal + V i then (1 : ℕ) else 0) =
            ∑ i ∈ Finset.range (i₀ + 1),
              if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
                  zeroBufferAdmit cap N0 V0 μ V i = true ∧
                  t < (countingJumpTime μ i).toReal + V i then 1 else 0 := by
          rw [← Finset.sum_sdiff (Finset.range_mono (Nat.succ_le_of_lt hi₀_m)), hzero_hi, zero_add]
        rw [hsplit, Finset.sum_range_succ]
        have hlast : (if countingJumpTime μ i₀ ≠ ∞ ∧ (countingJumpTime μ i₀).toReal ≤ t ∧
            zeroBufferAdmit cap N0 V0 μ V i₀ = true ∧
            t < (countingJumpTime μ i₀).toReal + V i₀ then (1 : ℕ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        have hprev_le :
            (∑ i ∈ Finset.range i₀,
              if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
                  zeroBufferAdmit cap N0 V0 μ V i = true ∧
                  t < (countingJumpTime μ i).toReal + V i then (1 : ℕ) else 0) ≤
              ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (countingJumpTime μ i₀).toReal)⌋₊,
                if countingJumpTime μ i ≠ ∞ ∧
                    (countingJumpTime μ i).toReal < (countingJumpTime μ i₀).toReal ∧
                    zeroBufferAdmit cap N0 V0 μ V i = true ∧
                    (countingJumpTime μ i₀).toReal ≤ (countingJumpTime μ i).toReal + V i
                then 1 else 0 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono hi₀_range.le) ?_).trans' ?_
          · intro _ _ _; positivity
          · refine Finset.sum_le_sum fun j hj ↦ ?_
            have hji : j < i₀ := Finset.mem_range.mp hj
            have hfj : countingJumpTime μ j ≠ ∞ :=
              ne_top_of_le_ne_top hadmit.1 (monotone_countingJumpTime μ hji.le)
            have hj_lt : (countingJumpTime μ j).toReal < (countingJumpTime μ i₀).toReal :=
              (ENNReal.toReal_lt_toReal hfj hadmit.1).mpr
                (countingJumpTime_strictMono_of_lt_top hint hsimp hfin hji hfj)
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 ⟨hfj, hj_lt, h1.2.2.1, hi₀_le_t.trans h1.2.2.2.le⟩)
            · exact zero_le_one
            · exact le_rfl
        omega
      dsimp only [m] at hsub_sum
      rw [zeroBufferCount_def, max_eq_left ht]
      have hleft_unfold := hadmit.2
      rw [zeroBufferLeftCount_def, max_eq_left hi₀_pos.le] at hleft_unfold
      omega
    · rw [zeroBufferCount_def, max_eq_left ht]
      have hzero : ∑ i ∈ Finset.range m,
          (if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
              zeroBufferAdmit cap N0 V0 μ V i = true ∧ t < (countingJumpTime μ i).toReal + V i
          then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hfalse : zeroBufferAdmit cap N0 V0 μ V i ≠ true := fun htr ↦
          hS ⟨i, Finset.mem_filter.mpr ⟨hi, htr⟩⟩
        exact ite_eq_right fun h ↦ hfalse h.2.2.1
      dsimp only [m] at hzero
      have hinit_le : (∑ k ∈ Finset.range N0, if t < V0 k then (1 : ℕ) else 0) ≤ N0 := by
        calc _ ≤ ∑ _k ∈ Finset.range N0, (1 : ℕ) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = N0 := by simp
      omega
  refine ⟨hcnt, fun t ht ↦ ?_⟩
  have hev := (zeroBufferLeftCount_eventuallyEq cap N0 V0 hint hfin V ht).1
  have hpos : ∀ᶠ s in 𝓝[<] t, 0 ≤ s :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT ht) fun s hs ↦ hs.1.le
  obtain ⟨s, hs_eq, hs_nonneg⟩ := (hev.and hpos).exists
  rw [← hs_eq]
  exact hcnt s hs_nonneg

/-- Pathwise balance identity `N_t = N_init(t) + B_t - C_t` (`\label{eq:XBC}`) and arrival split
`L_t + B_t = ⌊μ.real (Ioc 0 t)⌋₊` for `t ≥ 0`. -/
theorem zeroBufferCount_eq_init_add_admitted_sub (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ)
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (V : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (zeroBufferCount cap N0 V0 μ V t : ℝ) =
        (∑ k ∈ Finset.range N0, if t < V0 k then (1 : ℝ) else 0) +
          (zeroBufferAdmitted cap N0 V0 μ V t : ℝ) -
          (zeroBufferDepartedNew cap N0 V0 μ V t : ℝ) ∧
      zeroBufferBlocked cap N0 V0 μ V t + zeroBufferAdmitted cap N0 V0 μ V t =
        ⌊μ.real (Ioc 0 t)⌋₊ := by
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl ht
  simp only [hq0, zero_add] at hshift
  constructor
  · have hnat :
        zeroBufferCount cap N0 V0 μ V t + zeroBufferDepartedNew cap N0 V0 μ V t =
          (∑ k ∈ Finset.range N0, if t < V0 k then (1 : ℕ) else 0) +
            zeroBufferAdmitted cap N0 V0 μ V t := by
      rw [zeroBufferCount_def, zeroBufferDepartedNew_def, zeroBufferAdmitted_def, max_eq_left ht,
        add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hcond : countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
          zeroBufferAdmit cap N0 V0 μ V i = true
      · rcases lt_or_ge t ((countingJumpTime μ i).toReal + V i) with hlt | hle
        · simp [hcond, hlt, not_le.mpr hlt]
        · simp [hcond, hle, not_lt.mpr hle]
      · have h1 : ¬ (countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
            zeroBufferAdmit cap N0 V0 μ V i = true ∧ t < (countingJumpTime μ i).toReal + V i) :=
          fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
        have h2 : ¬ (countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ t ∧
            zeroBufferAdmit cap N0 V0 μ V i = true ∧ (countingJumpTime μ i).toReal + V i ≤ t) :=
          fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hcond, add_zero]
    have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast at hreal ⊢
    linarith
  · rw [zeroBufferBlocked_def, zeroBufferAdmitted_def, max_eq_left ht, ← Finset.sum_add_distrib]
    calc ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 t)⌋₊, _
        = ∑ _i ∈ Finset.range ⌊μ.real (Ioc 0 t)⌋₊, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hmem := (hshift.2 i).mpr ⟨Nat.zero_le i, Finset.mem_range.mp hi⟩
          cases zeroBufferAdmit cap N0 V0 μ V i <;> simp [hmem.1, hmem.2.2]
      _ = ⌊μ.real (Ioc 0 t)⌋₊ := by simp

/-- Monotonicity on `Ici 0` of `zeroBufferAdmitted`, `zeroBufferDepartedNew`, and
`zeroBufferBlocked`. -/
theorem zeroBuffer_monotoneOn (cap N0 : ℕ) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) (V : ℕ → ℝ) :
    MonotoneOn (fun t ↦ (zeroBufferAdmitted cap N0 V0 μ V t : ℝ)) (Ici 0) ∧
      MonotoneOn (fun t ↦ (zeroBufferDepartedNew cap N0 V0 μ V t : ℝ)) (Ici 0) ∧
      MonotoneOn (fun t ↦ (zeroBufferBlocked cap N0 V0 μ V t : ℝ)) (Ici 0) := by
  have hsub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (f : ℕ → ℝ → ℕ)
      (hf_mono : ∀ i, f i s ≤ f i t) :
      (∑ i ∈ Finset.range ⌊μ.real (Ioc 0 s)⌋₊, f i s : ℝ) ≤
        ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 t)⌋₊, f i t := by
    exact_mod_cast (Finset.sum_le_sum fun i _ ↦ hf_mono i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.floor_mono (measureReal_mono (Ioc_subset_Ioc_right hst)
          (hfin t (hs.trans hst)).ne))) fun _ _ _ ↦ Nat.zero_le _)
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · simpa [zeroBufferAdmitted_def, max_eq_left hs, max_eq_left (hs.trans hst)] using
      hsub hs hst (fun i r ↦ if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ r ∧
        zeroBufferAdmit cap N0 V0 μ V i = true then 1 else 0) fun i ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 ⟨h1.1, h1.2.1.trans hst, h1.2.2⟩)
          · exact zero_le_one
          · exact le_rfl
  · simpa [zeroBufferDepartedNew_def, max_eq_left hs, max_eq_left (hs.trans hst)] using
      hsub hs hst (fun i r ↦ if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ r ∧
        zeroBufferAdmit cap N0 V0 μ V i = true ∧ (countingJumpTime μ i).toReal + V i ≤ r then 1
        else 0) fun i ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 ⟨h1.1, h1.2.1.trans hst, h1.2.2.1, h1.2.2.2.trans hst⟩)
          · exact zero_le_one
          · exact le_rfl
  · simpa [zeroBufferBlocked_def, max_eq_left hs, max_eq_left (hs.trans hst)] using
      hsub hs hst (fun i r ↦ if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal ≤ r ∧
        zeroBufferAdmit cap N0 V0 μ V i = false then 1 else 0) fun i ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 ⟨h1.1, h1.2.1.trans hst, h1.2.2⟩)
          · exact zero_le_one
          · exact le_rfl

end PathwiseDynamics

section MarkedIntegrals

/-- Marked-counting integral representations of `B_t`, `C_t`, and `L_t` for an orderly arrival
measure `A ω` (`\label{eq:rho^n0}`, `\label{eq:BCsplit}`, `\label{eq:bar-L-*}`). -/
theorem zeroBuffer_eq_markedCountingIntegral {Ω : Type*} (cap : ℕ) (N0 : ℕ) (V0 : ℕ → ℝ)
    {A : Ω → Measure ℝ} {V : ℕ → Ω → ℝ} {ω : Ω}
    (hint : ((A ω).restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, A ω {x} ≤ 1)
    (hfin : ∀ T ≥ 0, A ω (Ioc 0 T) < ∞) {t : ℝ} (ht : 0 ≤ t) :
    let H : ℝ → ℝ := fun u ↦ if zeroBufferLeftCount cap N0 V0 (A ω) (fun i ↦ V i ω) u < cap
      then 1 else 0
    (zeroBufferAdmitted cap N0 V0 (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ, H p.1 ∂(markedCountingMeasure A V ω) ∧
      (zeroBufferDepartedNew cap N0 V0 (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ,
          H p.1 * (if p.2 ≤ t - p.1 then (1 : ℝ) else 0) ∂(markedCountingMeasure A V ω) ∧
      (zeroBufferBlocked cap N0 V0 (A ω) (fun i ↦ V i ω) t : ℝ) =
        ∫ p in Ioc 0 t ×ˢ univ, (1 - H p.1) ∂(markedCountingMeasure A V ω) := by
  intro H
  let Vω : ℕ → ℝ := fun i ↦ V i ω
  have hq0 : ⌊(A ω).real (Ioc 0 0)⌋₊ = 0 := by simp
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl ht
  simp only [hq0, zero_add] at hshift
  have hadmit_eq (i : ℕ) (hi : i < ⌊(A ω).real (Ioc 0 t)⌋₊) :
      H (countingJumpTime (A ω) i).toReal =
        if zeroBufferAdmit cap N0 V0 (A ω) Vω i = true then (1 : ℝ) else 0 := by
    have hmem := (hshift.2 i).mpr ⟨Nat.zero_le i, hi⟩
    have hiff := zeroBufferAdmit_eq_true_iff cap N0 V0 hint hsimp hfin Vω i
    dsimp only [H]
    change (if zeroBufferLeftCount cap N0 V0 (A ω) Vω (countingJumpTime (A ω) i).toReal < cap
      then (1 : ℝ) else 0) = _
    by_cases htr : zeroBufferLeftCount cap N0 V0 (A ω) Vω (countingJumpTime (A ω) i).toReal < cap
    · have hadm : zeroBufferAdmit cap N0 V0 (A ω) Vω i = true := hiff.mpr ⟨hmem.1, htr⟩
      simp [htr, hadm]
    · have hadm : ¬ (zeroBufferAdmit cap N0 V0 (A ω) Vω i = true) :=
        fun h ↦ htr (hiff.mp h).2
      simp [htr, hadm]
  refine ⟨?_, ?_, ?_⟩
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht (fun p ↦ H p.1),
      zeroBufferAdmitted_def, max_eq_left ht, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem := (hshift.2 i).mpr ⟨Nat.zero_le i, Finset.mem_range.mp hi⟩
    rw [hadmit_eq i (Finset.mem_range.mp hi)]
    dsimp only [Vω]
    by_cases hadm : zeroBufferAdmit cap N0 V0 (A ω) (fun i ↦ V i ω) i = true
    · simp [hadm, hmem.1, hmem.2.2]
    · simp [hadm]
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht
      (fun p ↦ H p.1 * (if p.2 ≤ t - p.1 then (1 : ℝ) else 0)),
      zeroBufferDepartedNew_def, max_eq_left ht, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem := (hshift.2 i).mpr ⟨Nat.zero_le i, Finset.mem_range.mp hi⟩
    rw [hadmit_eq i (Finset.mem_range.mp hi)]
    dsimp only [Vω]
    by_cases hadm : zeroBufferAdmit cap N0 V0 (A ω) (fun i ↦ V i ω) i = true
    · by_cases hdep : V i ω ≤ t - (countingJumpTime (A ω) i).toReal
      · have hdep' : (countingJumpTime (A ω) i).toReal + V i ω ≤ t := by linarith
        simp [hadm, hdep, hdep', hmem.1, hmem.2.2]
      · have hdep' : ¬ ((countingJumpTime (A ω) i).toReal + V i ω ≤ t) := by linarith
        simp [hadm, hdep, hdep']
    · simp [hadm]
  · rw [setIntegral_markedCountingMeasure_Ioc hint hfin ht (fun p ↦ 1 - H p.1),
      zeroBufferBlocked_def, max_eq_left ht, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem := (hshift.2 i).mpr ⟨Nat.zero_le i, Finset.mem_range.mp hi⟩
    rw [hadmit_eq i (Finset.mem_range.mp hi)]
    dsimp only [Vω]
    cases had : zeroBufferAdmit cap N0 V0 (A ω) (fun i ↦ V i ω) i <;> simp [hmem.1, hmem.2.2]

end MarkedIntegrals

end Papers.arxiv_2511_07650
