module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2501_10743.PeakAoI
public import Papers.arxiv_2501_10743.PlanarNetworkBridge

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Bernoulli Preemptive Replacement Process, Conditional Law, and Planar-Network PAoI

This module constructs the canonical discrete-time stochastic process underlying Section II.E,
Theorem 4, Theorem 5, Appendix E, and Section V of `arXiv:2501.10743v1`:

1. **Preemptive Cycle Sample Space (`PreemptiveCycleOmega`, `preemptiveCycleMeasure`)**:
   Carries the previous-cycle service duration $W_{i-1} \sim \mathrm{shiftedGeom}(p_\mu)$, i.i.d.
   intermediate slot arrival indicators $A_j \sim \mathrm{Bernoulli}(p_a)$ (`Measure.infinitePi`),
   idle vacation $V_i \sim \mathrm{Geom}(p_a)$, and next-cycle service duration
   $W_i \sim \mathrm{shiftedGeom}(p_\mu)$.
2. **Replacement Count, Inter-Replacement Intervals, and Effective Service (`replPositions`,
   `replCount`, `replTau`, `lastReplSlot`, `preemptiveEffectiveService`, `preemptiveCyclePAoI`)**:
   Proves the Section II.E telescoping identity
   `replacementElapsedSlots (replCount s A) (replTau s A) = lastReplSlot s A` and links the
   effective service duration to the staircase peak AoI (`aoiPath_preemptive_peak_before_delivery`).
3. **Appendix E Conditional PMF and Theorem 5 Marginal Law**:
   Derives `preemptiveCondPMF (pa : ℝ) s m` directly from the conditional distribution of
   `preemptiveEffectiveService` given `W_{i-1} = s` on `Measure.infinitePi`, marginalizes to
   `HasLaw preemptiveEffectiveService` for `preemptiveEffectiveUnitInterval pμ pa`,
   and obtains `paoiPreemptive_eq_expectation_of_bernoulliProcess`.
4. **Planar-Network Instantiation & Section V PAoI Results**:
   Connects `planarNetworkMeasure p s₁` via `jspLowerUnitInterval` to
   `paoiPreemptive_eq_expectation_planarNetwork`, establishes Section V transmit-power (`P_t`)
   antitonicity of both PAoI upper bounds on `planarNetworkMeasure`, and proves strict
   preemption advantage (`paoiPreemptiveUpper_lt_paoiNonPreemptiveUpper_defaultNetworkParams`) on
   `defaultNetworkParams`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### Bernoulli Preemptive Cycle Sample Space and Replacement Coordinates -/

/-- Canonical product sample space carrying $(W_{i-1}, (A_j)_{j \in \mathbb{N}}, V_i, W_i)$ for
one renewal cycle under Bernoulli arrivals and Geo/Geo/1 service. -/
abbrev PreemptiveCycleOmega : Type :=
  ℕ × (ℕ → Bool) × ℕ × ℕ

/-- Probability measure on `PreemptiveCycleOmega` with shifted-geometric service times
(`pμ`), i.i.d. `Bernoulli(pa)` slot arrival indicators, and geometric idle vacation (`pa`). -/
@[expose] def preemptiveCycleMeasure (pμ pa : unitInterval) : Measure PreemptiveCycleOmega :=
  ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ).prod
    ((Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pa).prod
      ((geometricMeasure pa).prod ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ)))

/-- Definitional equation for `preemptiveCycleMeasure`. -/
lemma preemptiveCycleMeasure_def (pμ pa : unitInterval) :
    preemptiveCycleMeasure pμ pa =
      ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ).prod
        ((Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pa).prod
          ((geometricMeasure pa).prod
            ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ))) := rfl

private lemma isProbabilityMeasure_preemptiveCycleMeasure (pμ pa : unitInterval) :
    IsProbabilityMeasure (preemptiveCycleMeasure pμ pa) := by
  rw [preemptiveCycleMeasure_def]
  let _ : IsProbabilityMeasure ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ) :=
    isProbabilityMeasure_map_succ_geometricMeasure pμ
  infer_instance

/-- Previous-cycle total service duration $W_{i-1}$. -/
@[expose] def preemptivePrevService (ω : PreemptiveCycleOmega) : ℕ := ω.1

/-- Definitional equation for `preemptivePrevService`. -/
lemma preemptivePrevService_def (ω : PreemptiveCycleOmega) :
    preemptivePrevService ω = ω.1 := rfl

/-- Intermediate slot arrival indicator sequence $(A_j)_{j \in \mathbb{N}}$. -/
@[expose] def preemptiveArrivals (ω : PreemptiveCycleOmega) : ℕ → Bool := ω.2.1

/-- Definitional equation for `preemptiveArrivals`. -/
lemma preemptiveArrivals_def (ω : PreemptiveCycleOmega) :
    preemptiveArrivals ω = ω.2.1 := rfl

/-- Idle vacation duration $V_i$ between delivery of packet $i-1$ and arrival of packet $i$. -/
@[expose] def preemptiveIdle (ω : PreemptiveCycleOmega) : ℕ := ω.2.2.1

/-- Definitional equation for `preemptiveIdle`. -/
lemma preemptiveIdle_def (ω : PreemptiveCycleOmega) :
    preemptiveIdle ω = ω.2.2.1 := rfl

/-- Current-cycle total service duration $W_i$. -/
@[expose] def preemptiveNextService (ω : PreemptiveCycleOmega) : ℕ := ω.2.2.2

/-- Definitional equation for `preemptiveNextService`. -/
lemma preemptiveNextService_def (ω : PreemptiveCycleOmega) :
    preemptiveNextService ω = ω.2.2.2 := rfl

/-- Finite set of intermediate slot indices $j \in \{1, \dots, s - 1\}$ at which a replacement
packet arrives under indicator sequence `A`. -/
@[expose] def replPositions (s : ℕ) (A : ℕ → Bool) : Finset ℕ :=
  (Finset.Ico 1 s).filter (fun j ↦ A j = true)

/-- Definitional equation for `replPositions`. -/
lemma replPositions_def (s : ℕ) (A : ℕ → Bool) :
    replPositions s A = (Finset.Ico 1 s).filter (fun j ↦ A j = true) := rfl

/-- Number $N_i$ of intermediate replacement arrivals during `[1, s)`. -/
@[expose] def replCount (s : ℕ) (A : ℕ → Bool) : ℕ :=
  (replPositions s A).card

/-- Definitional equation for `replCount`. -/
lemma replCount_def (s : ℕ) (A : ℕ → Bool) :
    replCount s A = (replPositions s A).card := rfl

/-- Offset of the `n`-th intermediate replacement arrival (`0`-indexed) within `[1, s)`. -/
@[expose] def replSlot (s : ℕ) (A : ℕ → Bool) (n : ℕ) : ℕ :=
  if hn : n < replCount s A then (replPositions s A).orderEmbOfFin rfl ⟨n, hn⟩ else 0

/-- Definitional equation for `replSlot`. -/
lemma replSlot_def (s : ℕ) (A : ℕ → Bool) (n : ℕ) :
    replSlot s A n =
      if hn : n < replCount s A then (replPositions s A).orderEmbOfFin rfl ⟨n, hn⟩ else 0 :=
  rfl

/-- Successive inter-replacement intervals $(\tau_n)$ whose partial sums track the replacement
epochs relative to initial packet arrival. -/
@[expose] def replTau (s : ℕ) (A : ℕ → Bool) : ℕ → ℕ
  | 0 => replSlot s A 0
  | n + 1 => if n + 1 < replCount s A then replSlot s A (n + 1) - replSlot s A n else 0

/-- Definitional equation for `replTau` at `0`. -/
lemma replTau_zero (s : ℕ) (A : ℕ → Bool) :
    replTau s A 0 = replSlot s A 0 := rfl

/-- Definitional equation for `replTau` at `n + 1`. -/
lemma replTau_succ (s : ℕ) (A : ℕ → Bool) (n : ℕ) :
    replTau s A (n + 1) =
      if n + 1 < replCount s A then replSlot s A (n + 1) - replSlot s A n else 0 := rfl

/-- Last intermediate replacement offset $X_{N_i}$ within `[1, s)` (`0` when no replacement
arrives). -/
@[expose] def lastReplSlot (s : ℕ) (A : ℕ → Bool) : ℕ :=
  if h : (replPositions s A).Nonempty then (replPositions s A).max' h else 0

/-- Definitional equation for `lastReplSlot`. -/
lemma lastReplSlot_def (s : ℕ) (A : ℕ → Bool) :
    lastReplSlot s A =
      if h : (replPositions s A).Nonempty then (replPositions s A).max' h else 0 := rfl

private lemma replSlot_strictMono {s : ℕ} {A : ℕ → Bool} {i j : ℕ} (hij : i < j)
    (hj : j < replCount s A) :
    replSlot s A i < replSlot s A j := by
  have hi : i < replCount s A := hij.trans hj
  rw [replSlot_def, dite_eq_left hi, replSlot_def, dite_eq_left hj]
  exact ((replPositions s A).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

private lemma sum_range_replTau_eq {s : ℕ} {A : ℕ → Bool} {k : ℕ} (hk1 : 1 ≤ k)
    (hkc : k ≤ replCount s A) :
    ∑ n ∈ Finset.range k, replTau s A n = replSlot s A (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [replTau_zero]
    · have hm1 : 1 ≤ m + 1 := by omega
      have hmc : m + 1 ≤ replCount s A := by omega
      have hlt : m + 1 < replCount s A := hkc
      have hmono : replSlot s A m < replSlot s A (m + 1) := replSlot_strictMono (by omega) hlt
      rw [Finset.sum_range_succ, ih hm1 hmc, replTau_succ, ite_eq_left hlt]
      simp only [Nat.add_sub_cancel]
      omega

/-- Section II.E telescoping identity: the elapsed replacement time
$X_{N_i} = \sum_{n=0}^{N_i - 1} \tau_n$ formed from the inter-replacement intervals `replTau`
equals `lastReplSlot s A`. -/
theorem replacementElapsedSlots_replCount_eq_lastReplSlot (s : ℕ) (A : ℕ → Bool) :
    replacementElapsedSlots (replCount s A) (replTau s A) = lastReplSlot s A := by
  rw [replacementElapsedSlots_def, lastReplSlot_def]
  by_cases hne : (replPositions s A).Nonempty
  · rw [dite_eq_left hne]
    have hpos : 0 < replCount s A := Finset.card_pos.mpr hne
    rw [sum_range_replTau_eq hpos le_rfl, replSlot_def, dite_eq_left (Nat.sub_lt hpos zero_lt_one)]
    exact Finset.orderEmbOfFin_last rfl hpos
  · rw [dite_eq_right hne]
    have hzero : replCount s A = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hzero, Finset.range_zero, Finset.sum_empty]

/-- For every `s ≥ 1`, `lastReplSlot s A < s`. -/
theorem lastReplSlot_lt {s : ℕ} (hs : 1 ≤ s) (A : ℕ → Bool) :
    lastReplSlot s A < s := by
  rw [lastReplSlot_def]
  split_ifs with h
  · let x := (replPositions s A).max' h
    have hx : x ∈ replPositions s A := Finset.max'_mem _ h
    rw [replPositions_def, Finset.mem_filter, Finset.mem_Ico] at hx
    exact hx.1.2
  · exact hs

/-- Effective unpreempted service duration $\hat{W}_{i-1} = W_{i-1} - X_{N_{i-1}}$ of the
delivered replacement packet on `PreemptiveCycleOmega`. -/
@[expose] def preemptiveEffectiveService (ω : PreemptiveCycleOmega) : ℕ :=
  effectiveServiceSlots (preemptivePrevService ω)
    (lastReplSlot (preemptivePrevService ω) (preemptiveArrivals ω))

/-- Definitional equation for `preemptiveEffectiveService`. -/
lemma preemptiveEffectiveService_def (ω : PreemptiveCycleOmega) :
    preemptiveEffectiveService ω =
      effectiveServiceSlots (preemptivePrevService ω)
        (lastReplSlot (preemptivePrevService ω) (preemptiveArrivals ω)) := rfl

/-- Total preemptive Peak Age of Information sample-path value
$A_i = \hat{W}_{i-1} + V_i + W_i$ on `PreemptiveCycleOmega`. -/
@[expose] def preemptiveCyclePAoI (ω : PreemptiveCycleOmega) : ℕ :=
  preemptiveEffectiveService ω + preemptiveIdle ω + preemptiveNextService ω

/-- Definitional equation for `preemptiveCyclePAoI`. -/
lemma preemptiveCyclePAoI_def (ω : PreemptiveCycleOmega) :
    preemptiveCyclePAoI ω =
      preemptiveEffectiveService ω + preemptiveIdle ω + preemptiveNextService ω := rfl

/-- Link between `preemptiveCyclePAoI` and the Section II.E staircase AoI sample path: when a
cycle starting at `g i` experiences delivery at `t i = g i + ω.1` of the replacement packet
generated at `g i + lastReplSlot ω.1 ω.2.1`, idle vacation `ω.2.2.1`, and next service
`ω.2.2.2`, both `aoiPath aoiStep ... + 1` and `aoiPath aoiStepOneIndexed ...` equal
`preemptiveCyclePAoI ω`. -/
theorem aoiPath_preemptiveCycle_peak_before_delivery (Δ₀ : ℕ) (gen : ℕ → ℕ)
    (delivered : ℕ → Bool) {g t : ℕ → ℕ} {i : ℕ} (ω : PreemptiveCycleOmega)
    (ht0 : 0 < t i) (htt : t i < t (i + 1))
    (hdel : delivered (t i - 1) = true)
    (hgen : gen (t i - 1) = g i + replacementElapsedSlots
      (replCount (preemptivePrevService ω) (preemptiveArrivals ω))
      (replTau (preemptivePrevService ω) (preemptiveArrivals ω)))
    (hnd : ∀ s, t i ≤ s → s < t (i + 1) - 1 → delivered s = false)
    (hWprev : serviceSlots g t i = preemptivePrevService ω)
    (hV : idleSlots t g i = preemptiveIdle ω)
    (hWnext : serviceSlots g t (i + 1) = preemptiveNextService ω)
    (htg : t i ≤ g (i + 1)) (hgt : g (i + 1) ≤ t (i + 1)) :
    aoiPath aoiStep Δ₀ gen delivered (t (i + 1) - 1) + 1 = preemptiveCyclePAoI ω ∧
      aoiPath aoiStepOneIndexed Δ₀ gen delivered (t (i + 1) - 1) = preemptiveCyclePAoI ω := by
  let X : ℕ → ℕ := fun _ ↦ lastReplSlot (preemptivePrevService ω) (preemptiveArrivals ω)
  have hgen' : gen (t i - 1) = g i + X i := by
    rwa [replacementElapsedSlots_replCount_eq_lastReplSlot] at hgen
  have hpeak := aoiPath_preemptive_peak_before_delivery Δ₀ gen delivered ht0 htt hdel hgen' hnd
  have heq : peakAoIPreemptive g t X i = preemptiveCyclePAoI ω := by
    rw [peakAoIPreemptive_def, peakAoIPreemptive_eq htg hgt, hWprev, hV, hWnext,
      preemptiveCyclePAoI_def, preemptiveEffectiveService_def, effectiveServiceSlots_def]
  exact ⟨hpeak.1.trans heq, hpeak.2.trans heq⟩

/-- Multi-delivery non-vacuity witness for `aoiPath_preemptiveCycle_peak_before_delivery` on a
periodic `PreemptiveCycleOmega` sample path (`W_{i-1} = 2`, intermediate replacement at slot `1`,
`V_i = 1`, `W_i = 2`): all cycle hypotheses hold jointly for every cycle index `i`. -/
theorem aoiPath_preemptiveCycle_peak_before_delivery_multi_witness (Δ₀ i : ℕ) :
    let ω : PreemptiveCycleOmega := (2, fun j ↦ decide (j = 1), 1, 2)
    let g : ℕ → ℕ := fun j ↦ 3 * j
    let t : ℕ → ℕ := fun j ↦ 3 * j + 2
    let delivered : ℕ → Bool := fun s ↦ decide (s % 3 = 1)
    let gen : ℕ → ℕ := fun s ↦ s
    (∀ j, 0 < t j ∧ t j < t (j + 1) ∧ delivered (t j - 1) = true ∧
      gen (t j - 1) = g j + replacementElapsedSlots
        (replCount (preemptivePrevService ω) (preemptiveArrivals ω))
        (replTau (preemptivePrevService ω) (preemptiveArrivals ω)) ∧
      (∀ s, t j ≤ s → s < t (j + 1) - 1 → delivered s = false) ∧
      serviceSlots g t j = preemptivePrevService ω ∧
      idleSlots t g j = preemptiveIdle ω ∧
      serviceSlots g t (j + 1) = preemptiveNextService ω ∧
      t j ≤ g (j + 1) ∧ g (j + 1) ≤ t (j + 1)) ∧
      (aoiPath aoiStep Δ₀ gen delivered (t (i + 1) - 1) + 1 = preemptiveCyclePAoI ω ∧
        aoiPath aoiStepOneIndexed Δ₀ gen delivered (t (i + 1) - 1) =
          preemptiveCyclePAoI ω) := by
  intro ω g t delivered gen
  have hlast : lastReplSlot (preemptivePrevService ω) (preemptiveArrivals ω) = 1 := by
    rw [lastReplSlot_def, preemptivePrevService_def, preemptiveArrivals_def]
    dsimp [ω]
    have hpos : replPositions 2 (fun j ↦ decide (j = 1)) = ({1} : Finset ℕ) := by decide
    simp [hpos]
  have hrepl : replacementElapsedSlots (replCount (preemptivePrevService ω) (preemptiveArrivals ω))
      (replTau (preemptivePrevService ω) (preemptiveArrivals ω)) = 1 := by
    rw [replacementElapsedSlots_replCount_eq_lastReplSlot, hlast]
  have hhyp : ∀ j, 0 < t j ∧ t j < t (j + 1) ∧ delivered (t j - 1) = true ∧
      gen (t j - 1) = g j + replacementElapsedSlots
        (replCount (preemptivePrevService ω) (preemptiveArrivals ω))
        (replTau (preemptivePrevService ω) (preemptiveArrivals ω)) ∧
      (∀ s, t j ≤ s → s < t (j + 1) - 1 → delivered s = false) ∧
      serviceSlots g t j = preemptivePrevService ω ∧
      idleSlots t g j = preemptiveIdle ω ∧
      serviceSlots g t (j + 1) = preemptiveNextService ω ∧
      t j ≤ g (j + 1) ∧ g (j + 1) ≤ t (j + 1) := by
    intro j
    refine ⟨by dsimp [t]; omega, by dsimp [t]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [t, delivered]
      exact decide_eq_true (by omega)
    · rw [hrepl]; dsimp [gen, t, g]
    · intro s hs1 hs2
      dsimp [t, delivered] at hs1 hs2 ⊢
      exact decide_eq_false (by omega)
    · rw [serviceSlots_def, preemptivePrevService_def]; dsimp [g, t, ω]; omega
    · rw [idleSlots_def, preemptiveIdle_def]; dsimp [g, t, ω]; omega
    · rw [serviceSlots_def, preemptiveNextService_def]; dsimp [g, t, ω]; omega
    · dsimp [g, t]; omega
    · dsimp [g, t]; omega
  obtain ⟨ht0, htt, hdel, hgen, hnd, hWp, hV, hWn, htg, hgt⟩ := hhyp i
  exact ⟨hhyp,
    aoiPath_preemptiveCycle_peak_before_delivery Δ₀ gen delivered ω ht0 htt hdel hgen hnd
      hWp hV hWn htg hgt⟩

/-! ### Conditional Law on Bernoulli Arrivals and Marginal Shifted-Geometric Law -/

private def preemptiveSliceSet (s m : ℕ) : Set (ℕ → Bool) :=
  {A | effectiveServiceSlots s (lastReplSlot s A) = m}

private lemma preemptiveSliceSet_of_zero {m : ℕ} (hm : 1 ≤ m) :
    preemptiveSliceSet 0 m = ∅ := by
  ext A
  simp only [preemptiveSliceSet, Set.mem_ofPred_eq, effectiveServiceSlots_def, Nat.zero_sub,
    Set.mem_empty_iff_false, iff_false]
  omega

private lemma preemptiveSliceSet_of_lt {s m : ℕ} (hsm : s < m) :
    preemptiveSliceSet s m = ∅ := by
  ext A
  simp only [preemptiveSliceSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have hle : effectiveServiceSlots s (lastReplSlot s A) ≤ s := effectiveServiceSlots_le _ _
  omega

private lemma lastReplSlot_eq_zero_iff (s : ℕ) (A : ℕ → Bool) :
    lastReplSlot s A = 0 ↔ ∀ j ∈ Finset.Ico 1 s, A j = false := by
  rw [lastReplSlot_def]
  by_cases hne : (replPositions s A).Nonempty
  · rw [dite_eq_left hne]
    let x := (replPositions s A).max' hne
    have hx : x ∈ replPositions s A := Finset.max'_mem _ hne
    rw [replPositions_def, Finset.mem_filter, Finset.mem_Ico] at hx
    constructor
    · intro h0
      change x = 0 at h0
      omega
    · intro hfalse
      have hf := hfalse x (Finset.mem_Ico.mpr hx.1)
      rw [hf] at hx
      simp at hx
  · rw [dite_eq_right hne]
    refine ⟨fun _ j hj ↦ ?_, fun _ ↦ rfl⟩
    by_contra htrue
    have htrue' : A j = true := Bool.eq_true_of_not_eq_false htrue
    exact hne ⟨j, by rw [replPositions_def, Finset.mem_filter]; exact ⟨hj, htrue'⟩⟩

private lemma lastReplSlot_eq_pos_iff {s r : ℕ} (hr1 : 1 ≤ r) (hrs : r < s) (A : ℕ → Bool) :
    lastReplSlot s A = r ↔ A r = true ∧ ∀ j ∈ Finset.Ico (r + 1) s, A j = false := by
  constructor
  · intro hlast
    have hne : (replPositions s A).Nonempty := by
      by_contra hnot
      rw [lastReplSlot_def, dite_eq_right hnot] at hlast
      omega
    rw [lastReplSlot_def, dite_eq_left hne] at hlast
    let x := (replPositions s A).max' hne
    have hx : x ∈ replPositions s A := Finset.max'_mem _ hne
    change x = r at hlast
    rw [hlast, replPositions_def, Finset.mem_filter] at hx
    refine ⟨hx.2, fun j hj ↦ ?_⟩
    rw [Finset.mem_Ico] at hj
    by_contra hnot
    have htrue : A j = true := Bool.eq_true_of_not_eq_false hnot
    have hj_mem : j ∈ replPositions s A := by
      rw [replPositions_def, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hj.2⟩, htrue⟩
    have hle : j ≤ x := Finset.le_max' _ j hj_mem
    omega
  · rintro ⟨hAr, hfalse⟩
    have hrmem : r ∈ replPositions s A := by
      rw [replPositions_def, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hr1, hrs⟩, hAr⟩
    have hne : (replPositions s A).Nonempty := ⟨r, hrmem⟩
    rw [lastReplSlot_def, dite_eq_left hne]
    refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_) (Finset.le_max' _ r hrmem)
    rw [replPositions_def, Finset.mem_filter, Finset.mem_Ico] at hj
    by_contra hgt
    have hj_ico : j ∈ Finset.Ico (r + 1) s := Finset.mem_Ico.mpr ⟨by omega, hj.1.2⟩
    have hf := hfalse j hj_ico
    rw [hf] at hj
    simp at hj

private lemma preemptiveSliceSet_eq_self {s : ℕ} (hs : 1 ≤ s) :
    preemptiveSliceSet s s =
      Set.pi (Finset.Ico 1 s : Set ℕ) (fun _ ↦ ({false} : Set Bool)) := by
  ext A
  simp only [preemptiveSliceSet, Set.mem_ofPred_eq, effectiveServiceSlots_def, Set.mem_pi,
    Finset.mem_coe, Set.mem_singleton_iff]
  have hlt : lastReplSlot s A < s := lastReplSlot_lt hs A
  rw [← lastReplSlot_eq_zero_iff s A]
  omega

private lemma preemptiveSliceSet_eq_gt {s m : ℕ} (hm : 1 ≤ m) (hms : m < s) :
    preemptiveSliceSet s m =
      Set.pi (Finset.Ico (s - m) s : Set ℕ)
        (fun j ↦ if j = s - m then ({true} : Set Bool) else ({false} : Set Bool)) := by
  ext A
  simp only [preemptiveSliceSet, Set.mem_ofPred_eq, effectiveServiceSlots_def, Set.mem_pi,
    Finset.mem_coe, Finset.mem_Ico]
  have hlt : lastReplSlot s A < s := lastReplSlot_lt (by omega) A
  have heq : s - lastReplSlot s A = m ↔ lastReplSlot s A = s - m := by omega
  rw [heq, lastReplSlot_eq_pos_iff (by omega) (by omega)]
  constructor
  · rintro ⟨hAr, hfalse⟩ j hj
    by_cases hjm : j = s - m
    · rw [ite_eq_left hjm, Set.mem_singleton_iff, hjm, hAr]
    · rw [ite_eq_right hjm, Set.mem_singleton_iff]
      exact hfalse j (Finset.mem_Ico.mpr ⟨by omega, hj.2⟩)
  · intro hpi
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have h1 := hpi (s - m) ⟨le_rfl, by omega⟩
      rwa [ite_eq_left rfl, Set.mem_singleton_iff] at h1
    · rw [Finset.mem_Ico] at hj
      have h1 := hpi j ⟨by omega, hj.2⟩
      have hne : j ≠ s - m := by omega
      rwa [ite_eq_right hne, Set.mem_singleton_iff] at h1

private lemma measurableSet_preemptiveSliceSet (s m : ℕ) :
    MeasurableSet (preemptiveSliceSet s m) := by
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · have huniv : preemptiveSliceSet 0 0 = Set.univ := by
        ext A
        simp [preemptiveSliceSet, effectiveServiceSlots_def]
      rw [huniv]
      exact MeasurableSet.univ
    · rw [preemptiveSliceSet_of_zero hm_pos]
      exact MeasurableSet.empty
  · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · have hemp : preemptiveSliceSet s 0 = ∅ := by
        ext A
        simp only [preemptiveSliceSet, Set.mem_ofPred_eq, effectiveServiceSlots_def,
          Set.mem_empty_iff_false, iff_false]
        have hlt := lastReplSlot_lt hs_pos A
        omega
      rw [hemp]
      exact MeasurableSet.empty
    · rcases lt_trichotomy s m with hlt | rfl | hgt
      · rw [preemptiveSliceSet_of_lt hlt]
        exact MeasurableSet.empty
      · rw [preemptiveSliceSet_eq_self hs_pos]
        exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
      · rw [preemptiveSliceSet_eq_gt hm_pos hgt]
        exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma measurable_preemptiveEffectiveService :
    Measurable preemptiveEffectiveService := by
  let g : ℕ × (ℕ → Bool) → ℕ := fun x ↦ effectiveServiceSlots x.1 (lastReplSlot x.1 x.2)
  have hg : Measurable g := by
    refine measurable_from_prod_countable_right fun s ↦ ?_
    refine measurable_to_countable' fun m ↦ ?_
    exact measurableSet_preemptiveSliceSet s m
  have hcomp :
      preemptiveEffectiveService = g ∘ fun ω : PreemptiveCycleOmega ↦ (ω.1, ω.2.1) := rfl
  rw [hcomp]
  exact hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- Conditional probability on the Bernoulli slot-arrival process: for any `pa : unitInterval`,
`s : ℕ`, and `m ≥ 1`, the `infinitePi (bernoulliMeasure true false pa)` probability that
`effectiveServiceSlots s (lastReplSlot s A) = m` equals `preemptiveCondPMF (pa : ℝ) s m`. -/
theorem infinitePi_bernoulli_preemptiveSliceSet (pa : unitInterval) {s m : ℕ} (hm : 1 ≤ m) :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pa).real
        {A : ℕ → Bool | effectiveServiceSlots s (lastReplSlot s A) = m} =
      preemptiveCondPMF (pa : ℝ) s m := by
  change (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pa).real
      (preemptiveSliceSet s m) = preemptiveCondPMF (pa : ℝ) s m
  let μB : Measure Bool := bernoulliMeasure true false pa
  have htrue : μB.real {true} = (pa : ℝ) := by
    dsimp [μB]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem pa MeasurableSet.of_discrete
      (Set.mem_singleton true) (by simp)]
  have hfalse : μB.real {false} = 1 - (pa : ℝ) := by
    dsimp [μB]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem pa MeasurableSet.of_discrete
      (by simp) (Set.mem_singleton false)]
  rcases lt_trichotomy s m with hlt | rfl | hgt
  · rw [preemptiveSliceSet_of_lt hlt, preemptiveCondPMF_of_lt (pa : ℝ) hlt, measureReal_empty]
  · rw [preemptiveSliceSet_eq_self hm, preemptiveCondPMF_self]
    rw [measureReal_def,
      Measure.infinitePi_pi (fun _ : ℕ ↦ μB) (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hfalse, Finset.prod_const, Nat.card_Ico]
  · rw [preemptiveSliceSet_eq_gt hm hgt, preemptiveCondPMF_eq_of_gt (pa : ℝ) hm hgt]
    rw [measureReal_def,
      Measure.infinitePi_pi (fun _ : ℕ ↦ μB) (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    have hsplit : Finset.Ico (s - m) s = insert (s - m) (Finset.Ico (s - m + 1) s) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : s - m ∉ Finset.Ico (s - m + 1) s := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.prod_insert hnot, ite_eq_left rfl, htrue]
    have hcongr : ∀ x ∈ Finset.Ico (s - m + 1) s,
        μB.real (if x = s - m then ({true} : Set Bool) else ({false} : Set Bool)) =
          1 - (pa : ℝ) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      have hne : x ≠ s - m := by omega
      rw [ite_eq_right hne, hfalse]
    have hexp : s - (s - m + 1) = m - 1 := by omega
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico, hexp]

/-- Exact Appendix E conditional PMF derivation on `PreemptiveCycleOmega`: conditional on
total service duration $W_{i-1} = s \ge 1$ (`s = 1 ∨ pμ ≠ 1` so the conditioning event has
positive probability), the effective service duration $\hat{W}_{i-1}$ has conditional probability
mass `preemptiveCondPMF (pa : ℝ) s m` at every $m \ge 1$. -/
theorem cond_preemptiveEffectiveService_eq_preemptiveCondPMF {pμ pa : unitInterval}
    (hμ0 : pμ ≠ 0) {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hsupp : s = 1 ∨ pμ ≠ 1) :
    ((preemptiveCycleMeasure pμ pa)[|{ω | preemptivePrevService ω = s}]).real
        {ω | preemptiveEffectiveService ω = m} =
      preemptiveCondPMF (pa : ℝ) s m := by
  let P₁ : Measure ℕ := (ProbabilityTheory.geometricMeasure pμ).map Nat.succ
  let P₂ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pa
  let P₃ : Measure ℕ := geometricMeasure pa
  let P₄ : Measure ℕ := (ProbabilityTheory.geometricMeasure pμ).map Nat.succ
  let _ : IsProbabilityMeasure ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ) :=
    isProbabilityMeasure_map_succ_geometricMeasure pμ
  let _ : IsProbabilityMeasure (bernoulliMeasure true false pa) := inferInstance
  let _ : IsProbabilityMeasure P₂ := inferInstance
  let _ : IsProbabilityMeasure (P₃.prod P₄) := inferInstance
  let _ : IsProbabilityMeasure (P₂.prod (P₃.prod P₄)) := inferInstance
  let _ : IsProbabilityMeasure (preemptiveCycleMeasure pμ pa) :=
    isProbabilityMeasure_preemptiveCycleMeasure pμ pa
  let Cs : Set PreemptiveCycleOmega := {ω | preemptivePrevService ω = s}
  have hCs_meas : MeasurableSet Cs := measurable_fst (measurableSet_singleton s)
  have hCs_eq : Cs = {s} ×ˢ Set.univ := by
    ext ω; simp [Cs, preemptivePrevService_def]
  have hP₁s_pos : 0 < P₁ {s} := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨k, rfl⟩
    rw [show P₁ = (ProbabilityTheory.geometricMeasure pμ).map Nat.succ from rfl,
      map_succ_geometricMeasure_singleton hμ0 k, ENNReal.ofReal_pos]
    have hp_pos : 0 < (pμ : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hμ0)
    rcases hsupp with h1 | hp1
    · have hk0 : k = 0 := by omega
      subst hk0
      simpa using hp_pos
    · have hp_lt1 : (pμ : ℝ) < 1 := lt_of_le_of_ne pμ.2.2 (Subtype.coe_ne_coe.mpr hp1)
      exact mul_pos (pow_pos (sub_pos.mpr hp_lt1) k) hp_pos
  have hP₁s_ne0 : P₁ {s} ≠ 0 := hP₁s_pos.ne'
  have hP₁s_neTop : P₁ {s} ≠ ∞ := measure_ne_top P₁ {s}
  let E : Set PreemptiveCycleOmega := {ω | preemptiveEffectiveService ω = m}
  have hinter : Cs ∩ E = {s} ×ˢ (preemptiveSliceSet s m ×ˢ Set.univ) := by
    ext ω
    simp only [Cs, E, preemptivePrevService_def, preemptiveEffectiveService_def,
      preemptiveArrivals_def, preemptiveSliceSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
  rw [measureReal_def, ProbabilityTheory.cond_apply hCs_meas]
  change ((preemptiveCycleMeasure pμ pa Cs)⁻¹ *
      preemptiveCycleMeasure pμ pa (Cs ∩ E)).toReal = preemptiveCondPMF (pa : ℝ) s m
  rw [hinter, hCs_eq, preemptiveCycleMeasure_def, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one, ← mul_assoc,
    ENNReal.inv_mul_cancel hP₁s_ne0 hP₁s_neTop, one_mul, ← measureReal_def]
  exact infinitePi_bernoulli_preemptiveSliceSet pa hm

/-- Theorem 5 marginal law derived directly from the Bernoulli($p_a$) preemptive arrival
process and shifted-geometric($p_\mu$) service process: the effective unpreempted service time
$\hat{W}_{i-1}$ follows
`(ProbabilityTheory.geometricMeasure (preemptiveEffectiveUnitInterval pμ pa)).map Nat.succ`
whenever `pμ ≠ 0`. -/
theorem hasLaw_preemptiveEffectiveService {pμ pa : unitInterval} (hμ : pμ ≠ 0) :
    HasLaw preemptiveEffectiveService
      ((ProbabilityTheory.geometricMeasure
          (preemptiveEffectiveUnitInterval pμ pa)).map Nat.succ)
      (preemptiveCycleMeasure pμ pa) := by
  let P₁ : Measure ℕ := (ProbabilityTheory.geometricMeasure pμ).map Nat.succ
  let P₂ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pa
  let P₃ : Measure ℕ := geometricMeasure pa
  let P₄ : Measure ℕ := (ProbabilityTheory.geometricMeasure pμ).map Nat.succ
  let _ : IsProbabilityMeasure ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ) :=
    isProbabilityMeasure_map_succ_geometricMeasure pμ
  let _ : IsProbabilityMeasure (bernoulliMeasure true false pa) := inferInstance
  let _ : IsProbabilityMeasure P₂ := inferInstance
  let _ : IsProbabilityMeasure (P₃.prod P₄) := inferInstance
  let _ : IsProbabilityMeasure (P₂.prod (P₃.prod P₄)) := inferInstance
  let _ := isProbabilityMeasure_preemptiveCycleMeasure pμ pa
  have hμ_pos : 0 < (pμ : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hμ)
  have hqs_ne : preemptiveEffectiveUnitInterval pμ pa ≠ 0 :=
    preemptiveEffectiveUnitInterval_ne_zero hμ
  refine ⟨measurable_preemptiveEffectiveService.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.map_apply measurable_preemptiveEffectiveService (measurableSet_singleton m)]
  have hpre_s : ∀ s : ℕ,
      Prod.mk s ⁻¹' (preemptiveEffectiveService ⁻¹' {m}) =
        preemptiveSliceSet s m ×ˢ Set.univ := by
    intro s
    ext y
    simp [preemptiveEffectiveService_def, preemptivePrevService_def, preemptiveArrivals_def,
      preemptiveSliceSet]
  rw [preemptiveCycleMeasure_def, Measure.prod_apply
      (measurable_preemptiveEffectiveService (measurableSet_singleton m))]
  have hlin :
      (∫⁻ s : ℕ, (P₂.prod (P₃.prod P₄))
          (Prod.mk s ⁻¹' (preemptiveEffectiveService ⁻¹' {m})) ∂P₁) =
        ∑' s : ℕ, P₂ (preemptiveSliceSet s m) * P₁ {s} := by
    rw [MeasureTheory.lintegral_countable']
    refine tsum_congr fun s ↦ ?_
    rw [hpre_s s, Measure.prod_prod, measure_univ, mul_one]
  rw [hlin]
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · rw [map_succ_geometricMeasure_singleton_zero]
    have h0 : (fun s : ℕ ↦ P₂ (preemptiveSliceSet s 0) * P₁ {s}) = fun _ ↦ 0 := by
      ext s
      rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
      · simp only [P₁, map_succ_geometricMeasure_singleton_zero, mul_zero]
      · have hemp : preemptiveSliceSet s 0 = ∅ := by
          ext A
          simp only [preemptiveSliceSet, Set.mem_ofPred_eq, effectiveServiceSlots_def,
            Set.mem_empty_iff_false, iff_false]
          have hlt := lastReplSlot_lt hs_pos A
          omega
        simp [hemp]
    rw [h0, tsum_zero]
  · have hterm_eq : ∀ s : ℕ,
        P₂ (preemptiveSliceSet s m) * P₁ {s} =
          ENNReal.ofReal (preemptiveCondPMF (pa : ℝ) s m * shiftedGeomPMF (pμ : ℝ) s) := by
      intro s
      have hP₂_eq : P₂ (preemptiveSliceSet s m) = ENNReal.ofReal (preemptiveCondPMF (pa : ℝ) s m) :=
        by
        change P₂ {A : ℕ → Bool | effectiveServiceSlots s (lastReplSlot s A) = m} = _
        rw [← infinitePi_bernoulli_preemptiveSliceSet pa hm, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P₂ _)]
      have hP₁_eq : P₁ {s} = ENNReal.ofReal (shiftedGeomPMF (pμ : ℝ) s) := by
        rw [← map_succ_geometricMeasure_real_singleton_eq_shiftedGeomPMF hμ s, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P₁ _)]
      rw [hP₂_eq, hP₁_eq, ← ENNReal.ofReal_mul (preemptiveCondPMF_nonneg pa.2.1 pa.2.2 hm)]
    simp_rw [hterm_eq]
    have hs_sum := hasSum_preemptive_marginal_pmf (pa := (pa : ℝ)) hμ_pos pμ.2.2 hm
    have hnonneg : ∀ s : ℕ, 0 ≤ preemptiveCondPMF (pa : ℝ) s m * shiftedGeomPMF (pμ : ℝ) s :=
      fun s ↦ mul_nonneg (preemptiveCondPMF_nonneg pa.2.1 pa.2.2 hm)
        (shiftedGeomPMF_nonneg pμ.2.1 pμ.2.2 s)
    let _ := isProbabilityMeasure_map_succ_geometricMeasure
      (preemptiveEffectiveUnitInterval pμ pa)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs_sum.summable, hs_sum.tsum_eq,
      ← coe_preemptiveEffectiveUnitInterval pμ pa,
      ← map_succ_geometricMeasure_real_singleton_eq_shiftedGeomPMF hqs_ne m, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Law of $W_{i-1}$ on `PreemptiveCycleOmega`. -/
theorem hasLaw_preemptivePrevService (pμ pa : unitInterval) :
    HasLaw preemptivePrevService ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ)
      (preemptiveCycleMeasure pμ pa) := by
  let _ := isProbabilityMeasure_preemptiveCycleMeasure pμ pa
  have hm : Measurable preemptivePrevService := measurable_fst
  refine ⟨hm.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  have hpre : preemptivePrevService ⁻¹' S = S ×ˢ Set.univ := by
    ext ω; simp [preemptivePrevService_def]
  rw [hpre, preemptiveCycleMeasure_def, Measure.prod_prod, measure_univ, mul_one]

/-- Law of $V_i$ on `PreemptiveCycleOmega`. -/
theorem hasLaw_preemptiveIdle (pμ pa : unitInterval) :
    HasLaw preemptiveIdle (ProbabilityTheory.geometricMeasure pa)
      (preemptiveCycleMeasure pμ pa) := by
  let _ := isProbabilityMeasure_preemptiveCycleMeasure pμ pa
  have hm : Measurable preemptiveIdle := measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine ⟨hm.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  have hpre : preemptiveIdle ⁻¹' S = Set.univ ×ˢ (Set.univ ×ˢ (S ×ˢ Set.univ)) := by
    ext ω; simp [preemptiveIdle_def]
  rw [hpre, preemptiveCycleMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, one_mul, mul_one]

/-- Law of $W_i$ on `PreemptiveCycleOmega`. -/
theorem hasLaw_preemptiveNextService (pμ pa : unitInterval) :
    HasLaw preemptiveNextService ((ProbabilityTheory.geometricMeasure pμ).map Nat.succ)
      (preemptiveCycleMeasure pμ pa) := by
  let _ := isProbabilityMeasure_preemptiveCycleMeasure pμ pa
  have hm : Measurable preemptiveNextService :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine ⟨hm.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  have hpre : preemptiveNextService ⁻¹' S = Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ S)) := by
    ext ω; simp [preemptiveNextService_def]
  rw [hpre, preemptiveCycleMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, one_mul]

/-- Theorem 4 expectation derived from the cycle process on `PreemptiveCycleOmega`: for `pμ ≠ 0`
and `pa ≠ 0`, $\mathbb{E}[W_{i-1} + V_i + W_i] = A_{i,\mathrm{NP}}(p_\mu, p_a)$. -/
theorem paoiNonPreemptive_eq_expectation_of_bernoulliProcess {pμ pa : unitInterval}
    (hμ : pμ ≠ 0) (hpa : pa ≠ 0) :
    (∫ ω, ((preemptivePrevService ω + preemptiveIdle ω + preemptiveNextService ω : ℕ) : ℝ)
        ∂(preemptiveCycleMeasure pμ pa)) =
      paoiNonPreemptive (pμ : ℝ) (pa : ℝ) :=
  paoiNonPreemptive_eq_expectation hμ hpa
    (hasLaw_preemptivePrevService pμ pa) (hasLaw_preemptiveIdle pμ pa)
    (hasLaw_preemptiveNextService pμ pa)

/-- Theorem 5 expectation derived from the Bernoulli($p_a$) replacement process on
`PreemptiveCycleOmega`: for `pμ ≠ 0` and `pa ≠ 0`,
$\mathbb{E}[A_i] = \mathbb{E}[\hat{W}_{i-1} + V_i + W_i] = A_{i,\mathrm{P}}(p_\mu, p_a)$. -/
theorem paoiPreemptive_eq_expectation_of_bernoulliProcess {pμ pa : unitInterval}
    (hμ : pμ ≠ 0) (hpa : pa ≠ 0) :
    (∫ ω, (preemptiveCyclePAoI ω : ℝ) ∂(preemptiveCycleMeasure pμ pa)) =
      paoiPreemptive (pμ : ℝ) (pa : ℝ) := by
  simp_rw [preemptiveCyclePAoI_def]
  exact paoiPreemptive_eq_expectation hμ hpa
    (hasLaw_preemptiveEffectiveService hμ) (hasLaw_preemptiveIdle pμ pa)
    (hasLaw_preemptiveNextService pμ pa)

/-! ### Planar-Network PAoI Realization, Section V Antitonicity, and Non-Vacuity -/

/-- Package `jointSuccessProbLower P state p` as a `unitInterval` element under any probability
measure `P`. -/
@[expose] def jspLowerUnitInterval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (state : Ω → FadingDiskState) (p : NetworkParams) :
    unitInterval :=
  ⟨jointSuccessProbLower P state p,
    by rw [jointSuccessProbLower_def]; exact measureReal_nonneg,
    by let _ := hP; rw [jointSuccessProbLower_def]; exact measureReal_le_one⟩

@[simp, grind =]
lemma coe_jspLowerUnitInterval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (state : Ω → FadingDiskState) (p : NetworkParams) :
    (jspLowerUnitInterval P hP state p : ℝ) = jointSuccessProbLower P state p := rfl

/-- On `planarNetworkMeasure p s₁` with positive `p`, `jspLowerUnitInterval` is strictly
positive (`≠ 0`). -/
theorem jspLowerUnitInterval_planarNetwork_ne_zero {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    jspLowerUnitInterval (planarNetworkMeasure p s₁)
      (isProbabilityMeasure_planarNetworkMeasure hp s₁) (planarNetworkState s₁) p ≠ 0 := by
  rw [ne_eq, ← Subtype.coe_inj, coe_jspLowerUnitInterval,
    show ((0 : unitInterval) : ℝ) = 0 from rfl,
    jointSuccessProbLower_planarNetwork_eq hp s₁]
  exact (repairedJspLowerCaseB_pos hp).ne'

/-- On `planarNetworkMeasure p s₁` with positive `p`, the JSP lower bound is strictly less than
`1`. -/
theorem jointSuccessProbLower_planarNetwork_lt_one {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    jointSuccessProbLower (planarNetworkMeasure p s₁) (planarNetworkState s₁) p < 1 := by
  rw [jointSuccessProbLower_planarNetwork_eq hp s₁]
  have hs := repairedJsp_sandwich hp
  have h1 := hs.2.1.trans (hs.2.2.1.trans hs.2.2.2.1)
  have hlam : 0 < p.lam := hp.1
  have hR : 0 < p.radius := hp.2.1
  have hpos : 0 < (1 + p.lam * Real.pi * p.radius ^ 2) *
      Real.exp (-(p.lam * Real.pi * p.radius ^ 2)) := by positivity
  linarith

/-- End-to-end planar-network non-preemptive PAoI expectation (Theorem 4, `\eqref{e16}`):
instantiating `preemptiveCycleMeasure` with
`jspLowerUnitInterval (planarNetworkMeasure p s₁) ... (planarNetworkState s₁) p` yields the exact
Theorem 4 upper bound
`paoiNonPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p`. -/
theorem paoiNonPreemptive_eq_expectation_planarNetwork {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {pa : unitInterval} (hpa : pa ≠ 0) :
    (∫ ω, ((preemptivePrevService ω + preemptiveIdle ω + preemptiveNextService ω : ℕ) : ℝ)
        ∂(preemptiveCycleMeasure
          (jspLowerUnitInterval (planarNetworkMeasure p s₁)
            (isProbabilityMeasure_planarNetworkMeasure hp s₁) (planarNetworkState s₁) p) pa)) =
      paoiNonPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p (pa : ℝ) := by
  rw [paoiNonPreemptive_eq_expectation_of_bernoulliProcess
      (jspLowerUnitInterval_planarNetwork_ne_zero hp s₁) hpa,
    coe_jspLowerUnitInterval, paoiNonPreemptiveUpper_def]

/-- End-to-end planar-network preemptive PAoI expectation (Theorem 5, `\eqref{e16p}`):
instantiating `preemptiveCycleMeasure` with
`jspLowerUnitInterval (planarNetworkMeasure p s₁) ... (planarNetworkState s₁) p` yields the exact
Theorem 5 upper bound
`paoiPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p`. -/
theorem paoiPreemptive_eq_expectation_planarNetwork {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {pa : unitInterval} (hpa : pa ≠ 0) :
    (∫ ω, (preemptiveCyclePAoI ω : ℝ)
        ∂(preemptiveCycleMeasure
          (jspLowerUnitInterval (planarNetworkMeasure p s₁)
            (isProbabilityMeasure_planarNetworkMeasure hp s₁) (planarNetworkState s₁) p) pa)) =
      paoiPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p (pa : ℝ) := by
  rw [paoiPreemptive_eq_expectation_of_bernoulliProcess
      (jspLowerUnitInterval_planarNetwork_ne_zero hp s₁) hpa,
    coe_jspLowerUnitInterval, paoiPreemptiveUpper_def]

/-- End-to-end Theorem 4 upper-bound guarantee on `planarNetworkMeasure`: the non-preemptive PAoI
evaluated at the actual planar-network JSP $\mu_\phi$ is bounded above by
`paoiNonPreemptiveUpper`. -/
theorem paoiNonPreemptive_le_upper_planarNetwork {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (pa : ℝ) :
    paoiNonPreemptive
        (jointSuccessProb (planarNetworkMeasure p s₁) (planarNetworkState s₁) p) pa ≤
      paoiNonPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p pa := by
  rw [paoiNonPreemptiveUpper_def]
  have hμL : 0 < jointSuccessProbLower (planarNetworkMeasure p s₁) (planarNetworkState s₁) p := by
    rw [jointSuccessProbLower_planarNetwork_eq hp s₁]
    exact repairedJspLowerCaseB_pos hp
  have hs := jointSuccessProb_planarNetwork_sandwich hp s₁
  rw [← jointSuccessProbLower_planarNetwork_eq hp s₁] at hs
  exact paoiNonPreemptive_antitone hμL hs.1 pa

/-- End-to-end Theorem 5 upper-bound guarantee on `planarNetworkMeasure`: the preemptive PAoI
evaluated at the actual planar-network JSP $\mu_\phi$ is bounded above by
`paoiPreemptiveUpper`. -/
theorem paoiPreemptive_le_upper_planarNetwork {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    paoiPreemptive
        (jointSuccessProb (planarNetworkMeasure p s₁) (planarNetworkState s₁) p) pa ≤
      paoiPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p pa := by
  rw [paoiPreemptiveUpper_def]
  have hμL : 0 < jointSuccessProbLower (planarNetworkMeasure p s₁) (planarNetworkState s₁) p := by
    rw [jointSuccessProbLower_planarNetwork_eq hp s₁]
    exact repairedJspLowerCaseB_pos hp
  have hs := jointSuccessProb_planarNetwork_sandwich hp s₁
  rw [← jointSuccessProbLower_planarNetwork_eq hp s₁] at hs
  exact paoiPreemptive_antitone hμL hs.1 hpa0 hpa1

/-- Package the actual `jointSuccessProb P state p` as a `unitInterval` element under any
probability measure `P`. -/
@[expose] def jspUnitInterval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (state : Ω → FadingDiskState) (p : NetworkParams) :
    unitInterval :=
  ⟨jointSuccessProb P state p,
    by rw [jointSuccessProb_def]; exact measureReal_nonneg,
    by let _ := hP; rw [jointSuccessProb_def]; exact measureReal_le_one⟩

@[simp, grind =]
lemma coe_jspUnitInterval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (state : Ω → FadingDiskState) (p : NetworkParams) :
    (jspUnitInterval P hP state p : ℝ) = jointSuccessProb P state p := rfl

/-- On `planarNetworkMeasure p s₁` with positive `p`, `jspUnitInterval` is strictly positive
(`≠ 0`). -/
theorem jspUnitInterval_planarNetwork_ne_zero {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    jspUnitInterval (planarNetworkMeasure p s₁)
      (isProbabilityMeasure_planarNetworkMeasure hp s₁) (planarNetworkState s₁) p ≠ 0 := by
  rw [ne_eq, ← Subtype.coe_inj, coe_jspUnitInterval,
    show ((0 : unitInterval) : ℝ) = 0 from rfl]
  have hpos : 0 < jointSuccessProbLower (planarNetworkMeasure p s₁) (planarNetworkState s₁) p := by
    rw [jointSuccessProbLower_planarNetwork_eq hp s₁]
    exact repairedJspLowerCaseB_pos hp
  have hs := jointSuccessProb_planarNetwork_sandwich hp s₁
  rw [← jointSuccessProbLower_planarNetwork_eq hp s₁] at hs
  exact (hpos.trans_le hs.1).ne'

/-- End-to-end Theorem 4 cycle-process upper bound on `planarNetworkMeasure`: the expected
non-preemptive cycle PAoI under the actual link success probability `jointSuccessProb` is bounded
above by `paoiNonPreemptiveUpper`. -/
theorem expectation_nonPreemptive_planarNetwork_le_upper {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {pa : unitInterval} (hpa : pa ≠ 0) :
    (∫ ω, ((preemptivePrevService ω + preemptiveIdle ω + preemptiveNextService ω : ℕ) : ℝ)
        ∂(preemptiveCycleMeasure
          (jspUnitInterval (planarNetworkMeasure p s₁)
            (isProbabilityMeasure_planarNetworkMeasure hp s₁) (planarNetworkState s₁) p) pa)) ≤
      paoiNonPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p (pa : ℝ) := by
  rw [paoiNonPreemptive_eq_expectation_of_bernoulliProcess
      (jspUnitInterval_planarNetwork_ne_zero hp s₁) hpa, coe_jspUnitInterval]
  exact paoiNonPreemptive_le_upper_planarNetwork hp s₁ (pa : ℝ)

/-- End-to-end Theorem 5 cycle-process upper bound on `planarNetworkMeasure`: the expected
preemptive cycle PAoI under the actual link success probability `jointSuccessProb` is bounded above
by `paoiPreemptiveUpper`. -/
theorem expectation_preemptive_planarNetwork_le_upper {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {pa : unitInterval} (hpa : pa ≠ 0) :
    (∫ ω, (preemptiveCyclePAoI ω : ℝ)
        ∂(preemptiveCycleMeasure
          (jspUnitInterval (planarNetworkMeasure p s₁)
            (isProbabilityMeasure_planarNetworkMeasure hp s₁) (planarNetworkState s₁) p) pa)) ≤
      paoiPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p (pa : ℝ) := by
  rw [paoiPreemptive_eq_expectation_of_bernoulliProcess
      (jspUnitInterval_planarNetwork_ne_zero hp s₁) hpa, coe_jspUnitInterval]
  exact paoiPreemptive_le_upper_planarNetwork hp s₁ pa.2.1 pa.2.2

/-- Section V transmit-power monotonicity for non-preemptive PAoI upper bound on
`planarNetworkMeasure`: increasing transmit power $0 < P_{t,1} \le P_{t,2}$ decreases
`paoiNonPreemptiveUpper`. -/
theorem paoiNonPreemptiveUpper_planarNetwork_withTxPower_antitone {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) {Pt₁ Pt₂ : ℝ} (hPt₁ : 0 < Pt₁)
    (h12 : Pt₁ ≤ Pt₂) (pa : ℝ) :
    paoiNonPreemptiveUpper (planarNetworkMeasure (p.withTxPower Pt₂) s₁)
        (planarNetworkState s₁) (p.withTxPower Pt₂) pa ≤
      paoiNonPreemptiveUpper (planarNetworkMeasure (p.withTxPower Pt₁) s₁)
        (planarNetworkState s₁) (p.withTxPower Pt₁) pa := by
  have hp₁ := hp.withTxPower hPt₁
  have hp₂ := hp.withTxPower (hPt₁.trans_le h12)
  rw [paoiNonPreemptiveUpper_def, paoiNonPreemptiveUpper_def,
    jointSuccessProbLower_planarNetwork_eq hp₁ s₁,
    jointSuccessProbLower_planarNetwork_eq hp₂ s₁]
  exact paoiNonPreemptive_antitone (repairedJspLowerCaseB_pos hp₁)
    (repairedJspLowerCaseB_withTxPower_mono hp hPt₁ h12) pa

/-- Section V transmit-power monotonicity for preemptive PAoI upper bound on
`planarNetworkMeasure`: increasing transmit power $0 < P_{t,1} \le P_{t,2}$ decreases
`paoiPreemptiveUpper` for every $p_a \in [0, 1]$. -/
theorem paoiPreemptiveUpper_planarNetwork_withTxPower_antitone {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) {Pt₁ Pt₂ pa : ℝ} (hPt₁ : 0 < Pt₁)
    (h12 : Pt₁ ≤ Pt₂) (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    paoiPreemptiveUpper (planarNetworkMeasure (p.withTxPower Pt₂) s₁)
        (planarNetworkState s₁) (p.withTxPower Pt₂) pa ≤
      paoiPreemptiveUpper (planarNetworkMeasure (p.withTxPower Pt₁) s₁)
        (planarNetworkState s₁) (p.withTxPower Pt₁) pa := by
  have hp₁ := hp.withTxPower hPt₁
  have hp₂ := hp.withTxPower (hPt₁.trans_le h12)
  rw [paoiPreemptiveUpper_def, paoiPreemptiveUpper_def,
    jointSuccessProbLower_planarNetwork_eq hp₁ s₁,
    jointSuccessProbLower_planarNetwork_eq hp₂ s₁]
  exact paoiPreemptive_antitone (repairedJspLowerCaseB_pos hp₁)
    (repairedJspLowerCaseB_withTxPower_mono hp hPt₁ h12) hpa0 hpa1

/-- Strict preemption advantage in expected PAoI whenever $0 < \mu < 1$ and $0 < p_a \le 1$. -/
theorem paoiPreemptive_lt_paoiNonPreemptive {μ pa : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hpa0 : 0 < pa) :
    paoiPreemptive μ pa < paoiNonPreemptive μ pa := by
  rw [paoiPreemptive_def, paoiNonPreemptive_def]
  have hlt_qs : μ < preemptiveEffectiveRate μ pa := by
    rw [preemptiveEffectiveRate_def]
    linarith [mul_pos hpa0 (sub_pos.mpr hμ1)]
  have hdiv : 1 / preemptiveEffectiveRate μ pa < 1 / μ :=
    one_div_lt_one_div_of_lt hμ0 hlt_qs
  have htwo : 2 / μ = 1 / μ + 1 / μ := by ring
  linarith

/-- Concrete non-vacuity arrival probability $p_a = 1/2$. -/
@[expose] def defaultArrivalProb : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

lemma defaultArrivalProb_ne_zero : defaultArrivalProb ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [defaultArrivalProb] at this

/-- Standing-hypothesis non-vacuity witness: on `planarNetworkMeasure` with positive parameters
`p` and any arrival probability `0 < pa`, the preemptive PAoI upper bound is strictly lower than
the non-preemptive PAoI upper bound. -/
theorem paoiPreemptiveUpper_lt_paoiNonPreemptiveUpper_planarNetwork {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) {pa : ℝ} (hpa0 : 0 < pa) :
    paoiPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p pa <
      paoiNonPreemptiveUpper (planarNetworkMeasure p s₁) (planarNetworkState s₁) p pa := by
  rw [paoiPreemptiveUpper_def, paoiNonPreemptiveUpper_def]
  have hμ0 : 0 < jointSuccessProbLower (planarNetworkMeasure p s₁) (planarNetworkState s₁) p := by
    rw [jointSuccessProbLower_planarNetwork_eq hp s₁]
    exact repairedJspLowerCaseB_pos hp
  exact paoiPreemptive_lt_paoiNonPreemptive hμ0 (jointSuccessProbLower_planarNetwork_lt_one hp s₁)
    hpa0

/-- Concrete non-vacuity witness on `defaultNetworkParams` and `defaultArrivalProb = 1 / 2`. -/
theorem paoiPreemptiveUpper_lt_paoiNonPreemptiveUpper_defaultNetworkParams
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    0 < paoiPreemptiveUpper (planarNetworkMeasure defaultNetworkParams s₁)
        (planarNetworkState s₁) defaultNetworkParams (defaultArrivalProb : ℝ) ∧
      paoiPreemptiveUpper (planarNetworkMeasure defaultNetworkParams s₁)
          (planarNetworkState s₁) defaultNetworkParams (defaultArrivalProb : ℝ) <
        paoiNonPreemptiveUpper (planarNetworkMeasure defaultNetworkParams s₁)
          (planarNetworkState s₁) defaultNetworkParams (defaultArrivalProb : ℝ) := by
  have hlt := paoiPreemptiveUpper_lt_paoiNonPreemptiveUpper_planarNetwork
    defaultNetworkParams_isPositive s₁ (show 0 < (defaultArrivalProb : ℝ) by
      norm_num [defaultArrivalProb])
  refine ⟨?_, hlt⟩
  rw [paoiPreemptiveUpper_def, paoiPreemptive_def]
  have hμ0 : 0 < jointSuccessProbLower (planarNetworkMeasure defaultNetworkParams s₁)
      (planarNetworkState s₁) defaultNetworkParams := by
    rw [jointSuccessProbLower_planarNetwork_eq defaultNetworkParams_isPositive s₁]
    exact repairedJspLowerCaseB_pos defaultNetworkParams_isPositive
  have hμ1 : jointSuccessProbLower (planarNetworkMeasure defaultNetworkParams s₁)
      (planarNetworkState s₁) defaultNetworkParams < 1 :=
    jointSuccessProbLower_planarNetwork_lt_one defaultNetworkParams_isPositive s₁
  have hqs : 0 < preemptiveEffectiveRate
      (jointSuccessProbLower (planarNetworkMeasure defaultNetworkParams s₁)
        (planarNetworkState s₁) defaultNetworkParams)
      (defaultArrivalProb : ℝ) :=
    preemptiveEffectiveRate_pos hμ0 defaultArrivalProb.2.1 defaultArrivalProb.2.2
  have hza : 0 ≤ meanIdleSlots (defaultArrivalProb : ℝ) :=
    meanIdleSlots_nonneg (by norm_num [defaultArrivalProb]) (by norm_num [defaultArrivalProb])
  linarith [one_div_pos.mpr hμ0, one_div_pos.mpr hqs]

/-- End-to-end Section V optimization equivalence on `planarNetworkMeasure` (non-preemptive):
on any subset $S \subseteq (0, 1)$, $\xi^* \in S$ minimizes the non-preemptive PAoI upper bound
`paoiNonPreemptiveUpper` on $S$ if and only if $\xi^*$ maximizes the JSP lower bound
`jointSuccessProbLower` on $S$. -/
theorem isMinOn_paoiNonPreemptiveUpper_planarNetwork_iff_isMaxOn {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) {S : Set ℝ}
    (hS : S ⊆ Set.Ioo (0 : ℝ) 1) {ξ_star : ℝ} (hstar : ξ_star ∈ S) (pa : ℝ) :
    (∀ ξ ∈ S,
        paoiNonPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star) pa ≤
          paoiNonPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) pa) ↔
      (∀ ξ ∈ S,
        jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) ≤
          jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star)) := by
  have hpos : ∀ ξ ∈ S,
      0 < jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
        (planarNetworkState s₁) (p.withSlotFraction ξ) := fun ξ hξ ↦ by
    have hξ01 := hS hξ
    have hpξ := hp.withSlotFraction hξ01.1 hξ01.2
    rw [jointSuccessProbLower_planarNetwork_eq hpξ s₁]
    exact repairedJspLowerCaseB_pos hpξ
  simpa only [paoiNonPreemptiveUpper_def] using
    isMinOn_paoiNonPreemptive_iff_isMaxOn hpos hstar pa

/-- End-to-end Section V optimization equivalence on `planarNetworkMeasure` (preemptive):
on any subset $S \subseteq (0, 1)$ and $p_a \in [0, 1]$, $\xi^* \in S$ minimizes the preemptive PAoI
upper bound `paoiPreemptiveUpper` on $S$ if and only if $\xi^*$ maximizes the JSP lower bound
`jointSuccessProbLower` on $S$. -/
theorem isMinOn_paoiPreemptiveUpper_planarNetwork_iff_isMaxOn {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) {S : Set ℝ}
    (hS : S ⊆ Set.Ioo (0 : ℝ) 1) {ξ_star : ℝ} (hstar : ξ_star ∈ S)
    {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    (∀ ξ ∈ S,
        paoiPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star) pa ≤
          paoiPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) pa) ↔
      (∀ ξ ∈ S,
        jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) ≤
          jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star)) := by
  have hpos : ∀ ξ ∈ S,
      0 < jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
        (planarNetworkState s₁) (p.withSlotFraction ξ) := fun ξ hξ ↦ by
    have hξ01 := hS hξ
    have hpξ := hp.withSlotFraction hξ01.1 hξ01.2
    rw [jointSuccessProbLower_planarNetwork_eq hpξ s₁]
    exact repairedJspLowerCaseB_pos hpξ
  simpa only [paoiPreemptiveUpper_def] using
    isMinOn_paoiPreemptive_iff_isMaxOn hpos hstar hpa0 hpa1

/-- End-to-end Section V simultaneous optimization equivalence on `planarNetworkMeasure`:
on any subset $S \subseteq (0, 1)$ and $p_a \in [0, 1]$, the slot-partitioning factors $\xi^* \in S$
minimizing the preemptive PAoI upper bound `paoiPreemptiveUpper` coincide with those minimizing
the non-preemptive PAoI upper bound `paoiNonPreemptiveUpper`. -/
theorem isMinOn_paoiPreemptiveUpper_planarNetwork_iff_isMinOn_nonPreemptive {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) {S : Set ℝ}
    (hS : S ⊆ Set.Ioo (0 : ℝ) 1) {ξ_star : ℝ} (hstar : ξ_star ∈ S)
    {pa : ℝ} (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1) :
    (∀ ξ ∈ S,
        paoiPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star) pa ≤
          paoiPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) pa) ↔
      (∀ ξ ∈ S,
        paoiNonPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star) pa ≤
          paoiNonPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) pa) :=
  (isMinOn_paoiPreemptiveUpper_planarNetwork_iff_isMaxOn hp s₁ hS hstar hpa0 hpa1).trans
    (isMinOn_paoiNonPreemptiveUpper_planarNetwork_iff_isMaxOn hp s₁ hS hstar pa).symm

end Papers.arxiv_2501_10743
