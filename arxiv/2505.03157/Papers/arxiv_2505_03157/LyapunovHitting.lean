module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.TruncationPathSpace

import PaperLib.Probability.MarkovChain.FosterDrift
import PaperLib.Probability.MarkovChain.LyapunovRecurrence
import PaperLib.Probability.MarkovChain.PotentialTheory

/-!
# Lyapunov Hitting-Time Bounds and Positive Recurrence

Formalizes the first hitting time `hitTime K`, positive recurrence from `IsLyapunovAdmissible`
via Foster's criterion, and the Lyapunov hitting-time bounds `(15)`–`(16)` (`\eqref{eq213}`,
`\eqref{eq214}`) for Assumption 1 (`(13)`–`(14)`, `\eqref{eq211}`, `\eqref{eq212}`) from Section 2
(`lines 352–372`) of `main.tex` (`arXiv:2505.03157`).

## Main declarations

* `Papers.«arxiv-2505.03157».hitTime`: first hitting time `inf {n ≥ 0 : X_n ∈ K}` of a set `K`.
* `Papers.«arxiv-2505.03157».transitionOp_indicator_ofReal`: real-to-`ℝ≥0∞` bridge for
  `κ.transitionOp` applied to a nonnegative indicator function.
* `Papers.«arxiv-2505.03157».isPositiveRecurrent_of_isLyapunovAdmissible`: `IsLyapunovAdmissible`
  implies positive recurrence of every state for a `Measure.count`-irreducible Markov kernel.
* `Papers.«arxiv-2505.03157».lintegral_hitTime_sum_le`: general Lyapunov hitting bound for
  nonnegative costs satisfying drift outside `K`.
* `Papers.«arxiv-2505.03157».eq213_lyapunov_cost_bound`,
  `Papers.«arxiv-2505.03157».eq214_lyapunov_time_bound`: Lyapunov hitting bounds `(15)` and `(16)`.

## Source correspondence

* Section 2 (`lines 352–372`), Assumption 1 (`\label{A1}`, `(13)`–`(14)` / `\eqref{eq211}`,
  `\eqref{eq212}`), and equations `(15)`–`(16)` (`\eqref{eq213}`, `\eqref{eq214}`) of
  `main.tex` (`arXiv:2505.03157`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2505_03157

section LyapunovBounds

variable {S : Type*}

/-- First hitting time `inf {n ≥ 0 : X_n ∈ K}` of a set `K ⊆ S`. -/
noncomputable def hitTime (K : Set S) : (ℕ → S) → WithTop ℕ :=
  hittingAfter (fun k ω ↦ ω k) K 0

/-- Definitional expansion of `hitTime`. -/
theorem hitTime_def (K : Set S) : hitTime K = hittingAfter (fun k ω ↦ ω k) K 0 := rfl

/-- `exitTime A` is definitionally `hitTime Aᶜ`. -/
theorem exitTime_eq_hitTime_compl (A : Set S) : exitTime A = hitTime Aᶜ := rfl

/-- `n < hitTime K ω` iff `ω k ∉ K` for all `k ≤ n`. -/
theorem lt_hitTime_iff (K : Set S) (n : ℕ) (ω : ℕ → S) :
    (n : WithTop ℕ) < hitTime K ω ↔ ∀ k ≤ n, ω k ∉ K := by
  simpa [hitTime_def, exitTime_def, Set.mem_compl_iff, not_not] using lt_exitTime_iff Kᶜ n ω

/-- One-step shift characterization of `(n + 1) < hitTime K ω` when `ω 0 ∉ K`. -/
theorem lt_hitTime_shift_one_iff (K : Set S) (n : ℕ) {ω : ℕ → S} (h0 : ω 0 ∉ K) :
    ((n + 1 : ℕ) : WithTop ℕ) < hitTime K ω ↔
      (n : WithTop ℕ) < hitTime K ((shift S)^[1] ω) := by
  rw [lt_hitTime_iff, lt_hitTime_iff]
  simp_rw [shift_iterate_apply]
  refine ⟨fun h k hk ↦ h (k + 1) (by omega), fun h k hk ↦ ?_⟩
  rcases k with _ | k
  · exact h0
  · exact h k (by omega)

/-- Measurability of `hitTime K` for measurable `K`. -/
theorem measurable_hitTime [MeasurableSpace S] {K : Set S} (hK : MeasurableSet K) :
    Measurable (hitTime K) := by
  simpa [hitTime_def, exitTime_def, compl_compl] using measurable_exitTime hK.compl

/-- `hitTime K` is a stopping time of the canonical filtration `Filtration.piLE`. -/
theorem isStoppingTime_hitTime [MeasurableSpace S] {K : Set S} (hK : MeasurableSet K) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (hitTime K) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter hK

variable [MeasurableSpace S]

/-- Real-to-`ℝ≥0∞` evaluation of `κ.transitionOp` on an indicator-restricted nonnegative
function `g` for a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space,
assuming `Summable (B.indicator fun y ↦ transProb κ x y * g y)`. -/
theorem transitionOp_indicator_ofReal [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {B : Set S} {g : S → ℝ}
    (hg : ∀ y, 0 ≤ g y) {x : S}
    (hs : Summable (B.indicator fun y ↦ transProb κ x y * g y)) :
    κ.transitionOp (B.indicator fun y ↦ ENNReal.ofReal (g y)) x =
      ENNReal.ofReal (∑' y, B.indicator (fun y ↦ transProb κ x y * g y) y) := by
  classical
  rw [Kernel.transitionOp_apply, lintegral_countable', ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun y ↦ ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        ENNReal.ofReal_mul (transProb_nonneg κ x y), ofReal_transProb, mul_comm]
    · simp [hy]
  · intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]; exact mul_nonneg (transProb_nonneg κ x y) (hg y)
    · rw [Set.indicator_of_notMem hy]
  · exact hs

/-- `IsLyapunovAdmissible` implies positive recurrence of every state `x₀` for a
`Measure.count`-irreducible Markov kernel `κ` on a `[MeasurableSingletonClass S]` space. -/
theorem isPositiveRecurrent_of_isLyapunovAdmissible [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  have _ : Countable S := countable_of_isIrreducible_count (κ := κ)
  let V : S → ℝ≥0∞ := Aᶜ.indicator fun y ↦ ENNReal.ofReal (g₂ y)
  refine Kernel.isPositiveRecurrent_of_foster κ A hadm.finite_trunc ⟨z, hadm.mem_trunc⟩
    1 one_pos ENNReal.one_ne_top V (fun x hxA ↦ ?_) (fun a haA ↦ ?_) x₀
  · have hxK : x ∉ K := fun h ↦ hxA (hadm.core_subset h)
    have hmono : ∀ y, V y ≤ Kᶜ.indicator (fun y ↦ ENNReal.ofReal (g₂ y)) y := fun y ↦ by
      classical
      by_cases hyA : y ∈ Aᶜ
      · have hyK : y ∈ Kᶜ := fun h ↦ hyA (hadm.core_subset h)
        simp [V, hyA, hyK]
      · simp [V, hyA]
    have htr : κ.transitionOp V x ≤
        κ.transitionOp (Kᶜ.indicator fun y ↦ ENNReal.ofReal (g₂ y)) x :=
      Kernel.transitionOp_mono κ hmono x
    rw [transitionOp_indicator_ofReal κ hadm.nonneg_lyap₂ (hadm.summable_drift₂ x hxK)] at htr
    have hdrift := hadm.drift₂ x hxK
    have hsum_nn : 0 ≤ ∑' y, Kᶜ.indicator (fun y ↦ transProb κ x y * g₂ y) y :=
      tsum_nonneg fun y ↦ by
        classical
        by_cases hy : y ∈ Kᶜ
        · rw [Set.indicator_of_mem hy]
          exact mul_nonneg (transProb_nonneg κ x y) (hadm.nonneg_lyap₂ y)
        · rw [Set.indicator_of_notMem hy]
    have hsub_nn : 0 ≤ g₂ x - 1 := hsum_nn.trans hdrift
    calc (1 : ℝ≥0∞) + κ.transitionOp V x
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal (g₂ x - 1) := by
          rw [ENNReal.ofReal_one]
          exact add_le_add_right (htr.trans (ENNReal.ofReal_le_ofReal hdrift)) 1
      _ = ENNReal.ofReal (g₂ x) := by
          rw [← ENNReal.ofReal_add zero_le_one hsub_nn]; ring_nf
      _ = V x := by simp [V, hxA]
  · rw [transitionOp_indicator_ofReal κ hadm.nonneg_lyap₂ (hadm.summable_ext₂ a haA)]
    exact ENNReal.ofReal_ne_top

private lemma absorbOn_pow_eq_prob_lt_hitTime [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {K : Set S} (hK : MeasurableSet K)
    (j : ℕ) (x : S) {y : S} (hy : y ∉ K) :
    ((κ.absorbOn hK ^ j) x) {y} =
      markovChainLaw (Measure.dirac x) κ {ω | (j : WithTop ℕ) < hitTime K ω ∧ ω j = y} := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    have hset : {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) < hitTime K ω ∧ ω 0 = y} =
        {ω : ℕ → S | ω 0 = y} := by
      ext ω; simp only [Set.mem_ofPred_eq, lt_hitTime_iff, Nat.le_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun k hk ↦ by rwa [hk, h], h⟩⟩
    rw [hset, Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp]
  | succ j ih =>
    by_cases hx : x ∈ K
    · rw [Kernel.absorbOn_pow_apply_of_mem κ hK hx,
        Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun (h : x = y) ↦ hy (h ▸ hx))]
      symm
      refine measure_mono_null (t := {ω : ℕ → S | ω 0 ≠ x}) ?_ ?_
      · intro ω hω h0
        exact ((lt_hitTime_iff K (j + 1) ω).mp hω.1 0 (Nat.zero_le _)) (h0 ▸ hx)
      · exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero κ x)
    · have hpow : ((κ.absorbOn hK ^ (j + 1)) x) {y} =
          ∑' w : S, κ.absorbOn hK x {w} * ((κ.absorbOn hK ^ j) w) {y} := by
        have hp := pow_add_apply_singleton (κ.absorbOn hK) 1 j x y
        rw [pow_one, Nat.add_comm 1 j] at hp; exact hp
      rw [hpow, Kernel.absorbOn_apply_of_notMem κ hK hx]
      have hmE : MeasurableSet {η : ℕ → S | (j : WithTop ℕ) < hitTime K η ∧ η j = y} :=
        (measurableSet_lt measurable_const (measurable_hitTime hK)).inter
          ((measurableSet_singleton y).preimage (measurable_pi_apply j))
      have hae : {ω : ℕ → S | ((j + 1 : ℕ) : WithTop ℕ) < hitTime K ω ∧ ω (j + 1) = y}
          =ᵐ[markovChainLaw (Measure.dirac x) κ]
          (shift S)^[1] ⁻¹' {η : ℕ → S | (j : WithTop ℕ) < hitTime K η ∧ η j = y} := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω₀
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply]
        rw [lt_hitTime_shift_one_iff K j (hω₀ ▸ hx)]
      rw [measure_congr hae, ← Measure.map_apply (measurable_shift_iterate 1) hmE,
        Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
        Measure.markovChainLaw_eq_comp, Measure.bind_apply hmE (Kernel.aemeasurable _),
        lintegral_countable']
      refine tsum_congr fun w ↦ ?_
      rw [Kernel.markovChainKernel_apply, mul_comm, ih w]

/-- General Lyapunov hitting bound on a countable `[MeasurableSingletonClass S]` space: for any
Markov kernel `κ`, nonnegative cost `f`, and nonnegative Lyapunov function `g` with summable
drift `∑_{y ∈ Kᶜ} P(x, y) g(y) ≤ g(x) - f(x)` outside `K`, the expected cumulative cost before
`hitTime K` started from any `x : S` is bounded by `ENNReal.ofReal (g x)`. -/
theorem lintegral_hitTime_sum_le [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {K : Set S} {f g : S → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsumm : ∀ x ∉ K, Summable (Kᶜ.indicator fun y ↦ transProb κ x y * g y))
    (hdrift : ∀ x ∉ K, ∑' y, Kᶜ.indicator (fun y ↦ transProb κ x y * g y) y ≤ g x - f x)
    (x : S) :
    ∫⁻ ω, ∑' j : ℕ, (if (j : WithTop ℕ) < hitTime K ω then ENNReal.ofReal (f (ω j)) else 0)
        ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal (g x) := by
  classical
  have hK : MeasurableSet K := MeasurableSet.of_discrete
  let κ' : Kernel S S := κ.absorbOn hK
  let f' : S → ℝ≥0∞ := Kᶜ.indicator fun y ↦ ENNReal.ofReal (f y)
  let v' : S → ℝ≥0∞ := Kᶜ.indicator fun y ↦ ENNReal.ofReal (g y)
  have hsuper : ∀ y, f' y + κ'.transitionOp v' y ≤ v' y := fun y ↦ by
    by_cases hy : y ∈ K
    · have h1 : f' y = 0 := Set.indicator_of_notMem (by simp [hy]) _
      have h2 : v' y = 0 := Set.indicator_of_notMem (by simp [hy]) _
      rw [h1, h2, zero_add, Kernel.transitionOp_apply,
        Kernel.absorbOn_apply_of_mem κ hK hy, lintegral_dirac' _ (measurable_of_countable v'), h2]
    · have h1 : f' y = ENNReal.ofReal (f y) := Set.indicator_of_mem hy _
      have h2 : v' y = ENNReal.ofReal (g y) := Set.indicator_of_mem hy _
      have htr : κ'.transitionOp v' y = κ.transitionOp v' y := by
        rw [Kernel.transitionOp_apply, Kernel.transitionOp_apply,
          Kernel.absorbOn_apply_of_notMem κ hK hy]
      rw [h1, h2, htr, transitionOp_indicator_ofReal κ hg (hsumm y hy)]
      have hsum_nn : 0 ≤ ∑' w, Kᶜ.indicator (fun w ↦ transProb κ y w * g w) w :=
        tsum_nonneg fun w ↦ by
          by_cases hw : w ∈ Kᶜ
          · rw [Set.indicator_of_mem hw]; exact mul_nonneg (transProb_nonneg κ y w) (hg w)
          · rw [Set.indicator_of_notMem hw]
      have hsub_nn : 0 ≤ g y - f y := hsum_nn.trans (hdrift y hy)
      calc ENNReal.ofReal (f y) +
            ENNReal.ofReal (∑' w, Kᶜ.indicator (fun w ↦ transProb κ y w * g w) w)
          ≤ ENNReal.ofReal (f y) + ENNReal.ofReal (g y - f y) :=
            add_le_add_right (ENNReal.ofReal_le_ofReal (hdrift y hy)) _
        _ = ENNReal.ofReal (g y) := by
            rw [← ENNReal.ofReal_add (hf y) hsub_nn]; ring_nf
  have hgreen : κ'.greenPotential f' x ≤ ENNReal.ofReal (g x) :=
    (κ'.greenPotential_le_of_add_transitionOp_le (measurable_of_countable f') hsuper x).trans
      (by by_cases hx : x ∈ K <;> simp [v', hx])
  have hm : ∀ j : ℕ, Measurable fun ω : ℕ → S ↦
      if (j : WithTop ℕ) < hitTime K ω then ENNReal.ofReal (f (ω j)) else 0 := fun j ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_hitTime hK))
      ((measurable_of_countable fun s ↦ ENNReal.ofReal (f s)).comp (measurable_pi_apply j))
      measurable_const
  rw [lintegral_tsum fun j ↦ (hm j).aemeasurable]
  refine (le_of_eq ?_).trans hgreen
  rw [Kernel.greenPotential_apply]
  refine tsum_congr fun j ↦ ?_
  have hEj : MeasurableSet {ω : ℕ → S | (j : WithTop ℕ) < hitTime K ω} :=
    measurableSet_lt measurable_const (measurable_hitTime hK)
  have hdom : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      ω ∈ {ω : ℕ → S | (j : WithTop ℕ) < hitTime K ω} → ω j ∈ Kᶜ :=
    ae_of_all _ fun ω hω ↦ (lt_hitTime_iff K j ω).mp hω j le_rfl
  calc ∫⁻ ω, (if (j : WithTop ℕ) < hitTime K ω then ENNReal.ofReal (f (ω j)) else 0)
        ∂markovChainLaw (Measure.dirac x) κ
      = ∫⁻ ω in {ω : ℕ → S | (j : WithTop ℕ) < hitTime K ω},
          ENNReal.ofReal (f (ω j)) ∂markovChainLaw (Measure.dirac x) κ := by
        rw [← lintegral_indicator hEj]
        exact lintegral_congr fun ω ↦ by by_cases h : (j : WithTop ℕ) < hitTime K ω <;> simp [h]
    _ = ∑' y : {s : S // s ∈ Kᶜ},
          markovChainLaw (Measure.dirac x) κ {ω | (j : WithTop ℕ) < hitTime K ω ∧ ω j = y.1} *
            ENNReal.ofReal (f y.1) :=
        setLIntegral_eq_tsum_subtype (· ∈ Kᶜ) hEj j (fun s ↦ ENNReal.ofReal (f s))
          (Set.to_countable _) hdom
    _ = ∑' y : {s : S // s ∈ Kᶜ}, ((κ' ^ j) x) {y.1} * ENNReal.ofReal (f y.1) :=
        tsum_congr fun y ↦ by rw [absorbOn_pow_eq_prob_lt_hitTime κ hK j x y.2]
    _ = ∑' y : S, f' y * ((κ' ^ j) x) {y} := by
        rw [tsum_subtype Kᶜ (fun y ↦ ((κ' ^ j) x) {y} * ENNReal.ofReal (f y))]
        refine tsum_congr fun y ↦ ?_
        by_cases hy : y ∈ Kᶜ
        · dsimp only [f']
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_comm]
        · simp [f', hy]
    _ = ∫⁻ y, f' y ∂((κ' ^ j) x) := (lintegral_countable' f').symm

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space satisfying
`IsLyapunovAdmissible`, the expected cost before `hitTime K` started from any `x : S` is bounded
by `ENNReal.ofReal (g₁ x)`. -/
theorem eq213_lyapunov_cost_bound [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂) (x : S) :
    ∫⁻ ω, ∑' j : ℕ, (if (j : WithTop ℕ) < hitTime K ω then ENNReal.ofReal (r (ω j)) else 0)
        ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal (g₁ x) :=
  lintegral_hitTime_sum_le κ hadm.nonneg_cost hadm.nonneg_lyap₁ hadm.summable_drift₁
    hadm.drift₁ x

/-- Helper expressing `ENat.toENNReal t` as a `tsum` of indicator ones for `j < t`. -/
theorem enat_toENNReal_eq_tsum_ite (t : WithTop ℕ) :
    ENat.toENNReal t = ∑' j : ℕ, if (j : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  induction t using WithTop.recTopCoe with
  | top =>
    have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
    rw [htop]
    have h1 : ∀ j : ℕ, (if (j : WithTop ℕ) < (⊤ : WithTop ℕ) then (1 : ℝ≥0∞) else 0) = 1 :=
      fun j ↦ ite_eq_left (Nat.cast_withTop j ▸ WithTop.coe_lt_top j)
    simp_rw [h1]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    have hcoe : ENat.toENNReal (WithTop.some n) = (n : ℝ≥0∞) := ENat.toENNReal_coe n
    rw [hcoe, tsum_eq_sum (s := Finset.range n) fun j hj ↦ by
      refine ite_eq_right fun h ↦ Finset.mem_range.not.mp hj ?_
      rw [Nat.cast_withTop] at h
      exact WithTop.coe_lt_coe.mp h]
    rw [Finset.sum_congr rfl fun j hj ↦
      ite_eq_left (Nat.cast_withTop j ▸ WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj))]
    simp

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space satisfying
`IsLyapunovAdmissible`, the expected hitting time `hitTime K` started from any `x : S` is bounded
by `ENNReal.ofReal (g₂ x)`. -/
theorem eq214_lyapunov_time_bound [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] {z : S} {A K : Set S} {r g₁ g₂ h₁ h₂ : S → ℝ}
    (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂) (x : S) :
    ∫⁻ ω, ENat.toENNReal (hitTime K ω) ∂markovChainLaw (Measure.dirac x) κ ≤
      ENNReal.ofReal (g₂ x) := by
  have h := lintegral_hitTime_sum_le κ (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    hadm.nonneg_lyap₂ hadm.summable_drift₂ hadm.drift₂ x
  refine (le_of_eq ?_).trans h
  refine lintegral_congr fun ω ↦ ?_
  rw [enat_toENNReal_eq_tsum_ite (hitTime K ω)]
  simp only [ENNReal.ofReal_one]

end LyapunovBounds

end Papers.arxiv_2505_03157
