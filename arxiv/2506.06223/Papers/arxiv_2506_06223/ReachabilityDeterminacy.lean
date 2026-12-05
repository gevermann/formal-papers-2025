module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthon, Joost-Pieter Katoen, Zihan
   Zhou, "A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games",
   arXiv:2506.06223, https://arxiv.org/abs/2506.06223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06223.StochasticGame

import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.MarkovChain

/-!
# Pure Memoryless Determinacy for Finite-State Stochastic Reachability Games

This module proves pure memoryless determinacy and sufficiency of pure memoryless strategies for
finite-state stochastic reachability games (SRGs / SSGs) unconditionally under standard Lean axioms,
via discounted Bellman fixed points (`β → 1⁻`) and finite strategy-space pigeonhole.

## Main results

* `srg_pure_memoryless_determinacy`: existence of a uniform pure memoryless saddle point `(σ*, γ*)`
  against all history-dependent randomized strategies `Σ_∃^A`, `Σ_∀^A`.
* `srg_determinacy`: the reachability case of Theorem 4 (`th:determinacy`) and Corollary 5
  (`corollary:pms`).
-/

namespace Papers.arxiv_2506_06223

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

public section

private noncomputable def reachProbLeHist {V : Type*} [Countable V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (T : Set V) (k : ℕ) (w : List V) (v : V) : ℝ :=
  reachProbLe (historyMC G σ γ) {h | h.current ∈ T} k ⟨w, v⟩

private theorem reachProbLeHist_zero_of_mem {V : Type*} [Countable V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) {T : Set V} {w : List V} {v : V} (hv : v ∈ T) :
    reachProbLeHist G σ γ T 0 w v = 1 :=
  reachProbLe_zero_of_mem (historyMC G σ γ) hv

private theorem reachProbLeHist_zero_of_notMem {V : Type*} [Countable V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) {T : Set V} {w : List V} {v : V} (hv : v ∉ T) :
    reachProbLeHist G σ γ T 0 w v = 0 :=
  reachProbLe_zero_of_notMem (historyMC G σ γ) hv

private theorem reachProbLeHist_succ_of_mem {V : Type*} [Countable V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) {T : Set V} {w : List V} {v : V} (hv : v ∈ T)
    (k : ℕ) :
    reachProbLeHist G σ γ T (k + 1) w v = 1 :=
  reachProbLe_succ_of_mem (historyMC G σ γ) hv k

private theorem reachProbLeHist_succ_of_notMem {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (σ : EveStrategy G)
    (γ : AdamStrategy G) {T : Set V} {w : List V} {v : V} (hv : v ∉ T) (k : ℕ) :
    reachProbLeHist G σ γ T (k + 1) w v =
      ∑ u : V, (stepDist G σ γ w v u).toReal * reachProbLeHist G σ γ T k (w ++ [v]) u := by
  let Q := historyMC G σ γ
  let TH : Set (PlayHistory V) := {h | h.current ∈ T}
  have hae : pathMeasure Q ⟨w, v⟩ (reachLeEvent TH (k + 1)) =
      pathMeasure Q ⟨w, v⟩ (TauCeti.Probability.shift (PlayHistory V) ⁻¹' reachLeEvent TH k) := by
    refine measure_congr ?_
    have h0 : ∀ᵐ H ∂pathMeasure Q ⟨w, v⟩, H 0 = ⟨w, v⟩ := by
      rw [pathMeasure_eq]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (mcKernel Q) ⟨w, v⟩
    filter_upwards [h0] with H hH
    simp only [Set.mem_preimage, mem_reachLeEvent_iff]
    constructor
    · rintro ⟨i, hik, hi⟩
      cases i with
      | zero =>
        rw [hH] at hi
        exact absurd hi hv
      | succ j => exact ⟨j, Nat.le_of_succ_le_succ hik, hi⟩
    · rintro ⟨j, hjk, hj⟩
      exact ⟨j + 1, Nat.succ_le_succ hjk, hj⟩
  have hshift_meas : Measurable (TauCeti.Probability.shift (PlayHistory V)) :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
  have hshift : pathMeasure Q ⟨w, v⟩
      (TauCeti.Probability.shift (PlayHistory V) ⁻¹' reachLeEvent TH k) =
      ∑ u : V, stepDist G σ γ w v u * pathMeasure Q ⟨w ++ [v], u⟩ (reachLeEvent TH k) := by
    rw [← Measure.map_apply hshift_meas (measurableSet_reachLeEvent TH k)]
    have hmap := Measure.markovChainLaw_map_shift_iterate
      (ν := Measure.dirac (PlayHistory.mk w v)) (κ := mcKernel Q) 1
    simp only [Function.iterate_one, pow_one] at hmap
    rw [pathMeasure_eq, hmap, Measure.dirac_bind (Kernel.measurable _),
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply (measurableSet_reachLeEvent TH k) (Kernel.measurable _).aemeasurable]
    have hker : (mcKernel Q) ⟨w, v⟩ =
        ((stepDist G σ γ w v).toMeasure).map (fun u => PlayHistory.mk (w ++ [v]) u) := by
      rw [mcKernel_apply, historyMC_step]
      exact (PMF.toMeasure_map _ _ Measurable.of_discrete).symm
    rw [hker, lintegral_map (Kernel.measurable_coe _ (measurableSet_reachLeEvent TH k))
      Measurable.of_discrete, lintegral_countable', tsum_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, mul_comm]
    congr 1
    rw [pathMeasure_eq, Measure.markovChainLaw_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  unfold reachProbLeHist
  rw [reachProbLe_eq, Measure.real, hae, hshift,
    ENNReal.toReal_sum (fun u _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.toReal_mul, reachProbLe_eq, Measure.real]

private theorem tendsto_reachProbLeHist_nil {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (σ : EveStrategy G)
    (γ : AdamStrategy G) (T : Set V) (v : V) :
    Tendsto (fun k => reachProbLeHist G σ γ T k [] v) atTop
      (𝓝 (winProb G σ γ (reachObjective G T) v)) := by
  have ht := tendsto_reachProbLe (historyMC G σ γ) {h | h.current ∈ T} ⟨[], v⟩
  have heq : reachProb (historyMC G σ γ) {h | h.current ∈ T} ⟨[], v⟩ =
      winProb G σ γ (reachObjective G T) v := by
    rw [reachObjective_eq, winProb_inter_playSet, winProb_eq, playMeasure_eq, reachProb_eq,
      Measure.real, Measure.real,
      Measure.map_apply measurable_projPlay (measurableSet_reachEvent T)]
    congr 2
    ext H
    simp [mem_reachEvent_iff]
  exact heq ▸ ht

private noncomputable def outNeighbors {V : Type*} [Fintype V] (G : StochasticArena V)
    (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => G.edge v u

private theorem outNeighbors_nonempty {V : Type*} [Fintype V] (G : StochasticArena V)
    (v : V) : (outNeighbors G v).Nonempty := by
  classical
  obtain ⟨w, hw⟩ := G.nonBlocking v
  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩

private theorem mem_outNeighbors {V : Type*} [Fintype V] (G : StochasticArena V) (v u : V) :
    u ∈ outNeighbors G v ↔ G.edge v u := by
  classical
  simp [outNeighbors]

/-- Discounted Bellman operator `T_β` (`β ∈ [0, 1]`) for reachability objective `RE(T)`. -/
private noncomputable def bellmanOp {V : Type*} [Fintype V] (G : StochasticArena V)
    (T : Set V) (β : ℝ) (x : V → ℝ) (v : V) : ℝ := by
  classical
  exact if v ∈ T then 1
    else β * match G.owner v with
      | Owner.eve => (outNeighbors G v).sup' (outNeighbors_nonempty G v) x
      | Owner.adam => (outNeighbors G v).inf' (outNeighbors_nonempty G v) x
      | Owner.rand => ∑ u : V, randProb G v u * x u

private theorem bellmanOp_mono {V : Type*} [Fintype V] (G : StochasticArena V)
    (T : Set V) {β : ℝ} (hβ : 0 ≤ β) {x y : V → ℝ} (hxy : ∀ v, x v ≤ y v) :
    ∀ v, bellmanOp G T β x v ≤ bellmanOp G T β y v := by
  classical
  intro v
  unfold bellmanOp
  split_ifs
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ hβ
    cases G.owner v with
    | eve =>
      refine Finset.sup'_le _ _ fun u hu => (hxy u).trans (Finset.le_sup' y hu)
    | adam =>
      refine Finset.le_inf' _ _ fun u hu => (Finset.inf'_le x hu).trans (hxy u)
    | rand =>
      exact Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hxy u) (randProb_nonneg G v u)

private theorem bellmanOp_nonneg {V : Type*} [Fintype V] (G : StochasticArena V)
    (T : Set V) {β : ℝ} (hβ : 0 ≤ β) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    ∀ v, 0 ≤ bellmanOp G T β x v := by
  classical
  intro v
  unfold bellmanOp
  split_ifs
  · exact zero_le_one
  · refine mul_nonneg hβ ?_
    cases G.owner v with
    | eve =>
      obtain ⟨u, hu⟩ := outNeighbors_nonempty G v
      exact (hx u).trans (Finset.le_sup' x hu)
    | adam =>
      exact Finset.le_inf' _ _ fun u _ => hx u
    | rand =>
      exact Finset.sum_nonneg fun u _ => mul_nonneg (randProb_nonneg G v u) (hx u)

private theorem bellmanOp_le_one {V : Type*} [Fintype V] (G : StochasticArena V)
    (T : Set V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {x : V → ℝ} (hx : ∀ v, x v ≤ 1) :
    ∀ v, bellmanOp G T β x v ≤ 1 := by
  classical
  intro v
  unfold bellmanOp
  split_ifs
  · exact le_rfl
  · have hstep : (match G.owner v with
        | Owner.eve => (outNeighbors G v).sup' (outNeighbors_nonempty G v) x
        | Owner.adam => (outNeighbors G v).inf' (outNeighbors_nonempty G v) x
        | Owner.rand => ∑ u : V, randProb G v u * x u) ≤ 1 := by
      cases G.owner v with
      | eve => exact Finset.sup'_le _ _ fun u _ => hx u
      | adam =>
        obtain ⟨u, hu⟩ := outNeighbors_nonempty G v
        exact (Finset.inf'_le x hu).trans (hx u)
      | rand =>
        calc ∑ u : V, randProb G v u * x u
            ≤ ∑ u : V, randProb G v u * 1 :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hx u) (randProb_nonneg G v u)
          _ = 1 := by simp [sum_randProb_eq_one]
    nlinarith

private theorem bellmanOp_scale_le {V : Type*} [Fintype V] (G : StochasticArena V)
    (T : Set V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (n : ℕ) :
    ∀ v, β ^ n * ((bellmanOp G T 1)^[n] 0 v) ≤ (bellmanOp G T β)^[n] 0 v := by
  classical
  induction n with
  | zero => intro v; simp
  | succ n ih =>
    intro v
    simp only [Function.iterate_succ_apply']
    unfold bellmanOp
    split_ifs
    · have hpow : β ^ (n + 1) ≤ 1 := pow_le_one₀ hβ0 hβ1
      linarith
    · rw [one_mul, pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      cases G.owner v with
      | eve =>
        have hpull : β ^ n * (outNeighbors G v).sup' (outNeighbors_nonempty G v)
            ((bellmanOp G T 1)^[n] 0) ≤
            (outNeighbors G v).sup' (outNeighbors_nonempty G v)
              (fun u => β ^ n * (bellmanOp G T 1)^[n] 0 u) := by
          obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup' (outNeighbors_nonempty G v)
            ((bellmanOp G T 1)^[n] 0)
          rw [hmax]
          exact Finset.le_sup' (fun u => β ^ n * (bellmanOp G T 1)^[n] 0 u) hu
        exact hpull.trans (Finset.sup'_le _ _ fun u hu => (ih u).trans (Finset.le_sup' _ hu))
      | adam =>
        refine Finset.le_inf' _ _ fun u hu => ?_
        have h1 : β ^ n * (outNeighbors G v).inf' (outNeighbors_nonempty G v)
            ((bellmanOp G T 1)^[n] 0) ≤ β ^ n * (bellmanOp G T 1)^[n] 0 u :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ hu) (pow_nonneg hβ0 n)
        exact h1.trans (ih u)
      | rand =>
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        calc β ^ n * (randProb G v u * (bellmanOp G T 1)^[n] 0 u)
            = randProb G v u * (β ^ n * (bellmanOp G T 1)^[n] 0 u) := by ring
          _ ≤ randProb G v u * (bellmanOp G T β)^[n] 0 u :=
              mul_le_mul_of_nonneg_left (ih u) (randProb_nonneg G v u)

private theorem bellmanOp_contracting {V : Type*} [Fintype V] (G : StochasticArena V)
    (T : Set V) {β : ℝ≥0} (hβ : β < 1) :
    ContractingWith β (bellmanOp G T (β : ℝ)) := by
  classical
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg β) dist_nonneg)).mpr fun v => ?_
  rw [Real.dist_eq]
  unfold bellmanOp
  split_ifs
  · simp [mul_nonneg (NNReal.coe_nonneg β) dist_nonneg]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg β)]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg β)
    have hxy : ∀ u : V, |x u - y u| ≤ dist x y := fun u => by
      simpa [Real.dist_eq] using dist_le_pi_dist x y u
    cases G.owner v with
    | eve =>
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · have hle : (outNeighbors G v).sup' (outNeighbors_nonempty G v) x ≤
            (outNeighbors G v).sup' (outNeighbors_nonempty G v) y + dist x y := by
          refine Finset.sup'_le _ _ fun u hu => ?_
          have h1 := (abs_sub_le_iff.mp (hxy u)).1
          have h2 := Finset.le_sup' y hu
          linarith
        linarith
      · have hle : (outNeighbors G v).sup' (outNeighbors_nonempty G v) y ≤
            (outNeighbors G v).sup' (outNeighbors_nonempty G v) x + dist x y := by
          refine Finset.sup'_le _ _ fun u hu => ?_
          have h1 := (abs_sub_le_iff.mp (hxy u)).2
          have h2 := Finset.le_sup' x hu
          linarith
        linarith
    | adam =>
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · have hle : (outNeighbors G v).inf' (outNeighbors_nonempty G v) x - dist x y ≤
            (outNeighbors G v).inf' (outNeighbors_nonempty G v) y := by
          refine Finset.le_inf' _ _ fun u hu => ?_
          have h1 := (abs_sub_le_iff.mp (hxy u)).1
          have h2 := Finset.inf'_le x hu
          linarith
        linarith
      · have hle : (outNeighbors G v).inf' (outNeighbors_nonempty G v) y - dist x y ≤
            (outNeighbors G v).inf' (outNeighbors_nonempty G v) x := by
          refine Finset.le_inf' _ _ fun u hu => ?_
          have h1 := (abs_sub_le_iff.mp (hxy u)).2
          have h2 := Finset.inf'_le y hu
          linarith
        linarith
    | rand =>
      rw [← Finset.sum_sub_distrib]
      calc |∑ u : V, (randProb G v u * x u - randProb G v u * y u)|
          ≤ ∑ u : V, |randProb G v u * x u - randProb G v u * y u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : V, randProb G v u * |x u - y u| := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (randProb_nonneg G v u)]
        _ ≤ ∑ u : V, randProb G v u * dist x y :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (hxy u) (randProb_nonneg G v u)
        _ = dist x y := by rw [← Finset.sum_mul, sum_randProb_eq_one, one_mul]

/-- Auxiliary discounted `k`-step value with terminal payoff `f` under strategies `(σ, γ)`. -/
private noncomputable def discEval {V : Type*} [Fintype V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (T : Set V) (β : ℝ) (f : V → ℝ) :
    ℕ → List V → V → ℝ
  | 0, _, v => by
      classical
      exact if v ∈ T then 1 else f v
  | k + 1, w, v => by
      classical
      exact if v ∈ T then 1
        else β * ∑ u : V, (stepDist G σ γ w v u).toReal * discEval G σ γ T β f k (w ++ [v]) u

private theorem discEval_zero_le_reachProbLeHist {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (σ : EveStrategy G) (γ : AdamStrategy G)
    (T : Set V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ (k : ℕ) (w : List V) (v : V),
      discEval G σ γ T β 0 k w v ≤ reachProbLeHist G σ γ T k w v := by
  classical
  intro k
  induction k with
  | zero =>
    intro w v
    unfold discEval
    by_cases hv : v ∈ T
    · simp only [hv, ↓reduceIte, reachProbLeHist_zero_of_mem G σ γ hv, le_refl]
    · simp only [hv, ↓reduceIte, reachProbLeHist_zero_of_notMem G σ γ hv, Pi.zero_apply, le_refl]
  | succ k ih =>
    intro w v
    unfold discEval
    by_cases hv : v ∈ T
    · simp only [hv, ↓reduceIte, reachProbLeHist_succ_of_mem G σ γ hv, le_refl]
    · simp only [hv, ↓reduceIte]
      rw [reachProbLeHist_succ_of_notMem G σ γ hv k]
      have hsum_nn : 0 ≤ ∑ u : V, (stepDist G σ γ w v u).toReal *
          reachProbLeHist G σ γ T k (w ++ [v]) u :=
        Finset.sum_nonneg fun u _ =>
          mul_nonneg ENNReal.toReal_nonneg (reachProbLe_nonneg ..)
      have hsum_le : ∑ u : V, (stepDist G σ γ w v u).toReal *
            discEval G σ γ T β 0 k (w ++ [v]) u ≤
          ∑ u : V, (stepDist G σ γ w v u).toReal *
            reachProbLeHist G σ γ T k (w ++ [v]) u :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (ih (w ++ [v]) u) ENNReal.toReal_nonneg
      calc β * ∑ u : V, (stepDist G σ γ w v u).toReal *
              discEval G σ γ T β 0 k (w ++ [v]) u
          ≤ β * ∑ u : V, (stepDist G σ γ w v u).toReal *
              reachProbLeHist G σ γ T k (w ++ [v]) u := mul_le_mul_of_nonneg_left hsum_le hβ0
        _ ≤ 1 * ∑ u : V, (stepDist G σ γ w v u).toReal *
              reachProbLeHist G σ γ T k (w ++ [v]) u := mul_le_mul_of_nonneg_right hβ1 hsum_nn
        _ = _ := one_mul _

private theorem discEval_le_zero_add_pow {V : Type*} [Fintype V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (T : Set V) {β : ℝ} (hβ0 : 0 ≤ β)
    {f : V → ℝ} (hf1 : ∀ v, f v ≤ 1) :
    ∀ (k : ℕ) (w : List V) (v : V),
      discEval G σ γ T β f k w v ≤ discEval G σ γ T β 0 k w v + β ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro w v
    unfold discEval
    by_cases hv : v ∈ T
    · simp only [hv, ↓reduceIte]; linarith
    · simp only [hv, ↓reduceIte, Pi.zero_apply, pow_zero, zero_add]; exact hf1 v
  | succ k ih =>
    intro w v
    unfold discEval
    by_cases hv : v ∈ T
    · simp only [hv, ↓reduceIte]; linarith [pow_nonneg hβ0 (k + 1)]
    · simp only [hv, ↓reduceIte]
      have hsum1 : ∑ u : V, (stepDist G σ γ w v u).toReal = 1 :=
        Cslib.Probability.PMF.sum_toReal (stepDist G σ γ w v)
      have h1 : ∑ u : V, (stepDist G σ γ w v u).toReal * discEval G σ γ T β f k (w ++ [v]) u ≤
          ∑ u : V, (stepDist G σ γ w v u).toReal *
            (discEval G σ γ T β 0 k (w ++ [v]) u + β ^ k) :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (ih (w ++ [v]) u) ENNReal.toReal_nonneg
      have h2 : ∑ u : V, (stepDist G σ γ w v u).toReal *
            (discEval G σ γ T β 0 k (w ++ [v]) u + β ^ k) =
          (∑ u : V, (stepDist G σ γ w v u).toReal * discEval G σ γ T β 0 k (w ++ [v]) u) +
          β ^ k := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hβ0
      rw [mul_add, ← pow_succ'] at hmul
      exact hmul

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sup'_real {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => s.sup' hs (fun i => f i n)) atTop (𝓝 (s.sup' hs l)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    simp_rw [Finset.sup'_cons hs']
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem tendsto_finset_inf'_real {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => s.inf' hs (fun i => f i n)) atTop (𝓝 (s.inf' hs l)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    simp_rw [Finset.inf'_cons hs']
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

/-- **Pure Memoryless Determinacy for Finite-State Stochastic Reachability Games** (reachability
half of Theorem 4 `th:determinacy` and Corollary 5 `corollary:pms`):
for any finite-state stochastic arena `G` and target set `T`, there exist pure memoryless
strategies `σ* ∈ Σ_∃` and `γ* ∈ Σ_∀` forming a uniform saddle point against all general
history-dependent randomized strategies `Σ_∃^A`, `Σ_∀^A`. -/
theorem srg_pure_memoryless_determinacy {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (T : Set V) :
    ∃ (σStar : PureMemorylessEve G) (γStar : PureMemorylessAdam G),
      (∀ v : V, ∀ σ : EveStrategy G,
        winProb G σ γStar.toStrategy (reachObjective G T) v ≤
          winProb G σStar.toStrategy γStar.toStrategy (reachObjective G T) v) ∧
      (∀ v : V, ∀ γ : AdamStrategy G,
        winProb G σStar.toStrategy γStar.toStrategy (reachObjective G T) v ≤
          winProb G σStar.toStrategy γ (reachObjective G T) v) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let iter1 : ℕ → V → ℝ := fun n => (bellmanOp G T 1)^[n] 0
  have hiter1_nn : ∀ n v, 0 ≤ iter1 n v := by
    intro n
    induction n with
    | zero => intro v; exact le_rfl
    | succ n ih =>
      intro v
      dsimp only [iter1]
      rw [Function.iterate_succ_apply']
      exact bellmanOp_nonneg G T zero_le_one ih v
  have hiter1_le1 : ∀ n v, iter1 n v ≤ 1 := by
    intro n
    induction n with
    | zero => intro v; exact zero_le_one
    | succ n ih =>
      intro v
      dsimp only [iter1]
      rw [Function.iterate_succ_apply']
      exact bellmanOp_le_one G T zero_le_one le_rfl ih v
  have hiter1_mono : ∀ n v, iter1 n v ≤ iter1 (n + 1) v := by
    intro n
    induction n with
    | zero => intro v; exact hiter1_nn 1 v
    | succ n ih =>
      intro v
      dsimp only [iter1]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact bellmanOp_mono G T zero_le_one ih v
  let vStar : V → ℝ := fun v => ⨆ n : ℕ, iter1 n v
  have hvStar_bdd : ∀ v, BddAbove (Set.range fun n : ℕ => iter1 n v) :=
    fun v => ⟨1, by rintro _ ⟨n, rfl⟩; exact hiter1_le1 n v⟩
  have hvStar_ge_iter : ∀ n v, iter1 n v ≤ vStar v :=
    fun n v => le_ciSup (hvStar_bdd v) n
  have hvStar_nn : ∀ v, 0 ≤ vStar v := fun v => (hiter1_nn 0 v).trans (hvStar_ge_iter 0 v)
  have hvStar_tendsto : ∀ v, Tendsto (fun n => iter1 n v) atTop (𝓝 (vStar v)) := fun v =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hiter1_mono n v) (hvStar_bdd v)
  have hvStar_fix : ∀ v, bellmanOp G T 1 vStar v ≤ vStar v := by
    intro v
    have hstep_le : ∀ n, bellmanOp G T 1 (iter1 n) v ≤ vStar v := fun n => by
      have h := hvStar_ge_iter (n + 1) v
      dsimp only [iter1] at h
      rw [Function.iterate_succ_apply'] at h
      exact h
    have ht : Tendsto (fun n => bellmanOp G T 1 (iter1 n) v) atTop
        (𝓝 (bellmanOp G T 1 vStar v)) := by
      unfold bellmanOp
      split_ifs
      · exact tendsto_const_nhds
      · simp only [one_mul]
        cases G.owner v with
        | eve =>
          exact tendsto_finset_sup'_real (outNeighbors G v) (outNeighbors_nonempty G v)
            fun u _ => hvStar_tendsto u
        | adam =>
          exact tendsto_finset_inf'_real (outNeighbors G v) (outNeighbors_nonempty G v)
            fun u _ => hvStar_tendsto u
        | rand =>
          exact tendsto_finset_sum_real Finset.univ fun u _ => (hvStar_tendsto u).const_mul _
    exact le_of_tendsto ht (Filter.Eventually.of_forall hstep_le)
  have hex_adam : ∀ (v : V), G.owner v = Owner.adam →
      ∃ u : V, G.edge v u ∧
        vStar u = (outNeighbors G v).inf' (outNeighbors_nonempty G v) vStar := by
    intro v _
    obtain ⟨u, hu, hmin⟩ := Finset.exists_mem_eq_inf' (outNeighbors_nonempty G v) vStar
    exact ⟨u, (mem_outNeighbors G v u).mp hu, hmin.symm⟩
  let γStar : PureMemorylessAdam G :=
    ⟨fun v hv => Classical.choose (hex_adam v hv),
     fun v hv => (Classical.choose_spec (hex_adam v hv)).1⟩
  have hγStar_eq : ∀ (v : V) (hv : G.owner v = Owner.adam),
      vStar (γStar.next v hv) = (outNeighbors G v).inf' (outNeighbors_nonempty G v) vStar :=
    fun v hv => (Classical.choose_spec (hex_adam v hv)).2
  have hγStar_ub : ∀ (σ : EveStrategy G) (v : V),
      winProb G σ γStar.toStrategy (reachObjective G T) v ≤ vStar v := by
    intro σ v
    have hle : ∀ (k : ℕ) (w : List V) (u : V),
        reachProbLeHist G σ γStar.toStrategy T k w u ≤ vStar u := by
      intro k
      induction k with
      | zero =>
        intro w u
        by_cases hu : u ∈ T
        · rw [reachProbLeHist_zero_of_mem G σ _ hu]
          have h1 : iter1 1 u = 1 := by simp [iter1, bellmanOp, hu]
          linarith [hvStar_ge_iter 1 u]
        · rw [reachProbLeHist_zero_of_notMem G σ _ hu]
          exact hvStar_nn u
      | succ k ih =>
        intro w u
        by_cases hu : u ∈ T
        · rw [reachProbLeHist_succ_of_mem G σ _ hu]
          have h1 : iter1 1 u = 1 := by simp [iter1, bellmanOp, hu]
          linarith [hvStar_ge_iter 1 u]
        · rw [reachProbLeHist_succ_of_notMem G σ _ hu k]
          refine (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (ih (w ++ [u]) z) ENNReal.toReal_nonneg).trans ?_
          refine le_trans ?_ (hvStar_fix u)
          unfold bellmanOp
          simp only [hu, ↓reduceIte, one_mul]
          cases ho : G.owner u with
          | eve =>
            have hsum1 : ∑ z : V, (σ.choose w u z).toReal = 1 :=
              Cslib.Probability.PMF.sum_toReal (σ.choose w u)
            calc ∑ z : V, (stepDist G σ γStar.toStrategy w u z).toReal * vStar z
                = ∑ z : V, (σ.choose w u z).toReal * vStar z := by
                  simp [stepDist_eve G _ _ w ho]
              _ ≤ ∑ z : V, (σ.choose w u z).toReal *
                    (outNeighbors G u).sup' (outNeighbors_nonempty G u) vStar := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  by_cases hz : σ.choose w u z = 0
                  · simp [hz]
                  · have hedge : G.edge u z := σ.valid w u ho z hz
                    exact mul_le_mul_of_nonneg_left
                      (Finset.le_sup' vStar ((mem_outNeighbors G u z).mpr hedge))
                      ENNReal.toReal_nonneg
              _ = (outNeighbors G u).sup' (outNeighbors_nonempty G u) vStar := by
                  rw [← Finset.sum_mul, hsum1, one_mul]
          | adam =>
            have hstep_adam : ∀ z : V, (stepDist G σ γStar.toStrategy w u z).toReal =
                if z = γStar.next u ho then 1 else 0 := by
              intro z
              rw [stepDist_adam G _ _ w ho, PureMemorylessAdam.toStrategy_choose γStar w ho,
                PMF.pure_apply]
              split_ifs <;> simp
            simp_rw [hstep_adam]
            simp [hγStar_eq u ho]
          | rand =>
            refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
            rw [stepDist_rand G _ _ w ho, randProb_eq]
    exact le_of_tendsto (tendsto_reachProbLeHist_nil G σ γStar.toStrategy T v)
      (Filter.Eventually.of_forall fun k => hle k [] v)
  let βseq : ℕ → ℝ≥0 := fun m => ⟨1 - 1 / ((m : ℝ) + 2), by
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith⟩
  have hβlt1 : ∀ m, βseq m < 1 := by
    intro m
    change (1 - 1 / ((m : ℝ) + 2)) < 1
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  let vβ : ℕ → V → ℝ := fun m =>
    (bellmanOp_contracting G T (hβlt1 m)).fixedPoint (bellmanOp G T (βseq m : ℝ))
  have hvβ_fix : ∀ m v, bellmanOp G T (βseq m : ℝ) (vβ m) v = vβ m v := fun m v =>
    congrFun ((bellmanOp_contracting G T (hβlt1 m)).fixedPoint_isFixedPt) v
  have hvβ_le1 : ∀ m v, vβ m v ≤ 1 := by
    intro m v
    have ht := (bellmanOp_contracting G T (hβlt1 m)).tendsto_iterate_fixedPoint (0 : V → ℝ)
    have htv : Tendsto (fun n => (bellmanOp G T (βseq m : ℝ))^[n] 0 v) atTop (𝓝 (vβ m v)) :=
      (continuous_apply v).continuousAt.tendsto.comp ht
    have hle : ∀ n u, (bellmanOp G T (βseq m : ℝ))^[n] 0 u ≤ 1 := by
      intro n
      induction n with
      | zero => intro u; exact zero_le_one
      | succ n ih =>
        intro u
        rw [Function.iterate_succ_apply']
        exact bellmanOp_le_one G T (βseq m).2 (le_of_lt (hβlt1 m)) ih u
    exact le_of_tendsto htv (Filter.Eventually.of_forall fun n => hle n v)
  have hvβ_ge_scale : ∀ m n v, (βseq m : ℝ) ^ n * iter1 n v ≤ vβ m v := by
    intro m n v
    have ht := (bellmanOp_contracting G T (hβlt1 m)).tendsto_iterate_fixedPoint (0 : V → ℝ)
    have htv : Tendsto (fun k => (bellmanOp G T (βseq m : ℝ))^[k] 0 v) atTop (𝓝 (vβ m v)) :=
      (continuous_apply v).continuousAt.tendsto.comp ht
    have hmono : ∀ k u, (bellmanOp G T (βseq m : ℝ))^[k] 0 u ≤
        (bellmanOp G T (βseq m : ℝ))^[k + 1] 0 u := by
      intro k
      induction k with
      | zero => intro u; exact bellmanOp_nonneg G T (βseq m).2 (fun _ => le_rfl) u
      | succ k ih =>
        intro u
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact bellmanOp_mono G T (βseq m).2 ih u
    have hmono' : Monotone (fun k => (bellmanOp G T (βseq m : ℝ))^[k] 0 v) :=
      monotone_nat_of_le_succ fun k => hmono k v
    have hle_lim : (bellmanOp G T (βseq m : ℝ))^[n] 0 v ≤ vβ m v :=
      ge_of_tendsto htv (Filter.eventually_atTop.mpr ⟨n, fun k hk => hmono' hk⟩)
    exact (bellmanOp_scale_le G T (βseq m).2 (le_of_lt (hβlt1 m)) n v).trans hle_lim
  have hex_eve : ∀ (m : ℕ) (v : V), G.owner v = Owner.eve →
      ∃ u : V, G.edge v u ∧
        vβ m u = (outNeighbors G v).sup' (outNeighbors_nonempty G v) (vβ m) := by
    intro m v _
    obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup' (outNeighbors_nonempty G v) (vβ m)
    exact ⟨u, (mem_outNeighbors G v u).mp hu, hmax.symm⟩
  let σseq : ℕ → PureMemorylessEve G := fun m =>
    ⟨fun v hv => Classical.choose (hex_eve m v hv),
     fun v hv => (Classical.choose_spec (hex_eve m v hv)).1⟩
  have hσseq_eq : ∀ (m : ℕ) (v : V) (hv : G.owner v = Owner.eve),
      vβ m ((σseq m).next v hv) =
        (outNeighbors G v).sup' (outNeighbors_nonempty G v) (vβ m) :=
    fun m v hv => (Classical.choose_spec (hex_eve m v hv)).2
  have hσseq_lb : ∀ (m : ℕ) (γ : AdamStrategy G) (v : V),
      vβ m v ≤ winProb G (σseq m).toStrategy γ (reachObjective G T) v := by
    intro m γ v
    have hge : ∀ (k : ℕ) (w : List V) (u : V),
        vβ m u ≤ discEval G (σseq m).toStrategy γ T (βseq m : ℝ) (vβ m) k w u := by
      intro k
      induction k with
      | zero =>
        intro w u
        unfold discEval
        by_cases hu : u ∈ T
        · simp only [hu, ↓reduceIte]
          have h1 := hvβ_fix m u
          simp only [bellmanOp, hu, ↓reduceIte] at h1
          linarith
        · simp only [hu, ↓reduceIte, le_refl]
      | succ k ih =>
        intro w u
        unfold discEval
        by_cases hu : u ∈ T
        · simp only [hu, ↓reduceIte]
          have h1 := hvβ_fix m u
          simp only [bellmanOp, hu, ↓reduceIte] at h1
          linarith
        · simp only [hu, ↓reduceIte]
          calc vβ m u = bellmanOp G T (βseq m : ℝ) (vβ m) u := (hvβ_fix m u).symm
            _ ≤ (βseq m : ℝ) * ∑ z : V,
                  (stepDist G (σseq m).toStrategy γ w u z).toReal * vβ m z := by
                unfold bellmanOp
                simp only [hu, ↓reduceIte]
                refine mul_le_mul_of_nonneg_left ?_ (βseq m).2
                cases ho : G.owner u with
                | eve =>
                  have hstep_eve : ∀ z : V, (stepDist G (σseq m).toStrategy γ w u z).toReal =
                      if z = (σseq m).next u ho then 1 else 0 := by
                    intro z
                    rw [stepDist_eve G _ _ w ho, PureMemorylessEve.toStrategy_choose (σseq m) w ho,
                      PMF.pure_apply]
                    split_ifs <;> simp
                  simp_rw [hstep_eve]
                  simp [hσseq_eq m u ho]
                | adam =>
                  have hsum1 : ∑ z : V, (γ.choose w u z).toReal = 1 :=
                    Cslib.Probability.PMF.sum_toReal (γ.choose w u)
                  calc (outNeighbors G u).inf' (outNeighbors_nonempty G u) (vβ m)
                      = ∑ z : V, (γ.choose w u z).toReal *
                          (outNeighbors G u).inf' (outNeighbors_nonempty G u) (vβ m) := by
                        rw [← Finset.sum_mul, hsum1, one_mul]
                    _ ≤ ∑ z : V, (γ.choose w u z).toReal * vβ m z := by
                        refine Finset.sum_le_sum fun z _ => ?_
                        by_cases hz : γ.choose w u z = 0
                        · simp [hz]
                        · have hedge : G.edge u z := γ.valid w u ho z hz
                          exact mul_le_mul_of_nonneg_left
                            (Finset.inf'_le (vβ m) ((mem_outNeighbors G u z).mpr hedge))
                            ENNReal.toReal_nonneg
                    _ = ∑ z : V, (stepDist G (σseq m).toStrategy γ w u z).toReal * vβ m z := by
                        simp [stepDist_adam G _ _ w ho]
                | rand =>
                  refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
                  rw [stepDist_rand G _ _ w ho, randProb_eq]
            _ ≤ (βseq m : ℝ) * ∑ z : V,
                  (stepDist G (σseq m).toStrategy γ w u z).toReal *
                    discEval G (σseq m).toStrategy γ T (βseq m : ℝ) (vβ m) k (w ++ [u]) z := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
                  mul_le_mul_of_nonneg_left (ih (w ++ [u]) z) ENNReal.toReal_nonneg) (βseq m).2
    have hbound : ∀ k : ℕ,
        vβ m v ≤ reachProbLeHist G (σseq m).toStrategy γ T k [] v + (βseq m : ℝ) ^ k := fun k => by
      have h1 := hge k [] v
      have h2 := discEval_le_zero_add_pow G (σseq m).toStrategy γ T (βseq m).2 (hvβ_le1 m) k [] v
      have h3 := discEval_zero_le_reachProbLeHist G (σseq m).toStrategy γ T (βseq m).2
        (le_of_lt (hβlt1 m)) k [] v
      exact h1.trans (h2.trans (add_le_add h3 le_rfl))
    have ht_pow : Tendsto (fun k : ℕ => (βseq m : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (βseq m).2 (hβlt1 m)
    have ht_rhs : Tendsto (fun k : ℕ =>
        reachProbLeHist G (σseq m).toStrategy γ T k [] v + (βseq m : ℝ) ^ k) atTop
        (𝓝 (winProb G (σseq m).toStrategy γ (reachObjective G T) v + 0)) :=
      (tendsto_reachProbLeHist_nil G (σseq m).toStrategy γ T v).add ht_pow
    rw [add_zero] at ht_rhs
    exact ge_of_tendsto ht_rhs (Filter.Eventually.of_forall hbound)
  have _ : Finite (PureMemorylessEve G) := finite_pureMemorylessEve G
  obtain ⟨σStar, hinf⟩ := Finite.exists_infinite_fiber σseq
  have hfreq : ∀ N : ℕ, ∃ m ≥ N, σseq m = σStar := by
    intro N
    by_contra h
    push Not at h
    have hsub : σseq ⁻¹' {σStar} ⊆ Set.Iio N := by
      intro m hm
      by_contra hge
      exact h m (not_lt.mp hge) (Set.mem_singleton_iff.mp hm)
    exact (Set.infinite_coe_iff.mp hinf) ((Set.finite_Iio N).subset hsub)
  have hσStar_lb : ∀ (γ : AdamStrategy G) (v : V),
      vStar v ≤ winProb G σStar.toStrategy γ (reachObjective G T) v := by
    intro γ v
    refine ciSup_le fun n => ?_
    have h1 : ∀ ε > 0, iter1 n v - ε ≤ winProb G σStar.toStrategy γ (reachObjective G T) v := by
      intro ε hε
      have ht_β : Tendsto (fun m : ℕ => (βseq m : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have hc :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine hc.congr fun m => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have hsub : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h0
        rw [sub_zero] at hsub
        exact hsub
      have ht_pow : Tendsto (fun m : ℕ => (βseq m : ℝ) ^ n * iter1 n v) atTop
          (𝓝 (1 ^ n * iter1 n v)) := (ht_β.pow n).mul_const _
      rw [one_pow, one_mul] at ht_pow
      rw [Metric.tendsto_atTop] at ht_pow
      obtain ⟨N, hN⟩ := ht_pow ε hε
      obtain ⟨m, hmN, hσm⟩ := hfreq N
      have hdist := hN m hmN
      rw [Real.dist_eq] at hdist
      have hclose : iter1 n v - ε < (βseq m : ℝ) ^ n * iter1 n v := by
        linarith [(abs_lt.mp hdist).1]
      have hlb : (βseq m : ℝ) ^ n * iter1 n v ≤
          winProb G σStar.toStrategy γ (reachObjective G T) v := by
        calc (βseq m : ℝ) ^ n * iter1 n v
            ≤ vβ m v := hvβ_ge_scale m n v
          _ ≤ winProb G (σseq m).toStrategy γ (reachObjective G T) v := hσseq_lb m γ v
          _ = winProb G σStar.toStrategy γ (reachObjective G T) v := by rw [hσm]
      linarith
    by_contra hlt
    push Not at hlt
    have hbad := h1 ((iter1 n v - winProb G σStar.toStrategy γ (reachObjective G T) v) / 2)
      (by linarith)
    linarith
  refine ⟨σStar, γStar, ?_, ?_⟩
  · intro v σ
    exact (hγStar_ub σ v).trans (hσStar_lb γStar.toStrategy v)
  · intro v γ
    exact (hγStar_ub σStar.toStrategy v).trans (hσStar_lb γ v)

/-- **Theorem 4 (`th:determinacy`, reachability case)** and **Corollary 5 (`corollary:pms`,
reachability case)** for finite-state stochastic reachability games (SRGs / SSGs). -/
theorem srg_determinacy {V : Type*} [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (T : Set V) :
    (∀ v : V, eveValue G (reachObjective G T) v + adamValue G (reachObjective G T) v = 1) ∧
    (∃ σ : PureMemorylessEve G, ∀ v : V, IsOptimalEve G (reachObjective G T) σ.toStrategy v) ∧
    (∃ γ : PureMemorylessAdam G, ∀ v : V, IsOptimalAdam G (reachObjective G T) γ.toStrategy v) ∧
    (∀ v : V, eveValue G (reachObjective G T) v =
      ⨆ σ : PureMemorylessEve G, ⨅ γ : PureMemorylessAdam G,
        reachProb (inducedMC G σ γ) T v) := by
  obtain ⟨σStar, γStar, hEve, hAdam⟩ := srg_pure_memoryless_determinacy G T
  obtain ⟨_, hsum, hopt, hpms⟩ := determinacy_of_saddle_point G
    (measurableSet_reachObjective G T) (reachObjective_subset_playSet G T) σStar γStar hEve hAdam
  refine ⟨hsum, ⟨σStar, fun v => (hopt v).1⟩, ⟨γStar, fun v => (hopt v).2⟩, fun v => ?_⟩
  rw [hpms v]
  congr 1; funext σ; congr 1; funext γ
  exact winProb_reachObjective_pureMemoryless G σ γ T v

end

end Papers.arxiv_2506_06223
