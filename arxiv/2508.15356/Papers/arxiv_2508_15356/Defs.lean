module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Process.MarkovChain
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multi-player Stochastic Graph Games

This module formalizes Section 2 (Preliminaries) of
Ali Asadi, Léonard Brice, Krishnendu Chatterjee, and K. S. Thejaswini,
"ε-Stationary Nash Equilibria in Multi-player Stochastic Graph Games" (`arXiv:2508.15356`).

## Main definitions

- `bitSizeNat`, `bitSizeRat`: binary bit-length encodings `bit(n)` and `bit(p / q)`.
- `StochasticGame`, `MarkovDecisionProcess`, `MarkovChainGame`: finite turn-based multi-player
  stochastic graph games with terminal rewards in `[0, 1]`, MDPs (one player), and MCs
  (zero players).
- `StochasticGame.Strategy`, `StochasticGame.StrategyProfile`, `StochasticGame.PureStrategy`:
  stationary strategies, strategy profiles, unilateral deviations, and pure stationary strategies.
- `IsStochastic`, `stepProb`, `reachAbsorbingProb`, `expectedReward`: finite Markov chain
  transition semantics and terminal reachability probabilities.
- `StochasticGame.inducedMarkovChain`, `playMeasure`, `StochasticGame.playPayoff`,
  `StochasticGame.expectedPayoffFrom`, `StochasticGame.expectedPayoff`: bridge to
  `Cslib.Probability.MarkovChain` and `TauCeti.Probability.markovChainLaw`, proving that
  `expectedPayoffFrom` equals the Bochner integral of `playPayoff` against the Ionescu–Tulcea
  path measure.
- `StochasticGame.IsNashEquilibrium`, `StochasticGame.IsEpsNashEquilibrium`,
  `StochasticGame.IsConstrainedNashEquilibrium`, `StochasticGame.IsEpsConstrainedNashEquilibrium`:
  exact and `ε`-approximate stationary Nash equilibria and constrained variants.
-/

public section

namespace Papers.arxiv_2508_15356

open scoped BigOperators ENNReal Topology
open Finset Filter MeasureTheory ProbabilityTheory

/-! ### Binary bit-size definitions (Section 2, lines 422–425) -/

/-- The binary bit-size of a natural number `n`, defined as `Nat.size n = ⌈log₂(n + 1)⌉`. -/
@[expose] def bitSizeNat (n : ℕ) : ℕ := Nat.size n

/-- Equivalence between `bitSizeNat n` and `⌈log₂(n + 1)⌉ = Nat.clog 2 (n + 1)`. -/
theorem bitSizeNat_eq_clog (n : ℕ) : bitSizeNat n = Nat.clog 2 (n + 1) := by
  unfold bitSizeNat
  rcases n with _ | n
  · simp
  · have hle : Nat.clog 2 (n + 1 + 1) ≤ Nat.size (n + 1) := by
      rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
      have hlt : n + 1 < 2 ^ (n + 1).size := Nat.lt_size_self (n + 1)
      omega
    have hge : Nat.size (n + 1) ≤ Nat.clog 2 (n + 1 + 1) := by
      rw [Nat.size_le]
      have hlt : n + 1 + 1 ≤ 2 ^ Nat.clog 2 (n + 1 + 1) :=
        Nat.le_pow_clog (by omega : 1 < 2) (n + 1 + 1)
      omega
    omega

/-- The binary bit-size of a reduced rational number `p / q`: `bit(|p|) + bit(q) + 1`. -/
@[expose] def bitSizeRat (q : ℚ) : ℕ :=
  bitSizeNat q.num.natAbs + bitSizeNat q.den + 1

/-! ### Stochastic matrices and terminal reachability -/

section StochasticMatrix

variable {V : Type*} [Fintype V]

/-- Predicate asserting that `P : V → V → ℝ` is a row-stochastic transition matrix on `V`. -/
structure IsStochastic (P : V → V → ℝ) : Prop where
  /-- All transition probabilities are nonnegative. -/
  nonneg : ∀ v w, 0 ≤ P v w
  /-- Each row sums to `1`. -/
  row_sum : ∀ v, ∑ w : V, P v w = 1

theorem IsStochastic.le_one {P : V → V → ℝ} (hP : IsStochastic P) (v w : V) :
    P v w ≤ 1 := by
  have hle : P v w ≤ ∑ u : V, P v u :=
    Finset.single_le_sum (fun u _ => hP.nonneg v u) (Finset.mem_univ w)
  linarith [hP.row_sum v]

theorem IsStochastic.eq_zero_of_absorbing {P : V → V → ℝ} (hP : IsStochastic P)
    {t w : V} (ht : P t t = 1) (hw : w ≠ t) : P t w = 0 := by
  classical
  have hsum : ∑ u ∈ Finset.univ.erase t, P t u = 0 := by
    have h := Finset.add_sum_erase Finset.univ (fun u => P t u) (Finset.mem_univ t)
    rw [hP.row_sum t, ht] at h
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hP.nonneg t u)).mp hsum w
    (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)

/-- The `k`-step transition probability `P^k(v, w)` of a transition matrix `P`. -/
@[expose] def stepProb [DecidableEq V] (P : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, v, w => if v = w then 1 else 0
  | k + 1, v, w => ∑ u : V, P v u * stepProb P k u w

@[simp]
theorem stepProb_zero [DecidableEq V] (P : V → V → ℝ) (v w : V) :
    stepProb P 0 v w = if v = w then 1 else 0 := rfl

theorem stepProb_succ [DecidableEq V] (P : V → V → ℝ) (k : ℕ) (v w : V) :
    stepProb P (k + 1) v w = ∑ u : V, P v u * stepProb P k u w := rfl

theorem stepProb_one [DecidableEq V] (P : V → V → ℝ) (v w : V) :
    stepProb P 1 v w = P v w := by
  simp [stepProb]

theorem stepProb_nonneg [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (k : ℕ) (v w : V) : 0 ≤ stepProb P k v w := by
  induction k generalizing v with
  | zero =>
    by_cases h : v = w <;> simp [stepProb, h]
  | succ k ih =>
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hP.nonneg v u) (ih u)

theorem stepProb_sum_eq_one [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (k : ℕ) (v : V) : ∑ w : V, stepProb P k v w = 1 := by
  induction k generalizing v with
  | zero => simp [stepProb]
  | succ k ih =>
    simp_rw [stepProb_succ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact hP.row_sum v

theorem stepProb_le_one [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (k : ℕ) (v w : V) : stepProb P k v w ≤ 1 := by
  have hle : stepProb P k v w ≤ ∑ u : V, stepProb P k v u :=
    Finset.single_le_sum (fun u _ => stepProb_nonneg hP k v u) (Finset.mem_univ w)
  linarith [stepProb_sum_eq_one hP k v]

/-- Chapman–Kolmogorov identity for `stepProb`. -/
theorem stepProb_add [DecidableEq V] (P : V → V → ℝ) (k m : ℕ) (v w : V) :
    stepProb P (k + m) v w = ∑ u : V, stepProb P k v u * stepProb P m u w := by
  induction k generalizing v with
  | zero => simp [stepProb]
  | succ k ih =>
    rw [Nat.succ_add, stepProb_succ]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [stepProb_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by ring

theorem stepProb_succ_right [DecidableEq V] (P : V → V → ℝ) (k : ℕ) (v w : V) :
    stepProb P (k + 1) v w = ∑ u : V, stepProb P k v u * P u w := by
  rw [stepProb_add]
  simp_rw [stepProb_one]

theorem stepProb_absorbing_self [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P) {t : V}
    (ht : P t t = 1) (k : ℕ) : stepProb P k t t = 1 := by
  induction k with
  | zero => simp [stepProb]
  | succ k ih =>
    rw [stepProb_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), ht, one_mul, ih]
    have hzero : ∑ u ∈ Finset.univ.erase t, P t u * stepProb P k u t = 0 :=
      Finset.sum_eq_zero fun u hu => by
        rw [hP.eq_zero_of_absorbing ht (Finset.mem_erase.mp hu).1, zero_mul]
    linarith

theorem stepProb_absorbing_ne [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P) {t w : V}
    (ht : P t t = 1) (hw : w ≠ t) (k : ℕ) : stepProb P k t w = 0 := by
  have hsum := stepProb_sum_eq_one hP k t
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), stepProb_absorbing_self hP ht k] at hsum
  have hzero : ∑ u ∈ Finset.univ.erase t, stepProb P k t u = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => stepProb_nonneg hP k t u)).mp hzero w
    (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)

/-- For an absorbing state `t`, `k ↦ stepProb P k v t` is monotone increasing. -/
theorem stepProb_absorbing_mono [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P) {t : V}
    (ht : P t t = 1) (v : V) : Monotone (fun k => stepProb P k v t) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [stepProb_succ_right]
  calc
    stepProb P k v t = stepProb P k v t * P t t := by rw [ht, mul_one]
    _ ≤ ∑ u : V, stepProb P k v u * P u t :=
      Finset.single_le_sum (fun u _ => mul_nonneg (stepProb_nonneg hP k v u) (hP.nonneg u t))
        (Finset.mem_univ t)

/-- Probability of eventually reaching an absorbing state `t` starting from `v`. -/
noncomputable def reachAbsorbingProb [DecidableEq V] (P : V → V → ℝ) (v t : V) : ℝ :=
  ⨆ k : ℕ, stepProb P k v t

theorem bddAbove_stepProb [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P) (v t : V) :
    BddAbove (Set.range fun k : ℕ => stepProb P k v t) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact stepProb_le_one hP k v t⟩

theorem stepProb_le_reachAbsorbingProb [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (k : ℕ) (v t : V) : stepProb P k v t ≤ reachAbsorbingProb P v t :=
  le_ciSup (bddAbove_stepProb hP v t) k

theorem reachAbsorbingProb_nonneg [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (v t : V) : 0 ≤ reachAbsorbingProb P v t :=
  (stepProb_nonneg hP 0 v t).trans (stepProb_le_reachAbsorbingProb hP 0 v t)

theorem reachAbsorbingProb_le_of_forall_le [DecidableEq V] {P : V → V → ℝ}
    {v t : V} {c : ℝ} (h : ∀ k : ℕ, stepProb P k v t ≤ c) :
    reachAbsorbingProb P v t ≤ c :=
  ciSup_le h

theorem reachAbsorbingProb_le_one [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (v t : V) : reachAbsorbingProb P v t ≤ 1 :=
  reachAbsorbingProb_le_of_forall_le fun k => stepProb_le_one hP k v t

theorem tendsto_stepProb_reachAbsorbingProb [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {t : V} (ht : P t t = 1) (v : V) :
    Tendsto (fun k => stepProb P k v t) atTop (𝓝 (reachAbsorbingProb P v t)) :=
  tendsto_atTop_ciSup (stepProb_absorbing_mono hP ht v) (bddAbove_stepProb hP v t)

theorem reachAbsorbingProb_self [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P) (t : V) :
    reachAbsorbingProb P t t = 1 := by
  refine le_antisymm (reachAbsorbingProb_le_one hP t t) ?_
  calc (1 : ℝ) = stepProb P 0 t t := by simp [stepProb]
    _ ≤ reachAbsorbingProb P t t := stepProb_le_reachAbsorbingProb hP 0 t t

theorem reachAbsorbingProb_of_absorbing_ne [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {t w : V} (ht : P t t = 1) (hw : w ≠ t) : reachAbsorbingProb P t w = 0 := by
  refine le_antisymm ?_ (reachAbsorbingProb_nonneg hP t w)
  exact ciSup_le fun k => le_of_eq (stepProb_absorbing_ne hP ht hw k)

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- First-step harmonic equation for reaching an absorbing state `t`. -/
theorem reachAbsorbingProb_eq_sum [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {t : V} (ht : P t t = 1) (v : V) :
    reachAbsorbingProb P v t = ∑ u : V, P v u * reachAbsorbingProb P u t := by
  have h1 : Tendsto (fun k => stepProb P (k + 1) v t) atTop (𝓝 (reachAbsorbingProb P v t)) :=
    (tendsto_stepProb_reachAbsorbingProb hP ht v).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => ∑ u : V, P v u * stepProb P k u t) atTop
      (𝓝 (∑ u : V, P v u * reachAbsorbingProb P u t)) :=
    tendsto_finset_sum_real Finset.univ fun u _ =>
      (tendsto_stepProb_reachAbsorbingProb hP ht u).const_mul (P v u)
  exact tendsto_nhds_unique h1 h2

/-- Sum of reachability probabilities over any set of absorbing states is at most `1`. -/
theorem sum_reachAbsorbingProb_le_one [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (v : V) :
    ∑ t ∈ T, reachAbsorbingProb P v t ≤ 1 := by
  have htend : Tendsto (fun k => ∑ t ∈ T, stepProb P k v t) atTop
      (𝓝 (∑ t ∈ T, reachAbsorbingProb P v t)) :=
    tendsto_finset_sum_real T fun t ht => tendsto_stepProb_reachAbsorbingProb hP (hT t ht) v
  refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
  calc ∑ t ∈ T, stepProb P k v t
      ≤ ∑ u : V, stepProb P k v u :=
        Finset.sum_le_univ_sum_of_nonneg fun u => stepProb_nonneg hP k v u
    _ = 1 := stepProb_sum_eq_one hP k v

/-- Expected terminal reward of a Markov chain with transition matrix `P`, terminal set `T`,
and terminal reward function `μ`, starting from vertex `v`. -/
noncomputable def expectedReward [DecidableEq V] (P : V → V → ℝ) (T : Finset V)
    (μ : V → ℝ) (v : V) : ℝ :=
  ∑ t ∈ T, reachAbsorbingProb P v t * μ t

theorem expectedReward_eq_sum_terminals [DecidableEq V] (P : V → V → ℝ) (T : Finset V)
    (μ : V → ℝ) (v : V) :
    expectedReward P T μ v = ∑ t ∈ T, reachAbsorbingProb P v t * μ t := by
  rfl

theorem expectedReward_empty [DecidableEq V] (P : V → V → ℝ) (μ : V → ℝ) (v : V) :
    expectedReward P ∅ μ v = 0 := by
  simp [expectedReward]

theorem expectedReward_eq_sum [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (μ : V → ℝ) (v : V) :
    expectedReward P T μ v = ∑ u : V, P v u * expectedReward P T μ u := by
  unfold expectedReward
  have hlhs : ∑ t ∈ T, reachAbsorbingProb P v t * μ t =
      ∑ t ∈ T, ∑ u : V, P v u * (reachAbsorbingProb P u t * μ t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [reachAbsorbingProb_eq_sum hP (hT t ht) v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]

theorem expectedReward_terminal [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (μ : V → ℝ) {t : V} (ht : t ∈ T) :
    expectedReward P T μ t = μ t := by
  unfold expectedReward
  rw [← Finset.add_sum_erase _ _ ht, reachAbsorbingProb_self hP t, one_mul]
  have hzero : ∑ u ∈ T.erase t, reachAbsorbingProb P t u * μ u = 0 :=
    Finset.sum_eq_zero fun u hu => by
      rw [reachAbsorbingProb_of_absorbing_ne hP (hT t ht) (Finset.mem_erase.mp hu).1, zero_mul]
  linarith

theorem expectedReward_nonneg [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (T : Finset V) {μ : V → ℝ} (hμ : ∀ t ∈ T, 0 ≤ μ t) (v : V) :
    0 ≤ expectedReward P T μ v :=
  Finset.sum_nonneg fun t ht => mul_nonneg (reachAbsorbingProb_nonneg hP v t) (hμ t ht)

theorem expectedReward_le_one [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) {μ : V → ℝ}
    (hμ : ∀ t ∈ T, μ t ≤ 1) (v : V) :
    expectedReward P T μ v ≤ 1 := by
  calc expectedReward P T μ v
      ≤ ∑ t ∈ T, reachAbsorbingProb P v t * 1 :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hμ t ht) (reachAbsorbingProb_nonneg hP v t)
    _ = ∑ t ∈ T, reachAbsorbingProb P v t := by simp
    _ ≤ 1 := sum_reachAbsorbingProb_le_one hP hT v

theorem tendsto_stepReward_expectedReward [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    {T : Finset V} (hT : ∀ t ∈ T, P t t = 1) (μ : V → ℝ) (v : V) :
    Tendsto (fun k => ∑ t ∈ T, stepProb P k v t * μ t) atTop (𝓝 (expectedReward P T μ v)) :=
  tendsto_finset_sum_real T fun t ht =>
    (tendsto_stepProb_reachAbsorbingProb hP (hT t ht) v).mul_const (μ t)

/-! ### Bridge to `Cslib.Probability.MarkovChain` and `TauCeti.Probability.markovChainLaw` -/

/-- The `PMF` row distribution induced by a stochastic matrix `P` at vertex `v`. -/
noncomputable def rowPMF {P : V → V → ℝ} (hP : IsStochastic P) (v : V) : PMF V :=
  PMF.ofFintype (fun w => ENNReal.ofReal (P v w)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hP.nonneg v w), hP.row_sum v,
      ENNReal.ofReal_one]

/-- The `Cslib.Probability.MarkovChain` induced by a stochastic matrix `P`. -/
noncomputable def toCslibMarkovChain {P : V → V → ℝ} (hP : IsStochastic P) :
    Cslib.Probability.MarkovChain V :=
  ⟨rowPMF hP⟩

theorem toCslibMarkovChain_pow_apply [DecidableEq V] {P : V → V → ℝ} (hP : IsStochastic P)
    (k : ℕ) (v w : V) :
    ((toCslibMarkovChain hP ^ k) v w) = ENNReal.ofReal (stepProb P k v w) := by
  induction k generalizing v with
  | zero =>
    by_cases h : v = w
    · subst h; simp [toCslibMarkovChain, stepProb]
    · simp [toCslibMarkovChain, stepProb, h, Ne.symm h]
  | succ k ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply', PMF.bind_apply, tsum_fintype]
    simp_rw [ih]
    rw [stepProb_succ, ENNReal.ofReal_sum_of_nonneg
      (fun u _ => mul_nonneg (hP.nonneg v u) (stepProb_nonneg hP k u w))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [toCslibMarkovChain, rowPMF, PMF.ofFintype_apply]
    exact (ENNReal.ofReal_mul (hP.nonneg v u)).symm

/-- The Markov kernel on discrete measurable space `V` induced by a stochastic matrix `P`. -/
noncomputable def toMarkovKernel [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : V → V → ℝ} (hP : IsStochastic P) : Kernel V V :=
  Kernel.ofFunOfCountable (fun v => (rowPMF hP v).toMeasure)

private instance toMarkovKernel_isMarkov [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : V → V → ℝ} (hP : IsStochastic P) : IsMarkovKernel (toMarkovKernel hP) where
  isProbabilityMeasure v := by
    change IsProbabilityMeasure ((rowPMF hP v).toMeasure)
    infer_instance

/-- The canonical Ionescu–Tulcea path measure `ℙ_v` on plays `ℕ → V` starting from `v`,
built via `TauCeti.Probability.markovChainLaw`. -/
noncomputable def playMeasure [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : V → V → ℝ} (hP : IsStochastic P) (v : V) : Measure (ℕ → V) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac v) (toMarkovKernel hP)

private theorem toMarkovKernel_pow_apply_singleton [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {P : V → V → ℝ} (hP : IsStochastic P) (k : ℕ) (v w : V) :
    ((toMarkovKernel hP ^ k) v) {w} = ENNReal.ofReal (stepProb P k v w) := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero]
    change Kernel.id v {w} = _
    rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton w)]
    by_cases h : v = w
    · subst h; simp [stepProb]
    · simp [stepProb, h]
  | succ k ih =>
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ (measurableSet_singleton w)]
    simp_rw [ih]
    change ∫⁻ u, ENNReal.ofReal (stepProb P k u w) ∂((rowPMF hP v).toMeasure) = _
    rw [PMF.lintegral_toMeasure _ (measurable_of_countable _), tsum_fintype]
    rw [stepProb_succ, ENNReal.ofReal_sum_of_nonneg
      (fun u _ => mul_nonneg (hP.nonneg v u) (stepProb_nonneg hP k u w))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [rowPMF, PMF.ofFintype_apply]
    exact (ENNReal.ofReal_mul (hP.nonneg v u)).symm

/-- Time-`k` marginal of `playMeasure hP v` at `w` equals `ENNReal.ofReal (stepProb P k v w)`. -/
theorem playMeasure_eval_eq [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : V → V → ℝ} (hP : IsStochastic P) (v w : V) (k : ℕ) :
    playMeasure hP v {ω | ω k = w} = ENNReal.ofReal (stepProb P k v w) := by
  unfold playMeasure
  rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  exact toMarkovKernel_pow_apply_singleton hP k v w

/-- Almost surely under `playMeasure hP v`, once a play visits an absorbing state `t`, it remains
at `t` at all subsequent steps. -/
theorem playMeasure_absorbing_stay [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : V → V → ℝ} (hP : IsStochastic P) {t : V} (ht : P t t = 1) (v : V) (k : ℕ) :
    playMeasure hP v {ω | ω k = t ∧ ω (k + 1) ≠ t} = 0 := by
  classical
  have hsub : {ω : ℕ → V | ω k = t ∧ ω (k + 1) ≠ t} ⊆
      ⋃ w ∈ (Finset.univ.erase t : Set V), {ω : ℕ → V | ω k = t ∧ ω (k + 1) = w} := by
    intro ω hω
    exact Set.mem_iUnion₂.mpr ⟨ω (k + 1), Finset.mem_erase.mpr ⟨hω.2, Finset.mem_univ _⟩, hω.1, rfl⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
  intro w hw
  have hne : w ≠ t := (Finset.mem_erase.mp hw).1
  have heq : {ω : ℕ → V | ω k = t ∧ ω (k + 1) = w} =
      (fun ω : ℕ → V => (ω k, ω (k + 1))) ⁻¹' ({t} ×ˢ {w}) := by
    ext ω; simp
  rw [heq, ← Measure.map_apply (Measurable.prodMk (measurable_pi_apply k)
      (measurable_pi_apply (k + 1))) ((measurableSet_singleton t).prod (measurableSet_singleton w))]
  unfold playMeasure
  rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
    Measure.compProd_apply_prod (measurableSet_singleton t) (measurableSet_singleton w)]
  have hzero : (toMarkovKernel hP t) {w} = 0 := by
    change (rowPMF hP t).toMeasure {w} = 0
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)]
    simp [rowPMF, hP.eq_zero_of_absorbing ht hne]
  refine le_antisymm ?_ bot_le
  calc
    ∫⁻ a in {t}, (toMarkovKernel hP a) {w}
        ∂Measure.map (fun x => x k) (TauCeti.Probability.markovChainLaw (Measure.dirac v)
          (toMarkovKernel hP))
      ≤ ∫⁻ _ in {t}, (0 : ℝ≥0∞)
          ∂Measure.map (fun x => x k) (TauCeti.Probability.markovChainLaw (Measure.dirac v)
            (toMarkovKernel hP)) :=
        setLIntegral_mono' (measurableSet_singleton t) fun a ha => by
          rw [Set.mem_singleton_iff.mp ha, hzero]
    _ = 0 := by simp

/-- For an absorbing state `t`, the path-law probability of eventually reaching `t` equals
`ENNReal.ofReal (reachAbsorbingProb P v t)`. -/
theorem playMeasure_reach_absorbing [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : V → V → ℝ} (hP : IsStochastic P) {t : V} (ht : P t t = 1) (v : V) :
    playMeasure hP v {ω | ∃ k, ω k = t} = ENNReal.ofReal (reachAbsorbingProb P v t) := by
  let A : ℕ → Set (ℕ → V) := fun k => {ω | ∃ j ≤ k, ω j = t}
  have hmono : Monotone A := fun i j hij ω ⟨r, hr, hrt⟩ => ⟨r, hr.trans hij, hrt⟩
  have hunion : {ω : ℕ → V | ∃ k, ω k = t} = ⋃ k, A k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩
  rw [hunion, hmono.measure_iUnion]
  have hAk : ∀ k, playMeasure hP v (A k) = ENNReal.ofReal (stepProb P k v t) := by
    intro k
    have hdiff : playMeasure hP v (A k \ {ω | ω k = t}) = 0 := by
      have hsub : A k \ {ω | ω k = t} ⊆
          ⋃ j ∈ (Finset.range k : Set ℕ), {ω : ℕ → V | ω j = t ∧ ω (j + 1) ≠ t} := by
        intro ω ⟨⟨r, hr, hrt⟩, hnotk⟩
        have hlt : r < k := lt_of_le_of_ne hr (fun h => hnotk (h ▸ hrt))
        have hex : ∃ m, m < k ∧ ω m = t ∧ ω (m + 1) ≠ t := by
          by_contra hall
          push Not at hall
          have hind : ∀ d, r + d ≤ k → ω (r + d) = t := by
            intro d hd
            induction d with
            | zero => simpa using hrt
            | succ d ih =>
              have hprev : ω (r + d) = t := ih (by omega)
              exact hall (r + d) (by omega) hprev
          exact hnotk (by simpa [Nat.add_sub_cancel' hr] using hind (k - r) (by omega))
        obtain ⟨m, hm, hm1, hm2⟩ := hex
        exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, hm1, hm2⟩
      refine measure_mono_null hsub ?_
      rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro j _
      exact playMeasure_absorbing_stay hP ht v j
    have hsub2 : {ω : ℕ → V | ω k = t} ⊆ A k := fun ω hω => ⟨k, le_rfl, hω⟩
    have hmeas_k : MeasurableSet {ω : ℕ → V | ω k = t} :=
      show MeasurableSet ((fun ω : ℕ → V => ω k) ⁻¹' {t}) from
        (measurable_pi_apply k) (measurableSet_singleton t)
    have hmeas_Ak : MeasurableSet (A k) := by
      have hAk_eq : A k = ⋃ j ∈ Finset.range (k + 1), {ω : ℕ → V | ω j = t} := by
        ext ω; simp [A]
      rw [hAk_eq]
      exact Finset.measurableSet_biUnion (Finset.range (k + 1)) fun j _ =>
        show MeasurableSet ((fun ω : ℕ → V => ω j) ⁻¹' {t}) from
          (measurable_pi_apply j) (measurableSet_singleton t)
    have hsplit : playMeasure hP v (A k) =
        playMeasure hP v {ω | ω k = t} + playMeasure hP v (A k \ {ω | ω k = t}) := by
      rw [← measure_union disjoint_sdiff_self_right (hmeas_Ak.diff hmeas_k),
        Set.union_sdiff_cancel hsub2]
    rw [hsplit, hdiff, add_zero, playMeasure_eval_eq hP v t k]
  simp_rw [hAk]
  have ht1 : Tendsto (fun k => ENNReal.ofReal (stepProb P k v t)) atTop
      (𝓝 (⨆ k, ENNReal.ofReal (stepProb P k v t))) :=
    tendsto_atTop_iSup fun i j hij =>
      ENNReal.ofReal_le_ofReal (stepProb_absorbing_mono hP ht v hij)
  have ht2 : Tendsto (fun k => ENNReal.ofReal (stepProb P k v t)) atTop
      (𝓝 (ENNReal.ofReal (reachAbsorbingProb P v t))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_stepProb_reachAbsorbingProb hP ht v)
  exact tendsto_nhds_unique ht1 ht2

end StochasticMatrix

/-! ### Turn-based multi-player stochastic graph games (Section 2, lines 439–503) -/

/-- A finite turn-based multi-player stochastic graph game with terminal payoffs in `[0, 1]`
(Definition 1, `main.tex:439–457`). -/
structure StochasticGame (V Pl : Type*) [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] where
  /-- Outgoing neighbors `E(v)` of each vertex `v`. -/
  edges : V → Finset V
  /-- Partition of vertices into player-controlled vertices (`some i`) and stochastic vertices
  (`none`). -/
  owner : V → Option Pl
  /-- Transition probability function on stochastic vertices. -/
  prob : V → V → ℝ
  /-- All stochastic transition probabilities are nonnegative. -/
  prob_nonneg : ∀ v w, 0 ≤ prob v w
  /-- Stochastic probabilities are supported on outgoing edges. -/
  prob_eq_zero_of_not_mem : ∀ v w, w ∉ edges v → prob v w = 0
  /-- At each non-terminal stochastic vertex, `prob v` is a probability distribution over `E(v)`. -/
  prob_sum_eq_one : ∀ v, owner v = none → (edges v).Nonempty → ∑ w ∈ edges v, prob v w = 1
  /-- Terminal payoff function `μ : V → Pl → [0, 1]` (zero on non-terminal vertices). -/
  payoff : V → Pl → ℝ
  /-- Payoffs are nonnegative. -/
  payoff_nonneg : ∀ v i, 0 ≤ payoff v i
  /-- Payoffs are at most `1`. -/
  payoff_le_one : ∀ v i, payoff v i ≤ 1
  /-- Payoffs vanish on non-terminal vertices. -/
  payoff_eq_zero_of_nonterminal : ∀ v i, (edges v).Nonempty → payoff v i = 0
  /-- Initial vertex `v₀ ∈ V`. -/
  init : V

/-- A Markov decision process is a stochastic game with one player (`main.tex:461–464`). -/
abbrev MarkovDecisionProcess (V : Type*) [Fintype V] [DecidableEq V] :=
  StochasticGame V Unit

/-- A Markov chain is a stochastic game with zero players (`main.tex:461–464`). -/
abbrev MarkovChainGame (V : Type*) [Fintype V] [DecidableEq V] :=
  StochasticGame V Empty

namespace StochasticGame

variable {V Pl : Type*} [Fintype V] [DecidableEq V] [Fintype Pl] [DecidableEq Pl]

/-- A vertex is terminal if it has no outgoing edges. -/
@[expose] def isTerminal (G : StochasticGame V Pl) (v : V) : Prop :=
  G.edges v = ∅

theorem isTerminal_iff (G : StochasticGame V Pl) (v : V) :
    G.isTerminal v ↔ G.edges v = ∅ := Iff.rfl

instance (G : StochasticGame V Pl) : DecidablePred G.isTerminal :=
  fun v => inferInstanceAs (Decidable (G.edges v = ∅))

/-- The finite set of terminal vertices `T` of `G`. -/
def terminals (G : StochasticGame V Pl) : Finset V :=
  Finset.univ.filter fun v => G.edges v = ∅

theorem mem_terminals (G : StochasticGame V Pl) (v : V) :
    v ∈ G.terminals ↔ G.isTerminal v := by
  simp [terminals, isTerminal]

/-- Total number of directed edges `m = |E|` in the underlying graph of `G`. -/
def edgeCount (G : StochasticGame V Pl) : ℕ :=
  ∑ v : V, (G.edges v).card

/-- A stationary strategy for player `i` assigns to each non-terminal vertex `v ∈ V_i` a
probability distribution over `E(v)`. -/
@[ext] structure Strategy (G : StochasticGame V Pl) (i : Pl) where
  /-- Probability assigned by player `i` at vertex `v` to moving to vertex `w`. -/
  dist : V → V → ℝ
  /-- Strategy probabilities are nonnegative. -/
  nonneg : ∀ v w, 0 ≤ dist v w
  /-- Strategy probabilities are supported on outgoing edges. -/
  support_subset : ∀ v w, w ∉ G.edges v → dist v w = 0
  /-- At every non-terminal vertex controlled by player `i`, probabilities sum to `1`. -/
  sum_eq_one : ∀ v, G.owner v = some i → (G.edges v).Nonempty → ∑ w ∈ G.edges v, dist v w = 1

/-- A pure (deterministic) stationary strategy for player `i`. -/
@[ext] structure PureStrategy (G : StochasticGame V Pl) (i : Pl) where
  /-- Chosen successor vertex at each vertex. -/
  choice : V → V
  /-- At every non-terminal vertex controlled by `i`, the chosen successor is an outgoing edge. -/
  choice_mem : ∀ v, G.owner v = some i → (G.edges v).Nonempty → choice v ∈ G.edges v

/-- Coercion of a pure stationary strategy to a (randomized) stationary strategy. -/
def PureStrategy.toStrategy {G : StochasticGame V Pl} {i : Pl} (π : G.PureStrategy i) :
    G.Strategy i where
  dist v w := if G.owner v = some i ∧ (G.edges v).Nonempty ∧ w = π.choice v then 1 else 0
  nonneg v w := by split_ifs <;> norm_num
  support_subset v w hw := by
    split_ifs with h
    · rcases h with ⟨ho, hne, rfl⟩
      exact absurd (π.choice_mem v ho hne) hw
    · rfl
  sum_eq_one v ho hne := by
    have hmem : π.choice v ∈ G.edges v := π.choice_mem v ho hne
    rw [← Finset.add_sum_erase _ _ hmem]
    have h1 : (if G.owner v = some i ∧ (G.edges v).Nonempty ∧ π.choice v = π.choice v
        then (1 : ℝ) else 0) = 1 := by simp [ho, hne]
    have h2 : ∑ w ∈ (G.edges v).erase (π.choice v),
        (if G.owner v = some i ∧ (G.edges v).Nonempty ∧ w = π.choice v then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        simp [(Finset.mem_erase.mp hw).1]
    linarith

theorem PureStrategy.toStrategy_dist {G : StochasticGame V Pl} {i : Pl} (π : G.PureStrategy i)
    (v w : V) :
    π.toStrategy.dist v w =
      if G.owner v = some i ∧ (G.edges v).Nonempty ∧ w = π.choice v then 1 else 0 := by
  rfl

/-- Predicate asserting that a stationary strategy is pure (deterministic). -/
def Strategy.IsPure {G : StochasticGame V Pl} {i : Pl} (σ : G.Strategy i) : Prop :=
  ∀ v, G.owner v = some i → (G.edges v).Nonempty → ∃ w ∈ G.edges v, σ.dist v w = 1

theorem PureStrategy.toStrategy_isPure {G : StochasticGame V Pl} {i : Pl} (π : G.PureStrategy i) :
    π.toStrategy.IsPure := by
  intro v ho hne
  refine ⟨π.choice v, π.choice_mem v ho hne, ?_⟩
  simp [PureStrategy.toStrategy, ho, hne]

/-- Every player has at least one pure stationary strategy. -/
noncomputable def defaultPureStrategy (G : StochasticGame V Pl) [Nonempty V] (i : Pl) :
    G.PureStrategy i where
  choice v :=
    if h : (G.edges v).Nonempty then h.choose else Classical.arbitrary V
  choice_mem v _ hne := by
    simp only [dite_eq_left, hne]
    exact hne.choose_spec

/-- A stationary strategy profile assigns a stationary strategy to each player. -/
abbrev StrategyProfile (G : StochasticGame V Pl) := ∀ i : Pl, G.Strategy i

/-- Unilateral deviation `(σ_{-i}, σ'_i)` replacing player `i`'s strategy with `σ'`. -/
def StrategyProfile.update {G : StochasticGame V Pl} (σ : G.StrategyProfile)
    (i : Pl) (σ' : G.Strategy i) : G.StrategyProfile :=
  Function.update σ i σ'

@[simp]
theorem StrategyProfile.update_self {G : StochasticGame V Pl} (σ : G.StrategyProfile)
    (i : Pl) (σ' : G.Strategy i) : (σ.update i σ') i = σ' :=
  Function.update_self i σ' σ

theorem StrategyProfile.update_of_ne {G : StochasticGame V Pl} (σ : G.StrategyProfile)
    {i j : Pl} (h : j ≠ i) (σ' : G.Strategy i) : (σ.update i σ') j = σ j :=
  Function.update_of_ne h σ' σ

/-- The absorbing transition matrix `P_σ` induced by a strategy profile `σ`. Terminal vertices
are made absorbing (`P_σ(t, t) = 1`). -/
def transitionMatrix (G : StochasticGame V Pl) (σ : G.StrategyProfile) (v w : V) : ℝ :=
  if G.edges v = ∅ then
    if w = v then 1 else 0
  else
    match G.owner v with
    | none => G.prob v w
    | some i => (σ i).dist v w

theorem transitionMatrix_terminal (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    {t : V} (ht : G.isTerminal t) (w : V) :
    G.transitionMatrix σ t w = if w = t then 1 else 0 := by
  simp [transitionMatrix, isTerminal] at ht ⊢
  simp [ht]

theorem transitionMatrix_terminal_self (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    {t : V} (ht : G.isTerminal t) :
    G.transitionMatrix σ t t = 1 := by
  rw [transitionMatrix_terminal G σ ht t]
  simp

theorem transitionMatrix_stochastic (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    {v : V} (hne : (G.edges v).Nonempty) (ho : G.owner v = none) (w : V) :
    G.transitionMatrix σ v w = G.prob v w := by
  have hne' : G.edges v ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  simp [transitionMatrix, hne', ho]

theorem transitionMatrix_player (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    {v : V} (hne : (G.edges v).Nonempty) {i : Pl} (ho : G.owner v = some i) (w : V) :
    G.transitionMatrix σ v w = (σ i).dist v w := by
  have hne' : G.edges v ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  simp [transitionMatrix, hne', ho]

theorem transitionMatrix_isStochastic (G : StochasticGame V Pl) (σ : G.StrategyProfile) :
    IsStochastic (G.transitionMatrix σ) where
  nonneg v w := by
    unfold transitionMatrix
    split_ifs
    · norm_num
    · norm_num
    · cases h : G.owner v with
      | none => exact G.prob_nonneg v w
      | some i => exact (σ i).nonneg v w
  row_sum v := by
    by_cases ht : G.edges v = ∅
    · simp [transitionMatrix, ht]
    · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      cases ho : G.owner v with
      | none =>
        have hsum : ∑ w : V, G.transitionMatrix σ v w = ∑ w ∈ G.edges v, G.prob v w := by
          rw [← Finset.sum_subset (Finset.subset_univ (G.edges v))]
          · exact Finset.sum_congr rfl fun w _ => G.transitionMatrix_stochastic σ hne ho w
          · intro w _ hw
            rw [G.transitionMatrix_stochastic σ hne ho w, G.prob_eq_zero_of_not_mem v w hw]
        rw [hsum, G.prob_sum_eq_one v ho hne]
      | some i =>
        have hsum : ∑ w : V, G.transitionMatrix σ v w = ∑ w ∈ G.edges v, (σ i).dist v w := by
          rw [← Finset.sum_subset (Finset.subset_univ (G.edges v))]
          · exact Finset.sum_congr rfl fun w _ => G.transitionMatrix_player σ hne ho w
          · intro w _ hw
            rw [G.transitionMatrix_player σ hne ho w, (σ i).support_subset v w hw]
        rw [hsum, (σ i).sum_eq_one v ho hne]

theorem transitionMatrix_eq_zero_of_not_mem (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    {v w : V} (hne : (G.edges v).Nonempty) (hw : w ∉ G.edges v) :
    G.transitionMatrix σ v w = 0 := by
  cases ho : G.owner v with
  | none => rw [G.transitionMatrix_stochastic σ hne ho w, G.prob_eq_zero_of_not_mem v w hw]
  | some i => rw [G.transitionMatrix_player σ hne ho w, (σ i).support_subset v w hw]

/-- The `Cslib.Probability.MarkovChain` induced by strategy profile `σ`. -/
noncomputable def inducedMarkovChain (G : StochasticGame V Pl) (σ : G.StrategyProfile) :
    Cslib.Probability.MarkovChain V :=
  toCslibMarkovChain (G.transitionMatrix_isStochastic σ)

/-- Expected payoff `𝔼_v(σ)[μ_i]` of player `i` under profile `σ` starting from vertex `v`. -/
noncomputable def expectedPayoffFrom (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) (v : V) : ℝ :=
  expectedReward (G.transitionMatrix σ) G.terminals (fun t => G.payoff t i) v

theorem expectedPayoffFrom_eq_expectedReward (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) (v : V) :
    G.expectedPayoffFrom σ i v =
      expectedReward (G.transitionMatrix σ) G.terminals (fun t => G.payoff t i) v := by
  rfl

/-- Expected payoff `𝔼(σ)[μ_i]` of player `i` under profile `σ` from the initial vertex `v₀`. -/
noncomputable def expectedPayoff (G : StochasticGame V Pl) (σ : G.StrategyProfile) (i : Pl) : ℝ :=
  G.expectedPayoffFrom σ i G.init

theorem expectedPayoff_eq_init (G : StochasticGame V Pl) (σ : G.StrategyProfile) (i : Pl) :
    G.expectedPayoff σ i = G.expectedPayoffFrom σ i G.init := by
  rfl

theorem expectedPayoffFrom_nonneg (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) (v : V) : 0 ≤ G.expectedPayoffFrom σ i v :=
  expectedReward_nonneg (G.transitionMatrix_isStochastic σ) G.terminals
    (fun t _ => G.payoff_nonneg t i) v

theorem expectedPayoffFrom_le_one (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) (v : V) : G.expectedPayoffFrom σ i v ≤ 1 :=
  expectedReward_le_one (G.transitionMatrix_isStochastic σ)
    (fun t ht => G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht))
    (fun t _ => G.payoff_le_one t i) v

theorem expectedPayoffFrom_terminal (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) {t : V} (ht : G.isTerminal t) :
    G.expectedPayoffFrom σ i t = G.payoff t i :=
  expectedReward_terminal (G.transitionMatrix_isStochastic σ)
    (fun u hu => G.transitionMatrix_terminal_self σ ((G.mem_terminals u).mp hu))
    (fun u => G.payoff u i) ((G.mem_terminals t).mpr ht)

theorem expectedPayoffFrom_eq_sum (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) (v : V) :
    G.expectedPayoffFrom σ i v =
      ∑ u : V, G.transitionMatrix σ v u * G.expectedPayoffFrom σ i u :=
  expectedReward_eq_sum (G.transitionMatrix_isStochastic σ)
    (fun u hu => G.transitionMatrix_terminal_self σ ((G.mem_terminals u).mp hu))
    (fun u => G.payoff u i) v

theorem expectedPayoffFrom_nonterminal_eq_sum (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) {v : V} (hne : (G.edges v).Nonempty) :
    G.expectedPayoffFrom σ i v =
      ∑ u ∈ G.edges v, G.transitionMatrix σ v u * G.expectedPayoffFrom σ i u := by
  rw [G.expectedPayoffFrom_eq_sum σ i v, ← Finset.sum_subset (Finset.subset_univ (G.edges v))]
  intro u _ hu
  rw [G.transitionMatrix_eq_zero_of_not_mem σ hne hu, zero_mul]

/-- The payoff random variable `μ_i : (ℕ → V) → ℝ` on plays: if a play reaches a terminal vertex,
it yields the payoff at the first terminal vertex reached; otherwise it yields `0`
(`main.tex:473`). -/
noncomputable def playPayoff (G : StochasticGame V Pl) (i : Pl) (ω : ℕ → V) : ℝ :=
  @dite _ (∃ k, G.isTerminal (ω k)) (Classical.propDecidable _)
    (fun h => G.payoff (ω (Nat.find h)) i) (fun _ => 0)

/-- The canonical Ionescu–Tulcea path probability measure `ℙ_σ` starting at `v`. -/
noncomputable def playLaw [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticGame V Pl) (σ : G.StrategyProfile) (v : V) : Measure (ℕ → V) :=
  playMeasure (G.transitionMatrix_isStochastic σ) v

/-- Measure-theoretic faithfulness bridge: `expectedPayoffFrom G σ i v` is literally the Bochner
integral `∫ ω, G.playPayoff i ω ∂(G.playLaw σ v)` against the Ionescu–Tulcea path law. -/
theorem integral_playPayoff_eq_expectedPayoffFrom [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticGame V Pl) (σ : G.StrategyProfile) (i : Pl) (v : V) :
    ∫ ω, G.playPayoff i ω ∂(G.playLaw σ v) = G.expectedPayoffFrom σ i v := by
  classical
  let hP := G.transitionMatrix_isStochastic σ
  let μLaw := G.playLaw σ v
  let A : V → Set (ℕ → V) := fun t => {ω | ∃ k, ω k = t}
  let B : Set (ℕ → V) := ⋃ t ∈ (G.terminals : Set V), ⋃ k, {ω | ω k = t ∧ ω (k + 1) ≠ t}
  have hB_null : μLaw B = 0 := by
    rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
    intro t ht
    rw [measure_iUnion_null_iff]
    intro k
    exact playMeasure_absorbing_stay hP
      (G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht)) v k
  have hA_meas : ∀ t : V, MeasurableSet (A t) := fun t => by
    have hA_eq : A t = ⋃ k, (fun ω : ℕ → V => ω k) ⁻¹' {t} := by
      ext ω; simp [A]
    rw [hA_eq]
    exact MeasurableSet.iUnion fun k => (measurable_pi_apply k) (measurableSet_singleton t)
  have hae : G.playPayoff i =ᵐ[μLaw]
      fun ω => ∑ t ∈ G.terminals, (A t).indicator (fun _ => G.payoff t i) ω := by
    have hcompl : Bᶜ ∈ ae μLaw := mem_ae_iff.mpr (by simpa using hB_null)
    filter_upwards [hcompl] with ω hω
    have hstay : ∀ t ∈ G.terminals, ∀ k, ω k = t → ∀ m, k ≤ m → ω m = t := by
      intro t ht k hkt m hkm
      induction m, hkm using Nat.le_induction with
      | base => exact hkt
      | succ m _ ih =>
        by_contra hne
        exact hω (Set.mem_iUnion₂.mpr ⟨t, ht, Set.mem_iUnion.mpr ⟨m, ih, hne⟩⟩)
    by_cases hex : ∃ k, G.isTerminal (ω k)
    · let k₀ := Nat.find hex
      have hk₀ : G.isTerminal (ω k₀) := Nat.find_spec hex
      let t₀ := ω k₀
      have ht₀ : t₀ ∈ G.terminals := (G.mem_terminals t₀).mpr hk₀
      have huniq : ∀ t ∈ G.terminals, ω ∈ A t ↔ t = t₀ := by
        intro t ht
        constructor
        · rintro ⟨j, hjt⟩
          have hm1 : ω (max j k₀) = t := hstay t ht j hjt _ (le_max_left j k₀)
          have hm2 : ω (max j k₀) = t₀ := hstay t₀ ht₀ k₀ rfl _ (le_max_right j k₀)
          exact hm1.symm.trans hm2
        · rintro rfl
          exact ⟨k₀, rfl⟩
      simp only [playPayoff, hex, ↓reduceDIte]
      rw [← Finset.add_sum_erase _ _ ht₀]
      have hmem₀ : ω ∈ A t₀ := ⟨k₀, rfl⟩
      have hterm : (A t₀).indicator (fun _ => G.payoff t₀ i) ω = G.payoff t₀ i :=
        Set.indicator_of_mem hmem₀ _
      have hrest : ∑ t ∈ G.terminals.erase t₀,
          (A t).indicator (fun _ => G.payoff t i) ω = 0 :=
        Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem
          (fun hmem => (Finset.mem_erase.mp ht).1
            ((huniq t (Finset.mem_of_mem_erase ht)).mp hmem)) _
      change G.payoff t₀ i = _
      linarith
    · simp only [playPayoff, hex, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem ?_ _
      rintro ⟨k, hkt⟩
      exact hex ⟨k, hkt.symm ▸ (G.mem_terminals t).mp ht⟩
  rw [integral_congr_ae hae]
  have hprob : IsProbabilityMeasure μLaw :=
    inferInstanceAs (IsProbabilityMeasure
      (TauCeti.Probability.markovChainLaw (Measure.dirac v) (toMarkovKernel hP)))
  have hfin : IsFiniteMeasure μLaw := inferInstance
  have hint : ∀ t ∈ G.terminals,
      Integrable ((A t).indicator (fun _ => G.payoff t i)) μLaw := fun t _ =>
    (integrable_const (G.payoff t i)).indicator (hA_meas t)
  have hint_fin : ∀ s : Finset V,
      (∀ t ∈ s, Integrable ((A t).indicator (fun _ => G.payoff t i)) μLaw) →
      Integrable (fun ω => ∑ t ∈ s, (A t).indicator (fun _ => G.payoff t i) ω) μLaw := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      simp_rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun t ht => hs t (Finset.mem_insert_of_mem ht))
  have hsum_int : ∀ s : Finset V,
      (∀ t ∈ s, Integrable ((A t).indicator (fun _ => G.payoff t i)) μLaw) →
      ∫ ω, ∑ t ∈ s, (A t).indicator (fun _ => G.payoff t i) ω ∂μLaw =
        ∑ t ∈ s, ∫ ω, (A t).indicator (fun _ => G.payoff t i) ω ∂μLaw := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hs a (Finset.mem_insert_self a s))
        (hint_fin s fun t ht => hs t (Finset.mem_insert_of_mem ht)),
        ih fun t ht => hs t (Finset.mem_insert_of_mem ht)]
  rw [hsum_int G.terminals hint]
  unfold expectedPayoffFrom expectedReward
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [integral_indicator_const _ (hA_meas t), smul_eq_mul]
  congr 1
  change (playMeasure hP v {ω | ∃ k, ω k = t}).toReal =
    reachAbsorbingProb (G.transitionMatrix σ) v t
  rw [playMeasure_reach_absorbing hP
    (G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht)) v,
    ENNReal.toReal_ofReal (reachAbsorbingProb_nonneg hP v t)]

/-! ### Equilibrium definitions (Section 2, lines 494–503, 570) -/

/-- Nash equilibrium (Definition 3, `main.tex:494–496`): no player can strictly improve their
expected payoff by a unilateral deviation to another stationary strategy. -/
@[expose] def IsNashEquilibrium (G : StochasticGame V Pl) (σ : G.StrategyProfile) : Prop :=
  ∀ (i : Pl) (σ' : G.Strategy i), G.expectedPayoff (σ.update i σ') i ≤ G.expectedPayoff σ i

/-- `ε`-Nash equilibrium (Definition 4, `main.tex:500–503`): no player can improve their expected
payoff by more than `ε` via a unilateral deviation. -/
@[expose] def IsEpsNashEquilibrium (G : StochasticGame V Pl) (ε : ℝ)
    (σ : G.StrategyProfile) : Prop :=
  ∀ (i : Pl) (σ' : G.Strategy i), G.expectedPayoff (σ.update i σ') i - ε ≤ G.expectedPayoff σ i

theorem IsNashEquilibrium.isEpsNashEquilibrium {G : StochasticGame V Pl}
    {σ : G.StrategyProfile} {ε : ℝ} (hε : 0 ≤ ε) (h : G.IsNashEquilibrium σ) :
    G.IsEpsNashEquilibrium ε σ := fun i σ' => by
  linarith [h i σ']

/-- Payoff constraint satisfaction: `x_i ≤ 𝔼(σ)[μ_i] ≤ y_i` for every player `i`. -/
@[expose] def SatisfiesConstraints (G : StochasticGame V Pl) (x y : Pl → ℝ)
    (σ : G.StrategyProfile) : Prop :=
  ∀ i : Pl, x i ≤ G.expectedPayoff σ i ∧ G.expectedPayoff σ i ≤ y i

/-- A constrained stationary Nash equilibrium (`main.tex:509, 570`). -/
@[expose] def IsConstrainedNashEquilibrium (G : StochasticGame V Pl) (x y : Pl → ℝ)
    (σ : G.StrategyProfile) : Prop :=
  G.IsNashEquilibrium σ ∧ G.SatisfiesConstraints x y σ

/-- An `ε`-constrained stationary Nash equilibrium (`main.tex:522, 570`): an `ε`-NE whose payoffs
lie in `[x_i - ε, y_i + ε]` for every player `i`. -/
@[expose] def IsEpsConstrainedNashEquilibrium (G : StochasticGame V Pl) (ε : ℝ) (x y : Pl → ℝ)
    (σ : G.StrategyProfile) : Prop :=
  G.IsEpsNashEquilibrium ε σ ∧ G.SatisfiesConstraints (fun i => x i - ε) (fun i => y i + ε) σ

theorem IsConstrainedNashEquilibrium.isEpsConstrainedNashEquilibrium
    {G : StochasticGame V Pl} {x y : Pl → ℝ} {σ : G.StrategyProfile} {ε : ℝ} (hε : 0 ≤ ε)
    (h : G.IsConstrainedNashEquilibrium x y σ) :
    G.IsEpsConstrainedNashEquilibrium ε x y σ :=
  ⟨h.1.isEpsNashEquilibrium hε, fun i => ⟨by linarith [(h.2 i).1], by linarith [(h.2 i).2]⟩⟩

/-- Optimal value `val_v(P_i)` of the single-player MDP obtained by fixing all other players'
strategies `σ_{-i}` (`main.tex:487, 817`). -/
noncomputable def mdpValueFrom (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) (v : V) : ℝ :=
  ⨆ σ' : G.Strategy i, G.expectedPayoffFrom (σ.update i σ') i v

theorem mdpValueFrom_eq_iSup (G : StochasticGame V Pl) (σ : G.StrategyProfile)
    (i : Pl) (v : V) :
    G.mdpValueFrom σ i v = ⨆ σ' : G.Strategy i, G.expectedPayoffFrom (σ.update i σ') i v := by
  rfl

/-- Optimal value `val(P)` of a one-player Markov decision process from vertex `v`. -/
noncomputable def mdpVal (M : MarkovDecisionProcess V) (v : V) : ℝ :=
  ⨆ σ : M.Strategy (), M.expectedPayoffFrom (fun _ => σ) () v

theorem mdpVal_eq_iSup (M : MarkovDecisionProcess V) (v : V) :
    M.mdpVal v = ⨆ σ : M.Strategy (), M.expectedPayoffFrom (fun _ => σ) () v := by
  rfl

end StochasticGame

end Papers.arxiv_2508_15356
