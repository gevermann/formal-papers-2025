module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh Srivastava,
   and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Gossip Network Communication Model, Quality Markov Chains, and Auxiliary Percolation Graphs

This module formalizes Section II of Thomas Jacob Maranzatto, Arunabh
Srivastava, and Sennur Ulukus, *"Information Degradation and Misinformation in Gossip Networks"*
(`arXiv:2501.13086v1`):

1. **Gossip network communication rates (Section II-A, lines 107--110)**:
   `gossipSourceRate`, `gossipEdgeRate`, `degree_pos_of_connected`,
   `sum_neighborFinset_gossipEdgeRate`, `gossipEdgeRate_ne_symm_of_degree_ne`.
2. **Quality-of-information discrete-time Markov chains (Section II-A, lines 110--116)**:
   `QualityChain` (backed by Mathlib's `Matrix.rowStochastic ℝ (Fin k)`),
   `QualityChain.qualityDist`, `QualityChain.qualityPMF`, `QualityChain.idChain`,
   `qualityStateToInt`, and `gossipQualityStepDist`.
3. **Auxiliary directed graph $G'$ and exponential weights (Section II-B, lines 117--137)**:
   `AuxVertex`, `IsAuxEdge`, `AuxEdge`, `auxEdgeRate`, `auxWeightMeasure`,
   `isProbabilityMeasure_auxWeightMeasure`, `iIndepFun_auxEdgeWeight`, `hasLaw_auxEdgeWeight`,
   `AuxWalk`, `AuxSourcePath`, `auxPassageTime`, `auxMinimizingPath`, and `auxHopCount`.

## Main declarations

* `Papers.arxiv_2501_13086.gossipSourceRate`, `Papers.arxiv_2501_13086.gossipEdgeRate`
* `Papers.arxiv_2501_13086.QualityChain`, `Papers.arxiv_2501_13086.QualityChain.qualityDist`,
  `Papers.arxiv_2501_13086.QualityChain.qualityPMF`,
  `Papers.arxiv_2501_13086.gossipQualityStepDist`,
  `Papers.arxiv_2501_13086.qualityStateToInt`
* `Papers.arxiv_2501_13086.AuxVertex`, `Papers.arxiv_2501_13086.IsAuxEdge`,
  `Papers.arxiv_2501_13086.AuxEdge`, `Papers.arxiv_2501_13086.auxEdgeRate`,
  `Papers.arxiv_2501_13086.auxWeightMeasure`
* `Papers.arxiv_2501_13086.AuxWalk`, `Papers.arxiv_2501_13086.AuxSourcePath`,
  `Papers.arxiv_2501_13086.auxPassageTime`, `Papers.arxiv_2501_13086.auxMinimizingPath`,
  `Papers.arxiv_2501_13086.auxHopCount`

## Source correspondence

* Section II-A (`\label{sec:model}`, lines 107--116):
  `gossipSourceRate`, `gossipEdgeRate`, `QualityChain`, `QualityChain.qualityDist`,
  `gossipQualityStepDist`, `qualityStateToInt`.
* Section II-B (`\label{sec:model}`, lines 117--137, equations (1)--(2)):
  `AuxVertex`, `IsAuxEdge`, `AuxEdge`, `auxEdgeRate`, `auxWeightMeasure`, `AuxWalk`,
  `auxWalkTime`, `AuxSourcePath`, `auxPassageTime`, `auxHopCount`.

## Formalization notes

In Section II-A (line 112), the displayed inequality $X_i(t^-) < X_j(t^-)$ for version lag $X_j$
is contradicted by the accompanying sentence *"if $i$ receives a newer packet, it immediately
accepts it"*, which requires sender lag $X_j(t^-) < X_i(t^-)$ (or larger source generation
timestamp $N_j(t^-) > N_i(t^-)$); we formalize the intended fresher-packet acceptance condition.
See also the `## Formalization Notes` section of `Papers/arxiv_2501_13086/README.md`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Gossip Network Communication Rates -/

section GossipRates

/-- The Poisson update rate $\frac{\lambda}{n}$ from the source node $n_0$ to each network vertex
$v \in \mathcal{N}$, where $n = |\mathcal{N}| = \mathrm{Fintype.card}\, V$. -/
noncomputable def gossipSourceRate (V : Type*) [Fintype V] (rate : ℝ) : ℝ :=
  rate / (Fintype.card V : ℝ)

lemma gossipSourceRate_def (V : Type*) [Fintype V] (rate : ℝ) :
    gossipSourceRate V rate = rate / (Fintype.card V : ℝ) := (rfl)

@[simp, grind =]
lemma gossipSourceRate_apply (V : Type*) [Fintype V] (rate : ℝ) :
    gossipSourceRate V rate = rate / (Fintype.card V : ℝ) := (rfl)

variable {V : Type*} [Fintype V]

/-- On a nonempty network with positive total Poisson rate $\lambda > 0$, the source-to-node rate
$\frac{\lambda}{n}$ is strictly positive. -/
theorem gossipSourceRate_pos [Nonempty V] {rate : ℝ} (hrate : 0 < rate) :
    0 < gossipSourceRate V rate :=
  div_pos hrate (Nat.cast_pos.mpr Fintype.card_pos)

/-- The directed Poisson transmission rate $\lambda_i(j) = \frac{\lambda}{\mathrm{deg}_G(i)}$ from
vertex $i$ to vertex $j$ along an edge of a gossip network $G = (\mathcal{N}, E)$ (and $0$ when $i$
and $j$ are not adjacent). -/
noncomputable def gossipEdgeRate (G : SimpleGraph V) [DecidableRel G.Adj] (rate : ℝ)
    (u v : V) : ℝ :=
  if G.Adj u v then rate / (G.degree u : ℝ) else 0

lemma gossipEdgeRate_def (G : SimpleGraph V) [DecidableRel G.Adj] (rate : ℝ) (u v : V) :
    gossipEdgeRate G rate u v = if G.Adj u v then rate / (G.degree u : ℝ) else 0 := (rfl)

@[simp, grind =]
lemma gossipEdgeRate_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] (rate : ℝ) {u v : V}
    (h : G.Adj u v) :
    gossipEdgeRate G rate u v = rate / (G.degree u : ℝ) := by
  rw [gossipEdgeRate_def, ite_eq_left h]

@[simp, grind =]
lemma gossipEdgeRate_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] (rate : ℝ) {u v : V}
    (h : ¬ G.Adj u v) :
    gossipEdgeRate G rate u v = 0 := by
  rw [gossipEdgeRate_def, ite_eq_right h]

/-- In a connected nontrivial gossip network $G$, every vertex has strictly positive degree
($\mathrm{deg}_G(i) > 0$). -/
theorem degree_pos_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (u : V) :
    0 < G.degree u :=
  hG.preconnected.degree_pos_of_nontrivial u

/-- In a gossip network $G$ with $\lambda > 0$, every adjacent pair $(u, v)$ has strictly
positive directed transmission rate $\lambda_u(v) > 0$. -/
theorem gossipEdgeRate_pos_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {rate : ℝ}
    (hrate : 0 < rate) {u v : V} (hadj : G.Adj u v) :
    0 < gossipEdgeRate G rate u v := by
  rw [gossipEdgeRate_of_adj rate hadj]
  have hdeg : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
  exact div_pos hrate (Nat.cast_pos.mpr hdeg)

/-- In a connected nontrivial gossip network $G$ with $\lambda > 0$, every adjacent pair $(u, v)$
has strictly positive transmission rate $\lambda_u(v) > 0$. -/
theorem gossipEdgeRate_pos_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {rate : ℝ} (hrate : 0 < rate) {u v : V} (hadj : G.Adj u v) :
    0 < gossipEdgeRate G rate u v := by
  rw [gossipEdgeRate_of_adj rate hadj]
  exact div_pos hrate (Nat.cast_pos.mpr (degree_pos_of_connected hG u))

/-- For any vertex $u$ of positive degree in $G$, the sum of outgoing gossip edge rates
$\sum_{v \sim u} \lambda_u(v)$ equals $\lambda$. -/
theorem sum_neighborFinset_gossipEdgeRate {G : SimpleGraph V} [DecidableRel G.Adj]
    (rate : ℝ) {u : V} (hdeg : 0 < G.degree u) :
    ∑ v ∈ G.neighborFinset u, gossipEdgeRate G rate u v = rate := by
  have hcongr : ∀ v ∈ G.neighborFinset u,
      gossipEdgeRate G rate u v = rate / (G.degree u : ℝ) := fun v hv ↦
    gossipEdgeRate_of_adj rate ((mem_neighborFinset G u v).mp hv)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_neighborFinset_eq_degree,
    nsmul_eq_mul, mul_div_cancel₀ rate (Nat.cast_ne_zero.mpr hdeg.ne')]

/-- Along an edge $\{u, v\}$ between vertices of unequal degree, $\lambda_u(v) \neq \lambda_v(u)$
whenever $\lambda \neq 0$. -/
theorem gossipEdgeRate_ne_symm_of_degree_ne {G : SimpleGraph V} [DecidableRel G.Adj] {rate : ℝ}
    (hrate : rate ≠ 0) {u v : V} (hadj : G.Adj u v) (hdeg : G.degree u ≠ G.degree v) :
    gossipEdgeRate G rate u v ≠ gossipEdgeRate G rate v u := by
  rw [gossipEdgeRate_of_adj rate hadj, gossipEdgeRate_of_adj rate hadj.symm]
  have hu : (G.degree u : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩).ne'
  have hv : (G.degree v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj.symm⟩).ne'
  intro heq
  rw [div_eq_div_iff hu hv] at heq
  exact hdeg (Nat.cast_injective (mul_left_cancel₀ hrate heq.symm))

end GossipRates

/-! ### 2. Quality-of-Information Discrete-Time Markov Chains -/

section QualityChain

/-- A discrete-time Markov chain $M = (\mathcal{S}, T)$ on $k$ quality states
$\mathcal{S} = \mathrm{Fin}\, k$, backed by Mathlib's canonical `Matrix.rowStochastic`. -/
@[expose] def QualityChain (k : ℕ) : Type := Matrix.rowStochastic ℝ (Fin k)

namespace QualityChain

/-- One-step transition probability matrix $T_{s, s'}$ on $\mathrm{Fin}\, k$. -/
@[expose] def trans {k : ℕ} (M : QualityChain k) : Matrix (Fin k) (Fin k) ℝ :=
  (M : Matrix.rowStochastic ℝ (Fin k)).1

@[ext]
theorem ext {k : ℕ} {M₁ M₂ : QualityChain k} (h : M₁.trans = M₂.trans) : M₁ = M₂ :=
  Subtype.ext h

variable {k : ℕ} (M : QualityChain k)

/-- All transition probabilities are nonnegative. -/
theorem trans_nonneg (s s' : Fin k) : 0 ≤ M.trans s s' :=
  Matrix.nonneg_of_mem_rowStochastic (M : Matrix.rowStochastic ℝ (Fin k)).2

/-- Each row of $T$ sums to $1$. -/
theorem row_sum_one (s : Fin k) : ∑ s' : Fin k, M.trans s s' = 1 :=
  Matrix.sum_row_of_mem_rowStochastic (M : Matrix.rowStochastic ℝ (Fin k)).2 s

/-- The distribution $M_s(r)$ on $\mathcal{S} = \mathrm{Fin}\, k$ induced by running the quality
Markov chain $M$ for $r \in \mathbb{N}$ steps starting in state $s \in \mathcal{S}$. -/
def qualityDist (s : Fin k) (r : ℕ) (s' : Fin k) : ℝ :=
  (M.trans ^ r) s s'

lemma qualityDist_def (s : Fin k) (r : ℕ) (s' : Fin k) :
    M.qualityDist s r s' = (M.trans ^ r) s s' := (rfl)

@[simp, grind =]
lemma qualityDist_zero (s s' : Fin k) :
    M.qualityDist s 0 s' = if s = s' then 1 else 0 := by
  simp [qualityDist, Matrix.one_apply]

@[simp, grind =]
lemma qualityDist_one (s s' : Fin k) :
    M.qualityDist s 1 s' = M.trans s s' := by
  simp [qualityDist]

/-- Chapman--Kolmogorov one-step recursion $M_s(r + 1)(s') = \sum_{u} M_s(r)(u) T_{u, s'}$. -/
theorem qualityDist_succ (s : Fin k) (r : ℕ) (s' : Fin k) :
    M.qualityDist s (r + 1) s' = ∑ u : Fin k, M.qualityDist s r u * M.trans u s' := by
  simp [qualityDist, pow_succ, Matrix.mul_apply]

/-- Chapman--Kolmogorov addition law $M_s(r_1 + r_2)(s') = \sum_u M_s(r_1)(u) M_u(r_2)(s')$. -/
theorem qualityDist_add (s : Fin k) (r₁ r₂ : ℕ) (s' : Fin k) :
    M.qualityDist s (r₁ + r₂) s' =
      ∑ u : Fin k, M.qualityDist s r₁ u * M.qualityDist u r₂ s' := by
  simp [qualityDist, pow_add, Matrix.mul_apply]

/-- Every entry of the $r$-step quality distribution $M_s(r)$ is nonnegative. -/
theorem qualityDist_nonneg (s : Fin k) (r : ℕ) (s' : Fin k) :
    0 ≤ M.qualityDist s r s' :=
  Matrix.nonneg_of_mem_rowStochastic
    (Submonoid.pow_mem _ (M : Matrix.rowStochastic ℝ (Fin k)).2 r)

/-- The $r$-step quality distribution $M_s(r)$ sums to $1$ over all states
$s' \in \mathrm{Fin}\, k$. -/
@[simp]
theorem sum_qualityDist_eq_one (s : Fin k) (r : ℕ) :
    ∑ s' : Fin k, M.qualityDist s r s' = 1 :=
  Matrix.sum_row_of_mem_rowStochastic
    (Submonoid.pow_mem _ (M : Matrix.rowStochastic ℝ (Fin k)).2 r) s

/-- Every entry of `M.qualityDist s r s'` is at most $1$. -/
theorem qualityDist_le_one (s : Fin k) (r : ℕ) (s' : Fin k) :
    M.qualityDist s r s' ≤ 1 :=
  Matrix.le_one_of_mem_rowStochastic
    (Submonoid.pow_mem _ (M : Matrix.rowStochastic ℝ (Fin k)).2 r)

/-- The $r$-step quality distribution $M_s(r)$ bundled as a `PMF (Fin k)`. -/
noncomputable def qualityPMF (s : Fin k) (r : ℕ) : PMF (Fin k) :=
  ⟨fun s' ↦ ENNReal.ofReal (M.qualityDist s r s'), by
    have hsum : ∑ s' : Fin k, ENNReal.ofReal (M.qualityDist s r s') = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ M.qualityDist_nonneg s r s'),
        M.sum_qualityDist_eq_one s r, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

@[simp, grind =]
lemma qualityPMF_apply (s : Fin k) (r : ℕ) (s' : Fin k) :
    qualityPMF M s r s' = ENNReal.ofReal (M.qualityDist s r s') := (rfl)

/-- The identity (noiseless) quality chain on `Fin k`, in which packets never degrade. -/
@[expose] def idChain (k : ℕ) : QualityChain k :=
  (1 : Matrix.rowStochastic ℝ (Fin k))

@[simp, grind =]
lemma idChain_qualityDist (s : Fin k) (r : ℕ) (s' : Fin k) :
    (idChain k).qualityDist s r s' = if s = s' then 1 else 0 := by
  simp [qualityDist, idChain, trans, Matrix.one_apply]

end QualityChain

/-- Integer encoding of a node's quality state in $\{-1\} \cup \{0, \dots, k - 1\}$:
`none` (no packet received yet) maps to $-1$, and `some s` maps to `(s.val : ℤ)`. -/
def qualityStateToInt {k : ℕ} : Option (Fin k) → ℤ
  | none => -1
  | some s => (s.val : ℤ)

@[simp, grind =]
lemma qualityStateToInt_none (k : ℕ) :
    qualityStateToInt (none : Option (Fin k)) = -1 := (rfl)

@[simp, grind =]
lemma qualityStateToInt_some {k : ℕ} (s : Fin k) :
    qualityStateToInt (some s) = (s.val : ℤ) := (rfl)

theorem qualityStateToInt_injective (k : ℕ) :
    Function.Injective (qualityStateToInt (k := k)) := by
  rintro (_ | s₁) (_ | s₂) h
  · rfl
  · simp only [qualityStateToInt_none, qualityStateToInt_some] at h; omega
  · simp only [qualityStateToInt_some, qualityStateToInt_none] at h; omega
  · simp only [qualityStateToInt_some, Int.ofNat_inj] at h
    exact congrArg some (Fin.ext h)

/-- One-step conditional quality distribution when node $i$ (version lag `lagI`, state `sI`)
receives a packet from neighbor $j$ (version lag `lagJ`, state `sJ`): if $j$'s packet is fresher
(`lagJ < lagI`), node $i$ accepts it and mutates quality via $M_{s_j}(1)$; otherwise node $i$
retains `sI`. -/
def gossipQualityStepDist {k : ℕ} (M : QualityChain k) (lagI lagJ : ℕ) (sI sJ : Fin k) :
    Fin k → ℝ :=
  if lagJ < lagI then M.qualityDist sJ 1 else fun s' ↦ if s' = sI then 1 else 0

lemma gossipQualityStepDist_def {k : ℕ} (M : QualityChain k) (lagI lagJ : ℕ) (sI sJ : Fin k) :
    gossipQualityStepDist M lagI lagJ sI sJ =
      if lagJ < lagI then M.qualityDist sJ 1 else fun s' ↦ if s' = sI then 1 else 0 := (rfl)

@[simp, grind =]
lemma gossipQualityStepDist_of_lt {k : ℕ} (M : QualityChain k) {lagI lagJ : ℕ}
    (h : lagJ < lagI) (sI sJ : Fin k) :
    gossipQualityStepDist M lagI lagJ sI sJ = M.qualityDist sJ 1 := by
  rw [gossipQualityStepDist_def, ite_eq_left h]

@[simp, grind =]
lemma gossipQualityStepDist_of_le {k : ℕ} (M : QualityChain k) {lagI lagJ : ℕ}
    (h : lagI ≤ lagJ) (sI sJ : Fin k) :
    gossipQualityStepDist M lagI lagJ sI sJ = fun s' ↦ if s' = sI then 1 else 0 := by
  rw [gossipQualityStepDist_def, ite_eq_right (not_lt.mpr h)]

@[simp]
theorem sum_gossipQualityStepDist_eq_one {k : ℕ} (M : QualityChain k) (lagI lagJ : ℕ)
    (sI sJ : Fin k) :
    ∑ s' : Fin k, gossipQualityStepDist M lagI lagJ sI sJ s' = 1 := by
  by_cases h : lagJ < lagI
  · rw [gossipQualityStepDist_of_lt M h, M.sum_qualityDist_eq_one]
  · rw [gossipQualityStepDist_of_le M (not_lt.mp h)]; simp

end QualityChain

/-! ### 3. Auxiliary Directed Graph $G'$ and Exponential Edge-Weight Measure -/

section AuxiliaryGraph

variable {V : Type*}

/-- The vertex set $\mathcal{N} \cup \{n_0\}$ of the auxiliary graph $G'$:
`some i` represents a network node $i \in \mathcal{N}$, and `none` represents the source $n_0$. -/
abbrev AuxVertex (V : Type*) := Option V

/-- Directed adjacency relation $E'$ of $G' = (\mathcal{N} \cup \{n_0\}, E')$: internal undirected
edges reverse to $(\mathrm{some}\, u, \mathrm{some}\, v)$ and source links reverse to
$(\mathrm{some}\, u, \mathrm{none})$. -/
@[expose] def IsAuxEdge (G : SimpleGraph V) : AuxVertex V → AuxVertex V → Prop
  | some u, some v => G.Adj v u
  | some _, none => True
  | none, _ => False

@[simp, grind =]
lemma isAuxEdge_some_some (G : SimpleGraph V) (u v : V) :
    IsAuxEdge G (some u) (some v) ↔ G.Adj v u := Iff.rfl

lemma isAuxEdge_some_some_iff_adj (G : SimpleGraph V) (u v : V) :
    IsAuxEdge G (some u) (some v) ↔ G.Adj u v :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

@[simp]
lemma isAuxEdge_some_none (G : SimpleGraph V) (u : V) :
    IsAuxEdge G (some u) none := trivial

@[simp]
lemma not_isAuxEdge_none (G : SimpleGraph V) (x : AuxVertex V) :
    ¬ IsAuxEdge G none x := False.elim

instance instDecidableRelIsAuxEdge (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (IsAuxEdge G)
  | some u, some v => inferInstanceAs (Decidable (G.Adj v u))
  | some _, none => isTrue trivial
  | none, _ => isFalse False.elim

/-- The subtype of directed edges $E'$ of the auxiliary graph $G'$. -/
abbrev AuxEdge (G : SimpleGraph V) :=
  {e : AuxVertex V × AuxVertex V // IsAuxEdge G e.1 e.2}

/-- Canonical internal directed edge $(\mathrm{some}\, u, \mathrm{some}\, v) \in E'$ for adjacent
vertices $u, v \in V$. -/
@[expose] def AuxEdge.internal {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : AuxEdge G :=
  ⟨(some u, some v), h.symm⟩

/-- Canonical directed edge $(\mathrm{some}\, u, \mathrm{none}) \in E'$ from node $u$ to $n_0$. -/
@[expose] def AuxEdge.toSource (G : SimpleGraph V) (u : V) : AuxEdge G :=
  ⟨(some u, none), trivial⟩

@[simp, grind =]
lemma AuxEdge.internal_val {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (AuxEdge.internal h).val = (some u, some v) := rfl

@[simp, grind =]
lemma AuxEdge.toSource_val (G : SimpleGraph V) (u : V) :
    (AuxEdge.toSource G u).val = (some u, none) := rfl

@[simp]
lemma AuxEdge.internal_ne_toSource {G : SimpleGraph V} {u v w : V} (h : G.Adj u v) :
    AuxEdge.internal h ≠ AuxEdge.toSource G w := by
  intro heq
  have h2 := congrArg (fun e : AuxEdge G ↦ e.val.2) heq
  simp at h2

section FintypeAuxEdge

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The exponential rate parameter of $e = (x, y) \in E'$ in $G'$: $\frac{\lambda}{\mathrm{deg}(v)}$
when $y = \mathrm{some}\, v$, and $\frac{\lambda}{n}$ when $y = \mathrm{none}$. -/
noncomputable def auxEdgeRate (rate : ℝ) (e : AuxEdge G) : ℝ :=
  match e.val.2 with
  | some v => rate / (G.degree v : ℝ)
  | none => rate / (Fintype.card V : ℝ)

lemma auxEdgeRate_def (rate : ℝ) (e : AuxEdge G) :
    auxEdgeRate G rate e =
      match e.val.2 with
      | some v => rate / (G.degree v : ℝ)
      | none => rate / (Fintype.card V : ℝ) := (rfl)

@[simp, grind =]
lemma auxEdgeRate_internal (rate : ℝ) {u v : V} (h : G.Adj u v) :
    auxEdgeRate G rate (AuxEdge.internal h) = rate / (G.degree v : ℝ) := (rfl)

@[simp, grind =]
lemma auxEdgeRate_toSource (rate : ℝ) (u : V) :
    auxEdgeRate G rate (AuxEdge.toSource G u) = rate / (Fintype.card V : ℝ) := (rfl)

/-- Every directed edge $e \in E'$ of a nonempty gossip network with $\lambda > 0$ has strictly
positive exponential rate parameter. -/
theorem auxEdgeRate_pos {rate : ℝ} (hrate : 0 < rate) (e : AuxEdge G) :
    0 < auxEdgeRate G rate e := by
  rcases e with ⟨⟨x, y⟩, hxy⟩
  cases x with
  | none => exact False.elim hxy
  | some u =>
    cases y with
    | none =>
      have : Nonempty V := ⟨u⟩
      exact div_pos hrate (Nat.cast_pos.mpr Fintype.card_pos)
    | some v =>
      rw [auxEdgeRate_def]
      have hdeg : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨u, hxy⟩
      exact div_pos hrate (Nat.cast_pos.mpr hdeg)

/-- Scaling the gossip rate $\lambda$ by $c$ scales every auxiliary edge rate by $c$. -/
theorem auxEdgeRate_mul (c rate : ℝ) (e : AuxEdge G) :
    auxEdgeRate G (c * rate) e = c * auxEdgeRate G rate e := by
  rcases e with ⟨⟨x, y⟩, hxy⟩
  cases y <;> simp [auxEdgeRate, mul_div_assoc]

/-- The canonical product exponential probability measure on $\mathrm{AuxEdge}\, G \to \mathbb{R}$,
under which edge weights $\{\tau_e\}_{e \in E'}$ are independent $\mathrm{Exp}$ random variables.
-/
noncomputable def auxWeightMeasure (rate : ℝ) : Measure (AuxEdge G → ℝ) :=
  Measure.pi fun e : AuxEdge G ↦ expMeasure (auxEdgeRate G rate e)

lemma auxWeightMeasure_def (rate : ℝ) :
    auxWeightMeasure G rate =
      Measure.pi fun e : AuxEdge G ↦ expMeasure (auxEdgeRate G rate e) := (rfl)

/-- For $\lambda > 0$, `auxWeightMeasure G rate` is a probability measure. -/
theorem isProbabilityMeasure_auxWeightMeasure {rate : ℝ} (hrate : 0 < rate) :
    IsProbabilityMeasure (auxWeightMeasure G rate) := by
  have : ∀ e : AuxEdge G, IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e)
  rw [auxWeightMeasure_def]
  infer_instance

/-- Under `auxWeightMeasure G rate`, the coordinate weights $\omega \mapsto \omega(e)$ are mutually
independent random variables. -/
theorem iIndepFun_auxEdgeWeight {rate : ℝ} (hrate : 0 < rate) :
    iIndepFun (fun (e : AuxEdge G) (ω : AuxEdge G → ℝ) ↦ ω e) (auxWeightMeasure G rate) := by
  have : ∀ e : AuxEdge G, IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e)
  simpa [auxWeightMeasure_def] using
    (iIndepFun_pi (μ := fun e : AuxEdge G ↦ expMeasure (auxEdgeRate G rate e))
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id))

/-- Under `auxWeightMeasure G rate`, each coordinate $\omega \mapsto \omega(e)$ has law
`expMeasure (auxEdgeRate G rate e)`. -/
theorem hasLaw_auxEdgeWeight {rate : ℝ} (hrate : 0 < rate) (e : AuxEdge G) :
    HasLaw (fun ω : AuxEdge G → ℝ ↦ ω e) (expMeasure (auxEdgeRate G rate e))
      (auxWeightMeasure G rate) := by
  have : ∀ e' : AuxEdge G, IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e')) :=
    fun e' ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e')
  exact ⟨(measurable_pi_apply e).aemeasurable,
    (MeasureTheory.measurePreserving_eval
      (fun e' : AuxEdge G ↦ expMeasure (auxEdgeRate G rate e')) e).map_eq⟩

/-- Under `auxWeightMeasure G rate` ($\lambda > 0$), all edge weights are almost surely strictly
positive. -/
theorem ae_forall_pos_auxWeightMeasure {rate : ℝ} (hrate : 0 < rate) :
    ∀ᵐ ω ∂(auxWeightMeasure G rate), ∀ e : AuxEdge G, 0 < ω e := by
  rw [ae_all_iff]
  exact fun e ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_auxEdgeWeight G hrate e)

end FintypeAuxEdge

/-! ### 4. Directed Walks, Simple Paths to the Source, Passage Time, and Hopcount -/

/-- Directed walks in the auxiliary graph $G' = (\mathcal{N} \cup \{n_0\}, E')$. -/
inductive AuxWalk (G : SimpleGraph V) : AuxVertex V → AuxVertex V → Type _
  | nil {u : AuxVertex V} : AuxWalk G u u
  | cons {u v w : AuxVertex V} (h : IsAuxEdge G u v) (rest : AuxWalk G v w) : AuxWalk G u w

namespace AuxWalk

variable {G : SimpleGraph V}

/-- The number of edges (hop length) of a directed walk in $G'$. -/
def length : ∀ {u v : AuxVertex V}, AuxWalk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

@[simp, grind =]
lemma length_nil (u : AuxVertex V) : (.nil : AuxWalk G u u).length = 0 := (rfl)

@[simp, grind =]
lemma length_cons {u v w : AuxVertex V} (h : IsAuxEdge G u v) (p : AuxWalk G v w) :
    (AuxWalk.cons h p).length = p.length + 1 := (rfl)

/-- The sequence of visited vertices along a directed walk in $G'$. -/
def support : ∀ {u v : AuxVertex V}, AuxWalk G u v → List (AuxVertex V)
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

@[simp, grind =]
lemma support_nil (u : AuxVertex V) : (.nil : AuxWalk G u u).support = [u] := (rfl)

@[simp, grind =]
lemma support_cons {u v w : AuxVertex V} (h : IsAuxEdge G u v) (p : AuxWalk G v w) :
    (AuxWalk.cons h p).support = u :: p.support := (rfl)

/-- A directed walk in $G'$ is a simple path if it visits no vertex more than once. -/
def IsPath {u v : AuxVertex V} (p : AuxWalk G u v) : Prop :=
  p.support.Nodup

lemma isPath_def {u v : AuxVertex V} (p : AuxWalk G u v) : p.IsPath ↔ p.support.Nodup := (Iff.rfl)

@[simp]
lemma isPath_nil (u : AuxVertex V) : (.nil : AuxWalk G u u).IsPath := by
  rw [isPath_def, support_nil]
  exact List.nodup_singleton u

/-- Any walk in $G'$ starting at `none` ($n_0$) must be `.nil`. -/
theorem eq_nil_of_none (p : AuxWalk G none none) : p = .nil := by
  cases p with
  | nil => rfl
  | cons h _ => exact False.elim h

/-- There is no directed walk in $G'$ from `none` ($n_0$) to `some v`. -/
theorem isEmpty_none_some (v : V) : IsEmpty (AuxWalk G none (some v)) :=
  ⟨fun p ↦ by cases p with | cons h _ => exact False.elim h⟩

/-- Embedding a walk $p : G.\mathrm{Walk}\, i\, w$ in $G$ into a directed walk in $G'$ from
`some i` to `none` ($n_0$) by appending $(\mathrm{some}\, w, \mathrm{none})$. -/
@[expose] def ofSimpleGraphWalk : ∀ {i w : V}, G.Walk i w → AuxWalk G (some i) none
  | w, _, .nil => .cons (isAuxEdge_some_none G w) .nil
  | _, _, .cons (v := v) h p =>
      .cons (v := some v) ((isAuxEdge_some_some G _ v).mpr h.symm) (ofSimpleGraphWalk p)

@[simp, grind =]
lemma ofSimpleGraphWalk_nil (w : V) :
    ofSimpleGraphWalk (.nil : G.Walk w w) = .cons (isAuxEdge_some_none G w) .nil := rfl

@[simp, grind =]
lemma ofSimpleGraphWalk_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    ofSimpleGraphWalk (.cons h p) =
      .cons (v := some v) ((isAuxEdge_some_some G u v).mpr h.symm) (ofSimpleGraphWalk p) := rfl

@[simp, grind =]
lemma length_ofSimpleGraphWalk {i w : V} (p : G.Walk i w) :
    (ofSimpleGraphWalk p).length = p.length + 1 := by
  induction p with
  | nil => simp [ofSimpleGraphWalk_nil]
  | cons _ p ih => simp [ofSimpleGraphWalk_cons, ih]

lemma support_ofSimpleGraphWalk {i w : V} (p : G.Walk i w) :
    (ofSimpleGraphWalk p).support = (p.support.map some) ++ [none] := by
  induction p with
  | nil => simp [ofSimpleGraphWalk_nil]
  | cons _ p ih => simp [ofSimpleGraphWalk_cons, ih]

@[simp]
theorem isPath_ofSimpleGraphWalk_iff {i w : V} (p : G.Walk i w) :
    (ofSimpleGraphWalk p).IsPath ↔ p.IsPath := by
  rw [isPath_def, SimpleGraph.Walk.isPath_def, support_ofSimpleGraphWalk, List.nodup_append]
  simp [List.nodup_map_iff (Option.some_injective V)]

end AuxWalk

/-- Passage time $T(\gamma) := \sum_{e \in \gamma} \tau_e$ of a directed walk $\gamma$ in $G'$
(equation (1)). -/
def auxWalkTime {G : SimpleGraph V} (ω : AuxEdge G → ℝ) :
    ∀ {u v : AuxVertex V}, AuxWalk G u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) h p => ω ⟨(u, v), h⟩ + auxWalkTime ω p

@[simp, grind =]
lemma auxWalkTime_nil {G : SimpleGraph V} (ω : AuxEdge G → ℝ) (u : AuxVertex V) :
    auxWalkTime ω (.nil : AuxWalk G u u) = 0 := (rfl)

@[simp, grind =]
lemma auxWalkTime_cons {G : SimpleGraph V} (ω : AuxEdge G → ℝ) {u v w : AuxVertex V}
    (h : IsAuxEdge G u v) (p : AuxWalk G v w) :
    auxWalkTime ω (.cons h p) = ω ⟨(u, v), h⟩ + auxWalkTime ω p := (rfl)

lemma auxWalkTime_ofSimpleGraphWalk_nil {G : SimpleGraph V} (ω : AuxEdge G → ℝ) (w : V) :
    auxWalkTime ω (AuxWalk.ofSimpleGraphWalk (.nil : G.Walk w w)) = ω (AuxEdge.toSource G w) := by
  rw [AuxWalk.ofSimpleGraphWalk_nil, auxWalkTime_cons, auxWalkTime_nil, add_zero]
  exact congrArg ω (Subtype.ext rfl)

/-- Decomposition of `auxWalkTime` along an embedded simple-graph walk into its internal darts sum
plus the final source edge weight. -/
theorem auxWalkTime_ofSimpleGraphWalk_eq_darts_sum {G : SimpleGraph V} (ω : AuxEdge G → ℝ)
    {i w : V} (p : G.Walk i w) :
    auxWalkTime ω (AuxWalk.ofSimpleGraphWalk p) =
      (p.darts.map fun d ↦ ω (AuxEdge.internal d.adj)).sum + ω (AuxEdge.toSource G w) := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil, zero_add]
    exact auxWalkTime_ofSimpleGraphWalk_nil ω _
  | cons h p ih =>
    rw [AuxWalk.ofSimpleGraphWalk_cons, auxWalkTime_cons, ih, SimpleGraph.Walk.darts_cons,
      List.map_cons, List.sum_cons, ← add_assoc]
    rfl

/-- If all edge weights are nonnegative, every directed walk in $G'$ has nonnegative passage
time. -/
theorem auxWalkTime_nonneg {G : SimpleGraph V} {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e)
    {u v : AuxVertex V} (p : AuxWalk G u v) :
    0 ≤ auxWalkTime ω p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih =>
    rw [auxWalkTime_cons]
    exact add_nonneg (hω ⟨_, h⟩) ih

/-- Scaling all edge weights by $c \in \mathbb{R}$ scales every walk's passage time by $c$. -/
theorem auxWalkTime_const_mul {G : SimpleGraph V} (c : ℝ) (ω : AuxEdge G → ℝ)
    {u v : AuxVertex V} (p : AuxWalk G u v) :
    auxWalkTime (fun e ↦ c * ω e) p = c * auxWalkTime ω p := by
  induction p with
  | nil => simp
  | cons h p ih => rw [auxWalkTime_cons, auxWalkTime_cons, ih, mul_add]

/-- Every directed walk from `some i` to `none` in $G'$ comes from a walk $p : G.\mathrm{Walk}\, i\,
w$ followed by $(\mathrm{some}\, w, \mathrm{none})$. -/
theorem exists_ofSimpleGraphWalk {G : SimpleGraph V} {i : V}
    (γ : AuxWalk G (some i) none) :
    ∃ (w : V) (p : G.Walk i w), γ = AuxWalk.ofSimpleGraphWalk p := by
  suffices h : ∀ (u v : AuxVertex V) (γ : AuxWalk G u v) (i : V) (hu : u = some i)
      (hv : v = none),
      ∃ (w : V) (p : G.Walk i w), hu ▸ hv ▸ γ = AuxWalk.ofSimpleGraphWalk p from
    h (some i) none γ i rfl rfl
  intro u v γ
  induction γ with
  | nil => intro i hu hv; nomatch hu.symm.trans hv
  | @cons u v z huv rest ih =>
    intro i hu hz
    subst hu; subst hz
    cases v with
    | none =>
      have hrest : rest = .nil := AuxWalk.eq_nil_of_none rest
      subst hrest
      exact ⟨i, .nil, rfl⟩
    | some j =>
      obtain ⟨w, p, hp⟩ := ih j rfl rfl
      refine ⟨w, .cons huv.symm p, ?_⟩
      simpa using congrArg (AuxWalk.cons huv) hp

/-- Two walks $p_1 : G.\mathrm{Walk}\, i\, w_1$ and $p_2 : G.\mathrm{Walk}\, i\, w_2$ yielding the
same auxiliary walk to $n_0$ have the same endpoint and are equal. -/
theorem ofSimpleGraphWalk_sigma_injective {G : SimpleGraph V} {i : V} :
    Function.Injective (fun wp : (Σ w : V, G.Walk i w) ↦ AuxWalk.ofSimpleGraphWalk wp.2) := by
  rintro ⟨w₁, p₁⟩ ⟨w₂, p₂⟩ h
  dsimp only at h
  induction p₁ generalizing w₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ =>
      simp only [AuxWalk.ofSimpleGraphWalk_nil, AuxWalk.ofSimpleGraphWalk_cons] at h
      nomatch (AuxWalk.cons.inj h).1
  | @cons u v w₁ h₁ q₁ ih =>
    cases p₂ with
    | nil =>
      simp only [AuxWalk.ofSimpleGraphWalk_nil, AuxWalk.ofSimpleGraphWalk_cons] at h
      nomatch (AuxWalk.cons.inj h).1
    | @cons _ v' w₂ h₂ q₂ =>
      simp only [AuxWalk.ofSimpleGraphWalk_cons] at h
      have hinj := AuxWalk.cons.inj h
      have hv : v = v' := Option.some.inj hinj.1
      subst hv
      have hq := eq_of_heq hinj.2
      rcases Sigma.mk.inj_iff.mp (ih (w₂ := w₂) q₂ hq) with ⟨hw, hp_eq⟩
      subst hw
      have hq_eq : q₁ = q₂ := eq_of_heq hp_eq
      subst hq_eq
      rfl

/-- A simple directed path from $\mathrm{some}\, i$ to $\mathrm{none}$ ($n_0$) in $G'$, represented
by its terminal vertex $w \in V$ and a simple path $p : G.\mathrm{Path}\, i\, w$ in $G$. -/
abbrev AuxSourcePath (G : SimpleGraph V) (i : V) :=
  Σ w : V, G.Path i w

namespace AuxSourcePath

variable {G : SimpleGraph V} {i : V}

/-- The direct 1-hop simple path $[(\mathrm{some}\, i, \mathrm{none})]$ from $i$ to $n_0$. -/
@[expose] def direct (G : SimpleGraph V) (i : V) : AuxSourcePath G i :=
  ⟨i, SimpleGraph.Path.nil⟩

theorem nonempty (G : SimpleGraph V) (i : V) : Nonempty (AuxSourcePath G i) :=
  ⟨direct G i⟩

/-- Conversion of an `AuxSourcePath G i` to the corresponding `AuxWalk G (some i) none`. -/
@[expose] def toAuxWalk (γ : AuxSourcePath G i) : AuxWalk G (some i) none :=
  AuxWalk.ofSimpleGraphWalk γ.2.1

lemma toAuxWalk_def (γ : AuxSourcePath G i) :
    γ.toAuxWalk = AuxWalk.ofSimpleGraphWalk γ.2.1 := rfl

@[simp]
lemma isPath_toAuxWalk (γ : AuxSourcePath G i) :
    γ.toAuxWalk.IsPath :=
  (AuxWalk.isPath_ofSimpleGraphWalk_iff γ.2.1).mpr γ.2.2

/-- The number of edges (hop length) of a simple source path $\gamma$ from $i$ to $n_0$:
$1 + |p| \ge 1$. -/
@[expose] def hopLength (γ : AuxSourcePath G i) : ℕ :=
  γ.2.1.length + 1

@[simp, grind =]
lemma hopLength_eq_length_toAuxWalk (γ : AuxSourcePath G i) :
    γ.hopLength = γ.toAuxWalk.length :=
  (AuxWalk.length_ofSimpleGraphWalk γ.2.1).symm

@[simp, grind =]
lemma hopLength_direct (G : SimpleGraph V) (i : V) :
    (direct G i).hopLength = 1 := rfl

theorem hopLength_pos (γ : AuxSourcePath G i) : 0 < γ.hopLength :=
  Nat.succ_pos _

theorem hopLength_le_card [Fintype V] (γ : AuxSourcePath G i) :
    γ.hopLength ≤ Fintype.card V :=
  γ.2.2.length_lt

theorem toAuxWalk_injective :
    Function.Injective (toAuxWalk (G := G) (i := i)) := by
  rintro ⟨w₁, ⟨p₁, hp₁⟩⟩ ⟨w₂, ⟨p₂, hp₂⟩⟩ h
  have hsig := ofSimpleGraphWalk_sigma_injective (G := G) (i := i)
    (a₁ := ⟨w₁, p₁⟩) (a₂ := ⟨w₂, p₂⟩) h
  rcases Sigma.mk.inj_iff.mp hsig with ⟨rfl, hp⟩
  have hp' : p₁ = p₂ := eq_of_heq hp
  subst hp'
  rfl

end AuxSourcePath

/-- Passage time $T(\gamma)$ of a simple path $\gamma : \mathrm{AuxSourcePath}\, G\, i$ from $i$ to
$n_0$ under edge weights $\omega : \mathrm{AuxEdge}\, G \to \mathbb{R}$. -/
def auxSourcePathTime {G : SimpleGraph V} (ω : AuxEdge G → ℝ) {i : V}
    (γ : AuxSourcePath G i) : ℝ :=
  auxWalkTime ω γ.toAuxWalk

lemma auxSourcePathTime_def {G : SimpleGraph V} (ω : AuxEdge G → ℝ) {i : V}
    (γ : AuxSourcePath G i) :
    auxSourcePathTime ω γ = auxWalkTime ω γ.toAuxWalk := (rfl)

@[simp, grind =]
lemma auxSourcePathTime_direct {G : SimpleGraph V} (ω : AuxEdge G → ℝ) (i : V) :
    auxSourcePathTime ω (AuxSourcePath.direct G i) = ω (AuxEdge.toSource G i) := by
  rw [auxSourcePathTime_def, AuxSourcePath.toAuxWalk_def]
  exact auxWalkTime_ofSimpleGraphWalk_nil ω i

/-- Decomposition of `auxSourcePathTime` into internal darts sum plus terminal source weight. -/
theorem auxSourcePathTime_eq_darts_sum {G : SimpleGraph V} (ω : AuxEdge G → ℝ) {i : V}
    (γ : AuxSourcePath G i) :
    auxSourcePathTime ω γ =
      (γ.2.1.darts.map fun d ↦ ω (AuxEdge.internal d.adj)).sum + ω (AuxEdge.toSource G γ.1) :=
  auxWalkTime_ofSimpleGraphWalk_eq_darts_sum ω γ.2.1

theorem auxSourcePathTime_const_mul {G : SimpleGraph V} (c : ℝ) (ω : AuxEdge G → ℝ) {i : V}
    (γ : AuxSourcePath G i) :
    auxSourcePathTime (fun e ↦ c * ω e) γ = c * auxSourcePathTime ω γ :=
  auxWalkTime_const_mul c ω γ.toAuxWalk

/-- Deterministic selection of a simple path minimizing `auxSourcePathTime ω` over a list. -/
noncomputable def selectMinSourcePath (G : SimpleGraph V) (i : V) (ω : AuxEdge G → ℝ) :
    List (AuxSourcePath G i) → AuxSourcePath G i
  | [] => AuxSourcePath.direct G i
  | γ :: rest =>
    let best := selectMinSourcePath G i ω rest
    if auxSourcePathTime ω γ ≤ auxSourcePathTime ω best then γ else best

@[simp, grind =]
lemma selectMinSourcePath_nil (G : SimpleGraph V) (i : V) (ω : AuxEdge G → ℝ) :
    selectMinSourcePath G i ω [] = AuxSourcePath.direct G i := (rfl)

@[simp, grind =]
lemma selectMinSourcePath_cons (G : SimpleGraph V) (i : V) (ω : AuxEdge G → ℝ)
    (γ : AuxSourcePath G i) (rest : List (AuxSourcePath G i)) :
    selectMinSourcePath G i ω (γ :: rest) =
      if auxSourcePathTime ω γ ≤ auxSourcePathTime ω (selectMinSourcePath G i ω rest) then γ
      else selectMinSourcePath G i ω rest := (rfl)

theorem auxSourcePathTime_selectMinSourcePath_le_of_mem (G : SimpleGraph V) (i : V)
    (ω : AuxEdge G → ℝ) (l : List (AuxSourcePath G i)) {γ : AuxSourcePath G i} (hγ : γ ∈ l) :
    auxSourcePathTime ω (selectMinSourcePath G i ω l) ≤ auxSourcePathTime ω γ := by
  induction l with
  | nil => nomatch hγ
  | cons a rest ih =>
    rw [selectMinSourcePath_cons]
    rcases List.mem_cons.mp hγ with rfl | hmem
    · split_ifs with hle <;> [exact le_rfl; exact (not_le.mp hle).le]
    · split_ifs with hle <;> [exact hle.trans (ih hmem); exact ih hmem]

section FinitePercolation

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The first-passage time $T(i, n_0) := \min_{\gamma : i \to n_0} T(\gamma)$ from node $i \in V$
to $n_0$ in the auxiliary graph $G'$ (equation (2)). -/
def auxPassageTime (i : V) (ω : AuxEdge G → ℝ) : ℝ :=
  Finset.univ.inf' (@Finset.univ_nonempty (AuxSourcePath G i) _ (AuxSourcePath.nonempty G i))
    (fun γ : AuxSourcePath G i ↦ auxSourcePathTime ω γ)

lemma auxPassageTime_def (i : V) (ω : AuxEdge G → ℝ) :
    auxPassageTime G i ω =
      Finset.univ.inf' (@Finset.univ_nonempty (AuxSourcePath G i) _ (AuxSourcePath.nonempty G i))
        (fun γ : AuxSourcePath G i ↦ auxSourcePathTime ω γ) :=
  (rfl)

/-- For every simple path $\gamma$ from $i$ to $n_0$, $T(i, n_0) \le T(\gamma)$. -/
theorem auxPassageTime_le (i : V) (ω : AuxEdge G → ℝ) (γ : AuxSourcePath G i) :
    auxPassageTime G i ω ≤ auxSourcePathTime ω γ :=
  Finset.inf'_le _ (Finset.mem_univ γ)

/-- $T(i, n_0)$ is at most the weight $\tau_{(i, n_0)}$ of the direct 1-hop edge $(i, n_0)$. -/
theorem auxPassageTime_le_toSource (i : V) (ω : AuxEdge G → ℝ) :
    auxPassageTime G i ω ≤ ω (AuxEdge.toSource G i) := by
  simpa using auxPassageTime_le G i ω (AuxSourcePath.direct G i)

/-- A simple path $\gamma^*$ from $i$ to $n_0$ realizing the minimum passage time $T(i, n_0)$. -/
noncomputable def auxMinimizingPath (i : V) (ω : AuxEdge G → ℝ) : AuxSourcePath G i :=
  selectMinSourcePath G i ω (Finset.univ : Finset (AuxSourcePath G i)).toList

lemma auxMinimizingPath_def (i : V) (ω : AuxEdge G → ℝ) :
    auxMinimizingPath G i ω =
      selectMinSourcePath G i ω (Finset.univ : Finset (AuxSourcePath G i)).toList := (rfl)

@[simp]
theorem auxSourcePathTime_auxMinimizingPath (i : V) (ω : AuxEdge G → ℝ) :
    auxSourcePathTime ω (auxMinimizingPath G i ω) = auxPassageTime G i ω := by
  apply le_antisymm
  · rw [auxPassageTime_def, Finset.le_inf'_iff]
    intro γ hγ
    exact auxSourcePathTime_selectMinSourcePath_le_of_mem G i ω _ (Finset.mem_toList.mpr hγ)
  · exact auxPassageTime_le G i ω (auxMinimizingPath G i ω)

/-- There exists a simple path $\gamma^*$ realizing $T(\gamma^*) = T(i, n_0)$. -/
theorem exists_auxSourcePathTime_eq_auxPassageTime (i : V) (ω : AuxEdge G → ℝ) :
    ∃ γ : AuxSourcePath G i, auxSourcePathTime ω γ = auxPassageTime G i ω :=
  ⟨auxMinimizingPath G i ω, auxSourcePathTime_auxMinimizingPath G i ω⟩

/-- If $\gamma$ is the unique simple path realizing $T(i, n_0)$, then
`auxMinimizingPath G i ω = γ`. -/
theorem auxMinimizingPath_eq_of_unique (i : V) (ω : AuxEdge G → ℝ) (γ : AuxSourcePath G i)
    (huniq : ∀ γ' : AuxSourcePath G i,
      auxSourcePathTime ω γ' = auxPassageTime G i ω → γ' = γ) :
    auxMinimizingPath G i ω = γ :=
  huniq (auxMinimizingPath G i ω) (auxSourcePathTime_auxMinimizingPath G i ω)

/-- The hopcount $H(i, n_0)$ from $i \in V$ to $n_0$ in $G'$: the number of edges in the
minimizing path. -/
noncomputable def auxHopCount (i : V) (ω : AuxEdge G → ℝ) : ℕ :=
  (auxMinimizingPath G i ω).hopLength

lemma auxHopCount_def (i : V) (ω : AuxEdge G → ℝ) :
    auxHopCount G i ω = (auxMinimizingPath G i ω).hopLength := (rfl)

theorem auxHopCount_pos (i : V) (ω : AuxEdge G → ℝ) :
    0 < auxHopCount G i ω :=
  (auxMinimizingPath G i ω).hopLength_pos

theorem auxHopCount_le_card (i : V) (ω : AuxEdge G → ℝ) :
    auxHopCount G i ω ≤ Fintype.card V :=
  (auxMinimizingPath G i ω).hopLength_le_card

end FinitePercolation

end AuxiliaryGraph

end Papers.arxiv_2501_13086
