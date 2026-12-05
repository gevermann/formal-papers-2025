module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Dehghan Tarzjani, Bhaskar
   Krishnamachari, "Computing the Saturation Throughput for Heterogeneous p-CSMA in a General
   Wireless Network", arXiv:2503.09869 (v1), https://arxiv.org/abs/2503.09869, DOI:
   https://doi.org/10.1109/ICCCN65249.2025.11133870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Heterogeneous p-CSMA on Conflict Graphs

This module defines the discrete-time heterogeneous $p$-persistent CSMA model on an arbitrary
finite simple conflict graph $G = (V, E)$, together with the renewal-theory throughput formulas
and the exact Markov-chain saturation throughput formula.

## Main declarations

* `Papers.arxiv_2503_09869.ValidProb`, `Papers.arxiv_2503_09869.StrictProb`: parameter
  domains $p_i \in [0, 1]$ and $p_i \in (0, 1)$ for node transmission probabilities.
* `Papers.arxiv_2503_09869.eligible`, `Papers.arxiv_2503_09869.transmits`,
  `Papers.arxiv_2503_09869.succeeds`: channel-sensing eligibility, transmission attempt, and
  collision-free successful transmission predicates.
* `Papers.arxiv_2503_09869.step`: deterministic state transition map $S(t+1) = f(S(t), tx(t))$.
* `Papers.arxiv_2503_09869.txWeight`, `Papers.arxiv_2503_09869.transMatrix`,
  `Papers.arxiv_2503_09869.succProb`: one-step Bernoulli vector weight, Markov transition
  probability matrix, and state-conditional successful transmission probability $R_i(s)$.
* `Papers.arxiv_2503_09869.saturationThroughput`: exact Markov saturation throughput
  $S_i = T \sum_s \pi(s) R_i(s)$.
* `Papers.arxiv_2503_09869.renewalClassicThroughput`,
  `Papers.arxiv_2503_09869.renewalApproxThroughput`: classic complete-graph renewal expression
  and neighborhood-based renewal approximation.

## Source correspondence

* `new_main.tex` Section III (`Problem Definition`, lines 185–198): conflict graph $G = (V, E)$,
  eligibility, collision-free success, and saturation throughput.
* `new_main.tex` Section IV (`eqREN1`, `eqREN2`, lines 228–245): renewal-theory expressions.
* `new_main.tex` Section V (`eqn:f_def`, `eqMarkov`, lines 268–291, 354–361): state vector
  $S(t) = (a_i(t))_{i \in V} \in \{0, \dots, T-1\}^V$, transition rule $f$, and $S_i$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_09869

noncomputable section

section Core

variable {V : Type*}

/-- Valid heterogeneous access probability vector: each node $i \in V$ has $p_i \in [0, 1]$. -/
def ValidProb (p : V → ℝ) : Prop :=
  ∀ i : V, p i ∈ Set.Icc (0 : ℝ) 1

@[simp]
lemma validProb_iff (p : V → ℝ) :
    ValidProb p ↔ ∀ i : V, 0 ≤ p i ∧ p i ≤ 1 :=
  Iff.rfl

/-- Strictly interior heterogeneous access probabilities: each node $i \in V$ has
$p_i \in (0, 1)$. -/
def StrictProb (p : V → ℝ) : Prop :=
  ∀ i : V, p i ∈ Set.Ioo (0 : ℝ) 1

@[simp]
lemma strictProb_iff (p : V → ℝ) :
    StrictProb p ↔ ∀ i : V, 0 < p i ∧ p i < 1 :=
  Iff.rfl

lemma StrictProb.validProb {p : V → ℝ} (hp : StrictProb p) : ValidProb p := by
  rw [validProb_iff]
  intro i
  obtain ⟨h0, h1⟩ := (strictProb_iff p).mp hp i
  exact ⟨h0.le, h1.le⟩

/-- Node $i$ is eligible to transmit in backoff state $s : V \to \mathrm{Fin}\, T$ iff
$s_i = 0$ and every neighbor $j$ of $i$ in the conflict graph $G$ also has $s_j = 0$. -/
def eligible (G : SimpleGraph V) {T : ℕ} [NeZero T] (s : V → Fin T) (i : V) : Prop :=
  s i = 0 ∧ ∀ j : V, G.Adj i j → s j = 0

@[simp]
lemma eligible_iff (G : SimpleGraph V) {T : ℕ} [NeZero T] (s : V → Fin T) (i : V) :
    eligible G s i ↔ s i = 0 ∧ ∀ j : V, G.Adj i j → s j = 0 :=
  Iff.rfl

/-- Every node is eligible in the all-zero state `0`. -/
lemma eligible_zero (G : SimpleGraph V) {T : ℕ} [NeZero T] (i : V) :
    eligible G (0 : V → Fin T) i :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Node $i$ transmits during a slot at state $s$ under binary decision vector $tx$ iff $i$ is
eligible to transmit and $tx_i = \mathrm{true}$. -/
def transmits (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) (i : V) : Prop :=
  eligible G s i ∧ tx i = true

@[simp]
lemma transmits_iff (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) (i : V) :
    transmits G s tx i ↔ eligible G s i ∧ tx i = true :=
  Iff.rfl

/-- Node $i$ achieves a successful transmission at state $s$ under $tx$ iff $i$ transmits and no
neighbor $j$ of $i$ transmits during the same slot. -/
def succeeds (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) (i : V) : Prop :=
  transmits G s tx i ∧ ∀ j : V, G.Adj i j → ¬ transmits G s tx j

@[simp]
lemma succeeds_iff (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) (i : V) :
    succeeds G s tx i ↔ transmits G s tx i ∧ ∀ j : V, G.Adj i j → ¬ transmits G s tx j :=
  Iff.rfl

/-- Equivalent characterization of collision-free success: $i$ is eligible with
$tx_i = \mathrm{true}$ and every eligible neighbor $j$ of $i$ has $tx_j = \mathrm{false}$. -/
lemma succeeds_iff_eligible_tx_false (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) (i : V) :
    succeeds G s tx i ↔
      eligible G s i ∧ tx i = true ∧ ∀ j : V, G.Adj i j → eligible G s j → tx j = false := by
  refine ⟨fun ⟨⟨hel, htx⟩, hno⟩ ↦ ⟨hel, htx, fun j hadj helj ↦ ?_⟩,
    fun ⟨hel, htx, hfalse⟩ ↦ ⟨⟨hel, htx⟩, fun j hadj ⟨helj, htxj⟩ ↦ by
      simp [hfalse j hadj helj] at htxj⟩⟩
  cases h : tx j with
  | false => rfl
  | true => exact False.elim (hno j hadj ⟨helj, h⟩)

/-- Deterministic state transition map $S(t+1) = f(S(t), tx(t))$: a transmitting node sets its
remaining busy counter to $T - 1$, while a non-transmitting node decrements $\max(0, s_i - 1)$. -/
def step (G : SimpleGraph V) {T : ℕ} [NeZero T]
    (s : V → Fin T) (tx : V → Bool) : V → Fin T :=
  fun i ↦
    let : Decidable (transmits G s tx i) := Classical.propDecidable _
    if transmits G s tx i then
      ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩
    else
      ⟨(s i).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s i).2⟩

lemma step_apply_of_transmits (G : SimpleGraph V) {T : ℕ} [NeZero T]
    {s : V → Fin T} {tx : V → Bool} {i : V} (h : transmits G s tx i) :
    step G s tx i = ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ := by
  unfold step
  exact ite_eq_left h

lemma step_apply_of_not_transmits (G : SimpleGraph V) {T : ℕ} [NeZero T]
    {s : V → Fin T} {tx : V → Bool} {i : V} (h : ¬ transmits G s tx i) :
    step G s tx i = ⟨(s i).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s i).2⟩ := by
  unfold step
  exact ite_eq_right h

/-- Stepping from any state with all transmission bits `false` decrements every coordinate. -/
lemma step_false (G : SimpleGraph V) {T : ℕ} [NeZero T] (s : V → Fin T) :
    step G s (fun _ ↦ false) =
      fun i ↦ ⟨(s i).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s i).2⟩ := by
  funext i
  exact step_apply_of_not_transmits G (by simp)

end Core

section FiniteNetwork

variable {V : Type*} [Fintype V]

/-- Joint Bernoulli probability weight $\prod_{i \in V} p_i^{tx_i} (1 - p_i)^{1 - tx_i}$ of a
binary transmission vector $tx : V \to \mathrm{Bool}$. -/
def txWeight (p : V → ℝ) (tx : V → Bool) : ℝ :=
  ∏ i : V, if tx i then p i else 1 - p i

lemma txWeight_apply (p : V → ℝ) (tx : V → Bool) :
    txWeight p tx = ∏ i : V, if tx i then p i else 1 - p i := by
  unfold txWeight; rfl

lemma txWeight_nonneg {p : V → ℝ} (hp : ValidProb p) (tx : V → Bool) :
    0 ≤ txWeight p tx := by
  rw [txWeight_apply]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := (validProb_iff p).mp hp i
  cases tx i <;> simp <;> linarith

lemma txWeight_pos {p : V → ℝ} (hp : StrictProb p) (tx : V → Bool) :
    0 < txWeight p tx := by
  rw [txWeight_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := (strictProb_iff p).mp hp i
  cases tx i <;> simp <;> linarith

/-- Extended neighborhood-based renewal-theory throughput approximation (`eqREN2`) for a conflict
graph $G$:
$$S_i = \frac{p_i \prod_{j \in N(i)}(1 - p_j) T}{\sigma (1 - p_i)\prod_{j \in N(i)}(1 - p_j) +
  (1 - \prod_{j \in N(i)}(1 - p_j)) T}.$$ -/
def renewalApproxThroughput (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (T σ : ℝ) (i : V) : ℝ :=
  let prodNbr := ∏ j ∈ G.neighborFinset i, (1 - p j)
  (p i * prodNbr * T) / (σ * (1 - p i) * prodNbr + (1 - prodNbr) * T)

lemma renewalApproxThroughput_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (T σ : ℝ) (i : V) :
    renewalApproxThroughput G p T σ i =
      (p i * (∏ j ∈ G.neighborFinset i, (1 - p j)) * T) /
        (σ * (1 - p i) * (∏ j ∈ G.neighborFinset i, (1 - p j)) +
          (1 - ∏ j ∈ G.neighborFinset i, (1 - p j)) * T) := by
  unfold renewalApproxThroughput; rfl

section DecidableVert

variable [DecidableEq V]

/-- One-step Markov chain transition matrix $P(s, s') = \mathbb{P}(S(t+1) = s' \mid S(t) = s)$
induced by the heterogeneous $p$-CSMA dynamics on conflict graph $G$ with packet duration $T$. -/
def transMatrix (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T] :
    Matrix (V → Fin T) (V → Fin T) ℝ :=
  fun s s' ↦ ∑ tx : V → Bool, if step G s tx = s' then txWeight p tx else 0

lemma transMatrix_apply (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (s s' : V → Fin T) :
    transMatrix G p T s s' =
      ∑ tx : V → Bool, if step G s tx = s' then txWeight p tx else 0 := by
  unfold transMatrix; rfl

/-- State-conditional one-slot successful transmission probability $R_i(s)$ of node $i$ given
current state $s$. -/
def succProb (G : SimpleGraph V) (p : V → ℝ) {T : ℕ} [NeZero T]
    (s : V → Fin T) (i : V) : ℝ :=
  let : DecidablePred (fun tx : V → Bool ↦ succeeds G s tx i) := Classical.decPred _
  ∑ tx : V → Bool, if succeeds G s tx i then txWeight p tx else 0

lemma succProb_apply (G : SimpleGraph V) (p : V → ℝ) {T : ℕ} [NeZero T]
    (s : V → Fin T) (i : V) :
    succProb G p s i =
      let : DecidablePred (fun tx : V → Bool ↦ succeeds G s tx i) := Classical.decPred _
      ∑ tx : V → Bool, if succeeds G s tx i then txWeight p tx else 0 := by
  unfold succProb; rfl

/-- Exact Markov-chain saturation throughput $S_i = T \sum_s \pi(s) R_i(s)$ of node $i$ under
stationary distribution $\pi$. -/
def saturationThroughput (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (π : (V → Fin T) → ℝ) (i : V) : ℝ :=
  (T : ℝ) * ∑ s : V → Fin T, π s * succProb G p s i

lemma saturationThroughput_apply (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (π : (V → Fin T) → ℝ) (i : V) :
    saturationThroughput G p T π i =
      (T : ℝ) * ∑ s : V → Fin T, π s * succProb G p s i := by
  unfold saturationThroughput; rfl

/-- Classic complete-graph renewal-theory saturation throughput formula (`eqREN1`):
$$S_i = \frac{p_i \prod_{j \neq i}(1 - p_j) T}{\sigma \prod_j (1 - p_j) +
  (1 - \prod_j (1 - p_j)) T}.$$ -/
def renewalClassicThroughput (p : V → ℝ) (T σ : ℝ) (i : V) : ℝ :=
  let prodAll := ∏ j : V, (1 - p j)
  let prodOther := ∏ j ∈ Finset.univ.erase i, (1 - p j)
  (p i * prodOther * T) / (σ * prodAll + (1 - prodAll) * T)

lemma renewalClassicThroughput_apply (p : V → ℝ) (T σ : ℝ) (i : V) :
    renewalClassicThroughput p T σ i =
      (p i * (∏ j ∈ Finset.univ.erase i, (1 - p j)) * T) /
        (σ * (∏ j : V, (1 - p j)) + (1 - ∏ j : V, (1 - p j)) * T) := by
  unfold renewalClassicThroughput; rfl

end DecidableVert

end FiniteNetwork

end

end Papers.arxiv_2503_09869
