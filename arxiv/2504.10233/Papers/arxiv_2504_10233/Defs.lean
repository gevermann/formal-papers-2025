module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinhuan Wang, Chengying Huan, Zhibin Wang,
   Chen Tian, Yuede Ji, Hang Liu, "Bingo: Radix-based Bias Factorization for Random Walk on
   Dynamic Graphs", arXiv:2504.10233, https://arxiv.org/abs/2504.10233, DOI:
   https://doi.org/10.1145/3689031.3717456. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Bingo: Radix-Based Bias Factorization

This module formalizes the foundational objects from Wang et al., *Bingo: Radix-based Bias
Factorization for Random Walk on Dynamic Graphs* (`arXiv:2504.10233`), Sections 2 and 4.1:

## Main definitions

* `Papers.arxiv_2504_10233.DynamicGraph`: discrete-time snapshot model of a dynamic graph
  `G^t = (V^t, E^t)` (Section 2.1, Definition 1, `main.tex:220-222`).
* `Papers.arxiv_2504_10233.DynamicWeightedGraph`: weighted dynamic graph and its per-snapshot
  biased random walk `Cslib.Probability.MarkovChain` (Section 2.1–2.3).
* `Papers.arxiv_2504_10233.node2vecFactor`: second-order `node2vec` transition bias factor
  `f(w, v)` (Section 2.2, Eq. (1), `main.tex:235-242`) and second-order `MarkovChain`.
* `Papers.arxiv_2504_10233.targetPMF`, `Papers.arxiv_2504_10233.targetNNRealPMF`:
  biased neighbor transition probability distribution `P(v_i) = w_i / ∑_j w_j`
  (Section 2.3, Eq. (2), `main.tex:250-253`).
* `Papers.arxiv_2504_10233.radixDecomp`, `Papers.arxiv_2504_10233.radixGroup`,
  `Papers.arxiv_2504_10233.groupWeight`, `Papers.arxiv_2504_10233.interGroupPMF`,
  `Papers.arxiv_2504_10233.intraGroupPMF`, `Papers.arxiv_2504_10233.bingoPMF`:
  binary radix-based bias decomposition and two-stage hierarchical sampling
  (Section 4.1, Eqs. (3)–(6), `main.tex:305-337`).

## Main results

* `Papers.arxiv_2504_10233.node2vec_edist_cases`: every 2-hop neighbor pair `(w, v)` along
  `w ~ u ~ v` has extended graph distance `0`, `1`, or `2`.
* `Papers.arxiv_2504_10233.sum_land_two_pow_eq`: binary radix reconstruction
  `∑_{k < K} (w &&& 2 ^ k) = w` for `w < 2 ^ K`.
* `Papers.arxiv_2504_10233.groupWeight_eq_card_mul_two_pow` and
  `Papers.arxiv_2504_10233.intraGroupPMF_apply_eq_bitand_div`: uniform intra-group sampling
  realizes Eq. (6), `P(v_i | p_k) = (w_i ∧ 2^k) / W(p_k)`.
-/

public section

namespace Papers.arxiv_2504_10233

open Finset
open scoped ENNReal NNReal

/-! ### Dynamic Graph Snapshot Model (Section 2.1, Definition 1) -/

/-- A dynamic graph in the discrete graph snapshot model (`main.tex:220-222`):
at each timestamp `t : ℕ`, `vertices t` is the finite vertex set `V^t` and `graph t` is the
edge relation `E^t` supported on `vertices t`. -/
@[ext]
structure DynamicGraph (V : Type*) where
  /-- Active finite vertex set `V^t` at timestamp `t`. -/
  vertices : ℕ → Finset V
  /-- Directed edge relation `E^t` at timestamp `t`. -/
  graph : ℕ → Digraph V
  /-- Every source endpoint of an edge at timestamp `t` belongs to `vertices t`. -/
  adj_mem_left : ∀ t u v, (graph t).Adj u v → u ∈ vertices t
  /-- Every target endpoint of an edge at timestamp `t` belongs to `vertices t`. -/
  adj_mem_right : ∀ t u v, (graph t).Adj u v → v ∈ vertices t

/-- A weighted dynamic graph equipping each snapshot of a `DynamicGraph` with edge biases
that vanish on non-edges (`main.tex:220-224`). -/
@[ext]
structure DynamicWeightedGraph (V : Type*) (W : Type*) [Zero W] extends DynamicGraph V where
  /-- Edge bias `w^t(u, v)` at timestamp `t`. -/
  weight : ℕ → V → V → W
  /-- Non-edges carry zero bias. -/
  weight_eq_zero_of_not_adj : ∀ t u v, ¬ (graph t).Adj u v → weight t u v = 0

/-! ### Target Weighted Transition Distributions (Section 2.3, Eq. (2)) -/

/-- Target biased transition probability distribution `P(v_i) = w_i / ∑_j w_j`
for natural-number biases `w` with positive total bias (`main.tex:250-253`, Eq. (2)). -/
noncomputable def targetPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (hpos : 0 < ∑ j, w j) :
    PMF ι :=
  PMF.ofFintype (fun i ↦ (w i : ℝ≥0∞) / ((∑ j, w j : ℕ) : ℝ≥0∞)) (by
    have h0 : ((∑ j, w j : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
    have htop : ((∑ j, w j : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact ENNReal.mul_inv_cancel h0 htop)

/-- Pointwise evaluation of `targetPMF` in `ℝ≥0∞`. -/
@[simp]
theorem targetPMF_apply {ι : Type*} [Fintype ι] (w : ι → ℕ) (hpos : 0 < ∑ j, w j) (i : ι) :
    targetPMF w hpos i = (w i : ℝ≥0∞) / ((∑ j, w j : ℕ) : ℝ≥0∞) := by
  rw [targetPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `targetPMF` as a real ratio matching Eq. (2) (`main.tex:251`). -/
theorem targetPMF_apply_toReal {ι : Type*} [Fintype ι] (w : ι → ℕ) (hpos : 0 < ∑ j, w j)
    (i : ι) :
    (targetPMF w hpos i).toReal = (w i : ℝ) / ∑ j, (w j : ℝ) := by
  rw [targetPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_sum]

/-- An element belongs to the support of `targetPMF w hpos` iff its bias is nonzero. -/
theorem mem_support_targetPMF_iff {ι : Type*} [Fintype ι] (w : ι → ℕ) (hpos : 0 < ∑ j, w j)
    (i : ι) :
    i ∈ (targetPMF w hpos).support ↔ w i ≠ 0 := by
  rw [PMF.mem_support_iff, targetPMF_apply]
  have htop : ((∑ j, w j : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [ne_eq, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero, htop, or_false]

/-- Target biased transition probability distribution `P(v_i) = w_i / ∑_j w_j`
for nonnegative real biases `w : ι → ℝ≥0` with positive total bias (`main.tex:250-253`). -/
noncomputable def targetNNRealPMF {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (hpos : 0 < ∑ j, w j) : PMF ι :=
  PMF.ofFintype (fun i ↦ (w i : ℝ≥0∞) / ((∑ j, w j : ℝ≥0) : ℝ≥0∞)) (by
    have h0 : ((∑ j, w j : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
    have htop : ((∑ j, w j : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum : ∑ i, (w i : ℝ≥0∞) = ((∑ j, w j : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    rw [hsum]
    exact ENNReal.mul_inv_cancel h0 htop)

/-- Pointwise evaluation of `targetNNRealPMF` in `ℝ≥0∞`. -/
@[simp]
theorem targetNNRealPMF_apply {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hpos : 0 < ∑ j, w j)
    (i : ι) :
    targetNNRealPMF w hpos i = (w i : ℝ≥0∞) / ((∑ j, w j : ℝ≥0) : ℝ≥0∞) := by
  rw [targetNNRealPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `targetNNRealPMF` as a real ratio matching Eq. (2). -/
theorem targetNNRealPMF_apply_toReal {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (hpos : 0 < ∑ j, w j) (i : ι) :
    (targetNNRealPMF w hpos i).toReal = (w i : ℝ) / ∑ j, (w j : ℝ) := by
  rw [targetNNRealPMF_apply, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_sum]

/-- An element belongs to the support of `targetNNRealPMF w hpos` iff its bias is nonzero. -/
theorem mem_support_targetNNRealPMF_iff {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (hpos : 0 < ∑ j, w j) (i : ι) :
    i ∈ (targetNNRealPMF w hpos).support ↔ w i ≠ 0 := by
  rw [PMF.mem_support_iff, targetNNRealPMF_apply]
  have htop : ((∑ j, w j : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  simp only [ne_eq, ENNReal.div_eq_zero_iff, ENNReal.coe_eq_zero, htop, or_false]

/-- Natural-number `targetPMF` agrees with `targetNNRealPMF` after casting weights to `ℝ≥0`. -/
theorem targetPMF_eq_targetNNRealPMF {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (hpos : 0 < ∑ j, w j) :
    targetPMF w hpos =
      targetNNRealPMF (fun i ↦ (w i : ℝ≥0)) (by exact_mod_cast hpos) := by
  ext i
  simp only [targetPMF_apply, targetNNRealPMF_apply, ENNReal.coe_natCast, ← Nat.cast_sum]

/-- Scaling all nonnegative real biases by any positive factor `c > 0` leaves the target
transition distribution unchanged (used in floating-point amortization, Section 4.3). -/
theorem targetNNRealPMF_scale {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hpos : 0 < ∑ j, w j)
    {c : ℝ≥0} (hc : 0 < c) :
    targetNNRealPMF (fun i ↦ c * w i) (by rw [← Finset.mul_sum]; exact mul_pos hc hpos) =
      targetNNRealPMF w hpos := by
  ext i
  rw [targetNNRealPMF_apply, targetNNRealPMF_apply, ← Finset.mul_sum]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.mul_div_mul_left _ _ hc0 hctop]

/-! ### Biased Random Walks and Node2vec (Section 2.2) -/

/-- The biased random walk `MarkovChain` on snapshot `t` of a natural-weighted dynamic graph.
Vertices with zero outgoing bias stay put, matching `Cslib.Probability.MarkovChain.randomWalk`. -/
noncomputable def DynamicWeightedGraph.randomWalk {V : Type*} [Fintype V]
    (G : DynamicWeightedGraph V ℕ) (t : ℕ) : Cslib.Probability.MarkovChain V where
  step u :=
    if h : 0 < ∑ v, G.weight t u v then targetPMF (G.weight t u) h else PMF.pure u

/-- Pointwise transition probability of `DynamicWeightedGraph.randomWalk` at a vertex with
positive outgoing weight. -/
theorem DynamicWeightedGraph.randomWalk_apply {V : Type*} [Fintype V]
    (G : DynamicWeightedGraph V ℕ) (t : ℕ) {u : V} (hu : 0 < ∑ v, G.weight t u v) (v : V) :
    G.randomWalk t u v = (G.weight t u v : ℝ≥0∞) / ((∑ x, G.weight t u x : ℕ) : ℝ≥0∞) := by
  change (if h : 0 < ∑ x, G.weight t u x then targetPMF (G.weight t u) h else PMF.pure u) v = _
  rw [dite_eq_left hu, targetPMF_apply]

/-- At a vertex with positive outgoing weight, the transition law of `G.randomWalk t` from `u`
is `targetPMF (G.weight t u) hu`. -/
theorem DynamicWeightedGraph.randomWalk_step_eq_targetPMF {V : Type*} [Fintype V]
    (G : DynamicWeightedGraph V ℕ) (t : ℕ) {u : V} (hu : 0 < ∑ v, G.weight t u v) :
    G.randomWalk t u = targetPMF (G.weight t u) hu := by
  change (if h : 0 < ∑ x, G.weight t u x then targetPMF (G.weight t u) h else PMF.pure u) = _
  exact dite_eq_left hu

/-- At a vertex with zero total outgoing weight, `G.randomWalk t` stays at `u`. -/
theorem DynamicWeightedGraph.randomWalk_step_of_sum_eq_zero {V : Type*} [Fintype V]
    (G : DynamicWeightedGraph V ℕ) (t : ℕ) {u : V} (hu : ∑ v, G.weight t u v = 0) :
    G.randomWalk t u = PMF.pure u := by
  change (if h : 0 < ∑ x, G.weight t u x then targetPMF (G.weight t u) h else PMF.pure u) = _
  rw [dite_eq_right (by omega)]

/-- Second-order `node2vec` bias multiplier `f(w, v)` (`main.tex:235-242`, Eq. (1)) on an
undirected graph `G` with hyperparameters `p, q : ℝ≥0`, using `G.edist` so unreachable pairs
are never conflated with distance `0`. -/
noncomputable def node2vecFactor {V : Type*} (G : SimpleGraph V) (p q : ℝ≥0) (w v : V) : ℝ≥0 := by
  classical
  exact if G.edist w v = 0 then p⁻¹
    else if G.edist w v = 1 then 1
    else if G.edist w v = 2 then q⁻¹
    else 0

/-- At distance `0` (`v = w`), `node2vecFactor` equals `1 / p`. -/
theorem node2vecFactor_of_eq {V : Type*} (G : SimpleGraph V) (p q : ℝ≥0) (w : V) :
    node2vecFactor G p q w w = p⁻¹ := by
  classical
  simp [node2vecFactor]

/-- At distance `1` (`G.Adj w v`), `node2vecFactor` equals `1`. -/
theorem node2vecFactor_of_adj {V : Type*} (G : SimpleGraph V) (p q : ℝ≥0) {w v : V}
    (h : G.Adj w v) :
    node2vecFactor G p q w v = 1 := by
  classical
  have h1 : G.edist w v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h
  simp [node2vecFactor, h1]

/-- At distance `2` (`G.edist w v = 2`), `node2vecFactor` equals `1 / q`. -/
theorem node2vecFactor_of_edist_two {V : Type*} (G : SimpleGraph V) (p q : ℝ≥0) {w v : V}
    (h : G.edist w v = 2) :
    node2vecFactor G p q w v = q⁻¹ := by
  classical
  simp [node2vecFactor, h]

/-- Whenever `w ~ u` and `u ~ v` in `G`, the extended distance `G.edist w v` is `0`, `1`, or `2`,
so the three cases of Eq. (1) (`main.tex:235-242`) are exhaustive. -/
theorem node2vec_edist_cases {V : Type*} (G : SimpleGraph V) {w u v : V}
    (hwu : G.Adj w u) (huv : G.Adj u v) :
    G.edist w v = 0 ∨ G.edist w v = 1 ∨ G.edist w v = 2 := by
  by_cases hEq : w = v
  · left; exact SimpleGraph.edist_eq_zero_iff.mpr hEq
  · by_cases hAdj : G.Adj w v
    · right; left; exact SimpleGraph.edist_eq_one_iff_adj.mpr hAdj
    · right; right
      exact SimpleGraph.edist_eq_two_iff.mpr ⟨hEq, hAdj, ⟨u, hwu, huv.symm⟩⟩

/-- Second-order `node2vec` random walk on state pairs `(w, u)` (previous vertex `w`, current
vertex `u`) of a weighted undirected graph `G`, multiplying neighbor weights by
`node2vecFactor G p q w v` and normalizing (`main.tex:233-244`). -/
noncomputable def node2vecMarkovChain {V : Type*} [Fintype V] (G : SimpleGraph V)
    (edgeWeight : V → V → ℝ≥0) (p q : ℝ≥0) : Cslib.Probability.MarkovChain (V × V) where
  step s :=
    let wNext : V → ℝ≥0 := fun v ↦ edgeWeight s.2 v * node2vecFactor G p q s.1 v
    if h : 0 < ∑ v, wNext v then
      (targetNNRealPMF wNext h).map (fun v ↦ (s.2, v))
    else
      PMF.pure s

/-! ### Binary Radix-Based Bias Decomposition (Section 4.1, Eqs. (3)–(6)) -/

/-- Bitwise AND with a power of two selects `2 ^ k` if bit `k` is set and `0` otherwise. -/
theorem nat_land_two_pow (w k : ℕ) : w &&& 2 ^ k = if w.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hwk : w.testBit k
  · simp only [hwk, ↓reduceIte, Nat.testBit_two_pow]
    by_cases hkj : k = j
    · subst hkj; simp [hwk]
    · simp [hkj]
  · simp only [hwk, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp [hwk]
    · simp [hkj]

/-- `w &&& 2 ^ k ≠ 0` iff bit `k` of `w` is `true`. -/
theorem nat_land_two_pow_ne_zero_iff (w k : ℕ) : w &&& 2 ^ k ≠ 0 ↔ w.testBit k = true := by
  rw [nat_land_two_pow]
  by_cases h : w.testBit k
  · simp [h]
  · simp [h]

/-- `w &&& 2 ^ k` equals `2 ^ k` when nonzero and `0` otherwise. -/
theorem nat_land_two_pow_eq_ite_ne_zero (w k : ℕ) :
    w &&& 2 ^ k = if w &&& 2 ^ k ≠ 0 then 2 ^ k else 0 := by
  rw [nat_land_two_pow]
  by_cases h : w.testBit k
  · simp [h]
  · simp [h]

/-- Summing `w &&& 2 ^ k` over `k < K` recovers `w % 2 ^ K`. -/
theorem sum_land_two_pow_eq_mod (w K : ℕ) :
    ∑ k ∈ Finset.range K, (w &&& 2 ^ k) = w % 2 ^ K := by
  induction K generalizing w with
  | zero => simp [Nat.mod_one]
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have h0 : w &&& 2 ^ 0 = w % 2 := by
      rw [nat_land_two_pow, pow_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h]
    have hshift : ∀ k, w &&& 2 ^ (k + 1) = 2 * ((w / 2) &&& 2 ^ k) := by
      intro k
      rw [nat_land_two_pow, nat_land_two_pow, Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    simp_rw [hshift]
    rw [← Finset.mul_sum, ih (w / 2), h0, pow_succ']
    have hlt : 2 * (w / 2 % 2 ^ K) + w % 2 < 2 * 2 ^ K := by
      have h1 : w / 2 % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
      have h2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hdecomp : w = 2 * 2 ^ K * (w / 2 / 2 ^ K) + (2 * (w / 2 % 2 ^ K) + w % 2) := by
      have h1 : 2 * (w / 2) + w % 2 = w := Nat.div_add_mod w 2
      have h2 : 2 ^ K * (w / 2 / 2 ^ K) + w / 2 % 2 ^ K = w / 2 :=
        Nat.div_add_mod (w / 2) (2 ^ K)
      calc w = 2 * (w / 2) + w % 2 := h1.symm
        _ = 2 * (2 ^ K * (w / 2 / 2 ^ K) + w / 2 % 2 ^ K) + w % 2 := by rw [h2]
        _ = 2 * 2 ^ K * (w / 2 / 2 ^ K) + (2 * (w / 2 % 2 ^ K) + w % 2) := by ring
    conv_rhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Binary radix reconstruction: for `w < 2 ^ K`, `∑_{k < K} (w &&& 2 ^ k) = w`. -/
theorem sum_land_two_pow_eq (w K : ℕ) (hw : w < 2 ^ K) :
    ∑ k ∈ Finset.range K, (w &&& 2 ^ k) = w := by
  rw [sum_land_two_pow_eq_mod, Nat.mod_eq_of_lt hw]

/-- `Fin K`-indexed binary radix reconstruction: `∑ k : Fin K, (w &&& 2 ^ k.val) = w`. -/
theorem sum_fin_land_two_pow_eq (w K : ℕ) (hw : w < 2 ^ K) :
    ∑ k : Fin K, (w &&& 2 ^ k.val) = w := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ w &&& 2 ^ k) K]
  exact sum_land_two_pow_eq w K hw

/-- Radix decomposition set `D(w) = {2^k | w ∧ 2^k ≠ 0, k = 0, ..., K - 1}`
(`main.tex:307-310`, Eq. (3)). -/
def radixDecomp (K w : ℕ) : Finset ℕ :=
  ((Finset.range K).filter (fun k ↦ w &&& 2 ^ k ≠ 0)).image (fun k ↦ 2 ^ k)

/-- Popcount `popc(w)` below bit width `K`: the number of set bits of `w` in `{0, ..., K - 1}`
(`main.tex:479`). -/
def popcount (K w : ℕ) : ℕ :=
  ((Finset.range K).filter (fun k ↦ w &&& 2 ^ k ≠ 0)).card

/-- Bit-width `K = ⌊log₂ M⌋ + 1` sufficient to represent every bias `w ≤ M` (`main.tex:442`). -/
def bitWidth (M : ℕ) : ℕ := Nat.log 2 M + 1

/-- Every bias `w ≤ M` strictly fits in `bitWidth M` bits: `w < 2 ^ bitWidth M`. -/
theorem lt_two_pow_bitWidth {w M : ℕ} (hw : w ≤ M) : w < 2 ^ bitWidth M := by
  exact lt_of_le_of_lt hw (Nat.lt_pow_succ_log_self (by decide) M)

/-- The cardinality of `radixDecomp K w` equals `popcount K w`. -/
theorem card_radixDecomp_eq_popcount (K w : ℕ) : (radixDecomp K w).card = popcount K w := by
  rw [radixDecomp, popcount, Finset.card_image_of_injective]
  intro a b hab
  exact Nat.pow_right_injective (by decide) hab

/-- `popcount K w` never exceeds the number of radix groups `K` (`main.tex:479`). -/
theorem popcount_le (K w : ℕ) : popcount K w ≤ K := by
  calc popcount K w ≤ (Finset.range K).card := Finset.card_filter_le _ _
    _ = K := Finset.card_range K

/-- `popcount K w` expressed as an indicator sum over `Fin K`. -/
theorem popcount_eq_sum_ite (K w : ℕ) :
    popcount K w = ∑ k : Fin K, if w &&& 2 ^ k.val ≠ 0 then 1 else 0 := by
  rw [popcount, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]

/-- Bit-width `bitWidth M` equals `Nat.log 2 M + 1`. -/
theorem bitWidth_eq (M : ℕ) : bitWidth M = Nat.log 2 M + 1 := by rfl

/-- Membership characterization for `radixDecomp K w`. -/
theorem mem_radixDecomp_iff (K w x : ℕ) :
    x ∈ radixDecomp K w ↔ ∃ k < K, w &&& 2 ^ k ≠ 0 ∧ 2 ^ k = x := by
  simp [radixDecomp, and_assoc]

/-- Summing all elements of `radixDecomp K w` recovers `w` when `w < 2 ^ K`. -/
theorem sum_radixDecomp_eq (K w : ℕ) (hw : w < 2 ^ K) :
    ∑ x ∈ radixDecomp K w, x = w := by
  rw [radixDecomp, Finset.sum_image (fun a _ b _ hab ↦ Nat.pow_right_injective (by decide) hab)]
  have hsum :
      ∑ k ∈ (Finset.range K).filter (fun k ↦ w &&& 2 ^ k ≠ 0), 2 ^ k =
        ∑ k ∈ Finset.range K, (w &&& 2 ^ k) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ (nat_land_two_pow_eq_ite_ne_zero w k).symm
  rw [hsum]
  exact sum_land_two_pow_eq w K hw

/-- The `k`-th radix group `G_k = {i | w_i ∧ 2^k ≠ 0}` of neighbors contributing to bit
position `k` (`main.tex:311-319`). -/
def radixGroup {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) : Finset ι :=
  Finset.univ.filter (fun i ↦ w i &&& 2 ^ k ≠ 0)

/-- Membership characterization for `radixGroup w k`. -/
@[simp]
theorem mem_radixGroup_iff {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) (i : ι) :
    i ∈ radixGroup w k ↔ w i &&& 2 ^ k ≠ 0 := by
  simp [radixGroup]

/-- Reorganized group weight `W(p_k) = ∑_i (w_i ∧ 2^k)` (`main.tex:314-317`, Eq. (4)). -/
def groupWeight {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) : ℕ :=
  ∑ i, (w i &&& 2 ^ k)

/-- Group weight `W(p_k)` equals `|G_k| · 2^k`, since every member contributes exactly `2^k`. -/
theorem groupWeight_eq_card_mul_two_pow {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) :
    groupWeight w k = (radixGroup w k).card * 2 ^ k := by
  rw [groupWeight, radixGroup]
  trans (∑ i : ι, if w i &&& 2 ^ k ≠ 0 then 2 ^ k else 0)
  · exact Finset.sum_congr rfl fun i _ ↦ nat_land_two_pow_eq_ite_ne_zero (w i) k
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- A radix group has positive weight iff it is nonempty. -/
theorem groupWeight_pos_iff {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) :
    0 < groupWeight w k ↔ (radixGroup w k).Nonempty := by
  rw [groupWeight_eq_card_mul_two_pow, Nat.mul_pos_iff_of_pos_right (by positivity),
    Finset.card_pos]

/-- The sum of all group weights `∑_{k < K} W(p_k)` preserves the total bias `∑_i w_i`
(`main.tex:351`). -/
theorem sum_groupWeight_eq_sum {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) :
    ∑ k : Fin K, groupWeight w k.val = ∑ i, w i := by
  simp_rw [groupWeight]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_fin_land_two_pow_eq (w i) K (hbound i)

/-- Stage (i) inter-group sampling distribution `P(p_k) = W(p_k) / ∑_j W(p_j)`
(`main.tex:324-327`, Eq. (5)). -/
noncomputable def interGroupPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) : PMF (Fin K) :=
  targetPMF (fun k : Fin K ↦ groupWeight w k.val)
    (by rwa [sum_groupWeight_eq_sum w K hbound])

/-- Pointwise evaluation of `interGroupPMF` in `ℝ≥0∞`. -/
@[simp]
theorem interGroupPMF_apply {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) (k : Fin K) :
    interGroupPMF w K hbound hpos k =
      (groupWeight w k.val : ℝ≥0∞) / ((∑ j : Fin K, groupWeight w j.val : ℕ) : ℝ≥0∞) := by
  rw [interGroupPMF, targetPMF_apply]

/-- Every group in the support of `interGroupPMF` is nonempty. -/
theorem radixGroup_nonempty_of_mem_support_interGroupPMF {ι : Type*} [Fintype ι]
    {w : ι → ℕ} {K : ℕ} {hbound : ∀ i, w i < 2 ^ K} {hpos : 0 < ∑ j, w j}
    {k : Fin K} (hk : k ∈ (interGroupPMF w K hbound hpos).support) :
    (radixGroup w k.val).Nonempty := by
  rw [interGroupPMF, mem_support_targetPMF_iff] at hk
  exact (groupWeight_pos_iff w k.val).mp (Nat.pos_of_ne_zero hk)

/-- Stage (ii) intra-group sampling distribution: uniform sampling over the nonempty radix
group `G_k` via `Cslib.Probability.PMF.uniformOfFinset` (`main.tex:329-337`, Eq. (6)). -/
noncomputable def intraGroupPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ)
    (hne : (radixGroup w k).Nonempty) : PMF ι :=
  Cslib.Probability.PMF.uniformOfFinset (radixGroup w k) hne

/-- Uniform intra-group sampling satisfies Eq. (6) (`main.tex:335`):
`P(v_i | p_k) = (w_i ∧ 2^k) / W(p_k)`. -/
theorem intraGroupPMF_apply_eq_bitand_div {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ)
    (hne : (radixGroup w k).Nonempty) (i : ι) :
    intraGroupPMF w k hne i = ((w i &&& 2 ^ k : ℕ) : ℝ≥0∞) / (groupWeight w k : ℕ) := by
  rw [intraGroupPMF, Cslib.Probability.PMF.uniformOfFinset_apply, groupWeight_eq_card_mul_two_pow]
  simp only [mem_radixGroup_iff]
  have h2pos : (0 : ℕ) < 2 ^ k := by positivity
  have h2ne0 : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast h2pos.ne'
  have h2top : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  by_cases hi : w i &&& 2 ^ k ≠ 0
  · have hval : w i &&& 2 ^ k = 2 ^ k := by
      rw [nat_land_two_pow_eq_ite_ne_zero, ite_eq_left hi]
    rw [ite_eq_left hi, hval, Nat.cast_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by exact_mod_cast hne.card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2top, mul_one]
  · push Not at hi
    simp [hi]

/-- Bingo's two-stage hierarchical sampling distribution: sample radix group `k` from
`interGroupPMF`, then sample a neighbor uniformly from `radixGroup w k` (`main.tex:322-337`). -/
noncomputable def bingoPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) : PMF ι :=
  (interGroupPMF w K hbound hpos).bindOnSupport fun k hk ↦
    intraGroupPMF w k.val (radixGroup_nonempty_of_mem_support_interGroupPMF hk)

/-- Support characterization for `interGroupPMF`. -/
theorem mem_support_interGroupPMF_iff {ι : Type*} [Fintype ι] {w : ι → ℕ} {K : ℕ}
    {hbound : ∀ i, w i < 2 ^ K} {hpos : 0 < ∑ j, w j} (k : Fin K) :
    k ∈ (interGroupPMF w K hbound hpos).support ↔ groupWeight w k.val ≠ 0 :=
  mem_support_targetPMF_iff _ _ k

/-- Pointwise evaluation of `intraGroupPMF` as a uniform probability on `radixGroup w k`. -/
theorem intraGroupPMF_apply {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ)
    (hne : (radixGroup w k).Nonempty) (i : ι) :
    intraGroupPMF w k hne i =
      if w i &&& 2 ^ k ≠ 0 then ((radixGroup w k).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [intraGroupPMF, Cslib.Probability.PMF.uniformOfFinset_apply]
  simp only [mem_radixGroup_iff]

/-- Pointwise expansion of `bingoPMF` as a finite sum over the `K` radix groups
(`main.tex:345-347`, Eq. (7)). -/
theorem bingoPMF_apply {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) (i : ι) :
    bingoPMF w K hbound hpos i =
      ∑ k : Fin K, interGroupPMF w K hbound hpos k *
        if hk : 0 < groupWeight w k.val then
          intraGroupPMF w k.val ((groupWeight_pos_iff w k.val).mp hk) i
        else 0 := by
  rw [bingoPMF, PMF.bindOnSupport_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hgw : 0 < groupWeight w k.val
  · have hsupp : k ∈ (interGroupPMF w K hbound hpos).support :=
      (mem_support_interGroupPMF_iff k).mpr hgw.ne'
    have hne0 : interGroupPMF w K hbound hpos k ≠ 0 := (PMF.mem_support_iff _ _).mp hsupp
    rw [dite_eq_right hne0, dite_eq_left hgw]
  · have hgw0 : groupWeight w k.val = 0 := Nat.eq_zero_of_not_pos hgw
    have h0 : interGroupPMF w K hbound hpos k = 0 := by
      rw [interGroupPMF_apply, hgw0, Nat.cast_zero, ENNReal.zero_div]
    rw [dite_eq_left h0, dite_eq_right hgw]

/-- Real-valued inter-group transition probability `P(p_k) = W(p_k) / ∑_j W(p_j)` (Eq. (5)). -/
noncomputable def groupProbReal {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ) (k : Fin K) : ℝ :=
  (groupWeight w k.val : ℝ) / ∑ j : Fin K, (groupWeight w j.val : ℝ)

/-- Real-valued intra-group conditional probability `P(v_i | p_k) = (w_i ∧ 2^k) / W(p_k)`
(Eq. (6)). -/
noncomputable def intraGroupProbReal {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) (i : ι) : ℝ :=
  ((w i &&& 2 ^ k : ℕ) : ℝ) / (groupWeight w k : ℝ)

/-- Evaluation of `groupProbReal` as a real ratio matching Eq. (5). -/
theorem groupProbReal_eq {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ) (k : Fin K) :
    groupProbReal w K k = (groupWeight w k.val : ℝ) / ∑ j : Fin K, (groupWeight w j.val : ℝ) := by
  rfl

/-- Evaluation of `intraGroupProbReal` as a real ratio matching Eq. (6). -/
theorem intraGroupProbReal_eq {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) (i : ι) :
    intraGroupProbReal w k i = ((w i &&& 2 ^ k : ℕ) : ℝ) / (groupWeight w k : ℝ) := by
  rfl

/-- Evaluation of `groupWeight` as the sum of bitwise-AND sub-biases matching Eq. (4). -/
theorem groupWeight_eq_sum {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) :
    groupWeight w k = ∑ i, (w i &&& 2 ^ k) := by
  rfl

end Papers.arxiv_2504_10233
