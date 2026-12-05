module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Papers.arxiv_2511_23175.OverestimationAM

/-!
# Network Traffic Engineering Case Study (Section 4)

This module formalizes Section 4 of Chandra and Tawarmalani (`arXiv:2511.23175v1`,
`Manuscript.tex`, lines 2676–3436):

- **Network traffic engineering model on canonical `Graph V E`** (`TrafficNetwork`,
  `TrafficNetwork.avail`): capacitated graph $G(V, E)$ with source–destination demand pairs $P$,
  tunnel sets $R$ with link subsets `tunnelEdges`, failure scenarios $Q$ with probability
  distribution `IsProbDist prob` and failed links `failedEdges`, and binary tunnel availability
  $Y_{tq} \in \{0, 1\}$.
- **Polytope `(25a)`–`(25d)` (`NteRow`, `nteMatrixA`, `nteMatrixB`, `nteRhs`, `ntePolytope`)**:
  embedding the traffic engineering feasible region $\mathcal{X}_T$ directly into `jointPolytope`,
  establishing convexity, closedness, nonemptiness, loss-fraction bounds $T_q \in [0, 1]$, and
  unconditional `BddBelow` bounds for VaR, $\mathbb{E}_{\alpha - \gamma}$, RLT, LP relaxation, and
  CVaR objectives.
- **Exact VaR IP and under/over-estimators (`(24)`, `(26)`, `U1`, `U2`, `O1` `(27)`, `O2`
  `(28)`, `O3`)**:
  - `nteVarStar` and `nteVarIpFeasible` (`M = 1`): exact equivalence `nteVarStar_eq_sInf_ip`.
  - `U1` (`nteVarLpRelaxFeasible`, `nteU1Star`): LP relaxation underestimate
    `nteU1Star ≤ nteVarStar`.
  - `U2` (`nteU2Star`): tightened RLT `(R_I)` underestimate `rltStar ≤ nteU2Star ≤ nteVarStar`.
  - `O1` (`nteCvarLpFeasible`, `nteCvarLpObj`, `nteO1Star`): Rockafellar–Uryasev CVaR LP `(27)`
    and `nteVarStar ≤ nteO1Star`.
  - `O2` (`nteO2Star`): shifted RLT overestimate `(28)` (`nteVarStar ≤ nteO2Star`).
  - `O3` (`nteO3Star`): alternating-minimization overestimate `nteVarStar ≤ nuStar ≤ nteO3Star ≤
    nteO1Star`, together with monotonicity in $\delta'$ (`nteO3_nuStar_mono`).
- **Concrete 3-node witness (`triGraph`, `triNetwork`, `triNetwork_estimator_separation`)**:
  computes exact optimal values on a capacitated 3-node triangle network at $\gamma = 17/20$,
  proving `nteU1Star = 0 < nteVarStar = 1/2 = nteO3Star < nteO2Star = 3/4 < nteO1Star = 5/6`.

## Main declarations

* `Papers.«arxiv-2511.23175».TrafficNetwork`, `TrafficNetwork.avail`, `ntePolytope`: Section 4.1
  network traffic engineering model and constraints `(25a)`–`(25d)`.
* `Papers.«arxiv-2511.23175».nteVarStar`, `nteVarIpFeasible`, `nteVarStar_eq_sInf_ip`: Equations
  `(24)` and `(26)` (`M = 1`).
* `Papers.«arxiv-2511.23175».nteU1Star`, `nteU1Star_le_nteVarStar`, `nteU2Star`,
  `nteU2Star_sandwich`: underestimates `U1` and `U2`.
* `Papers.«arxiv-2511.23175».nteO1Star`, `nteO1Star_eq_sInf_finCVaR`, `nteVarStar_le_nteO1Star`,
  `nteO2Star`, `nteVarStar_le_nteO2Star`, `nteO3Star`, `nteO3_sandwich`, `nteO3_nuStar_mono`:
  overestimates `O1` (`(27)`), `O2` (`(28)`), and `O3`.
* `Papers.«arxiv-2511.23175».triGraph`, `triNetwork`, `triNetwork_estimator_separation`:
  concrete non-degenerate separation witness across all estimators.

## Source correspondence

* Network model and Table 3 loss (`\label{section_NTE_formulation}`, lines 2747–2760):
  `TrafficNetwork`, `TrafficNetwork.avail`.
* Problem `(24)` and Polytope `(25a)`–`(25d)` (`\label{eq:Var_evaluate}`,
  `\label{eq:Network_polytope}`, lines 2766–2779): `nteVarStar`, `ntePolytope`.
* IP `(26)` (`\label{eq:IP_network_engg_Var_min}`, lines 2785–2791):
  `nteVarIpFeasible`, `nteVarStar_eq_sInf_ip`.
* Underestimates `U1`–`U2` and Overestimates `O1`–`O3` (`\label{U1}`, `\label{U2}`, `\label{O1}`,
  `\label{O2}`, `\label{O3}`, `(27)`, `(28)`, lines 2801–2842, 3422–3426):
  `nteU1Star`, `nteU2Star`, `nteO1Star`, `nteO2Star`, `nteO3Star`.

## Formalization notes

* Overestimate `O3` (`\label{O3}`, lines 2838–2840) invokes Algorithm 2 (`\label{Algo:alter_min}`),
  so `nteO3Star` uses the repaired CVaR initialization from `OverestimationAM`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2511_23175

/-! ### Network traffic engineering model and polytope `(25a)`–`(25d)` -/

section NteModelAndPolytope

/-- Network traffic engineering instance on an underlying `Graph V E`, with source–destination
demand pairs `P`, tunnels `R`, link capacities `cap`, and probabilistic link-failure states `Q`. -/
@[ext]
structure TrafficNetwork (V E P R Q : Type*) [Fintype Q] where
  /-- Underlying network topology graph `G(V, E)`. -/
  graph : Graph V E
  /-- Source node of each demand pair `k ∈ P`. -/
  src : P → V
  /-- Destination node of each demand pair `k ∈ P`. -/
  dst : P → V
  /-- Every demand source belongs to `graph.vertexSet`. -/
  src_mem : ∀ k, src k ∈ graph.vertexSet
  /-- Every demand destination belongs to `graph.vertexSet`. -/
  dst_mem : ∀ k, dst k ∈ graph.vertexSet
  /-- Demand pair `k ∈ P` served by each tunnel `t ∈ R`. -/
  pairOf : R → P
  /-- Link subset forming each tunnel `t ∈ R`. -/
  tunnelEdges : R → Finset E
  /-- Every tunnel link belongs to `graph.edgeSet`. -/
  tunnelEdges_subset : ∀ t e, e ∈ tunnelEdges t → e ∈ graph.edgeSet
  /-- Positive traffic demand `d_k > 0` for each pair `k ∈ P`. -/
  demand : P → ℝ
  /-- Positivity of every demand `d_k`. -/
  demand_pos : ∀ k, 0 < demand k
  /-- Nonnegative capacity `c_e ≥ 0` for each link `e ∈ E`. -/
  cap : E → ℝ
  /-- Nonnegativity of every link capacity `c_e`. -/
  cap_nonneg : ∀ e, 0 ≤ cap e
  /-- Failure-scenario probability weights `p_q` on `Q`. -/
  prob : Q → ℝ
  /-- `prob` is a probability distribution on `Q`. -/
  isProbDist : IsProbDist prob
  /-- Set of failed links `L_q` in scenario `q ∈ Q`. -/
  failedEdges : Q → Finset E
  /-- Every failed link belongs to `graph.edgeSet`. -/
  failedEdges_subset : ∀ q e, e ∈ failedEdges q → e ∈ graph.edgeSet

variable {V E P R Q : Type*}

/-- Binary tunnel availability indicator `Y_{tq} ∈ {0, 1}`: equals `1` if tunnel `t` is disjoint
from `N.failedEdges q`, and `0` otherwise. -/
def TrafficNetwork.avail [Fintype Q] [DecidableEq E] (N : TrafficNetwork V E P R Q)
    (t : R) (q : Q) : ℝ :=
  if Disjoint (N.tunnelEdges t) (N.failedEdges q) then 1 else 0

/-- Unfolding identity for `TrafficNetwork.avail`. -/
lemma TrafficNetwork.avail_def [Fintype Q] [DecidableEq E] (N : TrafficNetwork V E P R Q)
    (t : R) (q : Q) :
    N.avail t q = if Disjoint (N.tunnelEdges t) (N.failedEdges q) then 1 else 0 :=
  rfl

/-- `N.avail t q = 1` iff tunnel `t` shares no failed edge with scenario `q`. -/
@[simp, grind =]
lemma TrafficNetwork.avail_eq_one_iff [Fintype Q] [DecidableEq E] (N : TrafficNetwork V E P R Q)
    (t : R) (q : Q) :
    N.avail t q = 1 ↔ Disjoint (N.tunnelEdges t) (N.failedEdges q) := by
  rw [TrafficNetwork.avail_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `N.avail t q = 0` iff tunnel `t` contains a failed edge in scenario `q`. -/
@[simp, grind =]
lemma TrafficNetwork.avail_eq_zero_iff [Fintype Q] [DecidableEq E] (N : TrafficNetwork V E P R Q)
    (t : R) (q : Q) :
    N.avail t q = 0 ↔ ¬ Disjoint (N.tunnelEdges t) (N.failedEdges q) := by
  rw [TrafficNetwork.avail_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Nonnegativity `0 ≤ N.avail t q`. -/
lemma TrafficNetwork.avail_nonneg [Fintype Q] [DecidableEq E] (N : TrafficNetwork V E P R Q)
    (t : R) (q : Q) : 0 ≤ N.avail t q := by
  rw [TrafficNetwork.avail_def]; split_ifs <;> norm_num

/-- Upper bound `N.avail t q ≤ 1`. -/
lemma TrafficNetwork.avail_le_one [Fintype Q] [DecidableEq E] (N : TrafficNetwork V E P R Q)
    (t : R) (q : Q) : N.avail t q ≤ 1 := by
  rw [TrafficNetwork.avail_def]; split_ifs <;> norm_num

/-- Row index type encoding demand-loss (`P × Q`), link-capacity (`E`), tunnel-nonnegativity
(`R`), and loss-fraction bounds (`Q ⊕ Q`) in matrix inequality form `A x + B T ≤ c`. -/
abbrev NteRow (E P R Q : Type*) := (P × Q) ⊕ E ⊕ R ⊕ Q ⊕ Q

/-- Routing-allocation matrix `A` for the linear network traffic engineering constraints. -/
noncomputable def nteMatrixA [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    (N : TrafficNetwork V E P R Q) : Matrix (NteRow E P R Q) R ℝ :=
  Matrix.of fun r t ↦
    match r with
    | .inl (k, q) => if N.pairOf t = k then -(N.avail t q / N.demand k) else 0
    | .inr (.inl e) => if e ∈ N.tunnelEdges t then 1 else 0
    | .inr (.inr (.inl t')) => if t = t' then -1 else 0
    | .inr (.inr (.inr _)) => 0

/-- Unfolding identity for `nteMatrixA`. -/
lemma nteMatrixA_apply [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    (N : TrafficNetwork V E P R Q) (r : NteRow E P R Q) (t : R) :
    nteMatrixA N r t =
      match r with
      | .inl (k, q) => if N.pairOf t = k then -(N.avail t q / N.demand k) else 0
      | .inr (.inl e) => if e ∈ N.tunnelEdges t then 1 else 0
      | .inr (.inr (.inl t')) => if t = t' then -1 else 0
      | .inr (.inr (.inr _)) => 0 :=
  rfl

/-- Scenario-loss matrix `B` for the linear network traffic engineering constraints. -/
def nteMatrixB [Fintype Q] [DecidableEq Q] (N : TrafficNetwork V E P R Q) :
    Matrix (NteRow E P R Q) Q ℝ :=
  let _ := N
  Matrix.of fun r q ↦
    match r with
    | .inl (_, q') => if q = q' then -1 else 0
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (.inl q'))) => if q = q' then -1 else 0
    | .inr (.inr (.inr (.inr q'))) => if q = q' then 1 else 0

/-- Unfolding identity for `nteMatrixB`. -/
lemma nteMatrixB_apply [Fintype Q] [DecidableEq Q] (N : TrafficNetwork V E P R Q)
    (r : NteRow E P R Q) (q : Q) :
    nteMatrixB N r q =
      match r with
      | .inl (_, q') => if q = q' then -1 else 0
      | .inr (.inl _) => 0
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr (.inl q'))) => if q = q' then -1 else 0
      | .inr (.inr (.inr (.inr q'))) => if q = q' then 1 else 0 :=
  rfl

/-- Right-hand side vector `c` for the linear network traffic engineering constraints. -/
def nteRhs [Fintype Q] (N : TrafficNetwork V E P R Q) : NteRow E P R Q → ℝ
  | .inl _ => -1
  | .inr (.inl e) => N.cap e
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr _))) => 1

/-- Unfolding identity for `nteRhs`. -/
lemma nteRhs_apply [Fintype Q] (N : TrafficNetwork V E P R Q) (r : NteRow E P R Q) :
    nteRhs N r =
      match r with
      | .inl _ => -1
      | .inr (.inl e) => N.cap e
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr (.inl _))) => 0
      | .inr (.inr (.inr (.inr _))) => 1 := by
  rcases r with ⟨k, q⟩ | e | t | q | q <;> rfl

/-- Traffic engineering polytope $\mathcal{X}_T$, realized as
`jointPolytope (nteMatrixA N) (nteMatrixB N) (nteRhs N)`. -/
noncomputable def ntePolytope [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) : Set ((R → ℝ) × (Q → ℝ)) :=
  jointPolytope (nteMatrixA N) (nteMatrixB N) (nteRhs N)

/-- Unfolding identity for `ntePolytope`. -/
lemma ntePolytope_def [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) :
    ntePolytope N = jointPolytope (nteMatrixA N) (nteMatrixB N) (nteRhs N) :=
  rfl

/-- Explicit membership characterization of `ntePolytope N` in terms of demand satisfaction,
edge capacities, nonnegativity, and scenario loss bounds `[0, 1]`. -/
@[simp, grind =]
theorem mem_ntePolytope_iff [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] {N : TrafficNetwork V E P R Q} {z : (R → ℝ) × (Q → ℝ)} :
    z ∈ ntePolytope N ↔
      (∀ k q, 1 - (∑ t ∈ Finset.univ.filter (fun t ↦ N.pairOf t = k),
        z.1 t * N.avail t q) / N.demand k ≤ z.2 q) ∧
      (∀ e, (∑ t ∈ Finset.univ.filter (fun t ↦ e ∈ N.tunnelEdges t), z.1 t) ≤ N.cap e) ∧
      (∀ t, 0 ≤ z.1 t) ∧
      (∀ q, z.2 q ∈ Set.Icc (0 : ℝ) 1) := by
  rw [ntePolytope_def, mem_jointPolytope_iff]
  have hrow_a : ∀ k q,
      (nteMatrixA N *ᵥ z.1 + nteMatrixB N *ᵥ z.2) (.inl (k, q)) =
        -((∑ t ∈ Finset.univ.filter (fun t ↦ N.pairOf t = k),
          z.1 t * N.avail t q) / N.demand k) - z.2 q := fun k q ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, nteMatrixA_apply, nteMatrixB_apply,
      ite_mul, zero_mul, neg_mul, one_mul, div_eq_mul_inv]
    have hq_sum : (∑ x : Q, if x = q then -z.2 x else 0) = -z.2 q := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpt : (∑ t, if N.pairOf t = k then -(N.avail t q * (N.demand k)⁻¹ * z.1 t) else 0) =
        -((∑ t, if N.pairOf t = k then z.1 t * N.avail t q else 0) * (N.demand k)⁻¹) := by
      calc (∑ t, if N.pairOf t = k then -(N.avail t q * (N.demand k)⁻¹ * z.1 t) else 0)
          = ∑ t, -((if N.pairOf t = k then z.1 t * N.avail t q else 0) * (N.demand k)⁻¹) :=
              Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
        _ = -(∑ t, (if N.pairOf t = k then z.1 t * N.avail t q else 0) * (N.demand k)⁻¹) := by
              rw [Finset.sum_neg_distrib]
        _ = -((∑ t, if N.pairOf t = k then z.1 t * N.avail t q else 0) * (N.demand k)⁻¹) := by
              rw [← Finset.sum_mul]
    rw [hpt, hq_sum, ← Finset.sum_filter]
    ring
  have hrow_b : ∀ e,
      (nteMatrixA N *ᵥ z.1 + nteMatrixB N *ᵥ z.2) (.inr (.inl e)) =
        ∑ t ∈ Finset.univ.filter (fun t ↦ e ∈ N.tunnelEdges t), z.1 t := fun e ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, nteMatrixA_apply, nteMatrixB_apply,
      zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_filter]
  have hrow_c : ∀ t,
      (nteMatrixA N *ᵥ z.1 + nteMatrixB N *ᵥ z.2) (.inr (.inr (.inl t))) = -z.1 t := fun t ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, nteMatrixA_apply, nteMatrixB_apply,
      zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hrow_d1 : ∀ q,
      (nteMatrixA N *ᵥ z.1 + nteMatrixB N *ᵥ z.2) (.inr (.inr (.inr (.inl q)))) = -z.2 q :=
    fun q ↦ by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, nteMatrixA_apply, nteMatrixB_apply,
        zero_mul, Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  have hrow_d2 : ∀ q,
      (nteMatrixA N *ᵥ z.1 + nteMatrixB N *ᵥ z.2) (.inr (.inr (.inr (.inr q)))) = z.2 q :=
    fun q ↦ by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, nteMatrixA_apply, nteMatrixB_apply,
        zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  constructor
  · intro h
    refine ⟨fun k q ↦ ?_, fun e ↦ ?_, fun t ↦ ?_, fun q ↦ ⟨?_, ?_⟩⟩
    · have hk := h (.inl (k, q))
      rw [hrow_a, nteRhs_apply] at hk
      linarith
    · have he := h (.inr (.inl e))
      rw [hrow_b, nteRhs_apply] at he
      exact he
    · have ht := h (.inr (.inr (.inl t)))
      rw [hrow_c, nteRhs_apply] at ht
      linarith
    · have hq := h (.inr (.inr (.inr (.inl q))))
      rw [hrow_d1, nteRhs_apply] at hq
      linarith
    · have hq := h (.inr (.inr (.inr (.inr q))))
      rw [hrow_d2, nteRhs_apply] at hq
      exact hq
  · rintro ⟨ha, hb, hc, hd⟩ (⟨k, q⟩ | e | t | q | q)
    · rw [hrow_a, nteRhs_apply]; linarith [ha k q]
    · rw [hrow_b, nteRhs_apply]; exact hb e
    · rw [hrow_c, nteRhs_apply]; linarith [hc t]
    · rw [hrow_d1, nteRhs_apply]; linarith [(hd q).1]
    · rw [hrow_d2, nteRhs_apply]; exact (hd q).2

/-- Convexity of `ntePolytope N`. -/
theorem convex_ntePolytope [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) : Convex ℝ (ntePolytope N) :=
  convex_jointPolytope (nteMatrixA N) (nteMatrixB N) (nteRhs N)

/-- Closedness of `ntePolytope N`. -/
theorem isClosed_ntePolytope [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) : IsClosed (ntePolytope N) :=
  isClosed_jointPolytope (nteMatrixA N) (nteMatrixB N) (nteRhs N)

/-- Nonemptiness of `ntePolytope N`, witnessed by zero routing `(0, fun _ ↦ 1)`. -/
theorem nonempty_ntePolytope [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) :
    (ntePolytope N).Nonempty := by
  refine ⟨(0, fun _ ↦ 1), mem_ntePolytope_iff.mpr ⟨fun k q ↦ ?_, fun e ↦ ?_, fun _ ↦ le_rfl,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩⟩
  · simp
  · simpa [Pi.zero_apply] using N.cap_nonneg e

/-- Every `(x, T) ∈ ntePolytope N` has loss fractions `T q ∈ [0, 1]`. -/
lemma ntePolytope_snd_mem_Icc [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] {N : TrafficNetwork V E P R Q} {z : (R → ℝ) × (Q → ℝ)}
    (hz : z ∈ ntePolytope N) (q : Q) : z.2 q ∈ Set.Icc (0 : ℝ) 1 :=
  ((mem_ntePolytope_iff.mp hz).2.2.2 q)

end NteModelAndPolytope

/-! ### Unconditional lower-boundedness and Section 4 optimization formulations -/

section NteEstimators

variable {V E P R Q : Type*}

/-- Every `z ∈ ntePolytope N` satisfies `finVaR N.prob γ z.2 ∈ [0, 1]` for `γ ∈ (0, 1]`. -/
lemma finVaR_mem_Icc_of_ntePolytope [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] {N : TrafficNetwork V E P R Q} {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {z : (R → ℝ) × (Q → ℝ)} (hz : z ∈ ntePolytope N) :
    finVaR N.prob γ z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have : Nonempty Q := N.isProbDist.nonempty
  refine ⟨?_, ?_⟩
  · refine le_csInf ?_ fun η hη ↦ ?_
    · refine ⟨1, ?_⟩
      change γ ≤ finCdf N.prob z.2 1
      rw [finCdf_apply]
      have hsum : ∑ q : Q, {q | z.2 q ≤ 1}.indicator N.prob q = ∑ q : Q, N.prob q :=
        Finset.sum_congr rfl fun q _ ↦
          Set.indicator_of_mem (ntePolytope_snd_mem_Icc hz q).2 N.prob
      rwa [hsum, N.isProbDist.sum_eq_one]
    · by_contra! hlt
      have hcdf0 : finCdf N.prob z.2 η = 0 := by
        rw [finCdf_apply]
        exact Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem
          (fun hle ↦ hlt.not_ge ((ntePolytope_snd_mem_Icc hz q).1.trans hle)) N.prob
      have hle : γ ≤ finCdf N.prob z.2 η := hη
      linarith
  · exact (finVaR_le_sup' N.isProbDist ⟨hγ0, hγ1⟩ z.2).trans
      (Finset.sup'_le _ _ fun q _ ↦ (ntePolytope_snd_mem_Icc hz q).2)

/-- Unconditional lower boundedness of `finVaR N.prob γ` on `ntePolytope N` (`0 ≤ ...`). -/
lemma bddBelow_nteVar [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    BddBelow ((fun z : (R → ℝ) × (Q → ℝ) ↦ finVaR N.prob γ z.2) '' ntePolytope N) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (finVaR_mem_Icc_of_ntePolytope hγ0 hγ1 hz).1

/-- Unconditional lower boundedness of `discRangeExp N.prob α γ` on `ntePolytope N` (`0 ≤ ...`). -/
lemma bddBelow_nteDiscRangeExp [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {α γ : ℝ} (hα0 : 0 ≤ α)
    (hαγ : α < γ) (hγ1 : γ ≤ 1) :
    BddBelow ((fun z : (R → ℝ) × (Q → ℝ) ↦ discRangeExp N.prob α γ z.2) '' ntePolytope N) := by
  have : Nonempty Q := N.isProbDist.nonempty
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hγpos : 0 < γ := hα0.trans_lt hαγ
  have h0_nn : 0 ≤ discRangeExp N.prob 0 γ z.2 := by
    obtain ⟨w', hw', _, _, hPγ, _⟩ :=
      exists_optimal_discTailIntegral N.isProbDist ⟨hγpos.le, hγ1⟩ z.2
    have htail0 : discTailIntegral N.prob 0 z.2 = ∑ q, z.2 q * N.prob q := by
      rw [discTailIntegral_eq_mul_finCVaR N.isProbDist ⟨le_rfl, zero_lt_one⟩ z.2, sub_zero,
        one_mul, finCVaR_of_nonpos N.prob le_rfl]
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    have hle_tail : discTailIntegral N.prob γ z.2 ≤ discTailIntegral N.prob 0 z.2 := by
      rw [← hPγ, htail0]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [mul_right_comm]
      exact mul_le_of_le_one_right (mul_nonneg (ntePolytope_snd_mem_Icc hz q).1
        (N.isProbDist.nonneg q)) (hw'.1 q).2
    rw [discRangeExp_def, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hγpos.le) (sub_nonneg.mpr hle_tail)
  exact h0_nn.trans (discRangeExp_mono_left' N.isProbDist le_rfl hα0 hαγ hγ1 z.2)

/-- Unconditional lower boundedness of the first-level RLT relaxation on `ntePolytope N`:
every `u ∈ rltFeasible N.prob γ (nteMatrixA N) (nteMatrixB N) (nteRhs N)` satisfies
`-(1 - γ) / (γ - α) ≤ rltObj N.prob α γ u`. -/
lemma bddBelow_nteRlt [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ)
    (hγ1 : γ ≤ 1) :
    BddBelow (rltObj N.prob α γ ''
      rltFeasible N.prob γ (nteMatrixA N) (nteMatrixB N) (nteRhs N)) := by
  refine ⟨-(1 - γ) / (γ - α), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr (hαγ.le.trans hγ1)
  have hpos : 0 < γ - α := sub_pos.mpr hαγ
  have hXT : u.1 ∈ ntePolytope N := hu.1
  have hst : u.2.1 ∈ stPolytope N.prob u.1.2 := hu.2.1
  have hw' : u.2.2.1 ∈ weightPolytope N.prob γ := hu.2.2.1
  have hR7 := hu.2.2.2.2.2.2.2.2.2.1
  have hst_nn : 0 ≤ (1 - α) * u.2.1.1 + ∑ q, u.2.1.2 q := by
    rcases le_or_gt 0 u.2.1.1 with hs | hs
    · exact add_nonneg (mul_nonneg h1α hs) (Finset.sum_nonneg fun q _ ↦ hst.2 q)
    · have hsum : -u.2.1.1 ≤ ∑ q, u.2.1.2 q := by
        have hpt : ∀ q, 0 ≤ u.2.1.2 q + u.2.1.1 * N.prob q := fun q ↦
          (mul_nonneg (N.isProbDist.nonneg q) (ntePolytope_snd_mem_Icc hXT q).1).trans (hst.1 q)
        have htot := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ hpt q
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, N.isProbDist.sum_eq_one, mul_one] at htot
        linarith
      have hαs : 0 ≤ -α * u.2.1.1 :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα0) hs.le
      linarith
  have hdiag : ∑ q, u.2.2.2.1 q q * N.prob q ≤ 1 - γ := by
    have hpt : ∀ q, u.2.2.2.1 q q ≤ u.2.2.1 q := fun q ↦ by
      have hr7 := hR7 (.inr (.inr (.inr (.inr q)))) q
      simp only [nteMatrixA_apply, nteMatrixB_apply, nteRhs_apply, zero_mul, Finset.sum_const_zero,
        zero_add, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr7
      linarith
    calc ∑ q, u.2.2.2.1 q q * N.prob q
        ≤ ∑ q, u.2.2.1 q * N.prob q :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hpt q) (N.isProbDist.nonneg q)
      _ = 1 - γ := hw'.2
  rw [rltObj_def, Finset.sum_sub_distrib, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
  linarith

/-- Unconditional lower boundedness of the tightened RLT relaxation on `ntePolytope N`. -/
lemma bddBelow_nteTightenedRlt [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {α γ : ℝ} (hα0 : 0 ≤ α)
    (hαγ : α < γ) (hγ1 : γ ≤ 1) :
    BddBelow (rltObj N.prob α γ ''
      tightenedRltFeasible N.prob γ (nteMatrixA N) (nteMatrixB N) (nteRhs N)) := by
  obtain ⟨b, hb⟩ := bddBelow_nteRlt N hα0 hαγ hγ1
  exact ⟨b, fun _ ⟨u, hu, h⟩ ↦
    h ▸ hb ⟨u, tightenedRltFeasible_subset_rltFeasible N.isProbDist.nonneg _ _ _ _ hu, rfl⟩⟩

/-- Optimal VaR loss objective $\varrho^* = \min_{(x, T) \in \mathcal{X}_T} \mathrm{VaR}_\gamma[T]$
over `ntePolytope N`. -/
noncomputable def nteVarStar [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) : ℝ :=
  varStar N.prob γ (ntePolytope N)

/-- Unfolding identity for `nteVarStar`. -/
lemma nteVarStar_def [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    nteVarStar N γ = varStar N.prob γ (ntePolytope N) :=
  rfl

/-- Mixed-integer programming feasible set for network VaR minimization, obtained from
`varBigMFeasible` with $M = 1$. -/
noncomputable def nteVarIpFeasible [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    Set ((Q → ℝ) × ℝ × ((R → ℝ) × (Q → ℝ))) :=
  varBigMFeasible N.prob γ (ntePolytope N) 1

/-- Unfolding identity for `nteVarIpFeasible`. -/
lemma nteVarIpFeasible_def [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    nteVarIpFeasible N γ = varBigMFeasible N.prob γ (ntePolytope N) 1 :=
  rfl

/-- Exact Big-`M` IP equivalence: setting $M = 1$ yields
`nteVarStar N γ = sInf ((fun q ↦ q.2.1) '' nteVarIpFeasible N γ)` for all `γ ∈ (0, 1]`. -/
theorem nteVarStar_eq_sInf_ip [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) :
    nteVarStar N γ = sInf ((fun q ↦ q.2.1) '' nteVarIpFeasible N γ) := by
  refine varStar_eq_sInf_varBigM N.isProbDist hγ0 hγ1 (nonempty_ntePolytope N)
    (bddBelow_nteVar N hγ0 hγ1) fun z hz q ↦ ?_
  have hTq := (ntePolytope_snd_mem_Icc hz q).2
  have hVaR := (finVaR_mem_Icc_of_ntePolytope hγ0 hγ1 hz).1
  linarith

/-- Feasible set of the LP relaxation `U1` of `nteVarIpFeasible`, replacing binary
indicators `z_q ∈ {0, 1}` with `z_q ∈ [0, 1]`. -/
def nteVarLpRelaxFeasible [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    Set ((Q → ℝ) × ℝ × ((R → ℝ) × (Q → ℝ))) :=
  {q | q.2.2 ∈ ntePolytope N ∧ (∀ s, q.1 s ∈ Set.Icc (0 : ℝ) 1) ∧
    γ ≤ ∑ s, q.1 s * N.prob s ∧ ∀ s, q.2.2.2 s ≤ q.2.1 + (1 - q.1 s)}

/-- Membership characterization for `nteVarLpRelaxFeasible`. -/
@[simp, grind =]
lemma mem_nteVarLpRelaxFeasible_iff [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] {N : TrafficNetwork V E P R Q} {γ : ℝ}
    {q : (Q → ℝ) × ℝ × ((R → ℝ) × (Q → ℝ))} :
    q ∈ nteVarLpRelaxFeasible N γ ↔
      q.2.2 ∈ ntePolytope N ∧ (∀ s, q.1 s ∈ Set.Icc (0 : ℝ) 1) ∧
        γ ≤ ∑ s, q.1 s * N.prob s ∧ ∀ s, q.2.2.2 s ≤ q.2.1 + (1 - q.1 s) :=
  Iff.rfl

/-- Optimal value of the LP relaxation underestimate `U1`. -/
noncomputable def nteU1Star [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) : ℝ :=
  sInf ((fun q ↦ q.2.1) '' nteVarLpRelaxFeasible N γ)

/-- Unfolding identity for `nteU1Star`. -/
lemma nteU1Star_def [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    nteU1Star N γ = sInf ((fun q ↦ q.2.1) '' nteVarLpRelaxFeasible N γ) :=
  rfl

/-- Convexity of the `U1` LP relaxation feasible set `nteVarLpRelaxFeasible N γ`. -/
theorem convex_nteVarLpRelaxFeasible [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    Convex ℝ (nteVarLpRelaxFeasible N γ) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_nteVarLpRelaxFeasible_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨convex_ntePolytope N hq₁.1 hq₂.1 ha hb hab,
    fun s ↦ convex_Icc (0 : ℝ) 1 (hq₁.2.1 s) (hq₂.2.1 s) ha hb hab, ?_, fun s ↦ ?_⟩
  · have hsum : ∑ s, (a * q₁.1 s + b * q₂.1 s) * N.prob s =
        a * (∑ s, q₁.1 s * N.prob s) + b * (∑ s, q₂.1 s * N.prob s) := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    calc γ = a * γ + b * γ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (∑ s, q₁.1 s * N.prob s) + b * (∑ s, q₂.1 s * N.prob s) :=
          add_le_add (mul_le_mul_of_nonneg_left hq₁.2.2.1 ha)
            (mul_le_mul_of_nonneg_left hq₂.2.2.1 hb)
  · have h1 := mul_le_mul_of_nonneg_left (hq₁.2.2.2 s) ha
    have h2 := mul_le_mul_of_nonneg_left (hq₂.2.2.2 s) hb
    linear_combination h1 + h2 + hab

/-- Unconditional lower boundedness of `U1` (`-1 ≤ a`). -/
lemma bddBelow_nteVarLpRelax [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    BddBelow ((fun q ↦ q.2.1) '' nteVarLpRelaxFeasible N γ) := by
  obtain ⟨s₀⟩ := N.isProbDist.nonempty
  refine ⟨-1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hT := (ntePolytope_snd_mem_Icc hq.1 s₀).1
  have hq1 := (hq.2.1 s₀).1
  linarith [hq.2.2.2 s₀]

/-- LP relaxation lower bound: `nteU1Star N γ ≤ nteVarStar N γ`. -/
theorem nteU1Star_le_nteVarStar [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) :
    nteU1Star N γ ≤ nteVarStar N γ := by
  rw [nteU1Star_def, nteVarStar_eq_sInf_ip N hγ0 hγ1]
  have hne : (nteVarIpFeasible N γ).Nonempty := by
    obtain ⟨z, hz⟩ := nonempty_ntePolytope N
    exact ⟨(fun _ ↦ 1, 1, z), hz, fun _ ↦ Or.inr rfl,
      by simp [N.isProbDist.sum_eq_one, hγ1], fun s ↦ by
        simpa using (ntePolytope_snd_mem_Icc hz s).2⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  have hmem : q ∈ nteVarLpRelaxFeasible N γ :=
    ⟨hq.1, fun s ↦ (hq.2.1 s).mem_Icc, hq.2.2.1, fun s ↦ by simpa using hq.2.2.2 s⟩
  exact csInf_le (bddBelow_nteVarLpRelax N γ) ⟨q, hmem, rfl⟩

/-- Optimal value of the tightened RLT convex underestimate `U2`. -/
noncomputable def nteU2Star [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (α γ : ℝ) : ℝ :=
  tightenedRltStar N.prob α γ (nteMatrixA N) (nteMatrixB N) (nteRhs N)

/-- Unfolding identity for `nteU2Star`. -/
lemma nteU2Star_def [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) (α γ : ℝ) :
    nteU2Star N α γ = tightenedRltStar N.prob α γ (nteMatrixA N) (nteMatrixB N) (nteRhs N) :=
  rfl

/-- Convexity of the tightened RLT feasible set for `ntePolytope N`. -/
theorem convex_nteTightenedRltFeasible [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    Convex ℝ (tightenedRltFeasible N.prob γ (nteMatrixA N) (nteMatrixB N) (nteRhs N)) :=
  convex_tightenedRltFeasible N.prob γ (nteMatrixA N) (nteMatrixB N) (nteRhs N)

/-- Tightened RLT underestimate sandwich: for `algoAlpha N.isProbDist hγ0 hγ1 hb ≤ α < γ ≤ 1`,
`rltStar ≤ nteU2Star N α γ ≤ nteVarStar N γ`. -/
theorem nteU2Star_sandwich [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) {α : ℝ}
    (hα_lo : algoAlpha N.isProbDist hγ0 hγ1 hb ≤ α) (hα_hi : α < γ) :
    rltStar N.prob α γ (nteMatrixA N) (nteMatrixB N) (nteRhs N) ≤ nteU2Star N α γ ∧
      nteU2Star N α γ ≤ nteVarStar N γ :=
  tightenedRltStar_sandwich_varStar N.isProbDist hγ0 hγ1 hb hα_lo hα_hi (nonempty_ntePolytope N)
    (bddBelow_nteRlt N ((algoAlpha_pos N.isProbDist hγ0 hγ1 hb).le.trans hα_lo) hα_hi hγ1)

/-- Rockafellar–Uryasev CVaR LP feasible set for overestimate `O1`. -/
def nteCvarLpFeasible [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) :
    Set (ℝ × ((R → ℝ) × (Q → ℝ)) × (Q → ℝ)) :=
  {q | q.2.1 ∈ ntePolytope N ∧ (∀ s, q.2.1.2 s - q.1 ≤ q.2.2 s) ∧ ∀ s, 0 ≤ q.2.2 s}

/-- Membership characterization for `nteCvarLpFeasible`. -/
@[simp, grind =]
lemma mem_nteCvarLpFeasible_iff [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] {N : TrafficNetwork V E P R Q}
    {q : ℝ × ((R → ℝ) × (Q → ℝ)) × (Q → ℝ)} :
    q ∈ nteCvarLpFeasible N ↔
      q.2.1 ∈ ntePolytope N ∧ (∀ s, q.2.1.2 s - q.1 ≤ q.2.2 s) ∧ ∀ s, 0 ≤ q.2.2 s :=
  Iff.rfl

/-- Objective function `η + (1 - γ)⁻¹ ∑ φ_q p_q` of the CVaR LP. -/
noncomputable def nteCvarLpObj [Fintype Q] (N : TrafficNetwork V E P R Q) (γ : ℝ)
    (q : ℝ × ((R → ℝ) × (Q → ℝ)) × (Q → ℝ)) : ℝ :=
  q.1 + (1 - γ)⁻¹ * ∑ s, q.2.2 s * N.prob s

/-- Unfolding identity for `nteCvarLpObj`. -/
lemma nteCvarLpObj_def [Fintype Q] (N : TrafficNetwork V E P R Q) (γ : ℝ)
    (q : ℝ × ((R → ℝ) × (Q → ℝ)) × (Q → ℝ)) :
    nteCvarLpObj N γ q = q.1 + (1 - γ)⁻¹ * ∑ s, q.2.2 s * N.prob s :=
  rfl

/-- Optimal value $\varrho^*_{\mathrm{CVaR}}$ of the CVaR LP overestimate `O1`. -/
noncomputable def nteO1Star [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) : ℝ :=
  sInf (nteCvarLpObj N γ '' nteCvarLpFeasible N)

/-- Unfolding identity for `nteO1Star`. -/
lemma nteO1Star_def [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) (γ : ℝ) :
    nteO1Star N γ = sInf (nteCvarLpObj N γ '' nteCvarLpFeasible N) :=
  rfl

/-- Convexity of `nteCvarLpFeasible N`. -/
theorem convex_nteCvarLpFeasible [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) :
    Convex ℝ (nteCvarLpFeasible N) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_nteCvarLpFeasible_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨convex_ntePolytope N hq₁.1 hq₂.1 ha hb hab, fun s ↦ ?_, fun s ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hq₁.2.1 s) ha
    have h2 := mul_le_mul_of_nonneg_left (hq₂.2.1 s) hb
    linarith
  · exact add_nonneg (mul_nonneg ha (hq₁.2.2 s)) (mul_nonneg hb (hq₂.2.2 s))

/-- Nonnegativity `0 ≤ nteCvarLpObj N γ q` on `nteCvarLpFeasible N` for `γ ∈ [0, 1)`. -/
lemma nteCvarLpObj_nonneg [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {q : ℝ × ((R → ℝ) × (Q → ℝ)) × (Q → ℝ)} (hq : q ∈ nteCvarLpFeasible N) :
    0 ≤ nteCvarLpObj N γ q := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hinv_ge : 1 ≤ (1 - γ)⁻¹ := (one_le_inv₀ h1γ).mpr (sub_le_self 1 hγ0)
  rw [nteCvarLpObj_def]
  rcases le_or_gt 0 q.1 with hη | hη
  · exact add_nonneg hη (mul_nonneg (inv_nonneg.mpr h1γ.le)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hq.2.2 s) (N.isProbDist.nonneg s)))
  · have hsum : -q.1 ≤ ∑ s, q.2.2 s * N.prob s := by
      have hpt : ∀ s, (-q.1) * N.prob s ≤ q.2.2 s * N.prob s := fun s ↦
        mul_le_mul_of_nonneg_right (by linarith [(ntePolytope_snd_mem_Icc hq.1 s).1, hq.2.1 s])
          (N.isProbDist.nonneg s)
      calc -q.1 = (-q.1) * ∑ s, N.prob s := by rw [N.isProbDist.sum_eq_one, mul_one]
        _ = ∑ s, (-q.1) * N.prob s := by rw [Finset.mul_sum]
        _ ≤ ∑ s, q.2.2 s * N.prob s := Finset.sum_le_sum fun s _ ↦ hpt s
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h1γ.le)
    have hge1 : -q.1 ≤ (1 - γ)⁻¹ * (-q.1) := by
      nlinarith [hinv_ge, hη]
    linarith

/-- Equivalence of `nteO1Star N γ` and `sInf (finCVaR N.prob γ '' ntePolytope N)`
for `γ ∈ (0, 1)`. -/
theorem nteO1Star_eq_sInf_finCVaR [Fintype Q] [Nonempty Q] [DecidableEq E] [DecidableEq P]
    [DecidableEq R] [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    nteO1Star N γ =
      sInf ((fun z : (R → ℝ) × (Q → ℝ) ↦ finCVaR N.prob γ z.2) '' ntePolytope N) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hbdd_lp : BddBelow (nteCvarLpObj N γ '' nteCvarLpFeasible N) :=
    ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact nteCvarLpObj_nonneg N hγ0.le hγ1 hq⟩
  have hbdd_cvar : BddBelow ((fun z : (R → ℝ) × (Q → ℝ) ↦ finCVaR N.prob γ z.2) ''
      ntePolytope N) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hcvar := finCVaR_of_mem_Ioo N.prob ⟨hγ0, hγ1⟩ z.2
    have hvar := (finVaR_mem_Icc_of_ntePolytope hγ0 hγ1.le hz).1
    have hsum : 0 ≤ (1 - γ)⁻¹ * ∑ s, N.prob s * max (z.2 s - finVaR N.prob γ z.2) 0 :=
      mul_nonneg (inv_nonneg.mpr h1γ.le) (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (N.isProbDist.nonneg s) (le_max_right _ _))
    linarith
  have hne_lp : (nteCvarLpFeasible N).Nonempty := by
    obtain ⟨z, hz⟩ := nonempty_ntePolytope N
    exact ⟨(0, z, fun s ↦ max (z.2 s) 0), hz, fun s ↦ by simp,
      fun s ↦ le_max_right _ _⟩
  refine le_antisymm ?_ ?_
  · rw [nteO1Star_def]
    refine le_csInf ((nonempty_ntePolytope N).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [finCVaR_eq_sInf_rockafellarUryasev N.isProbDist ⟨hγ0, hγ1⟩ z.2]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨η, rfl⟩
    let φ : Q → ℝ := fun s ↦ max (z.2 s - η) 0
    have hq : (η, z, φ) ∈ nteCvarLpFeasible N :=
      ⟨hz, fun s ↦ le_max_left _ _, fun s ↦ le_max_right _ _⟩
    have hobj : nteCvarLpObj N γ (η, z, φ) =
        η + (1 - γ)⁻¹ * ∑ s, N.prob s * max (z.2 s - η) 0 := by
      rw [nteCvarLpObj_def]
      congr 2
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [φ]; ring
    exact (csInf_le hbdd_lp ⟨(η, z, φ), hq, rfl⟩).trans_eq hobj
  · refine le_csInf (hne_lp.image _) ?_
    rintro _ ⟨⟨η, z, φ⟩, hq, rfl⟩
    have hle_ru : finCVaR N.prob γ z.2 ≤ nteCvarLpObj N γ (η, z, φ) := by
      have hru_bdd : BddBelow (Set.range fun η' : ℝ ↦
          η' + (1 - γ)⁻¹ * ∑ s, N.prob s * max (z.2 s - η') 0) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨η', rfl⟩
        have hmem' : (η', z, fun s ↦ max (z.2 s - η') 0) ∈ nteCvarLpFeasible N :=
          ⟨hq.1, fun s ↦ le_max_left _ _, fun s ↦ le_max_right _ _⟩
        have hnn := nteCvarLpObj_nonneg N hγ0.le hγ1 hmem'
        simpa [nteCvarLpObj_def, mul_comm] using hnn
      rw [finCVaR_eq_sInf_rockafellarUryasev N.isProbDist ⟨hγ0, hγ1⟩ z.2]
      have hcs := csInf_le hru_bdd ⟨η, rfl⟩
      have hsum_le : ∑ s, N.prob s * max (z.2 s - η) 0 ≤ ∑ s, φ s * N.prob s :=
        Finset.sum_le_sum fun s _ ↦ by
          rw [mul_comm (N.prob s)]
          exact mul_le_mul_of_nonneg_right (max_le (hq.2.1 s) (hq.2.2 s))
            (N.isProbDist.nonneg s)
      exact hcs.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1γ.le)))
    exact (csInf_le hbdd_cvar ⟨z, hq.1, rfl⟩).trans hle_ru

/-- CVaR LP upper bound: `nteVarStar N γ ≤ nteO1Star N γ` for `γ ∈ (0, 1)`. -/
theorem nteVarStar_le_nteO1Star [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    nteVarStar N γ ≤ nteO1Star N γ := by
  have : Nonempty Q := N.isProbDist.nonempty
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [nteO1Star_eq_sInf_finCVaR N hγ0 hγ1, nteVarStar_def, varStar_def]
  refine le_csInf ((nonempty_ntePolytope N).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hvar_le : finVaR N.prob γ z.2 ≤ finCVaR N.prob γ z.2 := by
    rw [finCVaR_of_mem_Ioo N.prob ⟨hγ0, hγ1⟩ z.2]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr h1γ.le)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (N.isProbDist.nonneg s) (le_max_right _ _)))
  exact (csInf_le (bddBelow_nteVar N hγ0 hγ1.le) ⟨z, hz, rfl⟩).trans hvar_le

/-- Optimal value of the shifted first-level RLT overestimate `O2`. -/
noncomputable def nteO2Star [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (α' γ' : ℝ) : ℝ :=
  rltStar N.prob α' γ' (nteMatrixA N) (nteMatrixB N) (nteRhs N)

/-- Unfolding identity for `nteO2Star`. -/
lemma nteO2Star_def [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R] [DecidableEq Q]
    [Fintype R] (N : TrafficNetwork V E P R Q) (α' γ' : ℝ) :
    nteO2Star N α' γ' = rltStar N.prob α' γ' (nteMatrixA N) (nteMatrixB N) (nteRhs N) :=
  rfl

/-- Shifted RLT upper bound: when `0 < γ ≤ α' < γ' ≤ 1` and `1 - γ' < N.prob q` for all `q`,
`nteVarStar N γ ≤ nteO2Star N α' γ'`. -/
theorem nteVarStar_le_nteO2Star [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ α' γ' : ℝ} (hγ0 : 0 < γ)
    (hγα : γ ≤ α') (hαγ : α' < γ') (hγ'1 : γ' ≤ 1) (hmin : ∀ q, 1 - γ' < N.prob q) :
    nteVarStar N γ ≤ nteO2Star N α' γ' := by
  have hα0 : 0 < α' := hγ0.trans_le hγα
  rw [nteO2Star_def, rltStar_eq_nuStar_of_lt_min_prob N.isProbDist hα0.le hαγ hγ'1 hmin
    (nonempty_ntePolytope N) (bddBelow_nteDiscRangeExp N hα0.le hαγ hγ'1)]
  refine le_csInf ((nonempty_ntePolytope N).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 := finVaR_mono N.isProbDist hγ0 hγα (hαγ.le.trans hγ'1) z.2
  have h2 := finVaR_le_discRangeExp N.isProbDist hα0 hαγ hγ'1 z.2
  exact (csInf_le (bddBelow_nteVar N hγ0 (hγα.trans (hαγ.le.trans hγ'1)))
    ⟨z, hz, rfl⟩).trans (h1.trans h2)

/-- Diagonal-shift specialization of `nteVarStar_le_nteO2Star`: taking `α' = γ` and `γ' = γ + δ'`
with `δ' > 0` and `1 - (γ + δ') < N.prob q` for all `q`. -/
theorem nteVarStar_le_nteO2Star_of_gamma [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ δ' : ℝ} (hγ0 : 0 < γ)
    (hδ' : 0 < δ') (hγ'1 : γ + δ' ≤ 1) (hmin : ∀ q, 1 - (γ + δ') < N.prob q) :
    nteVarStar N γ ≤ nteO2Star N γ (γ + δ') :=
  nteVarStar_le_nteO2Star N hγ0 le_rfl (lt_add_of_pos_right γ hδ') hγ'1 hmin

/-- Alternating-minimization overestimate `O3` at `(γ, γ + δ')` with stopping tolerance `ε > 0`. -/
noncomputable def nteO3Star [Finite E] [Finite P] [Fintype Q] [DecidableEq E] [DecidableEq P]
    [DecidableEq R] [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) (γ δ' ε : ℝ)
    (hγ0 : 0 < γ) (hδ' : 0 < δ') (hγ'1 : γ + δ' ≤ 1) (hε : 0 < ε) : ℝ :=
  altMinVaROutput N.isProbDist hγ0 hδ' hγ'1 (nonempty_ntePolytope N)
    (bddBelow_nteVar N hγ0 (by linarith)) hε

/-- Sandwich bounds for `nteO3Star`:
`nteVarStar N γ ≤ nuStar N.prob γ (γ + δ') (ntePolytope N) ≤ nteO3Star ≤ nteO1Star N γ`. -/
theorem nteO3_sandwich [Finite E] [Finite P] [Fintype Q] [DecidableEq E] [DecidableEq P]
    [DecidableEq R] [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ δ' ε : ℝ}
    (hγ0 : 0 < γ) (hδ' : 0 < δ') (hγ'1 : γ + δ' ≤ 1) (hε : 0 < ε) :
    nteVarStar N γ ≤ nuStar N.prob γ (γ + δ') (ntePolytope N) ∧
      nuStar N.prob γ (γ + δ') (ntePolytope N) ≤ nteO3Star N γ δ' ε hγ0 hδ' hγ'1 hε ∧
      nteO3Star N γ δ' ε hγ0 hδ' hγ'1 hε ≤ nteO1Star N γ := by
  have : Nonempty Q := N.isProbDist.nonempty
  have hγ1 : γ < 1 := by linarith
  have hbounds := altMinVaROutput_bounds N.isProbDist hγ0 hδ' hγ'1 (nonempty_ntePolytope N)
    (bddBelow_nteVar N hγ0 hγ1.le) hε
  refine ⟨hbounds.1, ?_, ?_⟩
  · simpa only [nteO3Star, ntePolytope_def] using hbounds.2.1
  · have h := hbounds.2.2.trans_eq (nteO1Star_eq_sInf_finCVaR N hγ0 hγ1).symm
    simpa only [nteO3Star] using h

/-- Monotonicity of the target objective `nuStar N.prob γ (γ + δ')` with respect to `δ'`. -/
theorem nteO3_nuStar_mono [Fintype Q] [DecidableEq E] [DecidableEq P] [DecidableEq R]
    [DecidableEq Q] [Fintype R] (N : TrafficNetwork V E P R Q) {γ δ₁ δ₂ : ℝ} (hγ0 : 0 < γ)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hγ2 : γ + δ₂ ≤ 1) :
    nuStar N.prob γ (γ + δ₁) (ntePolytope N) ≤ nuStar N.prob γ (γ + δ₂) (ntePolytope N) :=
  nuStar_mono_right N.isProbDist hγ0.le (lt_add_of_pos_right γ hδ₁) (by linarith) hγ2
    (nonempty_ntePolytope N) (bddBelow_nteDiscRangeExp N hγ0.le (lt_add_of_pos_right γ hδ₁)
      (by linarith))

end NteEstimators

/-! ### Concrete 3-node witness separating `U1 < Var* = O3 < O2 < O1` -/

section TriangleWitness

/-- 3-node triangle graph (`0-1`, `1-2`, `2-0`) on `Fin 3`. -/
def triGraph : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  IsLink e u v :=
    (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ∨
    (e = 2 ∧ ((u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)))
  edgeSet := Set.univ
  isLink_symm := fun e _ ↦ ⟨by
    intro u v huv
    rcases huv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · left; exact ⟨rfl, (Or.symm h).imp And.symm And.symm⟩
    · right; left; exact ⟨rfl, (Or.symm h).imp And.symm And.symm⟩
    · right; right; exact ⟨rfl, (Or.symm h).imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun e x y v w h1 h2 ↦ by
    rcases h1 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;>
    rcases h2 with ⟨he, hv⟩ | ⟨he, hv⟩ | ⟨he, hv⟩ <;>
    first | contradiction | (rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hv with ⟨hvx, hwx⟩ | ⟨hvx, hwx⟩ <;> omega)
  edge_mem_iff_exists_isLink := fun e ↦ by
    simp only [Set.mem_univ, true_iff]
    fin_cases e
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 2, by simp⟩
    · exact ⟨2, 0, by simp⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

/-- Concrete non-degenerate 3-node triangle `TrafficNetwork` instance separating `U1`, `Var*`/`O3`,
`O2`, and `O1` at `γ = 17 / 20`, `δ' = 1 / 40`, `γ̃ = 19 / 20`. -/
noncomputable def triNetwork : TrafficNetwork (Fin 3) (Fin 3) (Fin 2) (Fin 4) (Fin 3) where
  graph := triGraph
  src := ![0, 2]
  dst := ![1, 0]
  src_mem := fun _ ↦ Set.mem_univ _
  dst_mem := fun _ ↦ Set.mem_univ _
  pairOf := ![0, 0, 1, 1]
  tunnelEdges := ![{0}, {1, 2}, {2}, {0, 1}]
  tunnelEdges_subset := fun _ _ _ ↦ Set.mem_univ _
  demand := ![1, 1]
  demand_pos := fun k ↦ by fin_cases k <;> norm_num
  cap := ![2, 1, 1]
  cap_nonneg := fun e ↦ by fin_cases e <;> norm_num
  prob := ![4 / 5, 1 / 10, 1 / 10]
  isProbDist := ⟨fun q ↦ by fin_cases q <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  failedEdges := ![∅, {0}, {0, 1}]
  failedEdges_subset := fun _ _ _ ↦ Set.mem_univ _

private lemma triNetwork_avail_eval :
    triNetwork.avail 0 0 = 1 ∧ triNetwork.avail 1 0 = 1 ∧
    triNetwork.avail 2 0 = 1 ∧ triNetwork.avail 3 0 = 1 ∧
    triNetwork.avail 0 1 = 0 ∧ triNetwork.avail 1 1 = 1 ∧
    triNetwork.avail 2 1 = 1 ∧ triNetwork.avail 3 1 = 0 ∧
    triNetwork.avail 0 2 = 0 ∧ triNetwork.avail 1 2 = 0 ∧
    triNetwork.avail 2 2 = 1 ∧ triNetwork.avail 3 2 = 0 := by
  simp only [TrafficNetwork.avail_def, triNetwork]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Witness routing vector `x^* = ![1, 1/2, 1/2, 1/2]` for `triNetwork`. -/
noncomputable def triXStar : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 1 / 2]

/-- Witness scenario loss vector `T^* = ![0, 1/2, 1]` for `triNetwork`. -/
noncomputable def triTStar : Fin 3 → ℝ := ![0, 1 / 2, 1]

private lemma triNetwork_polytope_bounds {x : Fin 4 → ℝ} {T : Fin 3 → ℝ}
    (hz : (x, T) ∈ ntePolytope triNetwork) :
    0 ≤ T 0 ∧ 1 / 2 ≤ T 1 ∧ T 2 = 1 := by
  obtain ⟨ha, hb, _, hd⟩ := mem_ntePolytope_iff.mp hz
  have hT0 := (hd 0).1
  have hT2_le : T 2 ≤ 1 := (hd 2).2
  have ha02 := ha 0 2
  have ha01 := ha 0 1
  have ha11 := ha 1 1
  have hb2 := hb 2
  have hpair0 : Finset.univ.filter (fun t : Fin 4 ↦ triNetwork.pairOf t = 0) = {0, 1} := by
    ext t; fin_cases t <;> simp [Finset.mem_filter, triNetwork]
  have hpair1 : Finset.univ.filter (fun t : Fin 4 ↦ triNetwork.pairOf t = 1) = {2, 3} := by
    ext t; fin_cases t <;> simp [Finset.mem_filter, triNetwork]
  have hedge2 : Finset.univ.filter (fun t : Fin 4 ↦ (2 : Fin 3) ∈ triNetwork.tunnelEdges t) =
      {1, 2} := by
    ext t; fin_cases t <;> simp [Finset.mem_filter, triNetwork]
  have hdem0 : triNetwork.demand 0 = 1 := rfl
  have hdem1 : triNetwork.demand 1 = 1 := rfl
  have hcap2 : triNetwork.cap 2 = 1 := rfl
  obtain ⟨_, _, _, _, ha01v, ha11v, ha21v, ha31v, ha02v, ha12v, _, _⟩ := triNetwork_avail_eval
  rw [hpair0, hdem0] at ha02 ha01
  rw [hpair1, hdem1] at ha11
  rw [hedge2, hcap2] at hb2
  have hsum02 : ∑ t ∈ ({0, 1} : Finset (Fin 4)), x t * triNetwork.avail t 2 = 0 := by
    rw [Finset.sum_pair (by decide), ha02v, ha12v]; ring
  have hsum01 : ∑ t ∈ ({0, 1} : Finset (Fin 4)), x t * triNetwork.avail t 1 = x 1 := by
    rw [Finset.sum_pair (by decide), ha01v, ha11v]; ring
  have hsum11 : ∑ t ∈ ({2, 3} : Finset (Fin 4)), x t * triNetwork.avail t 1 = x 2 := by
    rw [Finset.sum_pair (by decide), ha21v, ha31v]; ring
  have hsum_e2 : ∑ t ∈ ({1, 2} : Finset (Fin 4)), x t = x 1 + x 2 :=
    Finset.sum_pair (by decide)
  rw [hsum02] at ha02
  rw [hsum01] at ha01
  rw [hsum11] at ha11
  rw [hsum_e2] at hb2
  refine ⟨hT0, by linarith, by linarith⟩

private lemma triStar_mem_ntePolytope : (triXStar, triTStar) ∈ ntePolytope triNetwork := by
  rw [mem_ntePolytope_iff]
  obtain ⟨h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h22, h32⟩ := triNetwork_avail_eval
  have h2inv : (1 : ℝ) ≤ 2⁻¹ + 2⁻¹ := by norm_num
  refine ⟨fun k q ↦ ?_, fun e ↦ ?_, fun t ↦ ?_, fun q ↦ ?_⟩
  · fin_cases k <;> fin_cases q <;>
      · rw [Finset.sum_filter, Fin.sum_univ_four]
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h22, h32]
        simp [triNetwork, triXStar, triTStar, h2inv]
  · fin_cases e <;>
      · rw [Finset.sum_filter, Fin.sum_univ_four]
        simp [triNetwork, triXStar]
        norm_num
  · fin_cases t <;> norm_num [triXStar]
  · fin_cases q <;> norm_num [triTStar]

private lemma triNetwork_u1_eq : nteU1Star triNetwork (17 / 20) = 0 := by
  refine le_antisymm ?_ ?_
  · let z₀ : Fin 3 → ℝ := ![1, 1 / 2, 0]
    have hmem : (z₀, 0, (triXStar, triTStar)) ∈ nteVarLpRelaxFeasible triNetwork (17 / 20) := by
      refine ⟨triStar_mem_ntePolytope, fun s ↦ by fin_cases s <;> norm_num [z₀], ?_, fun s ↦ ?_⟩
      · simp [z₀, triNetwork, Fin.sum_univ_three]; norm_num
      · fin_cases s <;> norm_num [z₀, triTStar]
    exact csInf_le (bddBelow_nteVarLpRelax triNetwork (17 / 20)) ⟨_, hmem, rfl⟩
  · refine le_csInf ?_ ?_
    · obtain ⟨xt, hxt⟩ := nonempty_ntePolytope triNetwork
      exact ⟨1, ⟨fun _ ↦ 1, 1, xt⟩, ⟨hxt, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
        by simp [triNetwork.isProbDist.sum_eq_one]; norm_num,
        fun s ↦ by simpa using (ntePolytope_snd_mem_Icc hxt s).2⟩, rfl⟩
    · rintro _ ⟨⟨z, a, xt⟩, hq, rfl⟩
      obtain ⟨_, hT1, hT2⟩ := triNetwork_polytope_bounds hq.1
      have hz0 := (hq.2.1 0).2
      have hsum := hq.2.2.1
      rw [Fin.sum_univ_three] at hsum
      simp only [triNetwork] at hsum
      have hsum' : z 0 * (4 / 5) + z 1 * (1 / 10) + z 2 * (1 / 10) ≥ 17 / 20 := by
        simpa using hsum
      have h1 := hq.2.2.2 1
      have h2 := hq.2.2.2 2
      dsimp only at h1 h2
      linarith

private lemma triNetwork_var_eq : nteVarStar triNetwork (17 / 20) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have hle : finVaR triNetwork.prob (17 / 20) triTStar ≤ 1 / 2 := by
      refine csInf_le ?_ ?_
      · exact ⟨0, fun η (hη : 17 / 20 ≤ finCdf triNetwork.prob triTStar η) ↦ by
          by_contra! hlt
          have h0 : finCdf triNetwork.prob triTStar η = 0 := by
            rw [finCdf_apply]
            exact Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem
              (fun hq ↦ by fin_cases q <;> simp [triTStar] at hq <;> linarith) _
          linarith⟩
      · change 17 / 20 ≤ finCdf triNetwork.prob triTStar (1 / 2)
        rw [finCdf_apply, Fin.sum_univ_three]
        simp [triNetwork, triTStar]
        norm_num
    exact (csInf_le (bddBelow_nteVar triNetwork (by norm_num) (by norm_num))
      ⟨(triXStar, triTStar), triStar_mem_ntePolytope, rfl⟩).trans hle
  · refine le_csInf ((nonempty_ntePolytope triNetwork).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hT1, hT2⟩ := triNetwork_polytope_bounds hz
    refine le_csInf ?_ fun η (hη : 17 / 20 ≤ finCdf triNetwork.prob z.2 η) ↦ ?_
    · refine ⟨1, ?_⟩
      change 17 / 20 ≤ finCdf triNetwork.prob z.2 1
      rw [finCdf_apply]
      have hsum : ∑ q : Fin 3, {q | z.2 q ≤ 1}.indicator triNetwork.prob q =
          ∑ q : Fin 3, triNetwork.prob q :=
        Finset.sum_congr rfl fun q _ ↦
          Set.indicator_of_mem (ntePolytope_snd_mem_Icc hz q).2 triNetwork.prob
      rw [hsum, triNetwork.isProbDist.sum_eq_one]
      norm_num
    · by_contra! hlt
      have h1_not : (1 : Fin 3) ∉ {q | z.2 q ≤ η} := not_le.mpr (hlt.trans_le hT1)
      have h2_not : (2 : Fin 3) ∉ {q | z.2 q ≤ η} := not_le.mpr (hlt.trans_le (by linarith))
      have hcdf_le : finCdf triNetwork.prob z.2 η ≤ 4 / 5 := by
        rw [finCdf_apply, Fin.sum_univ_three]
        rw [Set.indicator_of_notMem h1_not, Set.indicator_of_notMem h2_not, add_zero, add_zero]
        by_cases h0 : z.2 0 ≤ η
        · rw [Set.indicator_of_mem h0]; norm_num [triNetwork]
        · rw [Set.indicator_of_notMem h0]; norm_num
      linarith

private lemma triNetwork_o1_eq : nteO1Star triNetwork (17 / 20) = 5 / 6 := by
  have hp0 : triNetwork.prob 0 = 4 / 5 := rfl
  have hp1 : triNetwork.prob 1 = 1 / 10 := rfl
  have hp2 : triNetwork.prob 2 = 1 / 10 := rfl
  refine le_antisymm ?_ ?_
  · have hmem : (1 / 2, (triXStar, triTStar), ![0, 0, 1 / 2]) ∈ nteCvarLpFeasible triNetwork := by
      refine ⟨triStar_mem_ntePolytope, fun s ↦ ?_, fun s ↦ ?_⟩
      · fin_cases s <;> norm_num [triTStar]
      · fin_cases s <;> norm_num
    have hval : nteCvarLpObj triNetwork (17 / 20) (1 / 2, (triXStar, triTStar), ![0, 0, 1 / 2]) =
        5 / 6 := by
      simp [nteCvarLpObj_def, triNetwork, Fin.sum_univ_three]
      norm_num
    have hbdd_lp : BddBelow (nteCvarLpObj triNetwork (17 / 20) '' nteCvarLpFeasible triNetwork) :=
      ⟨0, by rintro _ ⟨q, hq, rfl⟩
             exact nteCvarLpObj_nonneg triNetwork (by norm_num) (by norm_num) hq⟩
    exact (csInf_le hbdd_lp ⟨_, hmem, rfl⟩).trans_eq hval
  · refine le_csInf ?_ ?_
    · refine ⟨_, (0, (triXStar, triTStar), ![0, 1 / 2, 1]),
        ⟨triStar_mem_ntePolytope, fun s ↦ by fin_cases s <;> norm_num [triTStar],
          fun s ↦ by fin_cases s <;> norm_num⟩, rfl⟩
    · rintro _ ⟨⟨η, z, φ⟩, hq, rfl⟩
      obtain ⟨_, hT1, hT2⟩ := triNetwork_polytope_bounds hq.1
      have h1 : z.2 1 - η ≤ φ 1 := hq.2.1 1
      have h2 : z.2 2 - η ≤ φ 2 := hq.2.1 2
      have h0nn : 0 ≤ φ 0 := hq.2.2 0
      have h1nn : 0 ≤ φ 1 := hq.2.2 1
      have h2nn : 0 ≤ φ 2 := hq.2.2 2
      rw [nteCvarLpObj_def, Fin.sum_univ_three, hp0, hp1, hp2]
      rcases le_or_gt η (1 / 2) with hη1 | hη1
      · linarith
      · rcases le_or_gt η 1 with hη2 | hη2
        · linarith
        · linarith

private lemma triNetwork_fin3_tail_bounds {T : Fin 3 → ℝ} (hT0_hi : T 0 ≤ 1 / 2)
    (hT1 : T 1 = 1 / 2) (hT2 : T 2 = 1) :
    discTailIntegral triNetwork.prob (17 / 20) T = 1 / 8 ∧
      discTailIntegral triNetwork.prob (7 / 8) T = 9 / 80 ∧
      discTailIntegral triNetwork.prob (19 / 20) T = 1 / 20 := by
  have hp := triNetwork.isProbDist
  have hp0 : triNetwork.prob 0 = 4 / 5 := rfl
  have hp1 : triNetwork.prob 1 = 1 / 10 := rfl
  have hp2 : triNetwork.prob 2 = 1 / 10 := rfl
  have hupper : ∀ β : ℝ, ∀ b₁ b₂ : ℝ, b₂ * (1 / 10) + b₁ * (1 / 20) =
      (1 / 2) * (1 - β) + (1 / 20) * b₂ → b₂ = 1 →
      ∀ w ∈ weightPolytope triNetwork.prob β,
        ∑ q, T q * w q * triNetwork.prob q ≤ b₂ * (1 / 10) + b₁ * (1 / 20) :=
    fun β b₁ b₂ heq hb2 w hw ↦ by
      have hsum := hw.2
      rw [Fin.sum_univ_three, hp0, hp1, hp2] at hsum ⊢
      have hw0 := (hw.1 0).1
      have hw2 := (hw.1 2).2
      have hterm0 : T 0 * w 0 * (4 / 5) ≤ (1 / 2) * (w 0 * (4 / 5)) := by
        have := mul_le_mul_of_nonneg_right hT0_hi
          (mul_nonneg hw0 (show (0 : ℝ) ≤ 4 / 5 by norm_num))
        linarith
      rw [hT1, hT2]
      linarith
  refine ⟨?_, ?_, ?_⟩
  · let w₁ : Fin 3 → ℝ := ![0, 1 / 2, 1]
    have hw₁ : w₁ ∈ weightPolytope triNetwork.prob (17 / 20) := by
      refine ⟨fun q ↦ by fin_cases q <;> norm_num [w₁], ?_⟩
      simp [w₁, triNetwork, Fin.sum_univ_three]; norm_num
    refine le_antisymm (csSup_le ((nonempty_weightPolytope hp.sum_eq_one
        ⟨by norm_num, by norm_num⟩).image _) ?_)
      (le_csSup (bddAbove_weightPolytope_obj hp.nonneg (17 / 20) T) ⟨w₁, hw₁, ?_⟩)
    · rintro _ ⟨w, hw, rfl⟩
      exact (hupper (17 / 20) (1 / 2) 1 (by norm_num) rfl w hw).trans_eq (by norm_num)
    · simp [w₁, hT1, hT2, triNetwork, Fin.sum_univ_three]; norm_num
  · let w₂ : Fin 3 → ℝ := ![0, 1 / 4, 1]
    have hw₂ : w₂ ∈ weightPolytope triNetwork.prob (7 / 8) := by
      refine ⟨fun q ↦ by fin_cases q <;> norm_num [w₂], ?_⟩
      simp [w₂, triNetwork, Fin.sum_univ_three]; norm_num
    refine le_antisymm (csSup_le ((nonempty_weightPolytope hp.sum_eq_one
        ⟨by norm_num, by norm_num⟩).image _) ?_)
      (le_csSup (bddAbove_weightPolytope_obj hp.nonneg (7 / 8) T) ⟨w₂, hw₂, ?_⟩)
    · rintro _ ⟨w, hw, rfl⟩
      exact (hupper (7 / 8) (1 / 4) 1 (by norm_num) rfl w hw).trans_eq (by norm_num)
    · simp [w₂, hT1, hT2, triNetwork, Fin.sum_univ_three]; norm_num
  · let w₃ : Fin 3 → ℝ := ![0, 0, 1 / 2]
    have hw₃ : w₃ ∈ weightPolytope triNetwork.prob (19 / 20) := by
      refine ⟨fun q ↦ by fin_cases q <;> norm_num [w₃], ?_⟩
      simp [w₃, triNetwork, Fin.sum_univ_three]; norm_num
    refine le_antisymm (csSup_le ((nonempty_weightPolytope hp.sum_eq_one
        ⟨by norm_num, by norm_num⟩).image _) ?_)
      (le_csSup (bddAbove_weightPolytope_obj hp.nonneg (19 / 20) T) ⟨w₃, hw₃, ?_⟩)
    · rintro _ ⟨w, hw, rfl⟩
      dsimp only
      have hsum := hw.2
      rw [Fin.sum_univ_three, hp0, hp1, hp2] at hsum ⊢
      have hw0 := (hw.1 0).1
      have hw1 := (hw.1 1).1
      have hw2 := (hw.1 2).1
      have hterm0 : T 0 * w 0 * (4 / 5) ≤ (1 / 2) * (w 0 * (4 / 5)) := by
        have := mul_le_mul_of_nonneg_right hT0_hi
          (mul_nonneg hw0 (show (0 : ℝ) ≤ 4 / 5 by norm_num))
        linarith
      rw [hT1, hT2]
      linarith
    · simp [w₃, hT1, hT2, triNetwork, Fin.sum_univ_three]; norm_num

private lemma triNetwork_o2_eq : nteO2Star triNetwork (17 / 20) (19 / 20) = 3 / 4 := by
  have hp0 : triNetwork.prob 0 = 4 / 5 := rfl
  have hp1 : triNetwork.prob 1 = 1 / 10 := rfl
  have hp2 : triNetwork.prob 2 = 1 / 10 := rfl
  have hmin : ∀ q : Fin 3, 1 - (19 / 20 : ℝ) < triNetwork.prob q := fun q ↦ by
    fin_cases q <;> norm_num [triNetwork]
  rw [nteO2Star_def, rltStar_eq_nuStar_of_lt_min_prob triNetwork.isProbDist (by norm_num)
    (by norm_num) (by norm_num) hmin (nonempty_ntePolytope triNetwork)
    (bddBelow_nteDiscRangeExp triNetwork (by norm_num) (by norm_num) (by norm_num))]
  refine le_antisymm ?_ ?_
  · obtain ⟨h1, _, h3⟩ := triNetwork_fin3_tail_bounds (by norm_num [triTStar])
      (by norm_num [triTStar]) (by norm_num [triTStar]) (T := triTStar)
    have hdisc : discRangeExp triNetwork.prob (17 / 20) (19 / 20) triTStar = 3 / 4 := by
      rw [discRangeExp_def, h1, h3]; norm_num
    exact (csInf_le (bddBelow_nteDiscRangeExp triNetwork (by norm_num) (by norm_num) (by norm_num))
      ⟨(triXStar, triTStar), triStar_mem_ntePolytope, rfl⟩).trans_eq hdisc
  · refine le_csInf ((nonempty_ntePolytope triNetwork).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    obtain ⟨_, hT1, hT2⟩ := triNetwork_polytope_bounds hz
    have hT0_le := (ntePolytope_snd_mem_Icc hz 0).2
    let w : Fin 3 → ℝ := ![0, 1 / 2, 1]
    have hw : w ∈ weightPolytope triNetwork.prob (17 / 20) := by
      refine ⟨fun q ↦ by fin_cases q <;> norm_num [w], ?_⟩
      simp [w, triNetwork, Fin.sum_univ_three]; norm_num
    have hmax := (discRangeExp_eq_maximin_and_minimax triNetwork.isProbDist
      (by norm_num : (0 : ℝ) ≤ 17 / 20) (by norm_num : (17 / 20 : ℝ) < 19 / 20)
      (by norm_num : (19 / 20 : ℝ) ≤ 1) z.2).1
    rw [hmax, GameTheory.maximinValue_def]
    have hbdd_sup : BddAbove ((fun w₀ ↦ sInf ((fun w' ↦
        bilinearRangeKernel triNetwork.prob (17 / 20) (19 / 20) z.2 w' w₀) ''
          weightPolytope triNetwork.prob (19 / 20))) ''
        weightPolytope triNetwork.prob (17 / 20)) := by
      refine ⟨discRangeExp triNetwork.prob (17 / 20) (19 / 20) z.2, ?_⟩
      rintro _ ⟨w₀, hw₀, rfl⟩
      dsimp only
      rw [hmax, GameTheory.maximinValue_def]
      exact le_csSup (by
        obtain ⟨B, hB⟩ := bddAbove_weightPolytope_obj triNetwork.isProbDist.nonneg (17 / 20) z.2
        refine ⟨(19 / 20 - 17 / 20)⁻¹ * (B - discTailIntegral triNetwork.prob (19 / 20) z.2), ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have hinf : sInf ((fun w' ↦
            bilinearRangeKernel triNetwork.prob (17 / 20) (19 / 20) z.2 w' u) ''
            weightPolytope triNetwork.prob (19 / 20)) ≤
            (19 / 20 - 17 / 20)⁻¹ * (∑ i, z.2 i * u i * triNetwork.prob i -
              discTailIntegral triNetwork.prob (19 / 20) z.2) := by
          obtain ⟨w'₀, hw'₀, _, _, hP', _⟩ := exists_optimal_discTailIntegral
            triNetwork.isProbDist ⟨by norm_num, (by norm_num : (19 / 20 : ℝ) ≤ 1)⟩ z.2
          have hbdd_w' : BddBelow ((fun w' ↦
              bilinearRangeKernel triNetwork.prob (17 / 20) (19 / 20) z.2 w' u) ''
              weightPolytope triNetwork.prob (19 / 20)) := by
            refine ⟨(19 / 20 - 17 / 20)⁻¹ * (∑ i, z.2 i * u i * triNetwork.prob i -
              discTailIntegral triNetwork.prob (19 / 20) z.2), ?_⟩
            rintro _ ⟨w', hw', rfl⟩
            dsimp only
            rw [bilinearRangeKernel_def]
            refine mul_le_mul_of_nonneg_left (sub_le_sub_left
              (le_csSup (bddAbove_weightPolytope_obj triNetwork.isProbDist.nonneg (19 / 20) z.2)
                ⟨w', hw', rfl⟩) _) (by norm_num)
          exact (csInf_le hbdd_w' ⟨w'₀, hw'₀, rfl⟩).trans_eq (by
            dsimp only
            rw [bilinearRangeKernel_def, hP'])
        exact hinf.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (hB ⟨u, hu, rfl⟩) _)
          (by norm_num))) ⟨w₀, hw₀, rfl⟩
    refine le_trans ?_ (le_csSup hbdd_sup ⟨w, hw, rfl⟩)
    refine le_csInf ((nonempty_weightPolytope triNetwork.isProbDist.sum_eq_one
      ⟨by norm_num, by norm_num⟩).image _) ?_
    rintro _ ⟨w', hw', rfl⟩
    dsimp only
    rw [bilinearRangeKernel_def, Fin.sum_univ_three, Fin.sum_univ_three]
    have hsum' := hw'.2
    rw [Fin.sum_univ_three] at hsum'
    rw [hp0, hp1, hp2] at hsum' ⊢
    have hw'0 := (hw'.1 0).1
    have hw'1 := (hw'.1 1).1
    have hw'2 := (hw'.1 2).1
    have hw1_le : w' 1 ≤ 1 / 2 := by linarith
    have ht0 : -z.2 0 * (w' 0 * (4 / 5)) ≥ -(w' 0 * (4 / 5)) := by
      nlinarith [mul_nonneg hw'0 (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
    have ht1 : z.2 1 * (1 / 2 - w' 1) * (1 / 10) ≥ (1 / 2) * (1 / 2 - w' 1) * (1 / 10) := by
      nlinarith [sub_nonneg.mpr hw1_le]
    have hw0_val : w 0 = 0 := rfl
    have hw1_val : w 1 = 1 / 2 := rfl
    have hw2_val : w 2 = 1 := rfl
    rw [hw0_val, hw1_val, hw2_val, hT2]
    linarith

private lemma triNetwork_o3_eq :
    nteO3Star triNetwork (17 / 20) (1 / 40) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) = 1 / 2 := by
  have hp0 : triNetwork.prob 0 = 4 / 5 := rfl
  have hp1 : triNetwork.prob 1 = 1 / 10 := rfl
  have hp2 : triNetwork.prob 2 = 1 / 10 := rfl
  have h17 : (0 : ℝ) < 17 / 20 := by norm_num
  have hδ' : (0 : ℝ) < 1 / 40 := by norm_num
  have h17δ : (17 / 20 : ℝ) + 1 / 40 ≤ 1 := by norm_num
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have h78 : (17 / 20 : ℝ) + 1 / 40 = 7 / 8 := by norm_num
  let hne_jt : (jointPolytope (nteMatrixA triNetwork) (nteMatrixB triNetwork)
      (nteRhs triNetwork)).Nonempty := nonempty_ntePolytope triNetwork
  let hbdd_jt : BddBelow ((fun z : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦
      discRangeExp triNetwork.prob (17 / 20) (17 / 20 + 1 / 40) z.2) ''
        jointPolytope (nteMatrixA triNetwork) (nteMatrixB triNetwork) (nteRhs triNetwork)) :=
    bddBelow_nteDiscRangeExp triNetwork h17.le (lt_add_of_pos_right _ hδ') h17δ
  let z₀ := (altMinRound triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
    hne_jt hbdd_jt 0).1
  have hz₀_mem : z₀ ∈ ntePolytope triNetwork :=
    altMinRound_mem_jointPolytope triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
      hne_jt hbdd_jt 0
  have hz₀_cvar : finCVaR triNetwork.prob (17 / 20) z₀.2 = 5 / 6 := by
    have hspec := (chooseCvarOpt_spec triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ')
      h17δ hne_jt hbdd_jt).2
    rw [← ntePolytope_def] at hspec
    rw [← nteO1Star_eq_sInf_finCVaR triNetwork h17 (by norm_num), triNetwork_o1_eq] at hspec
    exact hspec
  obtain ⟨_, (hT1_ge : 1 / 2 ≤ z₀.2 1), (hT2 : z₀.2 2 = 1)⟩ :=
    triNetwork_polytope_bounds hz₀_mem
  have hz₀_shape : z₀.2 0 ≤ 1 / 2 ∧ z₀.2 1 = 1 / 2 ∧ z₀.2 2 = 1 := by
    set η := finVaR triNetwork.prob (17 / 20) z₀.2
    have hcvar_eq : η + (1 - 17 / 20)⁻¹ * ((4 / 5) * max (z₀.2 0 - η) 0 +
        (1 / 10) * max (z₀.2 1 - η) 0 + (1 / 10) * max (z₀.2 2 - η) 0) = 5 / 6 := by
      have h := finCVaR_of_mem_Ioo triNetwork.prob ⟨h17, by norm_num⟩ z₀.2
      rw [hz₀_cvar, Fin.sum_univ_three, hp0, hp1, hp2] at h
      linarith
    have h1_ge : 1 / 2 - η ≤ max (z₀.2 1 - η) 0 :=
      (sub_le_sub_right hT1_ge η).trans (le_max_left _ _)
    have h2_ge : 1 - η ≤ max (z₀.2 2 - η) 0 := by rw [hT2]; exact le_max_left _ _
    have hη_eq : η = 1 / 2 := by
      rcases lt_trichotomy η (1 / 2) with hlt | heq | hgt
      · exfalso
        have h0nn : 0 ≤ max (z₀.2 0 - η) 0 := le_max_right _ _
        linarith
      · exact heq
      · exfalso
        have h0nn : 0 ≤ max (z₀.2 0 - η) 0 := le_max_right _ _
        have h1nn : 0 ≤ max (z₀.2 1 - η) 0 := le_max_right _ _
        have h2nn : 0 ≤ max (z₀.2 2 - η) 0 := le_max_right _ _
        rcases le_or_gt η 1 with hle1 | hgt1
        · linarith
        · linarith
    rw [hη_eq, hT2] at hcvar_eq
    have hmax2 : max (1 - 1 / 2 : ℝ) 0 = 1 / 2 := by norm_num
    rw [hmax2] at hcvar_eq
    have h0nn : 0 ≤ max (z₀.2 0 - 1 / 2) 0 := le_max_right _ _
    have h1nn : 0 ≤ max (z₀.2 1 - 1 / 2) 0 := le_max_right _ _
    have h0zero : max (z₀.2 0 - 1 / 2) 0 = 0 := by linarith
    have h1zero : max (z₀.2 1 - 1 / 2) 0 = 0 := by linarith
    have hT0_le : z₀.2 0 ≤ 1 / 2 := by linarith [le_max_left (z₀.2 0 - 1 / 2) 0]
    have hT1_le : z₀.2 1 ≤ 1 / 2 := by linarith [le_max_left (z₀.2 1 - 1 / 2) 0]
    exact ⟨hT0_le, le_antisymm hT1_le hT1_ge, hT2⟩
  have hval1 : altMinVal triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
      hne_jt hbdd_jt 1 = 1 / 2 := by
    have h1 := altMinVal_two_mul_add_one triNetwork.isProbDist h17.le
      (lt_add_of_pos_right _ hδ') h17δ hne_jt hbdd_jt 0
    simp only [Nat.mul_zero, zero_add] at h1
    rw [h1]
    change discRangeExp triNetwork.prob (17 / 20) (17 / 20 + 1 / 40) z₀.2 = 1 / 2
    rw [h78]
    obtain ⟨ht17, ht78, _⟩ := triNetwork_fin3_tail_bounds hz₀_shape.1 hz₀_shape.2.1
      hz₀_shape.2.2
    rw [discRangeExp_def, ht17, ht78]
    norm_num
  have hval0 : altMinVal triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
      hne_jt hbdd_jt 0 = 5 / 6 := by
    rw [altMinVal_zero, ← ntePolytope_def,
      ← nteO1Star_eq_sInf_finCVaR triNetwork h17 (by norm_num), triNetwork_o1_eq]
  have hstop_pos : 1 ≤ altMinStop triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
      hne_jt hbdd_jt hε := by
    by_contra! hlt
    have hk0 : altMinStop triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
        hne_jt hbdd_jt hε = 0 := by omega
    have hspec := Nat.find_spec (exists_altMin_stop_of_pos triNetwork.isProbDist h17.le
      (lt_add_of_pos_right _ hδ') h17δ hne_jt hbdd_jt hε)
    change |altMinVal triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
        hne_jt hbdd_jt
        (2 * altMinStop triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
          hne_jt hbdd_jt hε + 1) -
      altMinVal triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
        hne_jt hbdd_jt
        (2 * altMinStop triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
          hne_jt hbdd_jt hε)| ≤ 1 / 10 at hspec
    rw [hk0, Nat.mul_zero, zero_add, hval1, hval0] at hspec
    norm_num at hspec
  have hle_half :
      nteO3Star triNetwork (17 / 20) (1 / 40) (1 / 10) h17 hδ' h17δ hε ≤ 1 / 2 := by
    obtain ⟨hbdd_var, hvar_eq⟩ := altMinVaROutput_def triNetwork.isProbDist h17 hδ' h17δ
      hne_jt (bddBelow_nteVar triNetwork h17 (by linarith)) hε
    dsimp only [nteO3Star]
    rw [hvar_eq, altMinOutput_def]
    have hanti := altMinVal_antitone triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
      hne_jt hbdd_jt (show 1 ≤ 2 * altMinStop triNetwork.isProbDist
        h17.le (lt_add_of_pos_right _ hδ') h17δ hne_jt hbdd_jt hε by omega)
    have hconv : altMinVal triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
        hne_jt hbdd_var
        (2 * altMinStop triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
          hne_jt hbdd_var hε) =
        altMinVal triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
          hne_jt hbdd_jt
          (2 * altMinStop triNetwork.isProbDist h17.le (lt_add_of_pos_right _ hδ') h17δ
            hne_jt hbdd_jt hε) := by
      congr 1
    exact hconv ▸ hanti.trans_eq hval1
  have hge_half :
      1 / 2 ≤ nteO3Star triNetwork (17 / 20) (1 / 40) (1 / 10) h17 hδ' h17δ hε := by
    have hs := nteO3_sandwich triNetwork h17 hδ' h17δ hε
    rw [triNetwork_var_eq] at hs
    exact hs.1.trans hs.2.1
  exact le_antisymm hle_half hge_half

/-- Joint non-vacuity and strict separation witness (`triNetwork`): on the concrete 3-node
triangle network `triNetwork` at `γ = 17/20`, `δ' = 1/40`, `γ̃ = 19/20`, `ε = 1/10`, all standing
network assumptions hold (`IsProbDist`, `0 < demand`, `0 ≤ cap`, `(triXStar, triTStar) ∈
ntePolytope`) and the five estimators strictly separate as
`nteU1Star = 0 < nteVarStar = 1/2 = nteO3Star < nteO2Star = 3/4 < nteO1Star = 5/6`. -/
theorem triNetwork_estimator_separation :
    IsProbDist triNetwork.prob ∧ (∀ k, 0 < triNetwork.demand k) ∧ (∀ e, 0 ≤ triNetwork.cap e) ∧
      (triXStar, triTStar) ∈ ntePolytope triNetwork ∧
      nteU1Star triNetwork (17 / 20) = 0 ∧
      nteVarStar triNetwork (17 / 20) = 1 / 2 ∧
      nteO3Star triNetwork (17 / 20) (1 / 40) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) = 1 / 2 ∧
      nteO2Star triNetwork (17 / 20) (19 / 20) = 3 / 4 ∧
      nteO1Star triNetwork (17 / 20) = 5 / 6 ∧
      nteU1Star triNetwork (17 / 20) < nteVarStar triNetwork (17 / 20) ∧
      nteO3Star triNetwork (17 / 20) (1 / 40) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) < nteO2Star triNetwork (17 / 20) (19 / 20) ∧
      nteO2Star triNetwork (17 / 20) (19 / 20) < nteO1Star triNetwork (17 / 20) := by
  have hu1 := triNetwork_u1_eq
  have hvar := triNetwork_var_eq
  have ho3 := triNetwork_o3_eq
  have ho2 := triNetwork_o2_eq
  have ho1 := triNetwork_o1_eq
  refine ⟨triNetwork.isProbDist, triNetwork.demand_pos, triNetwork.cap_nonneg,
    triStar_mem_ntePolytope, hu1, hvar, ho3, ho2, ho1, ?_, ?_, ?_⟩
  · rw [hu1, hvar]; norm_num
  · rw [ho3, ho2]; norm_num
  · rw [ho2, ho1]; norm_num

end TriangleWitness

end Papers.arxiv_2511_23175
