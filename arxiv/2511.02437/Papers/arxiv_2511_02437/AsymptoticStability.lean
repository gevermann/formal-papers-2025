/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_02437.FlowConfinement
public import Papers.arxiv_2511_02437.TechnicalLemma

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic Stability and Flow Integrability Under Acyclic Transition Graphs

This module formalizes Section 3.1 (Assumption 1 and Theorem 1), Section 3.2.1 Remark 3 (sink
persistence), Section 3.2.3 (Lemma 4), and Appendix A (proof of Lemma 4) of K. M. D. Chan,
D. T. Crommelin, and M. R. H. Mandjes, *"Asymptotic behavior for a general class of spreading
models"* (`arXiv:2511.02437v1`).

## Main declarations

- `Papers.arxiv_2511_02437.asymptoticLimit`
- `Papers.arxiv_2511_02437.DispersionModel.subsetSum`,
  `Papers.arxiv_2511_02437.DispersionModel.ancestors`,
  `Papers.arxiv_2511_02437.DispersionModel.strictAncestors`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.antitoneOn_subsetSum_of_closed_predecessors`
- `Papers.arxiv_2511_02437.DispersionModel.IsSolution.tendsto_asymptoticLimit`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.asymptoticLimit_mem_Icc`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.sum_asymptoticLimit`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.tendsto_inflow_zero`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.tendsto_outflow_zero`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.tendsto_netFlow_zero`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.tendsto_deriv_zero`,
  `Papers.arxiv_2511_02437.DispersionModel.asymptotic_stability`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.asymptoticLimit_pos_of_isSink`
- `Papers.arxiv_2511_02437.DispersionModel.integrableOn_inflow`,
  `Papers.arxiv_2511_02437.DispersionModel.integrableOn_outflow`,
  `Papers.arxiv_2511_02437.DispersionModel.integrableOn_inflow_and_outflow`,
  and inside `Papers.arxiv_2511_02437.DispersionModel.IsSolution`:
  `integral_Ici_inflow_sub_integral_Ici_outflow`

## Source correspondence

- `main.tex`:
  - Section 3.1, Assumption 1 & Theorem 1 (`\label{MR}`, lines 390–485):
    `asymptoticLimit`, `DispersionModel.subsetSum`, `DispersionModel.ancestors`,
    `DispersionModel.strictAncestors`, `DispersionModel.asymptotic_stability`.
  - Section 3.2.1, Remark 3 (line 533): `IsSolution.monotoneOn_of_isSink`,
    `IsSolution.asymptoticLimit_pos_of_isSink`.
  - Section 3.2.3, Lemma 4 (`\label{lem:I_and_O_finite}`, lines 616–618 & Appendix A lines
    1822–1841): `DispersionModel.integrableOn_inflow`, `DispersionModel.integrableOn_outflow`,
    `DispersionModel.integrableOn_inflow_and_outflow`,
    `IsSolution.integral_Ici_inflow_sub_integral_Ici_outflow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Filter Finset Function MeasureTheory Relation Topology

/-- The asymptotic limit value $y_i^* := \lim_{t \to \infty} y_i(t)$ of state `i` along a
trajectory `y`. -/
noncomputable def asymptoticLimit {V : Type*} (y : ℝ → V → ℝ) (i : V) : ℝ :=
  limUnder atTop (fun t ↦ y t i)

lemma asymptoticLimit_def {V : Type*} (y : ℝ → V → ℝ) (i : V) :
    asymptoticLimit y i = limUnder atTop (fun t ↦ y t i) := by rfl

namespace DispersionModel

/-- The partial population sum $Z_U(t) := \sum_{k \in U} y_k(t)$ over a subset of states
`U : Finset V`. -/
def subsetSum {V : Type*} (U : Finset V) (y : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ U, y t k

lemma subsetSum_def {V : Type*} (U : Finset V) (y : ℝ → V → ℝ) (t : ℝ) :
    subsetSum U y t = ∑ k ∈ U, y t k := by rfl

@[simp, grind =] theorem subsetSum_apply {V : Type*} (U : Finset V) (y : ℝ → V → ℝ) (t : ℝ) :
    subsetSum U y t = ∑ k ∈ U, y t k := by rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of transition-graph ancestors of state `i` (all states `k` from which `i` is
reachable in zero or more directed transition steps). -/
noncomputable def ancestors (M : DispersionModel V) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun k ↦ ReflTransGen M.transitionGraph.Adj k i

lemma ancestors_def (M : DispersionModel V) (i : V) :
    M.ancestors i =
      @Finset.filter V (fun k ↦ ReflTransGen M.transitionGraph.Adj k i)
        (Classical.decPred _) Finset.univ := by
  rw [ancestors]

@[simp, grind =] theorem mem_ancestors {M : DispersionModel V} {i k : V} :
    k ∈ M.ancestors i ↔ ReflTransGen M.transitionGraph.Adj k i := by
  classical simp [ancestors_def]

/-- Every state `i` belongs to `M.ancestors i`. -/
theorem self_mem_ancestors (M : DispersionModel V) (i : V) : i ∈ M.ancestors i :=
  mem_ancestors.mpr .refl

/-- The ancestor set `M.ancestors i` is closed under transition predecessors. -/
theorem ancestors_closed_predecessors (M : DispersionModel V) (i : V) :
    ∀ k ∈ M.ancestors i, ∀ n : V, M.transitionGraph.Adj n k → n ∈ M.ancestors i :=
  fun _ hk _ hadj ↦ mem_ancestors.mpr (.head hadj (mem_ancestors.mp hk))

/-- The finite set of strict transition-graph ancestors `(M.ancestors i).erase i` of state `i`. -/
noncomputable def strictAncestors (M : DispersionModel V) (i : V) : Finset V :=
  (M.ancestors i).erase i

lemma strictAncestors_def (M : DispersionModel V) (i : V) :
    M.strictAncestors i = (M.ancestors i).erase i := by rfl

@[simp, grind =] theorem mem_strictAncestors {M : DispersionModel V} {i k : V} :
    k ∈ M.strictAncestors i ↔ k ≠ i ∧ ReflTransGen M.transitionGraph.Adj k i := by
  rw [strictAncestors_def, mem_erase, mem_ancestors]

/-- When `M.transitionGraph` is acyclic, `M.strictAncestors i` is closed under transition
predecessors. -/
theorem strictAncestors_closed_predecessors (M : DispersionModel V)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    ∀ k ∈ M.strictAncestors i, ∀ n : V, M.transitionGraph.Adj n k → n ∈ M.strictAncestors i := by
  intro k hk n hadj
  have hki : ReflTransGen M.transitionGraph.Adj k i := (mem_strictAncestors.mp hk).2
  have hni : TransGen M.transitionGraph.Adj n i := TransGen.head' hadj hki
  exact mem_strictAncestors.mpr ⟨hacyc.ne_of_transGen hni, hni.to_reflTransGen⟩

/-- Every state variable $y_i(t)$ is the difference of the ancestor sums over `M.ancestors i` and
`M.strictAncestors i`. -/
theorem subsetSum_ancestors_sub_strictAncestors (M : DispersionModel V) (y : ℝ → V → ℝ)
    (i : V) (t : ℝ) :
    subsetSum (M.ancestors i) y t - subsetSum (M.strictAncestors i) y t = y t i := by
  simp only [subsetSum_def, strictAncestors_def]
  rw [← insert_erase (M.self_mem_ancestors i), sum_insert (notMem_erase i _),
    erase_insert (notMem_erase i _)]
  exact add_sub_cancel_right (y t i) _

namespace IsSolution
variable {M : DispersionModel V} {y : ℝ → V → ℝ}

/-- For any solution `y` of `M`, the subset sum $Z_U(t)$ is non-negative for all $t \ge 0$. -/
theorem subsetSum_nonneg (hy : M.IsSolution y) (U : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ subsetSum U y t := by
  rw [subsetSum_def]
  exact sum_nonneg fun k _ ↦ hy.nonneg ht k

/-- For any solution `y` of `M`, the subset sum $Z_U(t)$ is at most $1$ for all $t \ge 0$. -/
theorem subsetSum_le_one (hy : M.IsSolution y) (U : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    subsetSum U y t ≤ 1 := by
  rw [subsetSum_def, ← hy.sum_eq_one ht]
  exact sum_le_univ_sum_of_nonneg fun k ↦ hy.nonneg ht k

/-- For any solution `y` of `M`, the subset sum $Z_U(t)$ is at most `U.card` for all $t \ge 0$. -/
theorem subsetSum_le_card (hy : M.IsSolution y) (U : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    subsetSum U y t ≤ U.card := by
  rw [subsetSum_def]
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    sum_le_sum fun k (_ : k ∈ U) ↦ hy.le_one ht k

/-- Time derivative of a subset sum $Z_U(t)$ along a solution trajectory. -/
theorem hasDerivAt_subsetSum (hy : M.IsSolution y) (U : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (subsetSum U y) (∑ k ∈ U, M.netFlow (y t) k) t := by
  have h := HasDerivAt.sum fun k (_ : k ∈ U) ↦ hy.hasDerivAt_apply t ht k
  have heq : subsetSum U y = fun s ↦ ∑ k ∈ U, y s k := funext fun s ↦ subsetSum_def U y s
  rw [heq]
  simpa only [sum_fn] using h

/-- Time derivative of a predecessor-closed subset sum $Z_U(t)$ along a solution trajectory:
$\frac{d}{dt} Z_U(t) = -\sum_{k \in U} \sum_{p \notin U} \sum_j \beta^p_{kj} y_k(t) y_j(t)$. -/
theorem hasDerivAt_subsetSum_of_closed_predecessors (hy : M.IsSolution y) (U : Finset V)
    (hclosed : ∀ k ∈ U, ∀ n : V, M.transitionGraph.Adj n k → n ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (subsetSum U y)
      (- ∑ k ∈ U, ∑ p ∈ Uᶜ, ∑ j : V, M.rate p k j * y t k * y t j) t := by
  rw [← M.sum_netFlow_subset_of_closed_predecessors (y t) U hclosed]
  exact hy.hasDerivAt_subsetSum U ht

/-- Every predecessor-closed subset sum $Z_U(t)$ is non-increasing on $[0, \infty)$. -/
theorem antitoneOn_subsetSum_of_closed_predecessors (hy : M.IsSolution y) (U : Finset V)
    (hclosed : ∀ k ∈ U, ∀ n : V, M.transitionGraph.Adj n k → n ∈ U) :
    AntitoneOn (subsetSum U y) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hy.hasDerivAt_subsetSum U ht).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hy.hasDerivAt_subsetSum_of_closed_predecessors U hclosed
        (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ ?_
  have ht' : 0 ≤ t := interior_subset ht
  refine neg_nonpos.mpr (sum_nonneg fun k _ ↦ sum_nonneg fun p _ ↦ sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (M.rate_nonneg p k j) (hy.nonneg ht' k)) (hy.nonneg ht' j)

/-- Every predecessor-closed subset sum $Z_U(t)$ converges as $t \to \infty$ to a limit in
$[0, 1]$ (and hence in $[0, |U|]$). -/
theorem exists_tendsto_subsetSum_of_closed_predecessors (hy : M.IsSolution y) (U : Finset V)
    (hclosed : ∀ k ∈ U, ∀ n : V, M.transitionGraph.Adj n k → n ∈ U) :
    ∃ Z : ℝ, Z ∈ Set.Icc 0 1 ∧ Z ∈ Set.Icc 0 (U.card : ℝ) ∧
      Tendsto (subsetSum U y) atTop (𝓝 Z) := by
  obtain ⟨Z, hZ0, hZ⟩ :=
    exists_tendsto_of_antitoneOn_Ici (hy.antitoneOn_subsetSum_of_closed_predecessors U hclosed)
      fun t ht ↦ hy.subsetSum_nonneg U ht
  have hZ1 : Z ≤ 1 :=
    le_of_tendsto hZ ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hy.subsetSum_le_one U ht)
  have hZcard : Z ≤ U.card :=
    le_of_tendsto hZ ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hy.subsetSum_le_card U ht)
  exact ⟨Z, ⟨hZ0, hZ1⟩, ⟨hZ0, hZcard⟩, hZ⟩

/-- When `M.transitionGraph` is acyclic, every state fraction $y_i(t)$ converges to a finite limit
as $t \to \infty$. -/
theorem exists_tendsto_apply (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    ∃ L : ℝ, Tendsto (fun t ↦ y t i) atTop (𝓝 L) := by
  obtain ⟨Z₁, -, -, hZ₁⟩ :=
    hy.exists_tendsto_subsetSum_of_closed_predecessors (M.ancestors i)
      (M.ancestors_closed_predecessors i)
  obtain ⟨Z₂, -, -, hZ₂⟩ :=
    hy.exists_tendsto_subsetSum_of_closed_predecessors (M.strictAncestors i)
      (M.strictAncestors_closed_predecessors hacyc i)
  refine ⟨Z₁ - Z₂, ?_⟩
  simpa only [M.subsetSum_ancestors_sub_strictAncestors y i] using hZ₁.sub hZ₂

/-- When `M.transitionGraph` is acyclic, each state variable $y_i(t)$ converges to
`asymptoticLimit y i` as $t \to \infty$. -/
theorem tendsto_asymptoticLimit (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (i : V) : Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) := by
  obtain ⟨L, hL⟩ := hy.exists_tendsto_apply hacyc i
  rwa [asymptoticLimit_def, hL.limUnder_eq]

/-- When `M.transitionGraph` is acyclic, every asymptotic state limit is non-negative. -/
theorem asymptoticLimit_nonneg (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (i : V) : 0 ≤ asymptoticLimit y i :=
  ge_of_tendsto (hy.tendsto_asymptoticLimit hacyc i)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hy.nonneg ht i)

/-- When `M.transitionGraph` is acyclic, every asymptotic state limit is at most $1$. -/
theorem asymptoticLimit_le_one (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (i : V) : asymptoticLimit y i ≤ 1 :=
  le_of_tendsto (hy.tendsto_asymptoticLimit hacyc i)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hy.le_one ht i)

/-- When `M.transitionGraph` is acyclic, every asymptotic state limit lies in $[0, 1]$. -/
theorem asymptoticLimit_mem_Icc (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (i : V) : asymptoticLimit y i ∈ Set.Icc 0 1 :=
  ⟨hy.asymptoticLimit_nonneg hacyc i, hy.asymptoticLimit_le_one hacyc i⟩

/-- When `M.transitionGraph` is acyclic, the asymptotic state limits sum to $1$. -/
theorem sum_asymptoticLimit (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) :
    ∑ i : V, asymptoticLimit y i = 1 := by
  have hsum : Tendsto (fun t ↦ ∑ i : V, y t i) atTop (𝓝 (∑ i : V, asymptoticLimit y i)) :=
    tendsto_finsetSum univ fun i _ ↦ hy.tendsto_asymptoticLimit hacyc i
  have hconst : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine tendsto_nhds_unique hsum (hconst.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hy.sum_eq_one ht).symm

/-- When `M.transitionGraph` is acyclic, $S_i(y(t)) \to S_i(y^*)$ as $t \to \infty$. -/
theorem tendsto_unitOutflowRate (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (i : V) :
    Tendsto (fun t ↦ M.unitOutflowRate (y t) i) atTop
      (𝓝 (M.unitOutflowRate (asymptoticLimit y) i)) := by
  simp only [unitOutflowRate_def]
  exact tendsto_finsetSum univ fun m _ ↦
    (hy.tendsto_asymptoticLimit hacyc m).const_mul (M.rate i i m)

/-- When `M.transitionGraph` is acyclic, $O_i(y(t)) \to O_i(y^*)$ as $t \to \infty$. -/
theorem tendsto_outflow (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (fun t ↦ M.outflow (y t) i) atTop (𝓝 (M.outflow (asymptoticLimit y) i)) := by
  simp only [outflow_def]
  exact (hy.tendsto_asymptoticLimit hacyc i).mul (hy.tendsto_unitOutflowRate hacyc i)

/-- When `M.transitionGraph` is acyclic, $I_i(y(t)) \to I_i(y^*)$ as $t \to \infty$. -/
theorem tendsto_inflow (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (fun t ↦ M.inflow (y t) i) atTop (𝓝 (M.inflow (asymptoticLimit y) i)) := by
  simp only [inflow_def]
  refine tendsto_finsetSum (univ.erase i) fun n _ ↦ tendsto_finsetSum univ fun k _ ↦ ?_
  exact ((hy.tendsto_asymptoticLimit hacyc n).const_mul (M.rate i n k)).mul
    (hy.tendsto_asymptoticLimit hacyc k)

/-- When `M.transitionGraph` is acyclic, $I_i(y(t)) - O_i(y(t)) \to I_i(y^*) - O_i(y^*)$ as
$t \to \infty$. -/
theorem tendsto_netFlow (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (fun t ↦ M.netFlow (y t) i) atTop (𝓝 (M.netFlow (asymptoticLimit y) i)) := by
  simp only [netFlow_def]
  exact (hy.tendsto_inflow hacyc i).sub (hy.tendsto_outflow hacyc i)

/-- When `M.transitionGraph` is acyclic, both the inflow $I_i(y(t))$ and the outflow $O_i(y(t))$
converge to $0$ as $t \to \infty$. -/
theorem tendsto_inflow_and_outflow_zero (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (fun t ↦ M.inflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.outflow (y t) i) atTop (𝓝 0) := by
  have : IsTrans V (TransGen M.transitionGraph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen M.transitionGraph.Adj) := ⟨hacyc⟩
  have hwf : WellFounded (TransGen M.transitionGraph.Adj) :=
    Finite.wellFounded_of_trans_of_irrefl (TransGen M.transitionGraph.Adj)
  induction i using hwf.induction with
  | h m ih =>
    have hsum_pred :
        Tendsto (fun t ↦ ∑ k ∈ M.transitionPredecessors m, M.outflow (y t) k) atTop (𝓝 0) := by
      simpa only [sum_const_zero] using
        tendsto_finsetSum (M.transitionPredecessors m) fun k hk ↦
          (ih k (.single (M.mem_transitionPredecessors_iff_transitionGraph_adj.mp hk))).2
    have hin : Tendsto (fun t ↦ M.inflow (y t) m) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_pred
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hy.inflow_nonneg ht m)
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
          hy.inflow_le_sum_transitionPredecessors_outflow ht m)
    have hderiv_sub : ∀ t ≥ 0,
        HasDerivAt (fun s ↦ y s m) (M.inflow (y t) m - M.outflow (y t) m) t := fun t ht ↦ by
      rw [← netFlow_def]
      exact hy.hasDerivAt_apply t ht m
    have hout : Tendsto (fun t ↦ M.outflow (y t) m) atTop (𝓝 0) :=
      (tendsto_zero_of_hasDerivAt_sub_of_tendsto_zero_of_tendsto
        hderiv_sub (fun t ht ↦ hy.mem_Ioo ht m)
        hin (hy.tendsto_outflow hacyc m)).1
    exact ⟨hin, hout⟩

/-- When `M.transitionGraph` is acyclic, $\lim_{t \to \infty} I_i(y(t)) = 0$. -/
theorem tendsto_inflow_zero (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (fun t ↦ M.inflow (y t) i) atTop (𝓝 0) :=
  (hy.tendsto_inflow_and_outflow_zero hacyc i).1

/-- When `M.transitionGraph` is acyclic, $\lim_{t \to \infty} O_i(y(t)) = 0$. -/
theorem tendsto_outflow_zero (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (fun t ↦ M.outflow (y t) i) atTop (𝓝 0) :=
  (hy.tendsto_inflow_and_outflow_zero hacyc i).2

/-- When `M.transitionGraph` is acyclic, $\lim_{t \to \infty} (I_i(y(t)) - O_i(y(t))) = 0$. -/
theorem tendsto_netFlow_zero (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (fun t ↦ M.netFlow (y t) i) atTop (𝓝 0) := by
  simp only [netFlow_def]
  simpa only [sub_zero] using
    (hy.tendsto_inflow_zero hacyc i).sub (hy.tendsto_outflow_zero hacyc i)

/-- When `M.transitionGraph` is acyclic, $\lim_{t \to \infty} \frac{d}{dt} y_i(t) = 0$. -/
theorem tendsto_deriv_zero (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) := by
  refine (hy.tendsto_netFlow_zero hacyc i).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact ((hy.hasDerivAt_apply t ht i).deriv).symm

/-- When `M.transitionGraph` is acyclic, the inflow evaluated at the asymptotic limit vanishes:
$I_i(y^*) = 0$. -/
theorem inflow_asymptoticLimit_eq_zero (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (i : V) : M.inflow (asymptoticLimit y) i = 0 :=
  tendsto_nhds_unique (hy.tendsto_inflow hacyc i) (hy.tendsto_inflow_zero hacyc i)

/-- When `M.transitionGraph` is acyclic, the outflow evaluated at the asymptotic limit vanishes:
$O_i(y^*) = 0$. -/
theorem outflow_asymptoticLimit_eq_zero (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) : M.outflow (asymptoticLimit y) i = 0 :=
  tendsto_nhds_unique (hy.tendsto_outflow hacyc i) (hy.tendsto_outflow_zero hacyc i)

/-- When `M.transitionGraph` is acyclic, the net flow evaluated at the asymptotic limit vanishes:
$I_i(y^*) - O_i(y^*) = 0$. -/
theorem netFlow_asymptoticLimit_eq_zero (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) : M.netFlow (asymptoticLimit y) i = 0 :=
  tendsto_nhds_unique (hy.tendsto_netFlow hacyc i) (hy.tendsto_netFlow_zero hacyc i)

/-- Asymptotic stability of an interaction-driven dispersion model with acyclic transition graph:
for every state `i : V`, $y_i(t) \to y_i^* \in [0, 1]$, $\frac{dy_i}{dt} \to 0$,
$I_i(y(t)) - O_i(y(t)) \to 0$, $O_i(y(t)) \to 0$, and $I_i(y(t)) \to 0$ as $t \to \infty$. -/
theorem asymptotic_stability (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.inflow (y t) i) atTop (𝓝 0) :=
  ⟨hy.asymptoticLimit_mem_Icc hacyc i, hy.tendsto_asymptoticLimit hacyc i,
    hy.tendsto_deriv_zero hacyc i, hy.tendsto_netFlow_zero hacyc i,
    hy.tendsto_outflow_zero hacyc i, hy.tendsto_inflow_zero hacyc i⟩

/-- If `i` is a sink in `M.transitionGraph`, then $t \mapsto y_i(t)$ is monotone non-decreasing on
$[0, \infty)$. -/
theorem monotoneOn_of_isSink (hy : M.IsSolution y) {i : V} (hi : M.transitionGraph.IsSink i) :
    MonotoneOn (fun t ↦ y t i) (Set.Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (hy.continuousOn_apply i)
    (fun t ht ↦ (hy.hasDerivAt_apply t (interior_subset ht) i).hasDerivWithinAt) fun t ht ↦ ?_
  have ht' : 0 ≤ t := interior_subset ht
  rw [netFlow_def, M.outflow_eq_zero_of_isSink (y t) hi, sub_zero]
  exact hy.inflow_nonneg ht' i

/-- When `M.transitionGraph` is acyclic and `i` is a sink in `M.transitionGraph`,
$y_i(0) \le y_i^*$. -/
theorem init_le_asymptoticLimit_of_isSink (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {i : V} (hi : M.transitionGraph.IsSink i) :
    y 0 i ≤ asymptoticLimit y i :=
  ge_of_tendsto (hy.tendsto_asymptoticLimit hacyc i)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      hy.monotoneOn_of_isSink hi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)

/-- When `M.transitionGraph` is acyclic, every sink state in `M.transitionGraph` has a strictly
positive asymptotic limit ($0 < y_i^*$). -/
theorem asymptoticLimit_pos_of_isSink (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    {i : V} (hi : M.transitionGraph.IsSink i) : 0 < asymptoticLimit y i :=
  (hy.init_pos i).trans_le (hy.init_le_asymptoticLimit_of_isSink hacyc hi)

/-- When `M.transitionGraph` is acyclic, every sink state in `M.dependencyGraph` has a strictly
positive asymptotic limit ($0 < y_i^*$). -/
theorem asymptoticLimit_pos_of_isSink_dependencyGraph (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {i : V} (hi : M.dependencyGraph.IsSink i) :
    0 < asymptoticLimit y i :=
  hy.asymptoticLimit_pos_of_isSink hacyc
    ((M.isSink_dependencyGraph_iff_isSink_transitionGraph i).mp hi)

/-! ### Flow continuity and $L^1(0, \infty)$ integrability of inflow and outflow -/

/-- Along any solution `y` of `M`, $t \mapsto S_i(y(t))$ is continuous on $[0, \infty)$. -/
theorem continuousOn_unitOutflowRate (hy : M.IsSolution y) (i : V) :
    ContinuousOn (fun t ↦ M.unitOutflowRate (y t) i) (Set.Ici 0) := by
  simp only [unitOutflowRate_def]
  exact continuousOn_finsetSum univ fun m _ ↦ continuousOn_const.mul (hy.continuousOn_apply m)

/-- Along any solution `y` of `M`, $t \mapsto O_i(y(t))$ is continuous on $[0, \infty)$. -/
theorem continuousOn_outflow (hy : M.IsSolution y) (i : V) :
    ContinuousOn (fun t ↦ M.outflow (y t) i) (Set.Ici 0) := by
  simp only [outflow_def]
  exact (hy.continuousOn_apply i).mul (hy.continuousOn_unitOutflowRate i)

/-- Along any solution `y` of `M`, $t \mapsto I_i(y(t))$ is continuous on $[0, \infty)$. -/
theorem continuousOn_inflow (hy : M.IsSolution y) (i : V) :
    ContinuousOn (fun t ↦ M.inflow (y t) i) (Set.Ici 0) := by
  simp only [inflow_def]
  exact continuousOn_finsetSum (univ.erase i) fun n _ ↦
    continuousOn_finsetSum univ fun k _ ↦
      (continuousOn_const.mul (hy.continuousOn_apply n)).mul (hy.continuousOn_apply k)

/-- Along any solution `y` of `M`, $t \mapsto I_i(y(t)) - O_i(y(t))$ is continuous on
$[0, \infty)$. -/
theorem continuousOn_netFlow (hy : M.IsSolution y) (i : V) :
    ContinuousOn (fun t ↦ M.netFlow (y t) i) (Set.Ici 0) := by
  simp only [netFlow_def]
  exact (hy.continuousOn_inflow i).sub (hy.continuousOn_outflow i)

/-- Along any solution `y` of `M`, $I_i(y(t))$ is interval-integrable on $[0, T]$ for $T \ge 0$. -/
theorem intervalIntegrable_inflow (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    IntervalIntegrable (fun t ↦ M.inflow (y t) i) volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hT]
  exact (hy.continuousOn_inflow i).mono Set.Icc_subset_Ici_self

/-- Along any solution `y` of `M`, $O_i(y(t))$ is interval-integrable on $[0, T]$ for $T \ge 0$. -/
theorem intervalIntegrable_outflow (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    IntervalIntegrable (fun t ↦ M.outflow (y t) i) volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hT]
  exact (hy.continuousOn_outflow i).mono Set.Icc_subset_Ici_self

/-- Along any solution `y` of `M`, $I_i(y(t)) - O_i(y(t))$ is interval-integrable on $[0, T]$ for
$T \ge 0$. -/
theorem intervalIntegrable_netFlow (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    IntervalIntegrable (fun t ↦ M.netFlow (y t) i) volume 0 T := by
  simp only [netFlow_def]
  exact (hy.intervalIntegrable_inflow hT i).sub (hy.intervalIntegrable_outflow hT i)

/-- Along any solution `y` of `M`, $O_i(y(t))$ is integrable on $(0, T]$ for all $T \in \mathbb{R}$.
-/
theorem integrableOn_Ioc_outflow (hy : M.IsSolution y) (T : ℝ) (i : V) :
    IntegrableOn (fun t ↦ M.outflow (y t) i) (Set.Ioc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hy.intervalIntegrable_outflow hT i)
  · rw [Set.Ioc_eq_empty (not_lt.mpr hT.le)]
    exact integrableOn_empty

/-- Finite-horizon fundamental theorem of calculus for state `i`:
$\int_0^T (I_i(y(t)) - O_i(y(t)))\,dt = y_i(T) - y_i(0)$ for all $T \ge 0$. -/
theorem integral_netFlow_eq_sub (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    ∫ t in (0 : ℝ)..T, M.netFlow (y t) i = y T i - y 0 i :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    ((hy.continuousOn_apply i).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hy.hasDerivAt_apply s hs.1.le i)
    (hy.intervalIntegrable_netFlow hT i)

/-- Finite-horizon flow balance for state `i`:
$\int_0^T I_i(y(t))\,dt - \int_0^T O_i(y(t))\,dt = y_i(T) - y_i(0)$ for all $T \ge 0$. -/
theorem integral_inflow_sub_integral_outflow (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    (∫ t in (0 : ℝ)..T, M.inflow (y t) i) - (∫ t in (0 : ℝ)..T, M.outflow (y t) i) =
      y T i - y 0 i := by
  rw [← intervalIntegral.integral_sub (hy.intervalIntegrable_inflow hT i)
    (hy.intervalIntegrable_outflow hT i)]
  simpa only [netFlow_def] using hy.integral_netFlow_eq_sub hT i

/-- When `M.transitionGraph` is acyclic, both the inflow $t \mapsto I_i(y(t))$ and the outflow
$t \mapsto O_i(y(t))$ are integrable on $[0, \infty)$ for every state `i : V`. -/
theorem integrableOn_inflow_and_outflow (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    IntegrableOn (fun t ↦ M.inflow (y t) i) (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ M.outflow (y t) i) (Set.Ici 0) := by
  have : IsTrans V (TransGen M.transitionGraph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen M.transitionGraph.Adj) := ⟨hacyc⟩
  have hwf : WellFounded (TransGen M.transitionGraph.Adj) :=
    Finite.wellFounded_of_trans_of_irrefl (TransGen M.transitionGraph.Adj)
  induction i using hwf.induction with
  | h m ih =>
    have hsum_pred :
        IntegrableOn (fun t ↦ ∑ k ∈ M.transitionPredecessors m, M.outflow (y t) k) (Set.Ici 0) :=
      integrable_finsetSum (M.transitionPredecessors m) fun k hk ↦
        (ih k (.single (M.mem_transitionPredecessors_iff_transitionGraph_adj.mp hk))).2
    have hin : IntegrableOn (fun t ↦ M.inflow (y t) m) (Set.Ici 0) := by
      refine hsum_pred.mono' ((hy.continuousOn_inflow m).aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_of_nonneg (hy.inflow_nonneg ht m)]
      exact hy.inflow_le_sum_transitionPredecessors_outflow ht m
    have hout_Ioi : IntegrableOn (fun t ↦ M.outflow (y t) m) (Set.Ioi 0) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
        ((∫ t in Set.Ici (0 : ℝ), M.inflow (y t) m) + 1) 0
        (fun T ↦ hy.integrableOn_Ioc_outflow T m) tendsto_id ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hnorm_eq :
          (∫ t in (0 : ℝ)..T, ‖M.outflow (y t) m‖) = ∫ t in (0 : ℝ)..T, M.outflow (y t) m := by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        exact Real.norm_of_nonneg (hy.outflow_nonneg ht.1.le m)
      have hin_le :
          (∫ t in (0 : ℝ)..T, M.inflow (y t) m) ≤ ∫ t in Set.Ici (0 : ℝ), M.inflow (y t) m := by
        rw [intervalIntegral.integral_of_le hT]
        refine setIntegral_mono_set hin ?_ (ae_of_all _ fun _ h ↦ h.1.le)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht using hy.inflow_nonneg ht m
      have hbal := hy.integral_inflow_sub_integral_outflow hT m
      have hyT : 0 < y T m := hy.pos hT m
      have hy0 : y 0 m < 1 := hy.init_lt_one m
      linarith
    exact ⟨hin, (integrableOn_Ici_iff_integrableOn_Ioi (f := fun t ↦ M.outflow (y t) m)).mpr
      hout_Ioi⟩

/-- When `M.transitionGraph` is acyclic, $t \mapsto I_i(y(t))$ is integrable on $[0, \infty)$. -/
theorem integrableOn_inflow (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    IntegrableOn (fun t ↦ M.inflow (y t) i) (Set.Ici 0) :=
  (hy.integrableOn_inflow_and_outflow hacyc i).1

/-- When `M.transitionGraph` is acyclic, $t \mapsto O_i(y(t))$ is integrable on $[0, \infty)$. -/
theorem integrableOn_outflow (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    IntegrableOn (fun t ↦ M.outflow (y t) i) (Set.Ici 0) :=
  (hy.integrableOn_inflow_and_outflow hacyc i).2

/-- When `M.transitionGraph` is acyclic, $t \mapsto I_i(y(t)) - O_i(y(t))$ is integrable on
$[0, \infty)$. -/
theorem integrableOn_netFlow (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    IntegrableOn (fun t ↦ M.netFlow (y t) i) (Set.Ici 0) := by
  simp only [netFlow_def]
  exact (hy.integrableOn_inflow hacyc i).sub (hy.integrableOn_outflow hacyc i)

/-- Improper fundamental theorem of calculus on $[0, \infty)$ for state `i`:
$\int_0^\infty (I_i(y(t)) - O_i(y(t)))\,dt = y_i^* - y_i(0)$. -/
theorem integral_Ici_netFlow (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    ∫ t in Set.Ici (0 : ℝ), M.netFlow (y t) i = asymptoticLimit y i - y 0 i := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hIoi : IntegrableOn (fun t ↦ M.netFlow (y t) i) (Set.Ioi 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := fun t ↦ M.netFlow (y t) i)).mp
      (hy.integrableOn_netFlow hacyc i)
  exact integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ hy.hasDerivAt_apply t ht i) hIoi (hy.tendsto_asymptoticLimit hacyc i)

/-- Improper flow-balance identity on $[0, \infty)$:
$\int_0^\infty I_i(y(t))\,dt - \int_0^\infty O_i(y(t))\,dt = y_i^* - y_i(0)$. -/
theorem integral_Ici_inflow_sub_integral_Ici_outflow (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    (∫ t in Set.Ici (0 : ℝ), M.inflow (y t) i) - (∫ t in Set.Ici (0 : ℝ), M.outflow (y t) i) =
      asymptoticLimit y i - y 0 i := by
  rw [← integral_sub (hy.integrableOn_inflow hacyc i) (hy.integrableOn_outflow hacyc i)]
  simpa only [netFlow_def] using hy.integral_Ici_netFlow hacyc i

end IsSolution

/-- Asymptotic stability of an interaction-driven dispersion model `M` with acyclic transition
graph along a solution `y`. -/
theorem asymptotic_stability (M : DispersionModel V) {y : ℝ → V → ℝ} (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.inflow (y t) i) atTop (𝓝 0) :=
  hy.asymptotic_stability hacyc i

/-- Inflow integrability on $[0, \infty)$ for a dispersion model `M` with acyclic transition graph.
-/
theorem integrableOn_inflow (M : DispersionModel V) {y : ℝ → V → ℝ} (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    IntegrableOn (fun t ↦ M.inflow (y t) i) (Set.Ici 0) :=
  hy.integrableOn_inflow hacyc i

/-- Outflow integrability on $[0, \infty)$ for a dispersion model `M` with acyclic transition graph.
-/
theorem integrableOn_outflow (M : DispersionModel V) {y : ℝ → V → ℝ} (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    IntegrableOn (fun t ↦ M.outflow (y t) i) (Set.Ici 0) :=
  hy.integrableOn_outflow hacyc i

/-- Integrability of inflow and outflow on $[0, \infty)$ for a dispersion model `M` with acyclic
transition graph. -/
theorem integrableOn_inflow_and_outflow (M : DispersionModel V) {y : ℝ → V → ℝ}
    (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (i : V) :
    IntegrableOn (fun t ↦ M.inflow (y t) i) (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ M.outflow (y t) i) (Set.Ici 0) :=
  hy.integrableOn_inflow_and_outflow hacyc i

end DispersionModel
end Papers.arxiv_2511_02437
