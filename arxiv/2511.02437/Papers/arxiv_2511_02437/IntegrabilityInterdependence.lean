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

public import Papers.arxiv_2511_02437.AsymptoticStability

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Vanishing and Persistent States, Integrability, Interdependence, and Exponential Decay

This module formalizes Section 3.2 (Definition 8, Assumption 2, Theorem 2, and Theorem 3) and
Section 3.3 (Conjecture 1) of K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes,
*"Asymptotic behavior for a general class of spreading models"* (`arXiv:2511.02437v1`).

## Main declarations

- `Papers.arxiv_2511_02437.IsVanishing`, `Papers.arxiv_2511_02437.IsPersistent`
- `Papers.arxiv_2511_02437.induce_isAcyclic_mono`,
  `Papers.arxiv_2511_02437.DispersionModel.mapEquiv`,
  `Papers.arxiv_2511_02437.DispersionModel.HasPersistentDependencySuccessor`,
  `Papers.arxiv_2511_02437.DispersionModel.IsDagMinus`,
  `Papers.arxiv_2511_02437.DispersionModel.isDagMinus_iff_isAcyclic_induce`,
  `Papers.arxiv_2511_02437.DispersionModel.isDagMinus_iff_forall_isCycle`
- `Papers.arxiv_2511_02437.DispersionModel.IsSolution.log_apply_sub_log_init_eq`,
  `Papers.arxiv_2511_02437.DispersionModel.integrableOn_of_isVanishing`,
  and inside `Papers.arxiv_2511_02437.DispersionModel`:
  `isPersistent_iff_forall_dependencyGraph_adj_isVanishing`
- `Papers.arxiv_2511_02437.HasExponentialDecay`,
  `Papers.arxiv_2511_02437.ExponentialDecayConjecture`,
  `Papers.arxiv_2511_02437.exponentialDecayConjecture_iff_fintype`

## Source correspondence

- `main.tex`:
  - Section 3.2, Definition 8 (lines 492–499): `IsVanishing`, `IsPersistent`,
    `DispersionModel.IsSolution.isVanishing_or_isPersistent`.
  - Section 3.2.1, Assumption 2 (`\label{ass:depend_dag+}`, lines 512–534):
    `DispersionModel.HasPersistentDependencySuccessor`, `DispersionModel.IsDagMinus`,
    `DispersionModel.isDagMinus_iff_isAcyclic_induce`,
    `DispersionModel.isDagMinus_iff_forall_isCycle`.
  - Section 3.2.3, Equation `\eqref{eq:log}`, Theorem 2, and Theorem 3
    (`\label{thm:vanish_persist_basic}`, lines 622–713):
    `DispersionModel.IsSolution.log_apply_sub_log_init_eq`,
    `DispersionModel.integrableOn_of_isVanishing`,
    `DispersionModel.isPersistent_iff_forall_dependencyGraph_adj_isVanishing`.
  - Section 3.3, Conjecture 1 (`\label{conj:exp_decay}`, lines 1075–1085):
    `HasExponentialDecay`, `ExponentialDecayConjecture`,
    `DispersionModel.IsSolution.isVanishing_of_hasExponentialDecay`,
    `DispersionModel.IsSolution.integrableOn_of_hasExponentialDecay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Filter Finset Function MeasureTheory Relation Topology

/-! ### Induced-subdigraph acyclicity monotonicity -/

/-- Acyclicity of induced subdigraphs is monotone with respect to subset inclusion. -/
theorem induce_isAcyclic_mono {V : Type*} {D : Digraph V} {S₁ S₂ : Set V}
    (h : (D.induce S₂).IsAcyclic) (hsub : S₁ ⊆ S₂) : (D.induce S₁).IsAcyclic := by
  let ι : (D.induce S₁).Hom (D.induce S₂) :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun {_ _} hadj ↦ by
      rw [Digraph.induce_adj] at hadj ⊢
      exact hadj⟩
  exact ι.isAcyclic_of_codomain h

/-! ### Vanishing and persistent asymptotic states -/

/-- State `i` is asymptotically vanishing along `y` if $\lim_{t \to \infty} y_i(t) = 0$. -/
def IsVanishing {V : Type*} (y : ℝ → V → ℝ) (i : V) : Prop :=
  Tendsto (fun t ↦ y t i) atTop (𝓝 0)

lemma isVanishing_def {V : Type*} (y : ℝ → V → ℝ) (i : V) :
    IsVanishing y i = Tendsto (fun t ↦ y t i) atTop (𝓝 0) := by rfl

@[simp, grind =] theorem isVanishing_iff {V : Type*} {y : ℝ → V → ℝ} {i : V} :
    IsVanishing y i ↔ Tendsto (fun t ↦ y t i) atTop (𝓝 0) := by rfl

/-- State `i` is asymptotically persistent along `y` if $y_i(t)$ converges as $t \to \infty$ to a
strictly positive limit $y_i^* > 0$. -/
def IsPersistent {V : Type*} (y : ℝ → V → ℝ) (i : V) : Prop :=
  0 < asymptoticLimit y i ∧ Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i))

lemma isPersistent_def {V : Type*} (y : ℝ → V → ℝ) (i : V) :
    IsPersistent y i =
      (0 < asymptoticLimit y i ∧ Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i))) := by rfl

@[simp, grind =] theorem isPersistent_iff {V : Type*} {y : ℝ → V → ℝ} {i : V} :
    IsPersistent y i ↔
      0 < asymptoticLimit y i ∧ Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) := by rfl

/-- A persistent state cannot be vanishing. -/
theorem IsPersistent.not_isVanishing {V : Type*} {y : ℝ → V → ℝ} {i : V} (hp : IsPersistent y i) :
    ¬ IsVanishing y i := by
  rw [isPersistent_iff] at hp
  rw [isVanishing_iff]
  exact fun hv ↦ hp.1.ne' (tendsto_nhds_unique hp.2 hv)

/-- A vanishing state cannot be persistent. -/
theorem IsVanishing.not_isPersistent {V : Type*} {y : ℝ → V → ℝ} {i : V} (hv : IsVanishing y i) :
    ¬ IsPersistent y i := fun hp ↦ hp.not_isVanishing hv

namespace DispersionModel
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace IsSolution
variable {M : DispersionModel V} {y : ℝ → V → ℝ}

/-- When `M.transitionGraph` is acyclic, state `i` is vanishing if and only if $y_i^* = 0$. -/
theorem isVanishing_iff_asymptoticLimit_eq_zero (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) : IsVanishing y i ↔ asymptoticLimit y i = 0 := by
  rw [isVanishing_iff]
  exact ⟨fun hv ↦ tendsto_nhds_unique (hy.tendsto_asymptoticLimit hacyc i) hv,
    fun h ↦ h ▸ hy.tendsto_asymptoticLimit hacyc i⟩

/-- When `M.transitionGraph` is acyclic, state `i` is persistent if and only if $0 < y_i^*$. -/
theorem isPersistent_iff_asymptoticLimit_pos (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) : IsPersistent y i ↔ 0 < asymptoticLimit y i := by
  rw [isPersistent_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy.tendsto_asymptoticLimit hacyc i⟩⟩

/-- When `M.transitionGraph` is acyclic, every state is either vanishing or persistent. -/
theorem isVanishing_or_isPersistent (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) : IsVanishing y i ∨ IsPersistent y i :=
  (eq_or_lt_of_le (hy.asymptoticLimit_nonneg hacyc i)).imp
    (fun h ↦ (hy.isVanishing_iff_asymptoticLimit_eq_zero hacyc i).mpr h.symm)
    (hy.isPersistent_iff_asymptoticLimit_pos hacyc i).mpr

/-- When `M.transitionGraph` is acyclic, a state is not vanishing if and only if it is persistent.
-/
theorem not_isVanishing_iff_isPersistent (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) : ¬ IsVanishing y i ↔ IsPersistent y i :=
  ⟨fun hnot ↦ (hy.isVanishing_or_isPersistent hacyc i).resolve_left hnot,
    IsPersistent.not_isVanishing⟩

/-- When `M.transitionGraph` is acyclic, a state is not persistent if and only if it is vanishing.
-/
theorem not_isPersistent_iff_isVanishing (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (i : V) : ¬ IsPersistent y i ↔ IsVanishing y i :=
  ⟨fun hnot ↦ (hy.isVanishing_or_isPersistent hacyc i).resolve_right hnot,
    IsVanishing.not_isPersistent⟩

/-- When `M.transitionGraph` is acyclic, every sink in `M.transitionGraph` is persistent. -/
theorem isPersistent_of_isSink (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    {i : V} (hi : M.transitionGraph.IsSink i) : IsPersistent y i :=
  (hy.isPersistent_iff_asymptoticLimit_pos hacyc i).mpr (hy.asymptoticLimit_pos_of_isSink hacyc hi)

/-- When `M.transitionGraph` is acyclic, every sink in `M.dependencyGraph` is persistent. -/
theorem isPersistent_of_isSink_dependencyGraph (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {i : V} (hi : M.dependencyGraph.IsSink i) :
    IsPersistent y i :=
  (hy.isPersistent_iff_asymptoticLimit_pos hacyc i).mpr
    (hy.asymptoticLimit_pos_of_isSink_dependencyGraph hacyc hi)

end IsSolution

/-! ### The $\mathrm{DAG}^-$ dependency graph condition -/

/-- State `j` has a persistent dependency successor along `y` if `M.dependencyGraph.Adj j k` holds
for some persistent state `k`. -/
def HasPersistentDependencySuccessor (M : DispersionModel V) (y : ℝ → V → ℝ) (j : V) : Prop :=
  ∃ k : V, M.dependencyGraph.Adj j k ∧ IsPersistent y k

lemma hasPersistentDependencySuccessor_def (M : DispersionModel V) (y : ℝ → V → ℝ) (j : V) :
    M.HasPersistentDependencySuccessor y j =
      ∃ k : V, M.dependencyGraph.Adj j k ∧ IsPersistent y k := by rfl

@[simp, grind =] theorem hasPersistentDependencySuccessor_iff {M : DispersionModel V}
    {y : ℝ → V → ℝ} {j : V} : M.HasPersistentDependencySuccessor y j ↔
      ∃ k : V, M.dependencyGraph.Adj j k ∧ IsPersistent y k := by rfl

/-- The $\mathrm{DAG}^-$ condition on `M.dependencyGraph` along `y`: every directed cycle in an
induced subdigraph of `M.dependencyGraph` contains at least one state having a persistent
dependency successor. -/
def IsDagMinus (M : DispersionModel V) (y : ℝ → V → ℝ) : Prop :=
  ∀ (C : Set V) (v : C), TransGen (M.dependencyGraph.induce C).Adj v v →
    ∃ j ∈ C, M.HasPersistentDependencySuccessor y j

lemma isDagMinus_def (M : DispersionModel V) (y : ℝ → V → ℝ) :
    M.IsDagMinus y = ∀ (C : Set V) (v : C), TransGen (M.dependencyGraph.induce C).Adj v v →
      ∃ j ∈ C, M.HasPersistentDependencySuccessor y j := by rfl

@[grind =] theorem isDagMinus_iff {M : DispersionModel V} {y : ℝ → V → ℝ} :
    M.IsDagMinus y ↔ ∀ (C : Set V) (v : C), TransGen (M.dependencyGraph.induce C).Adj v v →
      ∃ j ∈ C, M.HasPersistentDependencySuccessor y j := by rfl

/-- `M.IsDagMinus y` holds if and only if the subdigraph of `M.dependencyGraph` induced on states
without a persistent dependency successor is acyclic. -/
theorem isDagMinus_iff_isAcyclic_induce (M : DispersionModel V) (y : ℝ → V → ℝ) :
    M.IsDagMinus y ↔
      (M.dependencyGraph.induce {j : V | ¬ M.HasPersistentDependencySuccessor y j}).IsAcyclic := by
  rw [isDagMinus_iff]
  let S : Set V := {j : V | ¬ M.HasPersistentDependencySuccessor y j}
  refine ⟨fun h v hv ↦ ?_, fun hacyc C v hv ↦ ?_⟩
  · obtain ⟨j, hjS, hjP⟩ := h S v hv; exact hjS hjP
  · by_contra! hnone; exact induce_isAcyclic_mono hacyc (fun j hjC ↦ hnone j hjC) v hv

/-- Characterization of `M.IsDagMinus y` via simple directed cycles `TauCeti.ArrowWalk.IsCycle` in
`M.dependencyGraph`. -/
theorem isDagMinus_iff_forall_isCycle (M : DispersionModel V) (y : ℝ → V → ℝ) :
    M.IsDagMinus y ↔
      ∀ (v : V) (c : TauCeti.ArrowWalk M.dependencyGraph.AdjHom v v),
        c.IsCycle → ∃ j ∈ c.vertices, M.HasPersistentDependencySuccessor y j := by
  rw [isDagMinus_iff]
  constructor
  · intro h v c hc
    have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    cases c with
    | nil => exact (Nat.lt_irrefl 0 hpos).elim
    | @cons u _ p e =>
      let C : Set V := {w : V | w ∈ TauCeti.ArrowWalk.vertices (Q := M.dependencyGraph.AdjHom)
        (TauCeti.ArrowWalk.cons p e)}
      have hvC : v ∈ C := @Quiver.Path.start_mem_vertices V ⟨M.dependencyGraph.AdjHom⟩ v v
        (TauCeti.ArrowWalk.cons p e)
      have hpC : ∀ w ∈ @Quiver.Path.vertices V ⟨M.dependencyGraph.AdjHom⟩ v u p, w ∈ C :=
        fun w hw ↦ by
          change w ∈ (@Quiver.Path.vertices V ⟨M.dependencyGraph.AdjHom⟩ v u p).concat v
          rw [List.concat_eq_append, List.mem_append]; exact .inl hw
      have huC : u ∈ C := hpC u (@Quiver.Path.end_mem_vertices V ⟨M.dependencyGraph.AdjHom⟩ v u p)
      have hreach : ReflTransGen (M.dependencyGraph.induce C).Adj ⟨v, hvC⟩ ⟨u, huC⟩ :=
        Digraph.reflTransGen_induce_iff.mpr ⟨p, hpC⟩
      exact h C ⟨v, hvC⟩ (TransGen.tail' hreach (Digraph.induce_adj.mpr e.down))
  · intro hcyc C v hv
    obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hv
    obtain ⟨p, hpC⟩ := Digraph.reflTransGen_induce_iff.mp hvu
    let w₀ : TauCeti.ArrowWalk M.dependencyGraph.AdjHom v.1 v.1 :=
      p.cons ⟨Digraph.induce_adj.mp huv⟩
    have hw₀ : ∀ x ∈ TauCeti.ArrowWalk.vertices w₀, x ∈ C := fun x hx ↦ by
      change x ∈ (@Quiver.Path.vertices V ⟨M.dependencyGraph.AdjHom⟩ v.1 u.1 p).concat v.1 at hx
      rw [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hpC x) fun hxv ↦ hxv ▸ v.2
    obtain ⟨c, hc, hsub⟩ := w₀.exists_isCycle_arrows_subset (Nat.succ_pos _)
    obtain ⟨j, hjc, hjP⟩ := hcyc v.1 c hc
    exact ⟨j, hw₀ j (TauCeti.ArrowWalk.vertices_subset_of_arrows_subset hsub hjc), hjP⟩

/-- Every dispersion model whose dependency graph is acyclic satisfies `IsDagMinus`. -/
theorem isDagMinus_of_isAcyclic_dependencyGraph (M : DispersionModel V) (y : ℝ → V → ℝ)
    (h : M.dependencyGraph.IsAcyclic) : M.IsDagMinus y :=
  (M.isDagMinus_iff_isAcyclic_induce y).mpr (h.induce _)

namespace IsSolution
variable {M : DispersionModel V} {y : ℝ → V → ℝ}

/-- When `M.transitionGraph` is acyclic, any state `j` with a dependency edge to a transition-graph
sink `k` has a persistent dependency successor. -/
theorem hasPersistentDependencySuccessor_of_adj_isSink (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {j k : V} (hadj : M.dependencyGraph.Adj j k)
    (hsink : M.transitionGraph.IsSink k) : M.HasPersistentDependencySuccessor y j :=
  hasPersistentDependencySuccessor_iff.mpr ⟨k, hadj, hy.isPersistent_of_isSink hacyc hsink⟩

/-- When `M.transitionGraph` is acyclic, any state `j` with a dependency edge to a dependency-graph
sink `k` has a persistent dependency successor. -/
theorem hasPersistentDependencySuccessor_of_adj_isSink_dependencyGraph (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {j k : V} (hadj : M.dependencyGraph.Adj j k)
    (hsink : M.dependencyGraph.IsSink k) : M.HasPersistentDependencySuccessor y j :=
  hasPersistentDependencySuccessor_iff.mpr
    ⟨k, hadj, hy.isPersistent_of_isSink_dependencyGraph hacyc hsink⟩

/-- Graph-structural sufficient condition for `M.IsDagMinus y`: if the subdigraph of
`M.dependencyGraph` induced on states without a dependency edge to a sink is acyclic, then
`M.IsDagMinus y` holds along every solution `y`. -/
theorem isDagMinus_of_isAcyclic_induce_not_adj_isSink (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic)
    (hdep :
      (M.dependencyGraph.induce
        {j : V | ¬ ∃ k : V, M.dependencyGraph.Adj j k ∧ M.dependencyGraph.IsSink k}).IsAcyclic) :
    M.IsDagMinus y :=
  (M.isDagMinus_iff_isAcyclic_induce y).mpr <|
    induce_isAcyclic_mono hdep fun _ hj ⟨_, hadj, hsink⟩ ↦
      hj (hy.hasPersistentDependencySuccessor_of_adj_isSink_dependencyGraph hacyc hadj hsink)

/-! ### Logarithmic integral identity, integrability of vanishing states, and interdependence -/

/-- Logarithmic derivative of $y_i(t)$ along a solution trajectory:
$\frac{d}{dt} \ln y_i(t) = \frac{I_i(y(t))}{y_i(t)} - S_i(y(t))$. -/
theorem hasDerivAt_log_apply (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    HasDerivAt (fun s ↦ Real.log (y s i))
      (M.inflow (y t) i / y t i - M.unitOutflowRate (y t) i) t := by
  have hy_ne : y t i ≠ 0 := (hy.pos ht i).ne'
  refine ((hy.hasDerivAt_apply t ht i).log hy_ne).congr_deriv ?_
  rw [netFlow_def, outflow_def, sub_div, mul_div_cancel_left₀ _ hy_ne]

/-- Along any solution `y` of `M`, $t \mapsto I_i(y(t)) / y_i(t)$ is interval-integrable on
$[0, T]$ for every $T \ge 0$. -/
theorem intervalIntegrable_inflow_div_apply (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    IntervalIntegrable (fun t ↦ M.inflow (y t) i / y t i) volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT]
  exact ((hy.continuousOn_inflow i).div (hy.continuousOn_apply i)
    fun _ ht ↦ (hy.pos ht i).ne').mono Set.Icc_subset_Ici_self

/-- Along any solution `y` of `M`, $t \mapsto S_i(y(t))$ is interval-integrable on $[0, T]$ for
every $T \ge 0$. -/
theorem intervalIntegrable_unitOutflowRate (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    IntervalIntegrable (fun t ↦ M.unitOutflowRate (y t) i) volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT]
  exact (hy.continuousOn_unitOutflowRate i).mono Set.Icc_subset_Ici_self

/-- Logarithmic integral identity along any solution `y` of `M` for $T \ge 0$:
$\ln y_i(T) - \ln y_i(0) = \int_0^T \frac{I_i(y(t))}{y_i(t)}\,dt - \int_0^T S_i(y(t))\,dt$. -/
theorem log_apply_sub_log_init_eq (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T) (i : V) :
    Real.log (y T i) - Real.log (y 0 i) =
      (∫ t in (0 : ℝ)..T, M.inflow (y t) i / y t i) -
        ∫ t in (0 : ℝ)..T, M.unitOutflowRate (y t) i := by
  rw [← intervalIntegral.integral_sub (hy.intervalIntegrable_inflow_div_apply hT i)
    (hy.intervalIntegrable_unitOutflowRate hT i)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun _ ht ↦ (hy.hasDerivAt_log_apply ht.1 i).continuousAt.continuousWithinAt)
    (fun s hs ↦ hy.hasDerivAt_log_apply hs.1.le i)
    ((hy.intervalIntegrable_inflow_div_apply hT i).sub
      (hy.intervalIntegrable_unitOutflowRate hT i))).symm

/-- Exponential lower bound $y_i(0) \exp(-\int_0^T S_i(y(t))\,dt) \le y_i(T)$ for $T \ge 0$. -/
theorem init_mul_exp_neg_integral_unitOutflowRate_le (hy : M.IsSolution y) {T : ℝ} (hT : 0 ≤ T)
    (i : V) : y 0 i * Real.exp (- ∫ t in (0 : ℝ)..T, M.unitOutflowRate (y t) i) ≤ y T i := by
  have hin_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, M.inflow (y t) i / y t i :=
    intervalIntegral.integral_nonneg hT fun t ht ↦
      div_nonneg (hy.inflow_nonneg ht.1 i) (hy.nonneg ht.1 i)
  have hlog := hy.log_apply_sub_log_init_eq hT i
  have hexp := Real.exp_le_exp.mpr (by linarith :
    Real.log (y 0 i) + (- ∫ t in (0 : ℝ)..T, M.unitOutflowRate (y t) i) ≤ Real.log (y T i))
  rwa [Real.exp_add, Real.exp_log (hy.init_pos i), Real.exp_log (hy.pos hT i)] at hexp

/-- For any vanishing state `i`, the unit outflow rate $t \mapsto S_i(y(t))$ is not integrable on
$[0, \infty)$. -/
theorem not_integrableOn_unitOutflowRate_of_isVanishing (hy : M.IsSolution y) {i : V}
    (hvan : IsVanishing y i) : ¬ IntegrableOn (fun t ↦ M.unitOutflowRate (y t) i) (Set.Ici 0) := by
  intro hint
  let I : ℝ := ∫ t in Set.Ici (0 : ℝ), M.unitOutflowRate (y t) i
  have hlower : ∀ T ≥ 0, y 0 i * Real.exp (-I) ≤ y T i := fun T hT ↦ by
    have hle_I : (∫ t in (0 : ℝ)..T, M.unitOutflowRate (y t) i) ≤ I := by
      rw [intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_set hint ?_ (ae_of_all _ fun _ h ↦ h.1.le)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        using hy.unitOutflowRate_nonneg ht i
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle_I))
      (hy.init_pos i).le).trans (hy.init_mul_exp_neg_integral_unitOutflowRate_le hT i)
  rw [isVanishing_iff] at hvan
  have hle_zero := ge_of_tendsto hvan ((eventually_ge_atTop (0 : ℝ)).mono hlower)
  linarith [mul_pos (hy.init_pos i) (Real.exp_pos (-I))]

/-- For any vanishing state `i`, there exists a dependency successor `k` whose state variable
$t \mapsto y_k(t)$ is not integrable on $[0, \infty)$. -/
theorem exists_dependencyGraph_adj_not_integrableOn_of_isVanishing (hy : M.IsSolution y) {i : V}
    (hvan : IsVanishing y i) :
    ∃ k : V, M.dependencyGraph.Adj i k ∧ ¬ IntegrableOn (fun t ↦ y t k) (Set.Ici 0) := by
  by_contra! hall
  refine hy.not_integrableOn_unitOutflowRate_of_isVanishing hvan ?_
  simp only [unitOutflowRate_def]
  refine integrable_finsetSum univ fun k _ ↦ ?_
  by_cases hadj : M.dependencyGraph.Adj i k
  · exact (hall k hadj).const_mul (M.rate i i k)
  · simp [M.not_dependencyGraph_adj_iff.mp hadj]

/-- When `M.transitionGraph` is acyclic, any state `i` having a persistent dependency successor is
integrable on $[0, \infty)$. -/
theorem integrableOn_of_hasPersistentDependencySuccessor (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {i : V}
    (hpers : M.HasPersistentDependencySuccessor y i) :
    IntegrableOn (fun t ↦ y t i) (Set.Ici 0) := by
  obtain ⟨k, hadj, hk_pers⟩ := hasPersistentDependencySuccessor_iff.mp hpers
  obtain ⟨hk_pos, hk_tendsto⟩ := isPersistent_iff.mp hk_pers
  let C : ℝ := asymptoticLimit y k / 2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.mp hk_tendsto).1 C (half_lt_self hk_pos))
  let T₀ : ℝ := max T₁ 0
  have hT₀ : 0 ≤ T₀ := le_max_right T₁ 0
  have hβ_pos : 0 < M.rate i i k := (M.dependencyGraph_adj i k).mp hadj
  have hβC_pos : 0 < M.rate i i k * C := mul_pos hβ_pos (half_pos hk_pos)
  have hout_T₀ : IntegrableOn (fun t ↦ (M.rate i i k * C)⁻¹ * M.outflow (y t) i) (Set.Ici T₀) :=
    ((hy.integrableOn_outflow hacyc i).mono_set (Set.Ici_subset_Ici.mpr hT₀)).const_mul _
  have hy_T₀ : IntegrableOn (fun t ↦ y t i) (Set.Ici T₀) := by
    refine hout_T₀.mono'
      (((hy.continuousOn_apply i).mono (Set.Ici_subset_Ici.mpr hT₀)).aestronglyMeasurable
        measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := hT₀.trans ht
    rw [Real.norm_of_nonneg (hy.nonneg ht0 i)]
    have hyk_ge : C ≤ y t k := (hT₁ t ((le_max_left T₁ 0).trans ht)).le
    have hunit_ge : M.rate i i k * C ≤ M.unitOutflowRate (y t) i := by
      rw [unitOutflowRate_def]
      exact (mul_le_mul_of_nonneg_left hyk_ge hβ_pos.le).trans
        (single_le_sum (fun m _ ↦ mul_nonneg (M.rate_nonneg i i m) (hy.nonneg ht0 m)) (mem_univ k))
    have hout_ge : (M.rate i i k * C) * y t i ≤ M.outflow (y t) i := by
      rw [outflow_def, mul_comm]; exact mul_le_mul_of_nonneg_left hunit_ge (hy.nonneg ht0 i)
    exact (le_inv_mul_iff₀ hβC_pos).mpr hout_ge
  rw [← Set.Icc_union_Ici_eq_Ici hT₀]
  exact (((hy.continuousOn_apply i).mono Set.Icc_subset_Ici_self).integrableOn_Icc).union hy_T₀

/-- When `M.transitionGraph` is acyclic and `M.IsDagMinus y` holds, every vanishing state `i` is
integrable on $[0, \infty)$. -/
theorem integrableOn_of_isVanishing (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (hdagm : M.IsDagMinus y) {i : V}
    (hvan : IsVanishing y i) : IntegrableOn (fun t ↦ y t i) (Set.Ici 0) := by
  by_contra hnot
  let A : Set V := {k : V | IsVanishing y k ∧ ¬ IntegrableOn (fun t ↦ y t k) (Set.Ici 0)}
  have hstep : ∀ j ∈ A, ∃ k ∈ A, M.dependencyGraph.Adj j k := fun j hj ↦ by
    obtain ⟨k, hadj, hk_not_int⟩ :=
      hy.exists_dependencyGraph_adj_not_integrableOn_of_isVanishing hj.1
    have hk_van : IsVanishing y k := (hy.not_isPersistent_iff_isVanishing hacyc k).mp fun hk_pers ↦
      hj.2 (hy.integrableOn_of_hasPersistentDependencySuccessor hacyc
        (hasPersistentDependencySuccessor_iff.mpr ⟨k, hadj, hk_pers⟩))
    exact ⟨k, ⟨hk_van, hk_not_int⟩, hadj⟩
  have hA : A.Nonempty := ⟨i, hvan, hnot⟩
  obtain ⟨v, hvv⟩ := exists_cycle_in_set_of_forall_exists_adj hA hstep
  obtain ⟨j, hjA, hj_pers⟩ := (isDagMinus_iff.mp hdagm) A v hvv
  exact hjA.2 (hy.integrableOn_of_hasPersistentDependencySuccessor hacyc hj_pers)

/-- When `M.transitionGraph` is acyclic, every dependency successor of a persistent state is
vanishing. -/
theorem isVanishing_of_isPersistent_of_dependencyGraph_adj (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {i j : V} (hp : IsPersistent y i)
    (hadj : M.dependencyGraph.Adj i j) : IsVanishing y j := by
  have hout0 : M.outflow (asymptoticLimit y) i = 0 := hy.outflow_asymptoticLimit_eq_zero hacyc i
  rw [outflow_apply, mul_eq_zero] at hout0
  have hp_pos : 0 < asymptoticLimit y i := (isPersistent_iff.mp hp).1
  have hterm0 : M.rate i i j * asymptoticLimit y j = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (M.rate_nonneg i i k)
      (hy.asymptoticLimit_nonneg hacyc k)).mp (hout0.resolve_left hp_pos.ne') j (mem_univ j)
  exact (hy.isVanishing_iff_asymptoticLimit_eq_zero hacyc j).mpr
    ((mul_eq_zero.mp hterm0).resolve_left ((dependencyGraph_adj M i j).mp hadj).ne')

/-- When `M.transitionGraph` is acyclic and `M.IsDagMinus y` holds, state `i` is persistent if and
only if all of its dependency successors are vanishing. -/
theorem isPersistent_iff_forall_dependencyGraph_adj_isVanishing (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (hdagm : M.IsDagMinus y) (i : V) :
    IsPersistent y i ↔ ∀ j : V, M.dependencyGraph.Adj i j → IsVanishing y j := by
  refine ⟨fun hp j hadj ↦ hy.isVanishing_of_isPersistent_of_dependencyGraph_adj hacyc hp hadj,
    fun hall ↦ (hy.not_isVanishing_iff_isPersistent hacyc i).mp fun hvan ↦ ?_⟩
  obtain ⟨k, hadj, hk_not_int⟩ :=
    hy.exists_dependencyGraph_adj_not_integrableOn_of_isVanishing hvan
  exact hk_not_int (hy.integrableOn_of_isVanishing hacyc hdagm (hall k hadj))

/-- Dual interdependence characterization: when `M.transitionGraph` is acyclic and `M.IsDagMinus y`
holds, state `i` is vanishing if and only if it has a persistent dependency successor. -/
theorem isVanishing_iff_hasPersistentDependencySuccessor (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) (hdagm : M.IsDagMinus y) (i : V) :
    IsVanishing y i ↔ M.HasPersistentDependencySuccessor y i := by
  rw [← hy.not_isPersistent_iff_isVanishing hacyc i,
    hy.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc hdagm i,
    hasPersistentDependencySuccessor_iff]; push Not
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ hy.not_isVanishing_iff_isPersistent hacyc j

end IsSolution

/-- Integrability on $[0, \infty)$ of any vanishing state when `M.transitionGraph` is acyclic and
`M.IsDagMinus y` holds. -/
theorem integrableOn_of_isVanishing (M : DispersionModel V) {y : ℝ → V → ℝ}
    (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (hdagm : M.IsDagMinus y)
    {i : V} (hvan : IsVanishing y i) : IntegrableOn (fun t ↦ y t i) (Set.Ici 0) :=
  hy.integrableOn_of_isVanishing hacyc hdagm hvan

/-- Characterization of persistence via vanishing of all dependency successors when
`M.transitionGraph` is acyclic and `M.IsDagMinus y` holds. -/
theorem isPersistent_iff_forall_dependencyGraph_adj_isVanishing (M : DispersionModel V)
    {y : ℝ → V → ℝ} (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (hdagm : M.IsDagMinus y) (i : V) :
    IsPersistent y i ↔ ∀ j : V, M.dependencyGraph.Adj i j → IsVanishing y j :=
  hy.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc hdagm i

section MapEquiv

/-- Relabel the vertex states of a `DispersionModel` along an equivalence `e : V ≃ W`. -/
def mapEquiv {W : Type*} [Fintype W] [DecidableEq W] (M : DispersionModel V) (e : V ≃ W) :
    DispersionModel W where
  rate k i m := M.rate (e.symm k) (e.symm i) (e.symm m)
  rate_nonneg k i m := M.rate_nonneg _ _ _
  sum_rate_eq i m := by
    have hbij : ∑ k ∈ univ.erase i, M.rate (e.symm k) (e.symm i) (e.symm m) =
        ∑ k' ∈ univ.erase (e.symm i), M.rate k' (e.symm i) (e.symm m) := by
      refine Finset.sum_bij (fun k _ ↦ e.symm k) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun k' hk' ↦ ⟨e k', ?_, by simp⟩) (fun _ _ ↦ rfl)
      · rw [mem_erase] at hk ⊢; exact ⟨fun h ↦ hk.1 (e.symm.injective h), mem_univ _⟩
      · rw [mem_erase] at hk' ⊢
        exact ⟨fun h ↦ hk'.1 (by simpa using congrArg e.symm h), mem_univ _⟩
    exact hbij.trans (M.sum_rate_eq (e.symm i) (e.symm m))

@[simp, grind =] theorem mapEquiv_rate {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (k i m : W) :
    (M.mapEquiv e).rate k i m = M.rate (e.symm k) (e.symm i) (e.symm m) := by rfl

/-- Transition-graph adjacency under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem transitionGraph_mapEquiv_adj {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (u v : W) :
    (M.mapEquiv e).transitionGraph.Adj u v ↔ M.transitionGraph.Adj (e.symm u) (e.symm v) := by
  simp only [transitionGraph_adj, mapEquiv_rate]
  exact and_congr e.symm.injective.ne_iff.symm
    ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨e k, by simpa using hk⟩⟩

/-- Transition-graph acyclicity is invariant under vertex relabeling via `DispersionModel.mapEquiv`.
-/
theorem isAcyclic_transitionGraph_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) :
    (M.mapEquiv e).transitionGraph.IsAcyclic ↔ M.transitionGraph.IsAcyclic := by
  let φ : (M.mapEquiv e).transitionGraph.Hom M.transitionGraph :=
    ⟨e.symm, fun h ↦ (transitionGraph_mapEquiv_adj M e _ _).mp h⟩
  let ψ : M.transitionGraph.Hom (M.mapEquiv e).transitionGraph :=
    ⟨e, fun h ↦ (transitionGraph_mapEquiv_adj M e _ _).mpr (by simpa using h)⟩
  exact ⟨fun h ↦ ψ.isAcyclic_of_codomain h, fun h ↦ φ.isAcyclic_of_codomain h⟩

/-- Dependency-graph adjacency under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem dependencyGraph_mapEquiv_adj {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (u v : W) :
    (M.mapEquiv e).dependencyGraph.Adj u v ↔ M.dependencyGraph.Adj (e.symm u) (e.symm v) := by
  simp only [dependencyGraph_adj, mapEquiv_rate]

/-- Unit outflow rate invariance under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem unitOutflowRate_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (x : V → ℝ) (i : W) :
    (M.mapEquiv e).unitOutflowRate (fun w ↦ x (e.symm w)) i = M.unitOutflowRate x (e.symm i) := by
  simp only [unitOutflowRate_apply, mapEquiv_rate]
  exact e.symm.sum_comp fun m ↦ M.rate (e.symm i) (e.symm i) m * x m

/-- Outflow invariance under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem outflow_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (x : V → ℝ) (i : W) :
    (M.mapEquiv e).outflow (fun w ↦ x (e.symm w)) i = M.outflow x (e.symm i) := by
  simp only [outflow_def, unitOutflowRate_mapEquiv]

/-- Inflow invariance under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem inflow_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (x : V → ℝ) (i : W) :
    (M.mapEquiv e).inflow (fun w ↦ x (e.symm w)) i = M.inflow x (e.symm i) := by
  simp only [inflow_apply, mapEquiv_rate]
  have hinner : ∀ n : W, ∑ k : W, M.rate (e.symm i) (e.symm n) (e.symm k) *
      x (e.symm n) * x (e.symm k) =
      ∑ k' : V, M.rate (e.symm i) (e.symm n) k' * x (e.symm n) * x k' :=
    fun n ↦ e.symm.sum_comp fun k' ↦ M.rate (e.symm i) (e.symm n) k' * x (e.symm n) * x k'
  simp_rw [hinner]
  refine Finset.sum_bij (fun n _ ↦ e.symm n) (fun n hn ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun n' hn' ↦ ⟨e n', ?_, by simp⟩) (fun _ _ ↦ rfl)
  · rw [mem_erase] at hn ⊢; exact ⟨fun h ↦ hn.1 (e.symm.injective h), mem_univ _⟩
  · rw [mem_erase] at hn' ⊢
    exact ⟨fun h ↦ hn'.1 (by simpa using congrArg e.symm h), mem_univ _⟩

/-- Net-flow invariance under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem netFlow_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (x : V → ℝ) (i : W) :
    (M.mapEquiv e).netFlow (fun w ↦ x (e.symm w)) i = M.netFlow x (e.symm i) := by
  simp only [netFlow_apply, inflow_mapEquiv, outflow_mapEquiv]

/-- Solution-trajectory invariance under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem isSolution_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (y : ℝ → V → ℝ) :
    (M.mapEquiv e).IsSolution (fun t w ↦ y t (e.symm w)) ↔ M.IsSolution y := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · refine ⟨fun i ↦ by simpa using hy.init_pos (e i),
      fun i ↦ by simpa using hy.init_lt_one (e i), ?_, fun t ht i ↦ ?_⟩
    · simpa only [← hy.sum_init] using (e.symm.sum_comp fun v ↦ y 0 v).symm
    · have hd := hy.hasDerivAt_apply t ht (e i)
      simpa only [Equiv.symm_apply_apply, netFlow_mapEquiv] using hd
  · refine ⟨fun w ↦ hy.init_pos (e.symm w), fun w ↦ hy.init_lt_one (e.symm w),
      (e.symm.sum_comp fun v ↦ y 0 v).trans hy.sum_init, fun t ht w ↦ ?_⟩
    rw [netFlow_mapEquiv]
    exact hy.hasDerivAt_apply t ht (e.symm w)

/-- `HasPersistentDependencySuccessor` invariance under vertex relabeling via `mapEquiv`. -/
theorem hasPersistentDependencySuccessor_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (y : ℝ → V → ℝ) (w : W) :
    (M.mapEquiv e).HasPersistentDependencySuccessor (fun t u ↦ y t (e.symm u)) w ↔
      M.HasPersistentDependencySuccessor y (e.symm w) := by
  simp only [hasPersistentDependencySuccessor_iff, dependencyGraph_mapEquiv_adj,
    isPersistent_iff, asymptoticLimit_def]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨e k, by simpa using hk⟩⟩

/-- `IsDagMinus` invariance under vertex relabeling via `DispersionModel.mapEquiv`. -/
theorem isDagMinus_mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : DispersionModel V) (e : V ≃ W) (y : ℝ → V → ℝ) :
    (M.mapEquiv e).IsDagMinus (fun t u ↦ y t (e.symm u)) ↔ M.IsDagMinus y := by
  rw [isDagMinus_iff_isAcyclic_induce, isDagMinus_iff_isAcyclic_induce]
  let S_W : Set W :=
    {j : W | ¬ (M.mapEquiv e).HasPersistentDependencySuccessor (fun t u ↦ y t (e.symm u)) j}
  let S_V : Set V := {j : V | ¬ M.HasPersistentDependencySuccessor y j}
  let φ : ((M.mapEquiv e).dependencyGraph.induce S_W).Hom (M.dependencyGraph.induce S_V) :=
    ⟨fun x ↦ ⟨e.symm x.1,
        fun hp ↦ x.2 ((hasPersistentDependencySuccessor_mapEquiv M e y x.1).mpr hp)⟩,
      fun h ↦ Digraph.induce_adj.mpr
        ((dependencyGraph_mapEquiv_adj M e _ _).mp (Digraph.induce_adj.mp h))⟩
  let ψ : (M.dependencyGraph.induce S_V).Hom ((M.mapEquiv e).dependencyGraph.induce S_W) :=
    ⟨fun x ↦ ⟨e x.1, fun hp ↦ x.2 (by
        have hp' := (hasPersistentDependencySuccessor_mapEquiv M e y (e x.1)).mp hp
        simpa only [Equiv.symm_apply_apply] using hp')⟩,
      fun h ↦ Digraph.induce_adj.mpr
        ((dependencyGraph_mapEquiv_adj M e _ _).mpr (by simpa using Digraph.induce_adj.mp h))⟩
  exact ⟨fun h ↦ ψ.isAcyclic_of_codomain h, fun h ↦ φ.isAcyclic_of_codomain h⟩

end MapEquiv

end DispersionModel

/-! ### Exponential decay predicate and the exponential-decay conjecture -/

/-- State `i` decays exponentially along `y` if there exist constants $C > 0$ and $r > 0$ such that
$y_i(t) \le C e^{-rt}$ for all $t \ge 0$. -/
def HasExponentialDecay {V : Type*} (y : ℝ → V → ℝ) (i : V) : Prop :=
  ∃ C > 0, ∃ r > 0, ∀ t ≥ 0, y t i ≤ C * Real.exp (-r * t)

lemma hasExponentialDecay_def {V : Type*} (y : ℝ → V → ℝ) (i : V) :
    HasExponentialDecay y i = (∃ C > 0, ∃ r > 0, ∀ t ≥ 0, y t i ≤ C * Real.exp (-r * t)) := by rfl

@[simp, grind =] theorem hasExponentialDecay_iff {V : Type*} {y : ℝ → V → ℝ} {i : V} :
    HasExponentialDecay y i ↔ ∃ C > 0, ∃ r > 0, ∀ t ≥ 0, y t i ≤ C * Real.exp (-r * t) := by rfl

/-- Closed statement of the exponential-decay conjecture across all finite state sizes `n : ℕ`:
for every interaction-driven dispersion model `M : DispersionModel (Fin n)` and solution `y` with
acyclic transition graph satisfying `M.IsDagMinus y`, every vanishing state decays exponentially to
$0$. -/
def ExponentialDecayConjecture : Prop :=
  ∀ (n : ℕ) (M : DispersionModel (Fin n)) (y : ℝ → Fin n → ℝ),
    M.IsSolution y → M.transitionGraph.IsAcyclic → M.IsDagMinus y →
      ∀ i : Fin n, IsVanishing y i → HasExponentialDecay y i

lemma exponentialDecayConjecture_def :
    ExponentialDecayConjecture = ∀ (n : ℕ) (M : DispersionModel (Fin n)) (y : ℝ → Fin n → ℝ),
      M.IsSolution y → M.transitionGraph.IsAcyclic → M.IsDagMinus y →
        ∀ i : Fin n, IsVanishing y i → HasExponentialDecay y i := by rfl

@[simp, grind =] theorem exponentialDecayConjecture_iff :
    ExponentialDecayConjecture ↔ ∀ (n : ℕ) (M : DispersionModel (Fin n)) (y : ℝ → Fin n → ℝ),
      M.IsSolution y → M.transitionGraph.IsAcyclic → M.IsDagMinus y →
        ∀ i : Fin n, IsVanishing y i → HasExponentialDecay y i := by rfl

universe u in
/-- Universe-polymorphic equivalence: `ExponentialDecayConjecture` holds if and only if every
interaction-driven dispersion model on every finite vertex type `V : Type u` with acyclic
transition graph satisfying `IsDagMinus` has exponentially decaying vanishing states. -/
theorem exponentialDecayConjecture_iff_fintype :
    ExponentialDecayConjecture ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (M : DispersionModel V) (y : ℝ → V → ℝ),
        M.IsSolution y → M.transitionGraph.IsAcyclic → M.IsDagMinus y →
          ∀ i : V, IsVanishing y i → HasExponentialDecay y i := by
  refine ⟨fun h V _ _ M y hy hacyc hdagm i hvan ↦ ?_,
    fun h n M y hy hacyc hdagm i hvan ↦ ?_⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let y' : ℝ → Fin (Fintype.card V) → ℝ := fun t k ↦ y t (e.symm k)
    have hexp := h (Fintype.card V) (M.mapEquiv e) y'
      ((M.isSolution_mapEquiv e y).mpr hy)
      ((M.isAcyclic_transitionGraph_mapEquiv e).mpr hacyc)
      ((M.isDagMinus_mapEquiv e y).mpr hdagm) (e i)
      (by simpa [y', isVanishing_iff] using hvan)
    simpa [y', hasExponentialDecay_iff] using hexp
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let y' : ℝ → ULift.{u} (Fin n) → ℝ := fun t w ↦ y t (e.symm w)
    have hexp := h (ULift.{u} (Fin n)) (M.mapEquiv e) y'
      ((M.isSolution_mapEquiv e y).mpr hy)
      ((M.isAcyclic_transitionGraph_mapEquiv e).mpr hacyc)
      ((M.isDagMinus_mapEquiv e y).mpr hdagm) (e i)
      (by simpa [y', isVanishing_iff] using hvan)
    simpa [y', hasExponentialDecay_iff] using hexp

namespace DispersionModel
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace IsSolution
variable {M : DispersionModel V} {y : ℝ → V → ℝ}

/-- Along any solution `y` of `M`, exponential decay of state `i` implies `IsVanishing y i`. -/
theorem isVanishing_of_hasExponentialDecay (hy : M.IsSolution y) {i : V}
    (hexp : HasExponentialDecay y i) : IsVanishing y i := by
  obtain ⟨C, _, r, hr, hbound⟩ := hasExponentialDecay_iff.mp hexp
  have hlin : Tendsto (fun t : ℝ ↦ -r * t) atTop atBot := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hr tendsto_id)
  have hexp0 : Tendsto (fun t : ℝ ↦ C * Real.exp (-r * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  rw [isVanishing_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hy.nonneg ht i)
    ((eventually_ge_atTop (0 : ℝ)).mono hbound)

/-- Along any solution `y` of `M`, exponential decay of state `i` implies integrability on
$[0, \infty)$. -/
theorem integrableOn_of_hasExponentialDecay (hy : M.IsSolution y) {i : V}
    (hexp : HasExponentialDecay y i) : IntegrableOn (fun t ↦ y t i) (Set.Ici 0) := by
  obtain ⟨C, _, r, hr, hbound⟩ := hasExponentialDecay_iff.mp hexp
  refine ((integrableOn_Ici_iff_integrableOn_Ioi (f := fun t : ℝ ↦ C * Real.exp (-r * t))).mpr
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul C)).mono'
      ((hy.continuousOn_apply i).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (hy.nonneg ht i)]; exact hbound t ht

end IsSolution
end DispersionModel
end Papers.arxiv_2511_02437
