module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Connectivity Graphs and Multiagent Systems: Core Definitions and Integral Equivalences

This module establishes the core definitions, structural properties, and integral-equation
characterizations under standard Lean axioms for first-order and second-order cooperative
multiagent systems on Euclidean space $\mathbb{R}^d$ with measurable time-varying connection
weights $M_{ij} : [0, +\infty) \to [0, 1]$.

## Main declarations

* `Euc`: Euclidean carrier `EuclideanSpace ℝ (Fin d)`.
* `IsBoundedWeights`, `connGraph`, `IsGloballyReachable`, `nodeDist`, `graphLength`,
  `IsPersistentExcitation`, `IsIntegralScrambling`: measurable bounded connection weights,
  $(T, \mu)$-connectivity digraphs, global reachability, directed distances, graph length,
  persistent excitation, and integral scrambling coefficients.
* `IsNonlinearWeights`, `firstOrderRHS`, `IsFirstOrderSol`, `linearRHS`, `IsLinearSol`,
  `linear1DRHS`, `IsLinear1DSol`: nonlinear cooperative weights, first-order nonlinear, linear,
  and one-dimensional linear Carathéodory solutions and their integral-equation equivalences.
* `integrableOn_smul_continuousOn`, `integrableOn_sum`: reusable $L^1$ integrability helpers for
  products and finite sums on compact intervals.
* `maxInitNorm`, `initBallBox`, `lowerInteractionBound`, `upperInteractionBound`, `supportHull`,
  `stateDiam`, `stateDiam_eq_zero_of_le_one`, `ReachesConsensus`, `motschTadmorWeight`: compact
  initial norm box, extremal nonlinear interaction bounds $\underline{m}$ and $\overline{m}$, convex
  support hull, state diameter, consensus, and Motsch–Tadmor normalized weights.
* `IsCuckerSmaleKernel`, `secondOrderVelRHS`, `IsSecondOrderSol`, `posDiam`, `velDiam`,
  `velSupportHull`, `Aligns`, `Flocks`: second-order Cucker–Smale dynamics, diameters, alignment,
  and flocking.

## Source correspondence

* `PE1st2ndArxiv.tex`:
  * Section 1 (`\label{d-conngraph}`, `\eqref{e-distance}`, `\eqref{e-length}`, `\label{hyp:M}`,
    `\label{hyp:Lip}`, `\eqref{e-um}`, `\eqref{e-om}`, `\eqref{e-ODE}`, `\eqref{e-ODE-2nd}`,
    `\label{hyp:Lip2}`): connectivity graphs, directed distance and graph length, first-order and
    second-order dynamics, consensus, alignment, and flocking.
  * Section 2.1–2.3 (`\label{s-contractive}`, `\eqref{e-support}`, `\eqref{e-ODElin}`,
    `\label{s-models}`): Carathéodory integral equivalences, convex support hull, diameters, linear
    systems, and Motsch–Tadmor weights.
  * Section 4.1–4.3 (`\label{s-consequences}`, `\label{s-ISC}`, `\label{p-2nd}`): persistent
    excitation, integral scrambling coefficients, and second-order alignment and flocking
    predicates.
-/

@[expose] public section

open Filter Function MeasureTheory Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

/-- Canonical $d$-dimensional real Euclidean state space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

instance instDecidableNonemptyFin (N : ℕ) : Decidable (Nonempty (Fin N)) :=
  decidable_of_iff (0 < N) Fin.pos_iff_nonempty

/-! ### Bounded connection weights and $(T, \mu)$-connectivity digraphs -/

/-- Measurability and pointwise $[0, 1]$-boundedness on $[0, +\infty)$ for connection weights
$M_{ij} : \mathbb{R} \to \mathbb{R}$. -/
def IsBoundedWeights {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) : Prop :=
  ∀ i j, AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)) ∧
    ∀ t ≥ 0, M i j t ∈ Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsBoundedWeights`. -/
theorem isBoundedWeights_def {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) :
    IsBoundedWeights M = (∀ i j, AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)) ∧
      ∀ t ≥ 0, M i j t ∈ Icc (0 : ℝ) 1) := rfl

/-- Characterization of `IsBoundedWeights`. -/
@[simp, grind =]
theorem isBoundedWeights_iff {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) :
    IsBoundedWeights M ↔ ∀ i j, AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)) ∧
      ∀ t ≥ 0, M i j t ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Almost-everywhere strong measurability on $[0, +\infty)$ from `IsBoundedWeights`. -/
theorem IsBoundedWeights.aestronglyMeasurable {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (i j : Fin N) :
    AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)) := (hM i j).1

/-- Pointwise nonnegativity on $[0, +\infty)$ from `IsBoundedWeights`. -/
theorem IsBoundedWeights.nonneg {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ M i j t :=
  ((hM i j).2 t ht).1

/-- Pointwise upper bound by $1$ on $[0, +\infty)$ from `IsBoundedWeights`. -/
theorem IsBoundedWeights.le_one {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : M i j t ≤ 1 :=
  ((hM i j).2 t ht).2

/-- Pointwise norm bound by $1$ on $[0, +\infty)$ from `IsBoundedWeights`. -/
theorem IsBoundedWeights.norm_le_one {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : ‖M i j t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hM.nonneg i j ht)]; exact hM.le_one i j ht

/-- Every entry of `M` satisfying `IsBoundedWeights` is integrable on compact subintervals
$[a, b] \subseteq [0, +\infty)$. -/
theorem integrableOn_of_isBoundedWeights {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (M i j) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hs ↦ ha.trans hs.1
  refine IntegrableOn.of_bound measure_Icc_lt_top
    ((hM.aestronglyMeasurable i j).mono_set hsub) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hM.norm_le_one i j (hsub hs)

/-- Every entry of `M` satisfying `IsBoundedWeights` is both interval-integrable and integrable on
$[a, b]$ whenever $0 \le a \le b$. -/
theorem intervalIntegrable_of_isBoundedWeights {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (M i j) volume a b ∧ IntegrableOn (M i j) (Icc a b) := by
  have hint : IntegrableOn (M i j) (Icc a b) := integrableOn_of_isBoundedWeights hM i j ha
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint, hint⟩

/-- Time-shift invariance of `IsBoundedWeights` by a nonnegative offset $t_0 \ge 0$. -/
theorem IsBoundedWeights.shift {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsBoundedWeights (fun i j s ↦ M i j (t₀ + s)) := by
  intro i j
  refine ⟨?_, fun s hs ↦ (hM i j).2 (t₀ + s) (add_nonneg ht₀ hs)⟩
  have hind : AEStronglyMeasurable ((Ici (0 : ℝ)).indicator (M i j)) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr (hM i j).1
  refine ((hind.comp_measurePreserving (measurePreserving_add_left volume t₀)).restrict).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact indicator_of_mem (add_nonneg ht₀ hs) (M i j)

/-- The $(T, \mu)$-connectivity digraph associated to connection functions $M$ at time $t$,
having an arc $i \to j$ whenever $\mu \le \frac{1}{T} \int_t^{t + T} M_{ij}(s)\,ds$. -/
noncomputable def connGraph {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ t : ℝ) : Digraph (Fin N) where
  Adj i j := μ ≤ (1 / T) * ∫ s in t..(t + T), M i j s

/-- Definitional unfolding of `connGraph`. -/
theorem connGraph_def {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ t : ℝ) :
    connGraph M T μ t = { Adj := fun i j ↦ μ ≤ (1 / T) * ∫ s in t..(t + T), M i j s } := rfl

/-- Adjacency characterization for `connGraph`. -/
@[simp, grind =]
theorem connGraph_adj {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ t : ℝ) (i j : Fin N) :
    (connGraph M T μ t).Adj i j ↔ μ ≤ (1 / T) * ∫ s in t..(t + T), M i j s := Iff.rfl

/-- Pointwise weight comparison transfers adjacency in `connGraph` with scaled threshold $c \mu$. -/
theorem connGraph_adj_mono_weights {N : ℕ} {M₁ M₂ : Fin N → Fin N → ℝ → ℝ}
    {T μ c t : ℝ} {i j : Fin N} (hT : 0 < T) (hc : 0 ≤ c)
    (hInt₁ : IntervalIntegrable (M₁ i j) volume t (t + T))
    (hInt₂ : IntervalIntegrable (M₂ i j) volume t (t + T))
    (hle : ∀ s ∈ Icc t (t + T), c * M₁ i j s ≤ M₂ i j s)
    (hadj : (connGraph M₁ T μ t).Adj i j) :
    (connGraph M₂ T (c * μ) t).Adj i j := by
  rw [connGraph_adj] at hadj ⊢
  have hint_le : ∫ s in t..(t + T), c * M₁ i j s ≤ ∫ s in t..(t + T), M₂ i j s :=
    intervalIntegral.integral_mono_on (by linarith) (hInt₁.const_mul c) hInt₂ hle
  rw [intervalIntegral.integral_const_mul] at hint_le
  calc c * μ ≤ c * ((1 / T) * ∫ s in t..(t + T), M₁ i j s) := mul_le_mul_of_nonneg_left hadj hc
    _ = (1 / T) * (c * ∫ s in t..(t + T), M₁ i j s) := by ring
    _ ≤ (1 / T) * ∫ s in t..(t + T), M₂ i j s := mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- Subdigraph monotonicity of `connGraph` under pointwise weight domination. -/
theorem connGraph_le_of_pointwise_le {N : ℕ} {M₁ M₂ : Fin N → Fin N → ℝ → ℝ}
    {T μ c t : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hInt₁ : ∀ i j, IntervalIntegrable (M₁ i j) volume t (t + T))
    (hInt₂ : ∀ i j, IntervalIntegrable (M₂ i j) volume t (t + T))
    (hle : ∀ i j, ∀ s ∈ Icc t (t + T), c * M₁ i j s ≤ M₂ i j s) :
    connGraph M₁ T μ t ≤ connGraph M₂ T (c * μ) t :=
  fun i j hadj ↦ connGraph_adj_mono_weights hT hc (hInt₁ i j) (hInt₂ i j) (hle i j) hadj

/-- Antitonicity of `connGraph` in the threshold parameter $\mu$. -/
theorem connGraph_anti_mu {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T : ℝ) {μ₁ μ₂ : ℝ}
    (hμ : μ₂ ≤ μ₁) (t : ℝ) : connGraph M T μ₁ t ≤ connGraph M T μ₂ t :=
  fun _ _ hadj ↦ hμ.trans hadj

/-- Time-shift compatibility of `connGraph`. -/
@[simp]
theorem connGraph_shift {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ t₀ t : ℝ) :
    connGraph (fun i j s ↦ M i j (t₀ + s)) T μ t = connGraph M T μ (t₀ + t) := by
  ext i j; simp only [connGraph_adj, intervalIntegral.integral_comp_add_left, add_assoc]

/-! ### Global reachability, directed node distance, and graph length -/

/-- A node $I$ is globally reachable in a digraph $G$ if every node $i$ has a directed walk to $I$.
-/
def IsGloballyReachable {V : Type*} (G : Digraph V) (I : V) : Prop :=
  ∀ i : V, ReflTransGen G.Adj i I

/-- Definitional unfolding of `IsGloballyReachable`. -/
theorem isGloballyReachable_def {V : Type*} (G : Digraph V) (I : V) :
    IsGloballyReachable G I = (∀ i : V, ReflTransGen G.Adj i I) := rfl

/-- Characterization of `IsGloballyReachable`. -/
@[simp, grind =]
theorem isGloballyReachable_iff {V : Type*} (G : Digraph V) (I : V) :
    IsGloballyReachable G I ↔ ∀ i : V, ReflTransGen G.Adj i I := Iff.rfl

/-- Subdigraph monotonicity of `IsGloballyReachable`. -/
theorem IsGloballyReachable.mono {V : Type*} {G₁ G₂ : Digraph V} {I : V}
    (hle : G₁ ≤ G₂) (hG : IsGloballyReachable G₁ I) : IsGloballyReachable G₂ I := by
  intro i
  refine ReflTransGen.head_induction_on (hG i) ReflTransGen.refl ?_
  intro a c hadj _ ih
  exact ReflTransGen.head (hle hadj) ih

/-- Equivalence between `IsGloballyReachable G I` and finiteness of `G.edist i I` for all $i$. -/
theorem isGloballyReachable_iff_edist_ne_top {V : Type*} (G : Digraph V) (I : V) :
    IsGloballyReachable G I ↔ ∀ i : V, G.edist i I ≠ ⊤ :=
  forall_congr' fun _ ↦ Digraph.edist_ne_top_iff_reflTransGen.symm

/-- Every vertex has finite extended directed distance to a globally reachable vertex $I$. -/
theorem edist_ne_top_of_isGloballyReachable {V : Type*} {G : Digraph V} {I : V}
    (hG : IsGloballyReachable G I) (i : V) : G.edist i I ≠ ⊤ :=
  Digraph.edist_ne_top_iff_reflTransGen.mpr (hG i)

/-- The natural-number distance `G.dist i I` casts to `G.edist i I` when $I$ is globally reachable.
-/
theorem natCast_dist_eq_edist_of_isGloballyReachable {V : Type*} {G : Digraph V} {I : V}
    (hG : IsGloballyReachable G I) (i : V) : (G.dist i I : ℕ∞) = G.edist i I :=
  ENat.natCast_toNat (edist_ne_top_of_isGloballyReachable hG i)

/-- Every vertex $i$ is joined to a globally reachable vertex $I$ by an injective finite sequence of
vertices of exact length `G.dist i I` following the arcs of $G$. -/
theorem exists_path_of_isGloballyReachable {V : Type*} {G : Digraph V} {I : V}
    (hG : IsGloballyReachable G I) (i : V) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → V),
      seq 0 = i ∧ seq (Fin.last k) = I ∧ k = G.dist i I ∧ Function.Injective seq ∧
        ∀ r : Fin k, G.Adj (seq r.castSucc) (seq r.succ) := by
  obtain ⟨p, hp, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe
    (natCast_dist_eq_edist_of_isGloballyReachable hG i).symm
  set k := G.dist i I
  have hvl : p.vertices.length = k + 1 :=
    (@Quiver.Path.vertices_length V ⟨G.AdjHom⟩ i I p).trans (congrArg (· + 1) hlen)
  have hvne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ i I p
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  let seq : Fin (k + 1) → V := fun m ↦ p.vertices.get (m.cast hvl.symm)
  refine ⟨k, seq, ?_, ?_, rfl, ?_, ?_⟩
  · simpa only [seq, List.get_eq_getElem, Fin.val_cast, Fin.val_zero,
      List.head_eq_getElem_zero] using @Quiver.Path.vertices_head_eq V ⟨G.AdjHom⟩ i I p hvne
  · simpa only [seq, Fin.last, List.get_eq_getElem, Fin.val_cast, List.getLast_eq_getElem, hvl,
      add_tsub_cancel_right] using @Quiver.Path.vertices_getLast V ⟨G.AdjHom⟩ i I p hvne
  · intro m₁ m₂ hm
    have hinj := List.nodup_iff_injective_get.mp hnodup hm
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  · intro r
    simpa only [seq, List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc, Fin.val_succ] using
      (List.isChain_iff_getElem.mp (Digraph.isChain_vertices p)) r.1 (by omega)

/-- Directed distance $d(i, I)$ from node $i$ to node $I$ in a digraph $G$. -/
noncomputable def nodeDist {V : Type*} (G : Digraph V) (i I : V) : ℕ := G.dist i I

/-- Definitional unfolding of `nodeDist`. -/
theorem nodeDist_def {V : Type*} (G : Digraph V) (i I : V) : nodeDist G i I = G.dist i I := rfl

/-- The directed distance from any node to itself is $0$. -/
@[simp, grind =]
theorem nodeDist_self {V : Type*} (G : Digraph V) (I : V) : nodeDist G I I = 0 := G.dist_self I

/-- When $I$ is globally reachable, `nodeDist G i I = 0` holds if and only if $i = I$. -/
theorem nodeDist_eq_zero_iff {V : Type*} {G : Digraph V} {I : V}
    (hG : IsGloballyReachable G I) (i : V) : nodeDist G i I = 0 ↔ i = I := by
  rw [nodeDist_def, ← Nat.cast_eq_zero (R := ℕ∞),
    natCast_dist_eq_edist_of_isGloballyReachable hG i, Digraph.edist_eq_zero_iff]

/-- When $I$ is globally reachable, every node $i \ne I$ satisfies $1 \le d(i, I)$. -/
theorem nodeDist_pos_of_ne {V : Type*} {G : Digraph V} {I : V}
    (hG : IsGloballyReachable G I) {i : V} (hne : i ≠ I) : 1 ≤ nodeDist G i I :=
  Nat.pos_of_ne_zero ((nodeDist_eq_zero_iff hG i).not.mpr hne)

/-- If $I$ is globally reachable in $G$ and $G$ has an arc $i \to j$, then
$d(i, I) \le d(j, I) + 1$. -/
theorem nodeDist_le_succ_of_adj {V : Type*} {G : Digraph V} {I : V}
    (hG : IsGloballyReachable G I) {i j : V} (hadj : G.Adj i j) :
    nodeDist G i I ≤ nodeDist G j I + 1 := by
  rw [nodeDist_def, nodeDist_def, ← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one,
    natCast_dist_eq_edist_of_isGloballyReachable hG i,
    natCast_dist_eq_edist_of_isGloballyReachable hG j, add_comm]
  exact (G.edist_triangle i j I).trans (add_le_add_left (Digraph.edist_le_of_adj hadj) _)

/-- Antitonicity of `nodeDist` under spanning subdigraph inclusion when $I$ is globally reachable in
the smaller digraph. -/
theorem nodeDist_anti {V : Type*} {G₁ G₂ : Digraph V} {I : V}
    (hle : G₁ ≤ G₂) (hG₁ : IsGloballyReachable G₁ I) (i : V) :
    nodeDist G₂ i I ≤ nodeDist G₁ i I := by
  have hG₂ := hG₁.mono hle
  rw [nodeDist_def, nodeDist_def, ← Nat.cast_le (α := ℕ∞),
    natCast_dist_eq_edist_of_isGloballyReachable hG₂ i,
    natCast_dist_eq_edist_of_isGloballyReachable hG₁ i]
  exact Digraph.edist_anti hle i I

/-- On `Fin N`, the directed distance from any vertex $i$ to a globally reachable vertex $I$ is at
most $N - 1$, because shortest paths visit each vertex at most once. -/
theorem nodeDist_le_card_sub_one {N : ℕ} {G : Digraph (Fin N)} {I : Fin N}
    (hG : IsGloballyReachable G I) (i : Fin N) : nodeDist G i I ≤ N - 1 := by
  obtain ⟨k, seq, -, -, hk, hinj, -⟩ := exists_path_of_isGloballyReachable hG i
  have hcard : Fintype.card (Fin (k + 1)) ≤ Fintype.card (Fin N) :=
    Fintype.card_le_of_injective seq hinj
  simp only [Fintype.card_fin] at hcard; rw [nodeDist_def, ← hk]; omega

/-- Length $d(G, I) := \max_{i} d(i, I)$ of a digraph $G$ on `Fin N` to a target node $I$. -/
noncomputable def graphLength {N : ℕ} (G : Digraph (Fin N)) (I : Fin N) : ℕ :=
  (Finset.univ : Finset (Fin N)).sup fun i ↦ nodeDist G i I

/-- Definitional unfolding of `graphLength`. -/
theorem graphLength_def {N : ℕ} (G : Digraph (Fin N)) (I : Fin N) :
    graphLength G I = (Finset.univ : Finset (Fin N)).sup fun i ↦ nodeDist G i I := rfl

/-- Every vertex $i$ satisfies $d(i, I) \le d(G, I)$. -/
theorem nodeDist_le_graphLength {N : ℕ} (G : Digraph (Fin N)) (I i : Fin N) :
    nodeDist G i I ≤ graphLength G I :=
  Finset.le_sup (f := fun j ↦ nodeDist G j I) (Finset.mem_univ i)

/-- The maximum in `graphLength G I` is attained at some vertex $i$. -/
theorem exists_nodeDist_eq_graphLength {N : ℕ} (G : Digraph (Fin N)) (I : Fin N) :
    ∃ i : Fin N, nodeDist G i I = graphLength G I := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨I, Finset.mem_univ I⟩
    (fun j ↦ nodeDist G j I)
  exact ⟨i, hi.symm⟩

/-- Upper-bound characterization of `graphLength`. -/
theorem graphLength_le_iff {N : ℕ} (G : Digraph (Fin N)) (I : Fin N) (k : ℕ) :
    graphLength G I ≤ k ↔ ∀ i : Fin N, nodeDist G i I ≤ k := by simp [graphLength_def]

/-- When $I$ is globally reachable in $G$, the graph length $d(G, I)$ is at most $N - 1$. -/
theorem graphLength_le_sub_one {N : ℕ} {G : Digraph (Fin N)} {I : Fin N}
    (hG : IsGloballyReachable G I) : graphLength G I ≤ N - 1 :=
  (graphLength_le_iff G I (N - 1)).mpr (nodeDist_le_card_sub_one hG)

/-- For $N \ge 2$ and globally reachable $I$, the graph length satisfies $1 \le d(G, I)$. -/
theorem graphLength_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)} {I : Fin N}
    (hG : IsGloballyReachable G I) : 1 ≤ graphLength G I := by
  let j : Fin N := if I.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ I := by
    intro h; have hval := congrArg Fin.val h
    by_cases hI : I.1 = 0
    · simp [j, hI] at hval
    · simp [j, hI] at hval; exact hI hval.symm
  exact (nodeDist_pos_of_ne hG hj).trans (nodeDist_le_graphLength G I j)

/-- Antitonicity of `graphLength` under spanning subdigraph inclusion when $I$ is globally
reachable in the smaller digraph. -/
theorem graphLength_anti {N : ℕ} {G₁ G₂ : Digraph (Fin N)} {I : Fin N}
    (hle : G₁ ≤ G₂) (hG₁ : IsGloballyReachable G₁ I) :
    graphLength G₂ I ≤ graphLength G₁ I :=
  (graphLength_le_iff G₂ I _).mpr fun i ↦
    (nodeDist_anti hle hG₁ i).trans (nodeDist_le_graphLength G₁ I i)

/-! ### Persistent excitation and integral scrambling coefficients -/

/-- Persistent excitation condition with parameters $(T, \mu)$: $T > 0$, $\mu > 0$, and every
ordered pair $(i, j)$ satisfies $\mu \le \frac{1}{T} \int_t^{t + T} M_{ij}(s)\,ds$ for all
$t \ge 0$. -/
def IsPersistentExcitation {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ : ℝ) : Prop :=
  0 < T ∧ 0 < μ ∧ ∀ i j : Fin N, ∀ t ≥ 0, μ ≤ (1 / T) * ∫ s in t..(t + T), M i j s

/-- Definitional unfolding of `IsPersistentExcitation`. -/
theorem isPersistentExcitation_def {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ : ℝ) :
    IsPersistentExcitation M T μ =
      (0 < T ∧ 0 < μ ∧ ∀ i j : Fin N, ∀ t ≥ 0, μ ≤ (1 / T) * ∫ s in t..(t + T), M i j s) := rfl

/-- Characterization of `IsPersistentExcitation`. -/
@[simp, grind =]
theorem isPersistentExcitation_iff {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ : ℝ) :
    IsPersistentExcitation M T μ ↔
      0 < T ∧ 0 < μ ∧ ∀ i j : Fin N, ∀ t ≥ 0, μ ≤ (1 / T) * ∫ s in t..(t + T), M i j s := Iff.rfl

/-- Under persistent excitation, `connGraph M T μ t` is the complete digraph `⊤` for all $t \ge 0$.
-/
theorem connGraph_eq_top_of_isPersistentExcitation {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    {T μ : ℝ} (hPE : IsPersistentExcitation M T μ) {t : ℝ} (ht : 0 ≤ t) :
    connGraph M T μ t = ⊤ := by
  ext i j; simp only [connGraph_adj, Digraph.top_adj, iff_true]; exact hPE.2.2 i j t ht

/-- Under persistent excitation, every vertex $I$ is globally reachable in `connGraph M T μ t` for
$t \ge 0$, and for $N \ge 2$ the graph length equals $1$. -/
theorem graphLength_eq_one_of_isPersistentExcitation {N : ℕ} (hN : 2 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {T μ : ℝ} (hPE : IsPersistentExcitation M T μ)
    (I : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IsGloballyReachable (connGraph M T μ t) I ∧ graphLength (connGraph M T μ t) I = 1 := by
  have htop := connGraph_eq_top_of_isPersistentExcitation hPE ht
  have hreach : IsGloballyReachable (connGraph M T μ t) I := fun i ↦ by
    rw [htop]; exact ReflTransGen.single trivial
  refine ⟨hreach, le_antisymm ((graphLength_le_iff _ _ _).mpr fun i ↦ ?_)
    (graphLength_pos_of_two_le hN hreach)⟩
  rw [nodeDist_def, ← Nat.cast_le (α := ℕ∞),
    natCast_dist_eq_edist_of_isGloballyReachable hreach i, Nat.cast_one, htop]
  exact Digraph.edist_le_of_adj trivial

/-- Integral Scrambling Coefficients condition with parameters $(T, \mu)$: $T > 0$, $\mu > 0$, and
for all $i, j$ and $t \ge 0$ there exists a common target $k$ such that both $i \to k$ and $j \to k$
belong to `connGraph M T μ t`. -/
def IsIntegralScrambling {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ : ℝ) : Prop :=
  0 < T ∧ 0 < μ ∧ ∀ i j : Fin N, ∀ t ≥ 0, ∃ k : Fin N,
    μ ≤ (1 / T) * ∫ s in t..(t + T), M i k s ∧ μ ≤ (1 / T) * ∫ s in t..(t + T), M j k s

/-- Definitional unfolding of `IsIntegralScrambling`. -/
theorem isIntegralScrambling_def {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ : ℝ) :
    IsIntegralScrambling M T μ = (0 < T ∧ 0 < μ ∧ ∀ i j : Fin N, ∀ t ≥ 0, ∃ k : Fin N,
      μ ≤ (1 / T) * ∫ s in t..(t + T), M i k s ∧
        μ ≤ (1 / T) * ∫ s in t..(t + T), M j k s) := rfl

/-- Characterization of `IsIntegralScrambling`. -/
@[simp, grind =]
theorem isIntegralScrambling_iff {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (T μ : ℝ) :
    IsIntegralScrambling M T μ ↔ 0 < T ∧ 0 < μ ∧ ∀ i j : Fin N, ∀ t ≥ 0, ∃ k : Fin N,
      μ ≤ (1 / T) * ∫ s in t..(t + T), M i k s ∧
        μ ≤ (1 / T) * ∫ s in t..(t + T), M j k s := Iff.rfl

/-- Persistent excitation implies the Integral Scrambling Coefficients condition. -/
theorem IsPersistentExcitation.isIntegralScrambling {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    {T μ : ℝ} (hPE : IsPersistentExcitation M T μ) : IsIntegralScrambling M T μ :=
  ⟨hPE.1, hPE.2.1, fun i j t ht ↦ ⟨i, hPE.2.2 i i t ht, hPE.2.2 j i t ht⟩⟩

/-! ### First-order cooperative systems, Carathéodory solutions, and integral equivalences -/

/-- Strictly positive globally Lipschitz scaling weights $\lambda_i$ and binary influence kernels
$\phi_{ij}$. -/
def IsNonlinearWeights {N d : ℕ} (lam : (Fin N → Euc d) → Fin N → ℝ)
    (phi : Fin N → Fin N → Euc d → Euc d → ℝ) : Prop :=
  (∀ i, ∃ K, LipschitzWith K (fun x ↦ lam x i)) ∧ (∀ i x, 0 < lam x i) ∧
    (∀ i j, ∃ K, LipschitzWith K (fun p : Euc d × Euc d ↦ phi i j p.1 p.2)) ∧
    (∀ i j u v, 0 < phi i j u v)

/-- Definitional unfolding of `IsNonlinearWeights`. -/
theorem isNonlinearWeights_def {N d : ℕ} (lam : (Fin N → Euc d) → Fin N → ℝ)
    (phi : Fin N → Fin N → Euc d → Euc d → ℝ) :
    IsNonlinearWeights lam phi =
      ((∀ i, ∃ K, LipschitzWith K (fun x ↦ lam x i)) ∧ (∀ i x, 0 < lam x i) ∧
        (∀ i j, ∃ K, LipschitzWith K (fun p : Euc d × Euc d ↦ phi i j p.1 p.2)) ∧
        (∀ i j u v, 0 < phi i j u v)) := rfl

/-- Characterization of `IsNonlinearWeights`. -/
@[simp, grind =]
theorem isNonlinearWeights_iff {N d : ℕ} (lam : (Fin N → Euc d) → Fin N → ℝ)
    (phi : Fin N → Fin N → Euc d → Euc d → ℝ) :
    IsNonlinearWeights lam phi ↔
      (∀ i, ∃ K, LipschitzWith K (fun x ↦ lam x i)) ∧ (∀ i x, 0 < lam x i) ∧
        (∀ i j, ∃ K, LipschitzWith K (fun p : Euc d × Euc d ↦ phi i j p.1 p.2)) ∧
        (∀ i j u v, 0 < phi i j u v) := Iff.rfl

/-- Continuity of `x ↦ lam x i` under `IsNonlinearWeights`. -/
theorem IsNonlinearWeights.continuous_lam {N d : ℕ} {lam : (Fin N → Euc d) → Fin N → ℝ}
    {phi : Fin N → Fin N → Euc d → Euc d → ℝ} (hW : IsNonlinearWeights lam phi) (i : Fin N) :
    Continuous (fun x ↦ lam x i) := let ⟨_, hK⟩ := hW.1 i; hK.continuous

/-- Continuity of `(u, v) ↦ phi i j u v` under `IsNonlinearWeights`. -/
theorem IsNonlinearWeights.continuous_phi {N d : ℕ} {lam : (Fin N → Euc d) → Fin N → ℝ}
    {phi : Fin N → Fin N → Euc d → Euc d → ℝ} (hW : IsNonlinearWeights lam phi) (i j : Fin N) :
    Continuous (fun p : Euc d × Euc d ↦ phi i j p.1 p.2) :=
  let ⟨_, hK⟩ := hW.2.2.1 i j; hK.continuous

/-- Constant unit weights $\lambda_i \equiv 1$ and $\phi_{ij} \equiv 1$ satisfy
`IsNonlinearWeights`. -/
theorem isNonlinearWeights_const_one {N d : ℕ} :
    IsNonlinearWeights (N := N) (d := d) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) :=
  ⟨fun _ ↦ ⟨0, LipschitzWith.const 1⟩, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ ⟨0, LipschitzWith.const 1⟩, fun _ _ _ _ ↦ zero_lt_one⟩

/-- Right-hand side of the first-order cooperative multiagent system:
$\frac{\lambda_i(x)}{N} \sum_{j=1}^N M_{ij}(t)\,\phi_{ij}(x_i, x_j)\,(x_j - x_i)$. -/
noncomputable def firstOrderRHS {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (M : Fin N → Fin N → ℝ → ℝ) (t : ℝ) (x : Fin N → Euc d) (i : Fin N) : Euc d :=
  (lam x i / (N : ℝ)) • ∑ j : Fin N, (M i j t * phi i j (x i) (x j)) • (x j - x i)

/-- Definitional unfolding of `firstOrderRHS`. -/
theorem firstOrderRHS_def {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (M : Fin N → Fin N → ℝ → ℝ) (t : ℝ) (x : Fin N → Euc d) (i : Fin N) :
    firstOrderRHS lam phi M t x i =
      (lam x i / (N : ℝ)) • ∑ j : Fin N, (M i j t * phi i j (x i) (x j)) • (x j - x i) := rfl

/-- Carathéodory solution on $[0, +\infty)$ of the first-order cooperative system. -/
def IsFirstOrderSol {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) : Prop :=
  (∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0),
      ∀ i, HasDerivAt (fun s ↦ x s i) (firstOrderRHS lam phi M t (x t) i) t)

/-- Definitional unfolding of `IsFirstOrderSol`. -/
theorem isFirstOrderSol_def {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) :
    IsFirstOrderSol lam phi M x =
      ((∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0),
          ∀ i, HasDerivAt (fun s ↦ x s i) (firstOrderRHS lam phi M t (x t) i) t)) := rfl

section ACAndIntegralHelpers

/-- On a compact interval $[a, b]$, scalar multiplication of an integrable function by a continuous
function is integrable. -/
theorem integrableOn_smul_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {u : ℝ → E} {a b : ℝ}
    (hg : IntegrableOn g (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ g s • u s) (Icc a b) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hg.norm.mul_const (max B 0)).mono'
    (hg.aestronglyMeasurable.smul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hB s hs).trans (le_max_left B 0)) (norm_nonneg _)

/-- On $[a, b]$, a finite sum of integrable functions is integrable. -/
theorem integrableOn_sum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {g : ι → ℝ → E} {a b : ℝ} (hg : ∀ j ∈ s, IntegrableOn (g j) (Icc a b)) :
    IntegrableOn (fun t ↦ ∑ j ∈ s, g j t) (Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact IntegrableOn.of_bound measure_Icc_lt_top aestronglyMeasurable_const 0
      (Eventually.of_forall fun _ ↦ by simp)
  | @insert j₀ s hj₀ ih =>
    have hfn : (fun t ↦ ∑ j ∈ insert j₀ s, g j t) = fun t ↦ g j₀ t + ∑ j ∈ s, g j t := by
      ext t; exact Finset.sum_insert hj₀
    rw [hfn]
    exact (hg j₀ (Finset.mem_insert_self j₀ s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b : ℝ} (c : ℝ) (hg : IntegrableOn g (Icc a b)) :
    IntegrableOn (fun t ↦ c • g t) (Icc a b) := Integrable.smul c hg

private lemma continuousOn_Ici_of_ac_intervals {E : Type*} [SeminormedAddCommGroup E]
    {u : ℝ → E} (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b) :
    ContinuousOn u (Ici 0) := by
  intro t ht
  rw [mem_Ici] at ht
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  have hcont : ContinuousOn u (Icc 0 (t + 1)) := by
    have h := (hac 0 (t + 1) le_rfl ht1).continuousOn; rwa [uIcc_of_le ht1] at h
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t + 1), isOpen_Iio, by rw [mem_Iio]; linarith, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact (hcont.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma caratheodory_on_Ici_iff_integral {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℝ → Fin N → E} {g : ℝ → Fin N → E}
    (hg_int : (∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0)) →
      ∀ b, 0 ≤ b → ∀ i, IntegrableOn (fun s ↦ g s i) (Icc 0 b)) :
    ((∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), ∀ i, HasDerivAt (fun s ↦ x s i) (g t i) t)) ↔
      (∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0)) ∧
        ∀ t ≥ 0, ∀ i, x t i = x 0 i + ∫ s in 0..t, g s i := by
  constructor
  · rintro ⟨hac, hderiv⟩
    have hcont : ∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0) :=
      fun i ↦ continuousOn_Ici_of_ac_intervals fun a b ha hab ↦ hac a b ha hab i
    refine ⟨hcont, fun t ht i ↦ ?_⟩
    have hd_i : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt (fun τ ↦ x τ i) (g s i) s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hderiv] with s hs
      exact hs i
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht (hg_int hcont t ht i)).mp ⟨hac 0 t le_rfl ht i, hd_i⟩) t ⟨ht, le_rfl⟩
  · rintro ⟨hcont, heq⟩
    have h_on_Icc (b : ℝ) (hb : 0 ≤ b) (i : Fin N) :
        AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 b ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt (fun s ↦ x s i) (g t i) t :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hb (hg_int hcont b hb i)).mpr fun t ht ↦ heq t ht.1 i
    refine ⟨fun a b ha hab i ↦ (h_on_Icc b (ha.trans hab) i).1.mono
      (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl), ?_⟩
    rw [ae_restrict_iff' measurableSet_Ici]
    have h_all : ∀ᵐ t ∂volume, ∀ (n : ℕ) (i : Fin N),
        t ∈ Icc (0 : ℝ) n → HasDerivAt (fun s ↦ x s i) (g t i) t := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro i
      exact (ae_restrict_iff' measurableSet_Icc).mp (h_on_Icc n (Nat.cast_nonneg n) i).2
    filter_upwards [h_all] with t ht hmem i
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ht n i ⟨hmem, hn⟩

private lemma absolutelyContinuousOnInterval_comp_add_left {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {t₀ a b : ℝ} (hf : AbsolutelyContinuousOnInterval f (t₀ + a) (t₀ + b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (t₀ + t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hsum ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun k ↦ (t₀ + (E.2 k).1, t₀ + (E.2 k).2))
  have hmem_uIcc {s : ℝ} (hs : s ∈ uIcc a b) : t₀ + s ∈ uIcc (t₀ + a) (t₀ + b) := by
    simp only [uIcc, mem_Icc] at hs ⊢; exact ⟨by grind, by grind⟩
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (t₀ + a) (t₀ + b) := by
    refine ⟨fun k hk ↦ ⟨hmem_uIcc (hE.1 k hk).1, hmem_uIcc (hE.1 k hk).2⟩, ?_⟩
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (uIoc (E'.2 k₁).1 (E'.2 k₁).2) (uIoc (E'.2 k₂).1 (E'.2 k₂).2)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hsub {p q : ℝ} (hz : z ∈ uIoc (t₀ + p) (t₀ + q)) : z - t₀ ∈ uIoc p q := by
      simp only [uIoc, mem_Ioc] at hz ⊢; exact ⟨by grind, by grind⟩
    exact Set.disjoint_left.mp (hE.2 hk₁ hk₂ hne) (hsub hz₁) (hsub hz₂)
  exact H E' hE' (by simpa [E', dist_add_left] using hsum)

end ACAndIntegralHelpers

/-- Integral-equation characterization of `IsFirstOrderSol` under `IsBoundedWeights M` and
continuous weights $\lambda_i$, $\phi_{ij}$. -/
theorem isFirstOrderSol_iff_integral {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} (hM : IsBoundedWeights M)
    (hlam : ∀ i, Continuous (fun x ↦ lam x i))
    (hphi : ∀ i j, Continuous (fun p : Euc d × Euc d ↦ phi i j p.1 p.2))
    (x : ℝ → Fin N → Euc d) :
    IsFirstOrderSol lam phi M x ↔
      (∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0)) ∧
        ∀ t ≥ 0, ∀ i, x t i = x 0 i + ∫ s in 0..t, firstOrderRHS lam phi M s (x s) i := by
  refine caratheodory_on_Ici_iff_integral fun hx_cont b _ i ↦ ?_
  have hx_pi : ContinuousOn x (Icc 0 b) :=
    continuousOn_pi.mpr fun k ↦ (hx_cont k).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)
  have hlam_c : ContinuousOn (fun s ↦ lam (x s) i / (N : ℝ)) (Icc 0 b) :=
    ((hlam i).comp_continuousOn hx_pi).div_const _
  have hsum_int : IntegrableOn
      (fun s ↦ ∑ j : Fin N, (M i j s * phi i j (x s i) (x s j)) • (x s j - x s i)) (Icc 0 b) := by
    refine integrableOn_sum (Finset.univ : Finset (Fin N)) fun j _ ↦ ?_
    have hci := (hx_cont i).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)
    have hcj := (hx_cont j).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)
    have hphi_c : ContinuousOn (fun s ↦ phi i j (x s i) (x s j) • (x s j - x s i)) (Icc 0 b) :=
      ((hphi i j).comp_continuousOn (hci.prodMk hcj)).smul (hcj.sub hci)
    simpa [mul_smul] using
      integrableOn_smul_continuousOn (integrableOn_of_isBoundedWeights hM i j le_rfl) hphi_c
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam_c
  refine (hsum_int.norm.const_mul (max B 0)).mono'
    ((hlam_c.aestronglyMeasurable measurableSet_Icc).smul hsum_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change ‖(lam (x s) i / (N : ℝ)) • ∑ j : Fin N, _‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hB s hs).trans (le_max_left B 0)) (norm_nonneg _)

/-- Right-hand side of the $d$-dimensional linear cooperative system:
$\frac{1}{N} \sum_{j=1}^N M_{ij}(t)\,(x_j - x_i)$. -/
noncomputable def linearRHS {N d : ℕ} (M : Fin N → Fin N → ℝ → ℝ)
    (t : ℝ) (x : Fin N → Euc d) (i : Fin N) : Euc d :=
  (1 / (N : ℝ)) • ∑ j : Fin N, M i j t • (x j - x i)

/-- Definitional unfolding of `linearRHS`. -/
theorem linearRHS_def {N d : ℕ} (M : Fin N → Fin N → ℝ → ℝ)
    (t : ℝ) (x : Fin N → Euc d) (i : Fin N) :
    linearRHS M t x i = (1 / (N : ℝ)) • ∑ j : Fin N, M i j t • (x j - x i) := rfl

/-- Carathéodory solution on $[0, +\infty)$ of the $d$-dimensional linear cooperative system. -/
def IsLinearSol {N d : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) : Prop :=
  (∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0),
      ∀ i, HasDerivAt (fun s ↦ x s i) (linearRHS M t (x t) i) t)

/-- Definitional unfolding of `IsLinearSol`. -/
theorem isLinearSol_def {N d : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) :
    IsLinearSol M x =
      ((∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0),
          ∀ i, HasDerivAt (fun s ↦ x s i) (linearRHS M t (x t) i) t)) := rfl

/-- `IsLinearSol M x` is equivalent to `IsFirstOrderSol` with unit weights $\lambda_i \equiv 1$
and $\phi_{ij} \equiv 1$. -/
@[simp]
theorem isLinearSol_iff_isFirstOrderSol_const_one {N d : ℕ}
    (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → Euc d) :
    IsLinearSol M x ↔ IsFirstOrderSol (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) M x := by
  simp only [IsLinearSol, IsFirstOrderSol, firstOrderRHS, linearRHS, mul_one]

/-- Integral-equation characterization of `IsLinearSol` for locally integrable weights `M`. -/
theorem isLinearSol_iff_integral {N d : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : ∀ i j b, 0 ≤ b → IntegrableOn (M i j) (Icc 0 b))
    (x : ℝ → Fin N → Euc d) :
    IsLinearSol M x ↔
      (∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0)) ∧
        ∀ t ≥ 0, ∀ i, x t i = x 0 i + ∫ s in 0..t, linearRHS M s (x s) i := by
  refine caratheodory_on_Ici_iff_integral fun hx_cont b hb i ↦ ?_
  unfold linearRHS
  refine integrableOn_const_smul _ (integrableOn_sum (Finset.univ : Finset (Fin N)) fun j _ ↦ ?_)
  exact integrableOn_smul_continuousOn (hM i j b hb)
    (((hx_cont j).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)).sub
      ((hx_cont i).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)))

/-- Right-hand side of the $1$-dimensional scalar linear cooperative system:
$\frac{1}{N} \sum_{j=1}^N M_{ij}(t)\,(x_j - x_i)$. -/
noncomputable def linear1DRHS {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ)
    (t : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x j - x i)

/-- Definitional unfolding of `linear1DRHS`. -/
theorem linear1DRHS_def {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ)
    (t : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    linear1DRHS M t x i = (1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x j - x i) := rfl

/-- Carathéodory solution on $[0, +\infty)$ of the $1$-dimensional scalar linear cooperative
system. -/
def IsLinear1DSol {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  (∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0),
      ∀ i, HasDerivAt (fun s ↦ x s i) (linear1DRHS M t (x t) i) t)

/-- Definitional unfolding of `IsLinear1DSol`. -/
theorem isLinear1DSol_def {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → ℝ) :
    IsLinear1DSol M x =
      ((∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0),
          ∀ i, HasDerivAt (fun s ↦ x s i) (linear1DRHS M t (x t) i) t)) := rfl

/-- Integral-equation characterization of `IsLinear1DSol` under local integrability of `M` on
$[0, b]$ for every $b \ge 0$. -/
theorem isLinear1DSol_iff_integral {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : ∀ i j b, 0 ≤ b → IntegrableOn (M i j) (Icc 0 b)) (x : ℝ → Fin N → ℝ) :
    IsLinear1DSol M x ↔
      (∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0)) ∧
        ∀ t ≥ 0, ∀ i, x t i = x 0 i +
          ∫ s in 0..t, (1 / (N : ℝ)) * ∑ j : Fin N, M i j s * (x s j - x s i) := by
  refine caratheodory_on_Ici_iff_integral fun hx_cont b hb i ↦ ?_
  unfold linear1DRHS
  refine integrableOn_const_smul (1 / (N : ℝ))
    (integrableOn_sum (Finset.univ : Finset (Fin N)) fun j _ ↦ ?_)
  exact integrableOn_smul_continuousOn (hM i j b hb)
    (((hx_cont j).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)).sub
      ((hx_cont i).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)))

/-- Time-shift invariance of `IsLinear1DSol` by a nonnegative offset $t_0 \ge 0$. -/
theorem IsLinear1DSol.shift {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsLinear1DSol M x) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsLinear1DSol (fun i j t ↦ M i j (t₀ + t)) (fun t ↦ x (t₀ + t)) := by
  refine ⟨fun a b ha hab i ↦ absolutelyContinuousOnInterval_comp_add_left
    (hx.1 (t₀ + a) (t₀ + b) (add_nonneg ht₀ ha) (by linarith) i), ?_⟩
  have hpre : (fun t ↦ t₀ + t) ⁻¹' Ici t₀ = Ici (0 : ℝ) := by ext t; simp [mem_Ici]
  have hmp : MeasurePreserving (fun t ↦ t₀ + t)
      (volume.restrict (Ici 0)) (volume.restrict (Ici t₀)) := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage
      (s := Ici t₀) measurableSet_Ici
    rwa [hpre] at h
  have hae := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₀) hx.2
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with t ht i
  have hinner : HasDerivAt (fun s ↦ t₀ + s) 1 t := by simpa using (hasDerivAt_id t).const_add t₀
  simpa [Function.comp_def, linear1DRHS] using (ht i).comp t hinner

/-- Affine reflection closure $t \mapsto c - x(t)$ for `IsLinear1DSol`. -/
theorem IsLinear1DSol.const_sub {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsLinear1DSol M x) (c : ℝ) :
    IsLinear1DSol M (fun t i ↦ c - x t i) := by
  refine ⟨fun a b ha hab i ↦
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).sub
      (hx.1 a b ha hab i), ?_⟩
  filter_upwards [hx.2] with t ht i
  have hlin : -linear1DRHS M t (x t) i = linear1DRHS M t (fun j ↦ c - x t j) i := by
    simp only [linear1DRHS]; rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact ((hasDerivAt_const t c).sub (ht i)).congr_deriv (by rw [zero_sub, hlin])

/-- Scalar multiplication closure $t \mapsto c \cdot x(t)$ for `IsLinear1DSol`. -/
theorem IsLinear1DSol.const_mul {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ}
    (hx : IsLinear1DSol M x) (c : ℝ) :
    IsLinear1DSol M (fun t i ↦ c * x t i) := by
  refine ⟨fun a b ha hab i ↦ (hx.1 a b ha hab i).const_mul c, ?_⟩
  filter_upwards [hx.2] with t ht i
  have hlin : c * linear1DRHS M t (x t) i = linear1DRHS M t (fun j ↦ c * x t j) i := by
    simp only [linear1DRHS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact ((ht i).const_mul c).congr_deriv hlin

/-! ### Initial norm box, interaction bounds $\underline{m}$ and $\overline{m}$, support, diameter,
consensus, and Motsch–Tadmor weights -/

/-- Maximum Euclidean norm $\max_i |x_i(0)|$ of an initial configuration $x_0$ ($0$ if $N = 0$). -/
noncomputable def maxInitNorm {N d : ℕ} (x₀ : Fin N → Euc d) : ℝ :=
  if h : Nonempty (Fin N) then
    Finset.univ.sup' (@Finset.univ_nonempty _ _ h) (fun i ↦ ‖x₀ i‖)
  else 0

/-- Definitional unfolding of `maxInitNorm`. -/
theorem maxInitNorm_def {N d : ℕ} (x₀ : Fin N → Euc d) :
    maxInitNorm x₀ = if h : Nonempty (Fin N) then
      Finset.univ.sup' (@Finset.univ_nonempty _ _ h) (fun i ↦ ‖x₀ i‖) else 0 := rfl

/-- Nonnegativity of `maxInitNorm`. -/
theorem maxInitNorm_nonneg {N d : ℕ} (x₀ : Fin N → Euc d) : 0 ≤ maxInitNorm x₀ := by
  rw [maxInitNorm_def]; split_ifs with h
  · obtain ⟨i₀⟩ := h
    exact (norm_nonneg (x₀ i₀)).trans (Finset.le_sup' (f := fun i ↦ ‖x₀ i‖) (Finset.mem_univ i₀))
  · exact le_rfl

/-- Every agent's initial norm is bounded by `maxInitNorm x₀`. -/
theorem norm_le_maxInitNorm {N d : ℕ} (x₀ : Fin N → Euc d) (i : Fin N) :
    ‖x₀ i‖ ≤ maxInitNorm x₀ := by
  rw [maxInitNorm_def]; split_ifs with h
  · exact Finset.le_sup' (f := fun k ↦ ‖x₀ k‖) (Finset.mem_univ i)
  · exact (h ⟨i⟩).elim

/-- Upper-bound characterization of `maxInitNorm` when $N \ge 1$. -/
theorem maxInitNorm_le_iff {N d : ℕ} (hN : 1 ≤ N) (x₀ : Fin N → Euc d) (R : ℝ) :
    maxInitNorm x₀ ≤ R ↔ ∀ i : Fin N, ‖x₀ i‖ ≤ R := by
  rw [maxInitNorm_def]; split_ifs with h
  · simp [Finset.sup'_le_iff]
  · exact (h ⟨⟨0, hN⟩⟩).elim

/-- Compact product ball $\{x \in (\mathbb{R}^d)^N : \forall k, |x_k| \le \max_i |x_i(0)|\}$. -/
def initBallBox {N d : ℕ} (x₀ : Fin N → Euc d) : Set (Fin N → Euc d) :=
  {x | ∀ k : Fin N, ‖x k‖ ≤ maxInitNorm x₀}

/-- Definitional unfolding of `initBallBox`. -/
theorem initBallBox_def {N d : ℕ} (x₀ : Fin N → Euc d) :
    initBallBox x₀ = {x | ∀ k : Fin N, ‖x k‖ ≤ maxInitNorm x₀} := rfl

/-- `initBallBox x₀` coincides with the closed ball of radius `maxInitNorm x₀` at the origin in
`Fin N → Euc d`. -/
theorem initBallBox_eq_closedBall {N d : ℕ} (x₀ : Fin N → Euc d) :
    initBallBox x₀ = Metric.closedBall 0 (maxInitNorm x₀) := by
  ext x
  simp [initBallBox, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (maxInitNorm_nonneg x₀)]

/-- The initial configuration $x_0$ belongs to `initBallBox x₀`. -/
theorem self_mem_initBallBox {N d : ℕ} (x₀ : Fin N → Euc d) : x₀ ∈ initBallBox x₀ :=
  fun k ↦ norm_le_maxInitNorm x₀ k

/-- Compactness of `initBallBox x₀`. -/
theorem isCompact_initBallBox {N d : ℕ} (x₀ : Fin N → Euc d) : IsCompact (initBallBox x₀) := by
  have hpi : initBallBox x₀ =
      Set.pi univ (fun _ : Fin N ↦ Metric.closedBall (0 : Euc d) (maxInitNorm x₀)) := by
    ext x; simp [initBallBox]
  rw [hpi]; exact isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : Euc d) (maxInitNorm x₀)

/-- Convexity of `initBallBox x₀`. -/
theorem convex_initBallBox {N d : ℕ} (x₀ : Fin N → Euc d) : Convex ℝ (initBallBox x₀) := by
  rw [initBallBox_eq_closedBall]; exact convex_closedBall 0 (maxInitNorm x₀)

/-- Lower nonlinear interaction bound
$\underline{m} := \min\{\lambda_i(x)\,\phi_{ij}(x_i, x_j) : x \in \mathrm{initBallBox}(x_0)\}$. -/
noncomputable def lowerInteractionBound {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (x₀ : Fin N → Euc d) : ℝ :=
  sInf ((fun p : Fin N × Fin N × (Fin N → Euc d) ↦
    lam p.2.2 p.1 * phi p.1 p.2.1 (p.2.2 p.1) (p.2.2 p.2.1)) ''
      (univ ×ˢ univ ×ˢ initBallBox x₀))

/-- Upper nonlinear interaction bound
$\overline{m} := \max\{\lambda_i(x)\,\phi_{ij}(x_i, x_j) : x \in \mathrm{initBallBox}(x_0)\}$. -/
noncomputable def upperInteractionBound {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (x₀ : Fin N → Euc d) : ℝ :=
  sSup ((fun p : Fin N × Fin N × (Fin N → Euc d) ↦
    lam p.2.2 p.1 * phi p.1 p.2.1 (p.2.2 p.1) (p.2.2 p.2.1)) ''
      (univ ×ˢ univ ×ˢ initBallBox x₀))

/-- Definitional unfolding of `lowerInteractionBound`. -/
theorem lowerInteractionBound_def {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (x₀ : Fin N → Euc d) :
    lowerInteractionBound lam phi x₀ = sInf ((fun p : Fin N × Fin N × (Fin N → Euc d) ↦
      lam p.2.2 p.1 * phi p.1 p.2.1 (p.2.2 p.1) (p.2.2 p.2.1)) ''
        (univ ×ˢ univ ×ˢ initBallBox x₀)) := rfl

/-- Definitional unfolding of `upperInteractionBound`. -/
theorem upperInteractionBound_def {N d : ℕ}
    (lam : (Fin N → Euc d) → Fin N → ℝ) (phi : Fin N → Fin N → Euc d → Euc d → ℝ)
    (x₀ : Fin N → Euc d) :
    upperInteractionBound lam phi x₀ = sSup ((fun p : Fin N × Fin N × (Fin N → Euc d) ↦
      lam p.2.2 p.1 * phi p.1 p.2.1 (p.2.2 p.1) (p.2.2 p.2.1)) ''
        (univ ×ˢ univ ×ˢ initBallBox x₀)) := rfl

section InteractionBounds

private lemma isCompact_interactionImage {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    (hW : IsNonlinearWeights lam phi) (x₀ : Fin N → Euc d) :
    IsCompact ((fun p : Fin N × Fin N × (Fin N → Euc d) ↦
      lam p.2.2 p.1 * phi p.1 p.2.1 (p.2.2 p.1) (p.2.2 p.2.1)) ''
        (univ ×ˢ univ ×ˢ initBallBox x₀)) := by
  have hS : IsCompact ((univ : Set (Fin N)) ×ˢ (univ : Set (Fin N)) ×ˢ initBallBox x₀) :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_initBallBox x₀))
  refine hS.image (continuous_iff_continuousAt.mpr ?_)
  rintro ⟨i, j, x⟩
  let pr : Fin N × Fin N × (Fin N → Euc d) → (Fin N → Euc d) := fun q ↦ q.2.2
  have hpr : Continuous pr := continuous_snd.comp continuous_snd
  have hc : Continuous (fun q : Fin N × Fin N × (Fin N → Euc d) ↦
      lam (pr q) i * phi i j (pr q i) (pr q j)) :=
    ((hW.continuous_lam i).comp hpr).mul
      ((hW.continuous_phi i j).comp
        (Continuous.prodMk ((continuous_apply i).comp hpr) ((continuous_apply j).comp hpr)))
  have hopen : IsOpen (({i} : Set (Fin N)) ×ˢ ({j} : Set (Fin N)) ×ˢ
      (univ : Set (Fin N → Euc d))) :=
    (isOpen_discrete _).prod ((isOpen_discrete _).prod isOpen_univ)
  refine hc.continuousAt.congr ?_
  filter_upwards [hopen.mem_nhds ⟨rfl, rfl, trivial⟩] with q hq
  rcases hq with ⟨rfl, rfl, -⟩; rfl

/-- Strict positivity $0 < \underline{m}$ for $N \ge 1$ and `IsNonlinearWeights`. -/
theorem lowerInteractionBound_pos {N d : ℕ} (hN : 1 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    (hW : IsNonlinearWeights lam phi) (x₀ : Fin N → Euc d) :
    0 < lowerInteractionBound lam phi x₀ := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hne : ((fun p : Fin N × Fin N × (Fin N → Euc d) ↦
      lam p.2.2 p.1 * phi p.1 p.2.1 (p.2.2 p.1) (p.2.2 p.2.1)) ''
        (univ ×ˢ univ ×ˢ initBallBox x₀)).Nonempty :=
    ⟨_, ⟨(i₀, i₀, x₀), ⟨trivial, trivial, self_mem_initBallBox x₀⟩, rfl⟩⟩
  have hmem := (isCompact_interactionImage hW x₀).sInf_mem hne
  rw [← lowerInteractionBound_def] at hmem
  rcases hmem with ⟨⟨i, j, x⟩, -, heq⟩
  rw [← heq]; exact mul_pos (hW.2.1 i x) (hW.2.2.2 i j (x i) (x j))

/-- Pointwise lower bound $\underline{m} \le \lambda_i(x)\,\phi_{ij}(x_i, x_j)$ on `initBallBox x₀`.
-/
theorem lowerInteractionBound_le {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    (hW : IsNonlinearWeights lam phi) {x₀ x : Fin N → Euc d}
    (hx : x ∈ initBallBox x₀) (i j : Fin N) :
    lowerInteractionBound lam phi x₀ ≤ lam x i * phi i j (x i) (x j) :=
  csInf_le (isCompact_interactionImage hW x₀).bddBelow ⟨(i, j, x), ⟨trivial, trivial, hx⟩, rfl⟩

/-- Pointwise upper bound $\lambda_i(x)\,\phi_{ij}(x_i, x_j) \le \overline{m}$ on `initBallBox x₀`.
-/
theorem le_upperInteractionBound {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    (hW : IsNonlinearWeights lam phi) {x₀ x : Fin N → Euc d}
    (hx : x ∈ initBallBox x₀) (i j : Fin N) :
    lam x i * phi i j (x i) (x j) ≤ upperInteractionBound lam phi x₀ :=
  le_csSup (isCompact_interactionImage hW x₀).bddAbove ⟨(i, j, x), ⟨trivial, trivial, hx⟩, rfl⟩

/-- Ordering $\underline{m} \le \overline{m}$ for $N \ge 1$ and `IsNonlinearWeights`. -/
theorem lowerInteractionBound_le_upperInteractionBound {N d : ℕ} (hN : 1 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    (hW : IsNonlinearWeights lam phi) (x₀ : Fin N → Euc d) :
    lowerInteractionBound lam phi x₀ ≤ upperInteractionBound lam phi x₀ :=
  let i₀ : Fin N := ⟨0, hN⟩
  (lowerInteractionBound_le hW (self_mem_initBallBox x₀) i₀ i₀).trans
    (le_upperInteractionBound hW (self_mem_initBallBox x₀) i₀ i₀)

/-- Strict positivity $0 < \overline{m}$ for $N \ge 1$ and `IsNonlinearWeights`. -/
theorem upperInteractionBound_pos {N d : ℕ} (hN : 1 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    (hW : IsNonlinearWeights lam phi) (x₀ : Fin N → Euc d) :
    0 < upperInteractionBound lam phi x₀ :=
  (lowerInteractionBound_pos hN hW x₀).trans_le
    (lowerInteractionBound_le_upperInteractionBound hN hW x₀)

/-- For constant unit weights $\lambda_i \equiv 1$ and $\phi_{ij} \equiv 1$ ($N \ge 1$),
$\underline{m} = 1$. -/
@[simp]
theorem lowerInteractionBound_const_one {N d : ℕ} (hN : 1 ≤ N) (x₀ : Fin N → Euc d) :
    lowerInteractionBound (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) x₀ = 1 := by
  have hne : ((univ : Set (Fin N)) ×ˢ (univ : Set (Fin N)) ×ˢ initBallBox x₀).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩, x₀), trivial, trivial, self_mem_initBallBox x₀⟩
  simp [lowerInteractionBound_def, hne.image_const]

/-- For constant unit weights $\lambda_i \equiv 1$ and $\phi_{ij} \equiv 1$ ($N \ge 1$),
$\overline{m} = 1$. -/
@[simp]
theorem upperInteractionBound_const_one {N d : ℕ} (hN : 1 ≤ N) (x₀ : Fin N → Euc d) :
    upperInteractionBound (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) x₀ = 1 := by
  have hne : ((univ : Set (Fin N)) ×ˢ (univ : Set (Fin N)) ×ˢ initBallBox x₀).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩, x₀), trivial, trivial, self_mem_initBallBox x₀⟩
  simp [upperInteractionBound_def, hne.image_const]

end InteractionBounds

/-- Convex support hull $\mathrm{conv}(\{x_i : i \in \{1, \dots, N\}\}) \subseteq \mathbb{R}^d$ of
an agent configuration $x$. -/
def supportHull {N d : ℕ} (x : Fin N → Euc d) : Set (Euc d) := convexHull ℝ (range x)

/-- Definitional unfolding of `supportHull`. -/
theorem supportHull_def {N d : ℕ} (x : Fin N → Euc d) :
    supportHull x = convexHull ℝ (range x) := rfl

/-- Every agent position $x_i$ belongs to `supportHull x`. -/
theorem mem_supportHull_self {N d : ℕ} (x : Fin N → Euc d) (i : Fin N) :
    x i ∈ supportHull x := subset_convexHull ℝ (range x) ⟨i, rfl⟩

/-- Convexity of `supportHull x`. -/
theorem convex_supportHull {N d : ℕ} (x : Fin N → Euc d) : Convex ℝ (supportHull x) :=
  convex_convexHull ℝ (range x)

/-- Compactness of `supportHull x` as the convex hull of a finite set in $\mathbb{R}^d$. -/
theorem isCompact_supportHull {N d : ℕ} (x : Fin N → Euc d) : IsCompact (supportHull x) :=
  (finite_range x).isCompact_convexHull ℝ

/-- Closedness of `supportHull x`. -/
theorem isClosed_supportHull {N d : ℕ} (x : Fin N → Euc d) : IsClosed (supportHull x) :=
  (isCompact_supportHull x).isClosed

/-- Euclidean state diameter $\max_{i, j} |x_i - x_j|$ of an agent configuration $x$ ($0$ if
$N = 0$). -/
noncomputable def stateDiam {N d : ℕ} (x : Fin N → Euc d) : ℝ :=
  if h : Nonempty (Fin N) then
    (Finset.univ ×ˢ Finset.univ).sup'
      ((@Finset.univ_nonempty _ _ h).product (@Finset.univ_nonempty _ _ h))
      (fun p ↦ ‖x p.1 - x p.2‖)
  else 0

/-- Definitional unfolding of `stateDiam`. -/
theorem stateDiam_def {N d : ℕ} (x : Fin N → Euc d) :
    stateDiam x = if h : Nonempty (Fin N) then
      (Finset.univ ×ˢ Finset.univ).sup'
        ((@Finset.univ_nonempty _ _ h).product (@Finset.univ_nonempty _ _ h))
        (fun p ↦ ‖x p.1 - x p.2‖) else 0 := rfl

/-- Nonnegativity of `stateDiam`. -/
theorem stateDiam_nonneg {N d : ℕ} (x : Fin N → Euc d) : 0 ≤ stateDiam x := by
  rw [stateDiam_def]; split_ifs with h
  · obtain ⟨i₀⟩ := h
    have h0 : 0 ≤ ‖x i₀ - x i₀‖ := norm_nonneg _
    have hmem : (i₀, i₀) ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.univ :=
      Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩
    exact h0.trans (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) hmem)
  · exact le_rfl

/-- Pairwise distance bound $|x_i - x_j| \le \mathrm{stateDiam}(x)$. -/
theorem norm_sub_le_stateDiam {N d : ℕ} (x : Fin N → Euc d) (i j : Fin N) :
    ‖x i - x j‖ ≤ stateDiam x := by
  rw [stateDiam_def]; split_ifs with h
  · have hmem : (i, j) ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.univ :=
      Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
    exact Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) hmem
  · exact (h ⟨i⟩).elim

/-- Upper-bound characterization of `stateDiam` when $N \ge 1$. -/
theorem stateDiam_le_iff {N d : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc d) (R : ℝ) :
    stateDiam x ≤ R ↔ ∀ i j : Fin N, ‖x i - x j‖ ≤ R := by
  rw [stateDiam_def]; split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun H i j ↦ H (i, j) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩),
      fun H ⟨i, j⟩ _ ↦ H i j⟩
  · exact (h ⟨⟨0, hN⟩⟩).elim

/-- Attainment of `stateDiam x` by a pair of indices $(i, j)$ when $N \ge 1$. -/
theorem exists_norm_sub_eq_stateDiam {N d : ℕ} (hN : 1 ≤ N) (x : Fin N → Euc d) :
    ∃ i j : Fin N, ‖x i - x j‖ = stateDiam x := by
  rw [stateDiam_def]; split_ifs with h
  · obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup'
      ((@Finset.univ_nonempty _ _ h).product (@Finset.univ_nonempty _ _ h))
      (fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖)
    exact ⟨i, j, hij.symm⟩
  · exact (h ⟨⟨0, hN⟩⟩).elim

/-- Continuity of `stateDiam` on `(Fin N → Euc d)`. -/
theorem continuous_stateDiam {N d : ℕ} : Continuous (stateDiam (N := N) (d := d)) := by
  by_cases hne : Nonempty (Fin N)
  · let s : Finset (Fin N × Fin N) := (Finset.univ : Finset (Fin N)) ×ˢ Finset.univ
    have hne_s : s.Nonempty :=
      (@Finset.univ_nonempty _ _ hne).product (@Finset.univ_nonempty _ _ hne)
    have heq : (stateDiam : (Fin N → Euc d) → ℝ) =
        s.sup' hne_s (fun p x ↦ ‖x p.1 - x p.2‖) := by
      ext x
      rw [stateDiam_def, dite_eq_left_of_eq_true (eq_true hne), Finset.sup'_apply]
    rw [heq]
    exact Continuous.finset_sup' hne_s fun p _ ↦
      ((continuous_apply p.1 : Continuous fun x : Fin N → Euc d ↦ x p.1).sub
        (continuous_apply p.2 : Continuous fun x : Fin N → Euc d ↦ x p.2)).norm
  · have heq : (stateDiam : (Fin N → Euc d) → ℝ) = fun _ ↦ 0 := by
      ext x; exact dite_eq_right_of_eq_false (eq_false hne)
    rw [heq]; exact continuous_const

/-- Any two points in `supportHull x` have distance at most `stateDiam x`. -/
theorem norm_sub_le_stateDiam_of_mem_supportHull {N d : ℕ} {x : Fin N → Euc d}
    {u v : Euc d} (hu : u ∈ supportHull x) (hv : v ∈ supportHull x) :
    ‖u - v‖ ≤ stateDiam x := by
  have hstep1 (j : Fin N) : u ∈ Metric.closedBall (x j) (stateDiam x) := by
    refine convexHull_min ?_ (convex_closedBall (x j) (stateDiam x)) hu
    rintro _ ⟨i, rfl⟩; simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_le_stateDiam]
  have hstep2 : v ∈ Metric.closedBall u (stateDiam x) := by
    refine convexHull_min ?_ (convex_closedBall u (stateDiam x)) hv
    rintro _ ⟨j, rfl⟩; simpa [Metric.mem_closedBall, dist_comm] using hstep1 j
  simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hstep2

/-- Monotonicity of `stateDiam` with respect to `supportHull` inclusion. -/
theorem stateDiam_le_of_supportHull_subset {N d : ℕ} {x y : Fin N → Euc d}
    (hsub : supportHull x ⊆ supportHull y) : stateDiam x ≤ stateDiam y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [stateDiam_def, stateDiam_def]; split_ifs with h
    · obtain ⟨i⟩ := h; exact i.elim0
    · exact le_rfl
  · exact (stateDiam_le_iff hN x _).mpr fun i j ↦
      norm_sub_le_stateDiam_of_mem_supportHull
        (hsub (mem_supportHull_self x i)) (hsub (mem_supportHull_self x j))

/-- For $N \le 1$ agents, `stateDiam x` vanishes identically. -/
theorem stateDiam_eq_zero_of_le_one {N d : ℕ} (hN : N ≤ 1) (x : Fin N → Euc d) :
    stateDiam x = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [stateDiam_def]; exact dite_eq_right_of_eq_false (eq_false fun ⟨i⟩ ↦ i.elim0)
  · refine le_antisymm ((stateDiam_le_iff hpos x 0).mpr fun i j ↦ ?_) (stateDiam_nonneg x)
    rw [Fin.ext (by omega : i.1 = j.1), sub_self, norm_zero]

/-- Consensus property: there exists a common state $x^* \in \mathbb{R}^d$ to which every agent
trajectory $t \mapsto x_i(t)$ converges as $t \to +\infty$. -/
def ReachesConsensus {N d : ℕ} (x : ℝ → Fin N → Euc d) : Prop :=
  ∃ xStar : Euc d, ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 xStar)

/-- Definitional unfolding of `ReachesConsensus`. -/
theorem reachesConsensus_def {N d : ℕ} (x : ℝ → Fin N → Euc d) :
    ReachesConsensus x =
      (∃ xStar : Euc d, ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 xStar)) := rfl

/-- If `supportHull (x s) ⊆ supportHull (x t)` for $0 \le t \le s$ and `stateDiam (x t) → 0` as
$t \to +\infty$, then `x` reaches consensus. -/
theorem reachesConsensus_of_supportHull_antitone {N d : ℕ} {x : ℝ → Fin N → Euc d}
    (hsub : ∀ t s, 0 ≤ t → t ≤ s → supportHull (x s) ⊆ supportHull (x t))
    (hdiam : Tendsto (fun t ↦ stateDiam (x t)) atTop (𝓝 0)) :
    ReachesConsensus x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, fun i ↦ i.elim0⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have hcauchy : CauchySeq fun t : ℝ ↦ x t i₀ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hdiam) (ε / 2) (half_pos hε)
    refine ⟨max T₀ 0, fun t ht s hs ↦ ?_⟩
    let T := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right T₀ 0
    have hdt := norm_sub_le_stateDiam_of_mem_supportHull
      (hsub T t hT0 ht (mem_supportHull_self (x t) i₀)) (mem_supportHull_self (x T) i₀)
    have hds := norm_sub_le_stateDiam_of_mem_supportHull
      (hsub T s hT0 hs (mem_supportHull_self (x s) i₀)) (mem_supportHull_self (x T) i₀)
    have hdiamT : stateDiam (x T) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (stateDiam_nonneg (x T))] using hT₀ T (le_max_left T₀ 0)
    rw [dist_eq_norm]
    calc ‖x t i₀ - x s i₀‖ = ‖(x t i₀ - x T i₀) - (x s i₀ - x T i₀)‖ := by abel_nf
      _ ≤ ‖x t i₀ - x T i₀‖ + ‖x s i₀ - x T i₀‖ := norm_sub_le _ _
      _ ≤ stateDiam (x T) + stateDiam (x T) := add_le_add hdt hds
      _ < ε / 2 + ε / 2 := add_lt_add hdiamT hdiamT
      _ = ε := add_halves ε
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨xStar, fun i ↦ ?_⟩
  simpa using (squeeze_zero_norm (fun t ↦ norm_sub_le_stateDiam (x t) i i₀) hdiam).add hxStar

/-- Geometric diameter decay at multiples of a period $\tau > 0$ together with nested convex
support hulls implies `ReachesConsensus`. -/
theorem reachesConsensus_of_stateDiam_geom_decay {N d : ℕ} {x : ℝ → Fin N → Euc d}
    {τ C : ℝ} (hτ : 0 < τ) (hC : C < 1)
    (hsub : ∀ t s, 0 ≤ t → t ≤ s → supportHull (x s) ⊆ supportHull (x t))
    (hdecay : ∀ n : ℕ, stateDiam (x (n * τ)) ≤ C ^ n * stateDiam (x 0)) :
    ReachesConsensus x := by
  refine reachesConsensus_of_supportHull_antitone hsub ?_
  rcases (stateDiam_nonneg (x 0)).eq_or_lt with hd0 | hdpos
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact le_antisymm
      ((stateDiam_le_of_supportHull_subset (hsub 0 t le_rfl ht)).trans hd0.symm.le)
      (stateDiam_nonneg (x t))
  · have hC0 : 0 ≤ C := by
      have h1 := (stateDiam_nonneg (x ((1 : ℕ) * τ))).trans (hdecay 1)
      rw [pow_one] at h1; exact nonneg_of_mul_nonneg_left h1 hdpos
    have hfl : Tendsto (fun s : ℝ ↦ ⌊s⌋₊) atTop atTop :=
      tendsto_atTop.mpr fun n ↦ (eventually_ge_atTop (n : ℝ)).mono fun _ hs ↦ Nat.le_floor hs
    have hpow : Tendsto (fun n : ℕ ↦ C ^ n * stateDiam (x 0)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hC0 hC).mul_const (stateDiam (x 0))
    refine squeeze_zero' ((eventually_ge_atTop 0).mono fun _ _ ↦ stateDiam_nonneg _) ?_
      (hpow.comp (hfl.comp (tendsto_id.atTop_div_const hτ)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hle_t : (⌊t / τ⌋₊ : ℝ) * τ ≤ t :=
      (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht hτ.le))
    exact (stateDiam_le_of_supportHull_subset (hsub _ t (by positivity) hle_t)).trans
      (hdecay ⌊t / τ⌋₊)

/-- Motsch–Tadmor normalized scaling weight $\lambda_i(x) := \frac{N}{\sum_{l=1}^N \phi(x_i, x_l)}$.
-/
noncomputable def motschTadmorWeight {N d : ℕ} (phi : Euc d → Euc d → ℝ)
    (x : Fin N → Euc d) (i : Fin N) : ℝ :=
  (N : ℝ) / ∑ l : Fin N, phi (x i) (x l)

/-- Definitional unfolding of `motschTadmorWeight`. -/
theorem motschTadmorWeight_def {N d : ℕ} (phi : Euc d → Euc d → ℝ)
    (x : Fin N → Euc d) (i : Fin N) :
    motschTadmorWeight phi x i = (N : ℝ) / ∑ l : Fin N, phi (x i) (x l) := rfl

/-- Any globally Lipschitz, strictly positive binary kernel $\phi$ whose diagonal $\phi(u, u)$ is
uniformly bounded away from zero induces `IsNonlinearWeights` via `motschTadmorWeight phi`. -/
theorem isNonlinearWeights_motschTadmorWeight {N d : ℕ} {phi : Euc d → Euc d → ℝ}
    (hLip : ∃ K, LipschitzWith K (fun p : Euc d × Euc d ↦ phi p.1 p.2))
    (hpos : ∀ u v, 0 < phi u v) (hdiag : ∃ c₀ > 0, ∀ u, c₀ ≤ phi u u) :
    IsNonlinearWeights (N := N) (d := d) (motschTadmorWeight phi) (fun _ _ ↦ phi) := by
  obtain ⟨K, hK⟩ := hLip; obtain ⟨c₀, hc₀, hphi_diag⟩ := hdiag
  refine ⟨fun i ↦ ?_, fun i x ↦ ?_, fun _ _ ↦ ⟨K, hK⟩, fun _ _ u v ↦ hpos u v⟩
  · let L : ℝ≥0 := ((N : ℝ) ^ 2 * (K : ℝ) / c₀ ^ 2).toNNReal
    refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    let S (z : Fin N → Euc d) : ℝ := ∑ l : Fin N, phi (z i) (z l)
    have hS_ge (z : Fin N → Euc d) : c₀ ≤ S z :=
      (hphi_diag (z i)).trans
        (Finset.single_le_sum (fun l _ ↦ (hpos (z i) (z l)).le) (Finset.mem_univ i))
    have hSx : 0 < S x := hc₀.trans_le (hS_ge x)
    have hSy : 0 < S y := hc₀.trans_le (hS_ge y)
    have hS_diff : |S x - S y| ≤ (N : ℝ) * (K : ℝ) * ‖x - y‖ := by
      change |∑ l : Fin N, phi (x i) (x l) - ∑ l : Fin N, phi (y i) (y l)| ≤ _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (l : Fin N) : |phi (x i) (x l) - phi (y i) (y l)| ≤ (K : ℝ) * ‖x - y‖ := by
        have hd := hK.dist_le_mul (x i, x l) (y i, y l)
        rw [Real.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left
          (max_le (norm_le_pi_norm (x - y) i) (norm_le_pi_norm (x - y) l)) K.coe_nonneg)
      calc ∑ l : Fin N, |phi (x i) (x l) - phi (y i) (y l)|
        _ ≤ ∑ _ : Fin N, (K : ℝ) * ‖x - y‖ := Finset.sum_le_sum fun l _ ↦ hterm l
        _ = (N : ℝ) * (K : ℝ) * ‖x - y‖ := by simp [mul_assoc]
    have hquot : motschTadmorWeight phi x i - motschTadmorWeight phi y i =
        (N : ℝ) * (S y - S x) / (S x * S y) := by
      change (N : ℝ) / S x - (N : ℝ) / S y = _; field_simp [hSx.ne', hSy.ne']
    rw [Real.dist_eq, dist_eq_norm, hquot, Real.coe_toNNReal _ (by positivity), abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos (mul_pos hSx hSy), abs_sub_comm]
    calc (N : ℝ) * |S x - S y| / (S x * S y)
      _ ≤ (N : ℝ) * ((N : ℝ) * (K : ℝ) * ‖x - y‖) / (S x * S y) := by gcongr
      _ ≤ (N : ℝ) * ((N : ℝ) * (K : ℝ) * ‖x - y‖) / c₀ ^ 2 := by
          gcongr; simpa [sq] using mul_le_mul (hS_ge x) (hS_ge y) hc₀.le hSx.le
      _ = ((N : ℝ) ^ 2 * (K : ℝ) / c₀ ^ 2) * ‖x - y‖ := by ring
  · exact div_pos (Nat.cast_pos.mpr i.pos)
      (hc₀.trans_le ((hphi_diag (x i)).trans
        (Finset.single_le_sum (fun l _ ↦ (hpos (x i) (x l)).le) (Finset.mem_univ i))))

/-! ### Second-order Cucker–Smale systems, diameters, alignment, and flocking -/

/-- Radial Cucker–Smale interaction kernel hypothesis: Lipschitz on $[0, +\infty)$, strictly
positive on $[0, +\infty)$, and nonincreasing on $[0, +\infty)$. -/
def IsCuckerSmaleKernel (phi : ℝ → ℝ) : Prop :=
  (∃ K, LipschitzOnWith K phi (Ici 0)) ∧ (∀ r ≥ 0, 0 < phi r) ∧ AntitoneOn phi (Ici 0)

/-- Definitional unfolding of `IsCuckerSmaleKernel`. -/
theorem isCuckerSmaleKernel_def (phi : ℝ → ℝ) :
    IsCuckerSmaleKernel phi = ((∃ K, LipschitzOnWith K phi (Ici 0)) ∧
      (∀ r ≥ 0, 0 < phi r) ∧ AntitoneOn phi (Ici 0)) := rfl

/-- Characterization of `IsCuckerSmaleKernel`. -/
@[simp, grind =]
theorem isCuckerSmaleKernel_iff (phi : ℝ → ℝ) :
    IsCuckerSmaleKernel phi ↔ (∃ K, LipschitzOnWith K phi (Ici 0)) ∧
      (∀ r ≥ 0, 0 < phi r) ∧ AntitoneOn phi (Ici 0) := Iff.rfl

/-- Upper bound $\phi(r) \le \phi(0)$ for all $r \ge 0$ under `IsCuckerSmaleKernel`. -/
theorem IsCuckerSmaleKernel.phi_le_zero_val {phi : ℝ → ℝ} (hphi : IsCuckerSmaleKernel phi)
    {r : ℝ} (hr : 0 ≤ r) : phi r ≤ phi 0 := hphi.2.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hr hr

/-- Continuity of $\phi$ on $[0, +\infty)$ under `IsCuckerSmaleKernel`. -/
theorem IsCuckerSmaleKernel.continuousOn {phi : ℝ → ℝ} (hphi : IsCuckerSmaleKernel phi) :
    ContinuousOn phi (Ici 0) := let ⟨_, hK⟩ := hphi.1; hK.continuousOn

/-- Velocity right-hand side of the second-order cooperative multiagent system:
$\frac{1}{N} \sum_{j=1}^N M_{ij}(t)\,\phi(|x_i - x_j|)\,(v_j - v_i)$. -/
noncomputable def secondOrderVelRHS {N d : ℕ} (phi : ℝ → ℝ) (M : Fin N → Fin N → ℝ → ℝ)
    (t : ℝ) (x v : Fin N → Euc d) (i : Fin N) : Euc d :=
  (1 / (N : ℝ)) • ∑ j : Fin N, (M i j t * phi ‖x i - x j‖) • (v j - v i)

/-- Definitional unfolding of `secondOrderVelRHS`. -/
theorem secondOrderVelRHS_def {N d : ℕ} (phi : ℝ → ℝ) (M : Fin N → Fin N → ℝ → ℝ)
    (t : ℝ) (x v : Fin N → Euc d) (i : Fin N) :
    secondOrderVelRHS phi M t x v i =
      (1 / (N : ℝ)) • ∑ j : Fin N, (M i j t * phi ‖x i - x j‖) • (v j - v i) := rfl

/-- Carathéodory solution on $[0, +\infty)$ of the second-order system $\dot x_i = v_i$,
$\dot v_i = \frac{1}{N} \sum_{j=1}^N M_{ij}(t)\,\phi(|x_i - x_j|)\,(v_j - v_i)$. -/
def IsSecondOrderSol {N d : ℕ} (phi : ℝ → ℝ) (M : Fin N → Fin N → ℝ → ℝ)
    (x v : ℝ → Fin N → Euc d) : Prop :=
  (∀ a b, 0 ≤ a → a ≤ b → ∀ i,
      AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b ∧
      AbsolutelyContinuousOnInterval (fun t ↦ v t i) a b) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0), ∀ i,
      HasDerivAt (fun s ↦ x s i) (v t i) t ∧
      HasDerivAt (fun s ↦ v s i) (secondOrderVelRHS phi M t (x t) (v t) i) t)

/-- Definitional unfolding of `IsSecondOrderSol`. -/
theorem isSecondOrderSol_def {N d : ℕ} (phi : ℝ → ℝ) (M : Fin N → Fin N → ℝ → ℝ)
    (x v : ℝ → Fin N → Euc d) :
    IsSecondOrderSol phi M x v =
      ((∀ a b, 0 ≤ a → a ≤ b → ∀ i,
          AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b ∧
          AbsolutelyContinuousOnInterval (fun t ↦ v t i) a b) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0), ∀ i,
          HasDerivAt (fun s ↦ x s i) (v t i) t ∧
          HasDerivAt (fun s ↦ v s i) (secondOrderVelRHS phi M t (x t) (v t) i) t)) := rfl

/-- Integral-equation characterization of `IsSecondOrderSol` under `IsBoundedWeights M` and
continuity of $\phi$ on $[0, +\infty)$. -/
theorem isSecondOrderSol_iff_integral {N d : ℕ} {phi : ℝ → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (hphi : ContinuousOn phi (Ici 0))
    (x v : ℝ → Fin N → Euc d) :
    IsSecondOrderSol phi M x v ↔
      (∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0) ∧ ContinuousOn (fun t ↦ v t i) (Ici 0)) ∧
        ∀ t ≥ 0, ∀ i,
          x t i = x 0 i + ∫ s in 0..t, v s i ∧
          v t i = v 0 i + ∫ s in 0..t, secondOrderVelRHS phi M s (x s) (v s) i := by
  have split_sol : IsSecondOrderSol phi M x v ↔
      ((∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0), ∀ i, HasDerivAt (fun s ↦ x s i) (v t i) t)) ∧
      ((∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ v t i) a b) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0),
          ∀ i, HasDerivAt (fun s ↦ v s i) (secondOrderVelRHS phi M t (x t) (v t) i) t)) := by
    refine ⟨fun ⟨hac, hd⟩ ↦ ⟨⟨fun a b ha hab i ↦ (hac a b ha hab i).1, ?_⟩,
      ⟨fun a b ha hab i ↦ (hac a b ha hab i).2, ?_⟩⟩,
      fun ⟨⟨hacx, hdx⟩, ⟨hacv, hdv⟩⟩ ↦ ⟨fun a b ha hab i ↦ ⟨hacx a b ha hab i, hacv a b ha hab i⟩,
        ?_⟩⟩
    · filter_upwards [hd] with t ht i; exact (ht i).1
    · filter_upwards [hd] with t ht i; exact (ht i).2
    · filter_upwards [hdx, hdv] with t htx htv i; exact ⟨htx i, htv i⟩
  have hvel_int (hx_c : ∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0))
      (hv_c : ∀ i, ContinuousOn (fun t ↦ v t i) (Ici 0)) (b : ℝ) (_ : 0 ≤ b) (i : Fin N) :
      IntegrableOn (fun s ↦ secondOrderVelRHS phi M s (x s) (v s) i) (Icc 0 b) := by
    unfold secondOrderVelRHS
    refine integrableOn_const_smul _ (integrableOn_sum (Finset.univ : Finset (Fin N)) fun j _ ↦ ?_)
    have hxi := (hx_c i).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)
    have hxj := (hx_c j).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)
    have hvi := (hv_c i).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)
    have hvj := (hv_c j).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)
    have hphi_c : ContinuousOn (fun s ↦ phi ‖x s i - x s j‖ • (v s j - v s i)) (Icc 0 b) :=
      (hphi.comp (hxi.sub hxj).norm fun _ _ ↦ norm_nonneg _).smul (hvj.sub hvi)
    simpa [mul_smul] using
      integrableOn_smul_continuousOn (integrableOn_of_isBoundedWeights hM i j le_rfl) hphi_c
  rw [split_sol]
  constructor
  · rintro ⟨hx_sol, hv_sol⟩
    have hv_cont : ∀ i, ContinuousOn (fun t ↦ v t i) (Ici 0) :=
      fun i ↦ continuousOn_Ici_of_ac_intervals fun a b ha hab ↦ hv_sol.1 a b ha hab i
    have hx_iff := (caratheodory_on_Ici_iff_integral (x := x) (g := v) fun _ b _ i ↦
      ((hv_cont i).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)).integrableOn_Icc).mp hx_sol
    have hv_iff := (caratheodory_on_Ici_iff_integral (x := v)
      (g := fun s ↦ secondOrderVelRHS phi M s (x s) (v s)) (hvel_int hx_iff.1)).mp hv_sol
    exact ⟨fun i ↦ ⟨hx_iff.1 i, hv_iff.1 i⟩, fun t ht i ↦ ⟨hx_iff.2 t ht i, hv_iff.2 t ht i⟩⟩
  · rintro ⟨hcont, heq⟩
    have hx_cont : ∀ i, ContinuousOn (fun t ↦ x t i) (Ici 0) := fun i ↦ (hcont i).1
    have hv_cont : ∀ i, ContinuousOn (fun t ↦ v t i) (Ici 0) := fun i ↦ (hcont i).2
    exact ⟨(caratheodory_on_Ici_iff_integral (x := x) (g := v) fun _ b _ i ↦
      ((hv_cont i).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0)).integrableOn_Icc).mpr
      ⟨hx_cont, fun t ht i ↦ (heq t ht i).1⟩,
      (caratheodory_on_Ici_iff_integral (x := v)
        (g := fun s ↦ secondOrderVelRHS phi M s (x s) (v s)) (hvel_int hx_cont)).mpr
        ⟨hv_cont, fun t ht i ↦ (heq t ht i).2⟩⟩

/-- Position diameter $D_X(t) := \max_{i, j} |x_i - x_j|$. -/
noncomputable abbrev posDiam {N d : ℕ} (x : Fin N → Euc d) : ℝ := stateDiam x

/-- Definitional unfolding of `posDiam`. -/
theorem posDiam_def {N d : ℕ} (x : Fin N → Euc d) : posDiam x = stateDiam x := rfl

/-- Velocity diameter $D_V(t) := \max_{i, j} |v_i - v_j|$. -/
noncomputable abbrev velDiam {N d : ℕ} (v : Fin N → Euc d) : ℝ := stateDiam v

/-- Definitional unfolding of `velDiam`. -/
theorem velDiam_def {N d : ℕ} (v : Fin N → Euc d) : velDiam v = stateDiam v := rfl

/-- Convex velocity support hull $\mathrm{supp}_V(v) := \mathrm{conv}(\{v_i\})$. -/
abbrev velSupportHull {N d : ℕ} (v : Fin N → Euc d) : Set (Euc d) := supportHull v

/-- Definitional unfolding of `velSupportHull`. -/
theorem velSupportHull_def {N d : ℕ} (v : Fin N → Euc d) :
    velSupportHull v = supportHull v := rfl

/-- Alignment property: all agent velocities converge to a common limit $v^* \in \mathbb{R}^d$ as
$t \to +\infty$. -/
def Aligns {N d : ℕ} (v : ℝ → Fin N → Euc d) : Prop :=
  ∃ vStar : Euc d, ∀ i : Fin N, Tendsto (fun t ↦ v t i) atTop (𝓝 vStar)

/-- Definitional unfolding of `Aligns`. -/
theorem aligns_def {N d : ℕ} (v : ℝ → Fin N → Euc d) :
    Aligns v = (∃ vStar : Euc d, ∀ i : Fin N, Tendsto (fun t ↦ v t i) atTop (𝓝 vStar)) := rfl

/-- Alignment implies that the velocity diameter `velDiam (v t)` converges to $0$. -/
theorem Aligns.tendsto_velDiam_zero {N d : ℕ} {v : ℝ → Fin N → Euc d} (h : Aligns v) :
    Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) := by
  obtain ⟨vStar, hv⟩ := h
  have hpi : Tendsto v atTop (𝓝 (fun _ : Fin N ↦ vStar)) := tendsto_pi_nhds.mpr hv
  have hzero : stateDiam (fun _ : Fin N ↦ vStar) = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [stateDiam_def]
      exact dite_eq_right_of_eq_false (eq_false (by rintro ⟨i⟩; exact i.elim0))
    · exact le_antisymm ((stateDiam_le_iff hN _ 0).mpr fun _ _ ↦ by simp) (stateDiam_nonneg _)
  have htend := continuous_stateDiam.continuousAt.tendsto.comp hpi
  change Tendsto (fun t ↦ stateDiam (v t)) atTop (𝓝 0)
  rwa [hzero] at htend

/-- Flocking property: velocity alignment together with uniform boundedness of pairwise agent
distances over $t \ge 0$. -/
def Flocks {N d : ℕ} (x v : ℝ → Fin N → Euc d) : Prop :=
  Aligns v ∧ ∃ K > 0, ∀ t ≥ 0, ∀ i j : Fin N, ‖x t i - x t j‖ < K

/-- Definitional unfolding of `Flocks`. -/
theorem flocks_def {N d : ℕ} (x v : ℝ → Fin N → Euc d) :
    Flocks x v = (Aligns v ∧ ∃ K > 0, ∀ t ≥ 0, ∀ i j : Fin N, ‖x t i - x t j‖ < K) := rfl

/-- Characterization of `Flocks` via uniform boundedness of `posDiam (x t)` on $[0, +\infty)$. -/
theorem flocks_iff_posDiam_bdd {N d : ℕ} (x v : ℝ → Fin N → Euc d) :
    Flocks x v ↔ Aligns v ∧ ∃ B, ∀ t ≥ 0, posDiam (x t) ≤ B := by
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨K, hKpos, hK⟩
    refine ⟨K, fun t ht ↦ ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [posDiam_def, stateDiam_def]; split_ifs with hn
      · obtain ⟨i⟩ := hn; exact i.elim0
      · exact hKpos.le
    · exact (stateDiam_le_iff hN (x t) K).mpr fun i j ↦ (hK t ht i j).le
  · rintro ⟨B, hB⟩
    refine ⟨max B 0 + 1, by positivity, fun t ht i j ↦ ?_⟩
    calc ‖x t i - x t j‖ ≤ posDiam (x t) := norm_sub_le_stateDiam (x t) i j
      _ ≤ B := hB t ht
      _ < max B 0 + 1 := by linarith [le_max_left B 0]

end Papers.arxiv_2510_11334
