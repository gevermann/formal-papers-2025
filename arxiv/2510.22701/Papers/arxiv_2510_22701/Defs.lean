module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Mean Field Stable Matchings

Core mathematical carriers, predicates, and random-process constructions for bipartite stable
matchings on the complete bipartite graph $K_{n,n}$ with i.i.d.\ continuous non-negative edge costs
of pseudo-dimension $d > 0$ (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.bipartiteGraph`,
  `Papers.arxiv_2510_22701.IsBipartiteMatching`,
  `Papers.arxiv_2510_22701.leftPartner`, `Papers.arxiv_2510_22701.rightPartner`,
  `Papers.arxiv_2510_22701.leftMatchingCost`, `Papers.arxiv_2510_22701.rightMatchingCost`,
  `Papers.arxiv_2510_22701.IsUnstablePair`, `Papers.arxiv_2510_22701.IsStableMatching`:
  matchings, partner maps, extended matching costs in `EReal`, unstable pairs, and stability on
  $K_{n,n}$.
* `Papers.arxiv_2510_22701.greedyEdgeList`, `Papers.arxiv_2510_22701.greedyMatchingSet`,
  `Papers.arxiv_2510_22701.matchingCost`, `Papers.arxiv_2510_22701.sortedMatchedCost`,
  `Papers.arxiv_2510_22701.totalMatchingCost`: deterministic greedy stable matching algorithm,
  vertex matching cost $c(v)$, $k$-th cheapest matched edge cost, and total matching cost $C_{n,n}$.
* `Papers.arxiv_2510_22701.typicalLimitMeasure`, `Papers.arxiv_2510_22701.HasTypicalLimitLaw`,
  `Papers.arxiv_2510_22701.IsNonnegProbDensity`, `Papers.arxiv_2510_22701.costMeasure`,
  `Papers.arxiv_2510_22701.bipartiteCostMeasure`, `Papers.arxiv_2510_22701.HasPseudoDim`,
  `Papers.arxiv_2510_22701.HasScaledPseudoDim`, `Papers.arxiv_2510_22701.HasCdfRate`,
  `Papers.arxiv_2510_22701.HasScaledCdfRate`: edge-cost probability laws, limiting typical cost
  distribution $W$, and pseudo-dimension regularity hypotheses.
* `Papers.arxiv_2510_22701.expIncrementMeasure`, `Papers.arxiv_2510_22701.expResampleMeasure`,
  `Papers.arxiv_2510_22701.expFiltration`, `Papers.arxiv_2510_22701.expStep`,
  `Papers.arxiv_2510_22701.expStepCopy`, `Papers.arxiv_2510_22701.expMatchedCost`,
  `Papers.arxiv_2510_22701.weibullMatchedCost`,
  `Papers.arxiv_2510_22701.expMatchedCostResampled`,
  `Papers.arxiv_2510_22701.weibullMatchedCostResampled`,
  `Papers.arxiv_2510_22701.cheapCost`, `Papers.arxiv_2510_22701.bulkCost`,
  `Papers.arxiv_2510_22701.expensiveCost`, `Papers.arxiv_2510_22701.bulkCostResampled`,
  `Papers.arxiv_2510_22701.martingaleDiff`, `Papers.arxiv_2510_22701.xiSum`,
  `Papers.arxiv_2510_22701.varianceProxy`, `Papers.arxiv_2510_22701.concRadius`,
  `Papers.arxiv_2510_22701.concEvent`, `Papers.arxiv_2510_22701.incompleteBeta`,
  `Papers.arxiv_2510_22701.gammaConst`: exponential greedy recursion, martingale difference
  approximation, incomplete beta integral $I_a(t)$, and limiting variance constant $\gamma(d)$.
* `Papers.arxiv_2510_22701.uniformIooMeasure`,
  `Papers.arxiv_2510_22701.quantileCouplingMeasure`,
  `Papers.arxiv_2510_22701.weibullCoupledWeights`,
  `Papers.arxiv_2510_22701.densityCoupledWeights`,
  `Papers.arxiv_2510_22701.weibullCoupledSortedCost`,
  `Papers.arxiv_2510_22701.densityCoupledSortedCost`,
  `Papers.arxiv_2510_22701.weibullCoupledTotalCost`,
  `Papers.arxiv_2510_22701.densityCoupledTotalCost`: quantile coupling between Weibull$(d)$ and
  general edge-cost density $\rho$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 1: bipartite matchings, stability, greedy algorithm,
  `\label{Wlim}` (`HasTypicalLimitLaw`), `\label{pd}` (`HasPseudoDim`), `\label{rspeed}`
  (`HasCdfRate`), `\label{gam}` (`gammaConst`), `\label{pd1}` (`HasScaledPseudoDim`),
  `\label{YY}` (`weibullMatchedCost`), `\label{recY}` and `\label{Yk}` (`expMatchedCost`).
* Section 3: `\label{Dlam}` (`lambdaCutoff`), `\label{Dal}` (`bulkCutoff`),
  `\label{split}` (`cheapCost`, `bulkCost`, `expensiveCost`), `\label{YYk}`
  (`expMatchedCostResampled`), `\label{DW}` (`bulkCostResampled`), `\label{mg}` (`martingaleDiff`),
  `\label{DXi}` (`xiSum`), `\label{vnk}` (`varianceProxy`), `\label{dni}` (`concRadius`),
  `\label{Ak}` (`concEvent`), `\label{ibf}` (`incompleteBeta`).
* Section 6: `\label{qt}` (`quantileCouplingMeasure`, `weibullCoupledWeights`,
  `densityCoupledWeights`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701

/-! ### Section 1: Complete Bipartite Graph, Stable Matchings, and Greedy Algorithm -/

/-- The complete bipartite graph $K_{n,n}$ on vertex parts `Fin n` and `Fin n`, realized as
`completeBipartiteGraph (Fin n) (Fin n)`. -/
abbrev bipartiteGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  completeBipartiteGraph (Fin n) (Fin n)

/-- A subset $M \subseteq V_n \times V_n'$ is a bipartite matching on $K_{n,n}$ if no two distinct
edges in $M$ share a left vertex or a right vertex. -/
def IsBipartiteMatching {n : ℕ} (M : Set (Fin n × Fin n)) : Prop :=
  (∀ ⦃u v₁ v₂⦄, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
    (∀ ⦃u₁ u₂ v⦄, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂)

theorem isBipartiteMatching_def {n : ℕ} (M : Set (Fin n × Fin n)) :
    IsBipartiteMatching M =
      ((∀ ⦃u v₁ v₂⦄, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
        (∀ ⦃u₁ u₂ v⦄, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂)) := by rfl

@[simp]
theorem isBipartiteMatching_iff {n : ℕ} {M : Set (Fin n × Fin n)} :
    IsBipartiteMatching M ↔
      (∀ ⦃u v₁ v₂⦄, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
        (∀ ⦃u₁ u₂ v⦄, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂) := by rfl

/-- Partner $M(v) \in V_n'$ of a left vertex $v \in V_n$ under $M \subseteq V_n \times V_n'$,
returning `none` when $v$ has no incident edge in $M$ (and the least index partner if multiple
incident edges exist). -/
noncomputable def leftPartner {n : ℕ} (M : Set (Fin n × Fin n)) (v : Fin n) : Option (Fin n) := by
  classical
  exact ((Finset.univ.filter fun v' : Fin n ↦ (v, v') ∈ M).sort (· ≤ ·)).head?

/-- Partner of a right vertex $v' \in V_n'$ under a subset $M \subseteq V_n \times V_n'$, returning
`none` when $v'$ has no incident edge in $M$. -/
noncomputable def rightPartner {n : ℕ} (M : Set (Fin n × Fin n)) (v' : Fin n) : Option (Fin n) := by
  classical
  exact ((Finset.univ.filter fun v : Fin n ↦ (v, v') ∈ M).sort (· ≤ ·)).head?

@[simp]
theorem leftPartner_eq_none_iff {n : ℕ} {M : Set (Fin n × Fin n)} {v : Fin n} :
    leftPartner M v = none ↔ ∀ v', (v, v') ∉ M := by
  classical
  simp [leftPartner, List.head?_eq_none_iff, List.eq_nil_iff_forall_not_mem]

@[simp]
theorem rightPartner_eq_none_iff {n : ℕ} {M : Set (Fin n × Fin n)} {v' : Fin n} :
    rightPartner M v' = none ↔ ∀ v, (v, v') ∉ M := by
  classical
  simp [rightPartner, List.head?_eq_none_iff, List.eq_nil_iff_forall_not_mem]

theorem leftPartner_mem_of_some {n : ℕ} {M : Set (Fin n × Fin n)} {v v' : Fin n}
    (h : leftPartner M v = some v') : (v, v') ∈ M := by
  classical
  unfold leftPartner at h
  have hmem := List.mem_of_head? h
  exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hmem)).2

theorem rightPartner_mem_of_some {n : ℕ} {M : Set (Fin n × Fin n)} {v v' : Fin n}
    (h : rightPartner M v' = some v) : (v, v') ∈ M := by
  classical
  unfold rightPartner at h
  have hmem := List.mem_of_head? h
  exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hmem)).2

theorem IsBipartiteMatching.leftPartner_eq_some_iff {n : ℕ} {M : Set (Fin n × Fin n)}
    (hM : IsBipartiteMatching M) {v v' : Fin n} :
    leftPartner M v = some v' ↔ (v, v') ∈ M := by
  refine ⟨leftPartner_mem_of_some, fun hvv' ↦ ?_⟩
  cases hopt : leftPartner M v with
  | none => exact False.elim ((leftPartner_eq_none_iff.mp hopt) v' hvv')
  | some w => exact congrArg some (hM.1 (leftPartner_mem_of_some hopt) hvv')

theorem IsBipartiteMatching.rightPartner_eq_some_iff {n : ℕ} {M : Set (Fin n × Fin n)}
    (hM : IsBipartiteMatching M) {v v' : Fin n} :
    rightPartner M v' = some v ↔ (v, v') ∈ M := by
  refine ⟨rightPartner_mem_of_some, fun hvv' ↦ ?_⟩
  cases hopt : rightPartner M v' with
  | none => exact False.elim ((rightPartner_eq_none_iff.mp hopt) v hvv')
  | some u => exact congrArg some (hM.2 (rightPartner_mem_of_some hopt) hvv')

/-- Extended matching cost $c(v) \in \mathbb{R} \cup \{\pm\infty\}$ of a left vertex $v \in V_n$
under matching $M$ and edge weights $\omega$: equal to $\omega(v, M(v))$ if $v$ is matched and
$\infty$ (`⊤`) if $v$ is unmatched. -/
noncomputable def leftMatchingCost {n : ℕ} (M : Set (Fin n × Fin n)) (ω : Fin n × Fin n → ℝ)
    (v : Fin n) : EReal :=
  match leftPartner M v with
  | some v' => (ω (v, v') : EReal)
  | none => ⊤

/-- Extended matching cost $c(v') \in \mathbb{R} \cup \{\pm\infty\}$ of a right vertex
$v' \in V_n'$ under matching $M$ and edge weights $\omega$: equal to $\omega(M^{-1}(v'), v')$ if
$v'$ is matched and $\infty$ (`⊤`) if $v'$ is unmatched. -/
noncomputable def rightMatchingCost {n : ℕ} (M : Set (Fin n × Fin n)) (ω : Fin n × Fin n → ℝ)
    (v' : Fin n) : EReal :=
  match rightPartner M v' with
  | some v => (ω (v, v') : EReal)
  | none => ⊤

theorem leftMatchingCost_def {n : ℕ} (M : Set (Fin n × Fin n)) (ω : Fin n × Fin n → ℝ)
    (v : Fin n) :
    leftMatchingCost M ω v =
      match leftPartner M v with
      | some v' => (ω (v, v') : EReal)
      | none => ⊤ := by rfl

theorem rightMatchingCost_def {n : ℕ} (M : Set (Fin n × Fin n)) (ω : Fin n × Fin n → ℝ)
    (v' : Fin n) :
    rightMatchingCost M ω v' =
      match rightPartner M v' with
      | some v => (ω (v, v') : EReal)
      | none => ⊤ := by rfl

/-- An edge $e = (v, v') \in E_n$ is an unstable (blocking) pair for matching $M$ under edge costs
$\omega$ if $e \notin M$ and $\omega(v, v') < \min\{c(v), c(v')\}$. -/
def IsUnstablePair {n : ℕ} (M : Set (Fin n × Fin n)) (ω : Fin n × Fin n → ℝ)
    (e : Fin n × Fin n) : Prop :=
  e ∉ M ∧ (ω e : EReal) < min (leftMatchingCost M ω e.1) (rightMatchingCost M ω e.2)

@[simp]
theorem isUnstablePair_iff {n : ℕ} {M : Set (Fin n × Fin n)} {ω : Fin n × Fin n → ℝ}
    {e : Fin n × Fin n} :
    IsUnstablePair M ω e ↔
      e ∉ M ∧ (ω e : EReal) < min (leftMatchingCost M ω e.1) (rightMatchingCost M ω e.2) := by
  rfl

/-- A subset $M \subseteq E_n$ is a stable matching of $(K_{n,n}, \omega)$ if $M$ is a bipartite
matching and admits no unstable pair. -/
def IsStableMatching {n : ℕ} (M : Set (Fin n × Fin n)) (ω : Fin n × Fin n → ℝ) : Prop :=
  IsBipartiteMatching M ∧ ∀ e : Fin n × Fin n, ¬ IsUnstablePair M ω e

@[simp]
theorem isStableMatching_iff {n : ℕ} {M : Set (Fin n × Fin n)} {ω : Fin n × Fin n → ℝ} :
    IsStableMatching M ω ↔ IsBipartiteMatching M ∧ ∀ e : Fin n × Fin n, ¬ IsUnstablePair M ω e := by
  rfl

/-- Deterministic edge comparison with lexicographic tie-breaking via `finProdFinEquiv`, making the
greedy algorithm a total, measurable function on all $\omega : \mathrm{Fin}\,n \times
\mathrm{Fin}\,n \to \mathbb{R}$ while agreeing with the unique minimum on injective weights. -/
noncomputable def greedyBetter {n : ℕ} (ω : Fin n × Fin n → ℝ) (e₁ e₂ : Fin n × Fin n) : Bool := by
  classical
  exact decide (ω e₁ < ω e₂ ∨ (ω e₁ = ω e₂ ∧ finProdFinEquiv e₁ ≤ finProdFinEquiv e₂))

@[simp]
theorem greedyBetter_eq_true_iff {n : ℕ} {ω : Fin n × Fin n → ℝ} {e₁ e₂ : Fin n × Fin n} :
    greedyBetter ω e₁ e₂ = true ↔
      ω e₁ < ω e₂ ∨ (ω e₁ = ω e₂ ∧ finProdFinEquiv e₁ ≤ finProdFinEquiv e₂) := by
  classical
  simp [greedyBetter]

/-- Selects the minimum-cost edge in a list under `greedyBetter`, returning `none` on `[]`. -/
noncomputable def pickMinEdge {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    List (Fin n × Fin n) → Option (Fin n × Fin n)
  | [] => none
  | e :: es =>
    match pickMinEdge ω es with
    | none => some e
    | some b => if greedyBetter ω e b then some e else some b

@[simp]
theorem pickMinEdge_nil {n : ℕ} (ω : Fin n × Fin n → ℝ) : pickMinEdge ω [] = none := by rfl

@[simp]
theorem pickMinEdge_cons {n : ℕ} (ω : Fin n × Fin n → ℝ) (e : Fin n × Fin n)
    (es : List (Fin n × Fin n)) :
    pickMinEdge ω (e :: es) =
      match pickMinEdge ω es with
      | none => some e
      | some b => if greedyBetter ω e b then some e else some b := by rfl

/-- Canonical enumeration of all $n^2$ edges of $K_{n,n}$ via `finProdFinEquiv.symm`. -/
def allBipartiteEdges (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange (n * n)).map finProdFinEquiv.symm

theorem allBipartiteEdges_def (n : ℕ) :
    allBipartiteEdges n = (List.finRange (n * n)).map finProdFinEquiv.symm := by rfl

/-- Residual unmatched edges after `acc` has been selected. -/
def residualEdges {n : ℕ} (acc : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  (allBipartiteEdges n).filter fun e ↦
    decide (e.1 ∉ acc.map Prod.fst ∧ e.2 ∉ acc.map Prod.snd)

theorem residualEdges_def {n : ℕ} (acc : List (Fin n × Fin n)) :
    residualEdges acc =
      (allBipartiteEdges n).filter fun e ↦
        decide (e.1 ∉ acc.map Prod.fst ∧ e.2 ∉ acc.map Prod.snd) := by rfl

/-- Recursive greedy accumulator performing `k` greedy selection steps starting from `acc`. -/
noncomputable def greedySteps {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    ℕ → List (Fin n × Fin n) → List (Fin n × Fin n)
  | 0, acc => acc.reverse
  | k + 1, acc =>
    match pickMinEdge ω (residualEdges acc) with
    | none => acc.reverse
    | some e => greedySteps ω k (e :: acc)

@[simp]
theorem greedySteps_zero {n : ℕ} (ω : Fin n × Fin n → ℝ) (acc : List (Fin n × Fin n)) :
    greedySteps ω 0 acc = acc.reverse := by rfl

@[simp]
theorem greedySteps_succ {n : ℕ} (ω : Fin n × Fin n → ℝ) (k : ℕ) (acc : List (Fin n × Fin n)) :
    greedySteps ω (k + 1) acc =
      match pickMinEdge ω (residualEdges acc) with
      | none => acc.reverse
      | some e => greedySteps ω k (e :: acc) := by rfl

/-- Ordered list of $n$ edges chosen sequentially by the greedy algorithm on $(K_{n,n}, \omega)$,
selecting at each step the cheapest edge with both endpoints still unmatched (breaking ties by
`finProdFinEquiv`). -/
noncomputable def greedyEdgeList {n : ℕ} (ω : Fin n × Fin n → ℝ) : List (Fin n × Fin n) :=
  greedySteps ω n []

theorem greedyEdgeList_def {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    greedyEdgeList ω = greedySteps ω n [] := by rfl

/-- The set of edges selected by the greedy algorithm on $(K_{n,n}, \omega)$. -/
def greedyMatchingSet {n : ℕ} (ω : Fin n × Fin n → ℝ) : Set (Fin n × Fin n) :=
  {e | e ∈ greedyEdgeList ω}

@[simp]
theorem mem_greedyMatchingSet_iff {n : ℕ} {ω : Fin n × Fin n → ℝ} {e : Fin n × Fin n} :
    e ∈ greedyMatchingSet ω ↔ e ∈ greedyEdgeList ω := by rfl

/-- Real matching cost $c(v)$ of left vertex $v \in V_n$ in the greedy stable matching of
$(K_{n,n}, \omega)$. -/
noncomputable def matchingCost {n : ℕ} (ω : Fin n × Fin n → ℝ) (v : Fin n) : ℝ :=
  match (greedyEdgeList ω).find? (fun e ↦ e.1 == v) with
  | some e => ω e
  | none => 0

theorem matchingCost_def {n : ℕ} (ω : Fin n × Fin n → ℝ) (v : Fin n) :
    matchingCost ω v =
      match (greedyEdgeList ω).find? (fun e ↦ e.1 == v) with
      | some e => ω e
      | none => 0 := by rfl

/-- Cost of the $k$-th cheapest matched edge ($1 \le k \le n$, returning `0` outside `[1, n]`) in
the greedy stable matching of $(K_{n,n}, \omega)$. Because the greedy algorithm selects edges from
nested residual subgraphs, `greedyEdgeList ω` is already ordered in non-decreasing edge cost. -/
noncomputable def sortedMatchedCost {n : ℕ} (ω : Fin n × Fin n → ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then
    match (greedyEdgeList ω)[k - 1]? with
    | some e => ω e
    | none => 0
  else 0

theorem sortedMatchedCost_def {n : ℕ} (ω : Fin n × Fin n → ℝ) (k : ℕ) :
    sortedMatchedCost ω k =
      if 1 ≤ k ∧ k ≤ n then
        match (greedyEdgeList ω)[k - 1]? with
        | some e => ω e
        | none => 0
      else 0 := by rfl

@[simp]
theorem sortedMatchedCost_zero {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    sortedMatchedCost ω 0 = 0 := by
  simp [sortedMatchedCost]

theorem sortedMatchedCost_of_gt {n k : ℕ} (ω : Fin n × Fin n → ℝ) (hk : n < k) :
    sortedMatchedCost ω k = 0 := by
  have hnot : ¬ (1 ≤ k ∧ k ≤ n) := by omega
  simp [sortedMatchedCost, hnot]

/-- Total cost $C_{n,n}(\omega) = \sum_{k=1}^n Y_k(\omega)$ of the greedy stable matching on
$(K_{n,n}, \omega)$. -/
noncomputable def totalMatchingCost {n : ℕ} (ω : Fin n × Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, sortedMatchedCost ω k

theorem totalMatchingCost_def {n : ℕ} (ω : Fin n × Fin n → ℝ) :
    totalMatchingCost ω = ∑ k ∈ Finset.Icc 1 n, sortedMatchedCost ω k := by rfl

@[simp]
theorem totalMatchingCost_zero (ω : Fin 0 × Fin 0 → ℝ) :
    totalMatchingCost ω = 0 := by
  simp [totalMatchingCost]

/-! ### Section 1: Canonical Edge-Cost Measures, Limiting Law $W$, and Pseudo-Dimension -/

/-- Canonical probability measure on $\mathbb{R}$ for the limiting rescaled typical matching cost
$W$ in equation (1.1), with tail $\mathbb{P}(W \ge x) = (1 + x)^{-1}$ for $x \ge 0$ and density
$(1 + x)^{-2}\,\mathbf{1}_{[0, \infty)}(x)$. -/
noncomputable def typicalLimitMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ if 0 ≤ x then ENNReal.ofReal ((1 + x) ^ (-2 : ℝ)) else 0

theorem typicalLimitMeasure_def :
    typicalLimitMeasure =
      volume.withDensity fun x ↦ if 0 ≤ x then ENNReal.ofReal ((1 + x) ^ (-2 : ℝ)) else 0 := by
  rfl

/-- Condition (1.1): $W$ is an a.e.\ non-negative real random variable under $P'$
with survival function $P'(W \ge x) = (1 + x)^{-1}$ for every $x \ge 0$. -/
def HasTypicalLimitLaw {Ω' : Type*} [MeasurableSpace Ω'] (W : Ω' → ℝ) (P' : Measure Ω') : Prop :=
  AEMeasurable W P' ∧ (∀ᵐ ω' ∂P', 0 ≤ W ω') ∧
    ∀ x : ℝ, 0 ≤ x → P'.real {ω' | x ≤ W ω'} = 1 / (1 + x)

@[simp]
theorem hasTypicalLimitLaw_iff {Ω' : Type*} [MeasurableSpace Ω'] {W : Ω' → ℝ}
    {P' : Measure Ω'} :
    HasTypicalLimitLaw W P' ↔
      AEMeasurable W P' ∧ (∀ᵐ ω' ∂P', 0 ≤ W ω') ∧
        ∀ x : ℝ, 0 ≤ x → P'.real {ω' | x ≤ W ω'} = 1 / (1 + x) := by rfl

/-- Standing edge-cost density assumption: $\rho : \mathbb{R} \to \mathbb{R}$ is a measurable
non-negative probability density supported on $[0, \infty)$. -/
def IsNonnegProbDensity (ρ : ℝ → ℝ) : Prop :=
  Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x < 0, ρ x = 0) ∧ Integrable ρ volume ∧ ∫ x, ρ x = 1

@[simp]
theorem isNonnegProbDensity_iff {ρ : ℝ → ℝ} :
    IsNonnegProbDensity ρ ↔
      Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x < 0, ρ x = 0) ∧ Integrable ρ volume ∧ ∫ x, ρ x = 1 := by
  rfl

/-- Edge-cost probability measure $\mu_\rho$ on $\mathbb{R}$ with Lebesgue density $\rho$. -/
noncomputable def costMeasure (ρ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)

theorem costMeasure_def (ρ : ℝ → ℝ) :
    costMeasure ρ = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by rfl

/-- Product i.i.d.\ edge-cost measure on $K_{n,n}$ with common edge marginal $\mu$. -/
noncomputable def bipartiteCostMeasure (μ : Measure ℝ) (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ ↦ μ

theorem bipartiteCostMeasure_def (μ : Measure ℝ) (n : ℕ) :
    bipartiteCostMeasure μ n = Measure.pi fun _ ↦ μ := by rfl

/-- Pseudo-dimension condition (1.2): $d > 0$ and
$\lim_{x \to 0^+} \rho(x) / (d x^{d-1}) = 1$. -/
def HasPseudoDim (ρ : ℝ → ℝ) (d : ℝ) : Prop :=
  0 < d ∧ Tendsto (fun x ↦ ρ x / (d * x ^ (d - 1))) (𝓝[>] 0) (𝓝 1)

@[simp]
theorem hasPseudoDim_iff {ρ : ℝ → ℝ} {d : ℝ} :
    HasPseudoDim ρ d ↔ 0 < d ∧ Tendsto (fun x ↦ ρ x / (d * x ^ (d - 1))) (𝓝[>] 0) (𝓝 1) := by
  rfl

/-- Scaled pseudo-dimension condition: $d > 0$, $a > 0$, and
$\lim_{x \to 0^+} \rho(x) / (d x^{d-1}) = a$. -/
def HasScaledPseudoDim (ρ : ℝ → ℝ) (d a : ℝ) : Prop :=
  0 < d ∧ 0 < a ∧ Tendsto (fun x ↦ ρ x / (d * x ^ (d - 1))) (𝓝[>] 0) (𝓝 a)

@[simp]
theorem hasScaledPseudoDim_iff {ρ : ℝ → ℝ} {d a : ℝ} :
    HasScaledPseudoDim ρ d a ↔
      0 < d ∧ 0 < a ∧ Tendsto (fun x ↦ ρ x / (d * x ^ (d - 1))) (𝓝[>] 0) (𝓝 a) := by rfl

/-- Near-zero cumulative distribution rate condition:
$\int_0^z \rho(x)\,\mathrm{d}x = z^d + O(z^{d+\zeta})$ as $z \to 0^+$. -/
def HasCdfRate (ρ : ℝ → ℝ) (d ζ : ℝ) : Prop :=
  (fun z ↦ (∫ x in (0 : ℝ)..z, ρ x) - z ^ d) =O[𝓝[>] 0] (fun z ↦ z ^ (d + ζ))

@[simp]
theorem hasCdfRate_iff {ρ : ℝ → ℝ} {d ζ : ℝ} :
    HasCdfRate ρ d ζ ↔
      (fun z ↦ (∫ x in (0 : ℝ)..z, ρ x) - z ^ d) =O[𝓝[>] 0] (fun z ↦ z ^ (d + ζ)) := by rfl

/-- Scaled near-zero cumulative distribution rate condition from Subsection 1.2:
$\int_0^z \rho(x)\,\mathrm{d}x = a z^d + O(z^{d+\zeta})$ as $z \to 0^+$. -/
def HasScaledCdfRate (ρ : ℝ → ℝ) (d a ζ : ℝ) : Prop :=
  (fun z ↦ (∫ x in (0 : ℝ)..z, ρ x) - a * z ^ d) =O[𝓝[>] 0] (fun z ↦ z ^ (d + ζ))

@[simp]
theorem hasScaledCdfRate_iff {ρ : ℝ → ℝ} {d a ζ : ℝ} :
    HasScaledCdfRate ρ d a ζ ↔
      (fun z ↦ (∫ x in (0 : ℝ)..z, ρ x) - a * z ^ d) =O[𝓝[>] 0] (fun z ↦ z ^ (d + ζ)) := by
  rfl

/-! ### Section 3: Exponential Greedy Recursion, Resampling, and Martingale Differences -/

/-- Sample space `Fin n → ℝ` for the $n$ independent exponential greedy increments
$(X_1, \dots, X_n)$ where $X_k \sim \mathrm{Exp}((n - k + 1)^2)$. -/
abbrev ExpSample (n : ℕ) : Type := Fin n → ℝ

/-- Coupled sample space `(Fin n → ℝ) × (Fin n → ℝ)` carrying $(X_1, \dots, X_n)$ and its
independent copy $(X_1', \dots, X_n')$. -/
abbrev ExpResampleSample (n : ℕ) : Type := ExpSample n × ExpSample n

/-- Product measure on `ExpSample n` under which coordinate `i : Fin n` (representing $X_{i+1}$)
has law `expMeasure ((n - i.1 : ℝ) ^ 2)`. -/
noncomputable def expIncrementMeasure (n : ℕ) : Measure (ExpSample n) :=
  Measure.pi fun i : Fin n ↦ expMeasure (((n - i.1 : ℝ)) ^ 2)

theorem expIncrementMeasure_def (n : ℕ) :
    expIncrementMeasure n = Measure.pi fun i : Fin n ↦ expMeasure (((n - i.1 : ℝ)) ^ 2) := by
  rfl

scoped instance instIsProbabilityMeasureExpIncrement (n : ℕ) :
    IsProbabilityMeasure (expIncrementMeasure n) := by
  rw [expIncrementMeasure_def]
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (((n - i.1 : ℝ)) ^ 2)) := fun i ↦ by
    have hpos : (0 : ℝ) < ((n - i.1 : ℝ)) ^ 2 := by
      have hi : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      positivity
    exact isProbabilityMeasure_expMeasure hpos
  infer_instance

/-- Coupled product probability measure on `ExpResampleSample n` for $(X_1, \dots, X_n)$ and its
independent copy $(X_1', \dots, X_n')$. -/
noncomputable def expResampleMeasure (n : ℕ) : Measure (ExpResampleSample n) :=
  (expIncrementMeasure n).prod (expIncrementMeasure n)

theorem expResampleMeasure_def (n : ℕ) :
    expResampleMeasure n = (expIncrementMeasure n).prod (expIncrementMeasure n) := by rfl

scoped instance instIsProbabilityMeasureExpResample (n : ℕ) :
    IsProbabilityMeasure (expResampleMeasure n) := by
  rw [expResampleMeasure_def]
  infer_instance

/-- Prefix projection retaining $(X_1, \dots, X_k)$ on the first coordinate and zeroing all other
coordinates, generating the $\sigma$-algebra $\mathcal{F}_k = \sigma(X_1, \dots, X_k)$ with
$\mathcal{F}_0 = \{\emptyset, \Omega\}$. -/
def expPrefix {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) : ExpSample n :=
  fun i ↦ if i.1 < k then ω.1 i else 0

theorem expPrefix_def {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) :
    expPrefix k ω = fun i ↦ if i.1 < k then ω.1 i else 0 := by rfl

@[simp]
theorem expPrefix_zero {n : ℕ} (ω : ExpResampleSample n) :
    expPrefix 0 ω = 0 := by
  ext i; simp [expPrefix]

/-- Filtration $(\mathcal{F}_k)_{k \in \mathbb{N}}$ generated by $(X_1, \dots, X_k)$ on
`ExpResampleSample n`, with $\mathcal{F}_0 = \bot$. -/
def expFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ExpResampleSample n)) where
  seq k := MeasurableSpace.comap (expPrefix k) inferInstance
  mono' j k hjk := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    let trunc : ExpSample n → ExpSample n := fun x i ↦ if i.1 < j then x i else 0
    have htrunc : Measurable trunc := Measurable.of_eval fun i : Fin n ↦ by
      by_cases hi : i.1 < j
      · simpa [trunc, hi] using measurable_pi_apply i
      · simp [trunc, hi]
    refine ⟨trunc ⁻¹' t, ht.preimage htrunc, ?_⟩
    ext ω
    simp only [mem_preimage]
    have heq : trunc (expPrefix k ω) = expPrefix j ω := by
      ext i
      by_cases hi : i.1 < j
      · have hik : i.1 < k := lt_of_lt_of_le hi hjk
        simp [trunc, expPrefix, hi, hik]
      · simp [trunc, expPrefix, hi]
    rw [heq]
  le' k := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    have hmeas : Measurable (expPrefix k : ExpResampleSample n → ExpSample n) :=
      Measurable.of_eval fun i : Fin n ↦ by
        by_cases hi : i.1 < k
        · have hfn : (fun ω : ExpResampleSample n ↦ expPrefix k ω i) =
              (fun x : ExpSample n ↦ x i) ∘ Prod.fst := by
            ext ω; simp [expPrefix, hi]
          rw [hfn]
          exact (measurable_pi_apply i).comp measurable_fst
        · simp [expPrefix, hi]
    exact ht.preimage hmeas

/-- Splicing helper retaining coordinates `i.1 < k` from `x` and taking coordinates `k ≤ i.1`
from `z`. -/
def spliceExp {n : ℕ} (k : ℕ) (x z : ExpSample n) : ExpSample n :=
  fun i ↦ if i.1 < k then x i else z i

@[simp]
theorem spliceExp_apply {n : ℕ} (k : ℕ) (x z : ExpSample n) (i : Fin n) :
    spliceExp k x z i = if i.1 < k then x i else z i := by rfl

/-- One-indexed exponential greedy increment $X_k \sim \mathrm{Exp}((n - k + 1)^2)$ for
$1 \le k \le n$ (`0` outside `[1, n]`). -/
def expStep {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n then ω.1 ⟨k - 1, by omega⟩ else 0

theorem expStep_def {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) :
    expStep k ω = if hk : 1 ≤ k ∧ k ≤ n then ω.1 ⟨k - 1, by omega⟩ else 0 := by rfl

@[simp]
theorem expStep_zero {n : ℕ} (ω : ExpResampleSample n) : expStep 0 ω = 0 := by
  simp [expStep]

/-- Independent resampled copy $X_k' \sim \mathrm{Exp}((n - k + 1)^2)$ for $1 \le k \le n$ (`0`
outside `[1, n]`). -/
def expStepCopy {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n then ω.2 ⟨k - 1, by omega⟩ else 0

theorem expStepCopy_def {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) :
    expStepCopy k ω = if hk : 1 ≤ k ∧ k ≤ n then ω.2 ⟨k - 1, by omega⟩ else 0 := by rfl

@[simp]
theorem expStepCopy_zero {n : ℕ} (ω : ExpResampleSample n) : expStepCopy 0 ω = 0 := by
  simp [expStepCopy]

/-- Cumulative exponential greedy cost $Y_k = \sum_{i=1}^k X_i$, with $Y_0 = 0$. -/
def expMatchedCost {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, expStep i ω

theorem expMatchedCost_def {n : ℕ} (k : ℕ) (ω : ExpResampleSample n) :
    expMatchedCost k ω = ∑ i ∈ Finset.Icc 1 k, expStep i ω := by rfl

@[simp]
theorem expMatchedCost_zero {n : ℕ} (ω : ExpResampleSample n) :
    expMatchedCost 0 ω = 0 := by
  simp [expMatchedCost]

/-- Weibull$(d)$ $k$-th matched edge cost $\widetilde{Y}_k = Y_k^{1/d}$. -/
noncomputable def weibullMatchedCost {n : ℕ} (d : ℝ) (k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  (expMatchedCost k ω) ^ (1 / d)

theorem weibullMatchedCost_def {n : ℕ} (d : ℝ) (k : ℕ) (ω : ExpResampleSample n) :
    weibullMatchedCost d k ω = (expMatchedCost k ω) ^ (1 / d) := by rfl

/-- Resampled exponential cost sequence $Y_j^k$ obtained by replacing $X_k$ with
$X_k'$ for $j \ge k$. -/
def expMatchedCostResampled {n : ℕ} (k j : ℕ) (ω : ExpResampleSample n) : ℝ :=
  if j < k then expMatchedCost j ω
  else (∑ i ∈ (Finset.Icc 1 j).erase k, expStep i ω) + expStepCopy k ω

theorem expMatchedCostResampled_def {n : ℕ} (k j : ℕ) (ω : ExpResampleSample n) :
    expMatchedCostResampled k j ω =
      if j < k then expMatchedCost j ω
      else (∑ i ∈ (Finset.Icc 1 j).erase k, expStep i ω) + expStepCopy k ω := by rfl

/-- Resampled Weibull$(d)$ cost sequence $\widetilde{Y}_i^k = (Y_i^k)^{1/d}$. -/
noncomputable def weibullMatchedCostResampled {n : ℕ} (d : ℝ) (k i : ℕ)
    (ω : ExpResampleSample n) : ℝ :=
  (expMatchedCostResampled k i ω) ^ (1 / d)

theorem weibullMatchedCostResampled_def {n : ℕ} (d : ℝ) (k i : ℕ) (ω : ExpResampleSample n) :
    weibullMatchedCostResampled d k i ω = (expMatchedCostResampled k i ω) ^ (1 / d) := by rfl

/-- Cheap-edge cutoff $\lambda_n = \lceil n^{1/2 + \alpha} \rceil$ (`\label{Dlam}`, equation
(3.1)). -/
noncomputable def lambdaCutoff (α : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 + α))

theorem lambdaCutoff_def (α : ℝ) (n : ℕ) :
    lambdaCutoff α n = Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 + α)) := by rfl

/-- Bulk upper cutoff $m_n = n - \kappa_n$ (`\label{Dal}`, equation (3.2)). -/
def bulkCutoff (n κ : ℕ) : ℕ := n - κ

@[simp]
theorem bulkCutoff_def (n κ : ℕ) : bulkCutoff n κ = n - κ := by rfl

/-- Cheap-edge Weibull total cost $W_{n,1} = \sum_{k=1}^{\lambda_n - 1} \widetilde{Y}_k$
(`\label{split}`, equation (3.3)). -/
noncomputable def cheapCost {n : ℕ} (d α : ℝ) (ω : ExpResampleSample n) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1), weibullMatchedCost d k ω

theorem cheapCost_def {n : ℕ} (d α : ℝ) (ω : ExpResampleSample n) :
    cheapCost d α ω = ∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1), weibullMatchedCost d k ω := by
  rfl

/-- Bulk-edge Weibull total cost $W_{n,2} = \sum_{k=\lambda_n}^{m_n} \widetilde{Y}_k$
(`\label{split}`, equation (3.3)). -/
noncomputable def bulkCost {n : ℕ} (d α : ℝ) (κ : ℕ) (ω : ExpResampleSample n) : ℝ :=
  ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ), weibullMatchedCost d k ω

theorem bulkCost_def {n : ℕ} (d α : ℝ) (κ : ℕ) (ω : ExpResampleSample n) :
    bulkCost d α κ ω =
      ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ), weibullMatchedCost d k ω := by rfl

/-- Expensive-edge Weibull total cost $W_{n,3} = \sum_{k=m_n+1}^n \widetilde{Y}_k$
(`\label{split}`, equation (3.3)). -/
noncomputable def expensiveCost {n : ℕ} (d : ℝ) (κ : ℕ) (ω : ExpResampleSample n) : ℝ :=
  ∑ k ∈ Finset.Icc (bulkCutoff n κ + 1) n, weibullMatchedCost d k ω

theorem expensiveCost_def {n : ℕ} (d : ℝ) (κ : ℕ) (ω : ExpResampleSample n) :
    expensiveCost d κ ω = ∑ k ∈ Finset.Icc (bulkCutoff n κ + 1) n, weibullMatchedCost d k ω := by
  rfl

/-- Coupled resampled bulk cost $W_{n,2}^k = \sum_{i=\lambda_n}^{m_n} \widetilde{Y}_i^k$. -/
noncomputable def bulkCostResampled {n : ℕ} (d α : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  ∑ i ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ), weibullMatchedCostResampled d k i ω

theorem bulkCostResampled_def {n : ℕ} (d α : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) :
    bulkCostResampled d α κ k ω =
      ∑ i ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ),
        weibullMatchedCostResampled d k i ω := by rfl

/-- Explicit $\mathcal{F}_k$-measurable conditional expectation
$\mathbb{E}[W_{n,2} \mid \mathcal{F}_k]$ obtained by integrating out coordinates $> k$ against
`expIncrementMeasure n`. -/
noncomputable def bulkCondExp {n : ℕ} (d α : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  ∫ z, bulkCost d α κ (spliceExp k ω.1 z, z) ∂expIncrementMeasure n

theorem bulkCondExp_def {n : ℕ} (d α : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) :
    bulkCondExp d α κ k ω =
      ∫ z, bulkCost d α κ (spliceExp k ω.1 z, z) ∂expIncrementMeasure n := by rfl

/-- Martingale difference $\widehat{\Delta}_{n,k} = \mathbb{E}[W_{n,2} \mid \mathcal{F}_k] -
\mathbb{E}[W_{n,2} \mid \mathcal{F}_{k-1}]$. -/
noncomputable def martingaleDiff {n : ℕ} (d α : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  bulkCondExp d α κ k ω - bulkCondExp d α κ (k - 1) ω

theorem martingaleDiff_def {n : ℕ} (d α : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) :
    martingaleDiff d α κ k ω = bulkCondExp d α κ k ω - bulkCondExp d α κ (k - 1) ω := by rfl

/-- Deterministic mean $\mathbb{E} X_k = (n - k + 1)^{-2}$ of $X_k$ for $1 \le k \le n$ (`0`
outside `[1, n]`). -/
noncomputable def expStepMean (n k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then (((n - k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0

theorem expStepMean_def (n k : ℕ) :
    expStepMean n k = if 1 ≤ k ∧ k ≤ n then (((n - k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 := by rfl

@[simp]
theorem expStepMean_zero (n : ℕ) : expStepMean n 0 = 0 := by
  simp [expStepMean]

/-- Deterministic mean $\mathbb{E} Y_k = \sum_{i=1}^k (n - i + 1)^{-2}$ for $k \ge 0$. -/
noncomputable def expMean (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, expStepMean n i

theorem expMean_def (n k : ℕ) : expMean n k = ∑ i ∈ Finset.Icc 1 k, expStepMean n i := by rfl

@[simp]
theorem expMean_zero (n : ℕ) : expMean n 0 = 0 := by
  simp [expMean]

/-- Deterministic weight sum $\Xi_k = \sum_{i=k}^{m_n} (\mathbb{E} Y_i)^{1/d - 1}$. -/
noncomputable def xiSum (n κ : ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc k (bulkCutoff n κ), (expMean n i) ^ (1 / d - 1)

theorem xiSum_def (n κ : ℕ) (d : ℝ) (k : ℕ) :
    xiSum n κ d k = ∑ i ∈ Finset.Icc k (bulkCutoff n κ), (expMean n i) ^ (1 / d - 1) := by rfl

/-- Independent quadratic-variation proxy $V_{n,k} = (\Xi_k^2 / d^2)(X_k - \mathbb{E} X_k)^2$. -/
noncomputable def varianceProxy {n : ℕ} (d : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  (xiSum n κ d k) ^ 2 / d ^ 2 * (expStep k ω - expStepMean n k) ^ 2

theorem varianceProxy_def {n : ℕ} (d : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) :
    varianceProxy d κ k ω =
      (xiSum n κ d k) ^ 2 / d ^ 2 * (expStep k ω - expStepMean n k) ^ 2 := by rfl

/-- Concentration radius $\delta_{n,k} = 2^{3/2} (n - k + 1)^{-3/2} \kappa_n^{1/7}$. -/
noncomputable def concRadius (n κ k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) - (k : ℝ) + 1) ^ (-(3 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7)

theorem concRadius_def (n κ k : ℕ) :
    concRadius n κ k =
      (2 : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) - (k : ℝ) + 1) ^ (-(3 : ℝ) / 2) *
        (κ : ℝ) ^ ((1 : ℝ) / 7) := by rfl

/-- Concentration event $\mathcal{A}_{n,k} = \{|Y_k - \mathbb{E} Y_k| \le \delta_{n,k}\} \cap
\{|Y_{k-1} - \mathbb{E} Y_{k-1}| \le \delta_{n,k-1}\}$. -/
def concEvent (n κ k : ℕ) : Set (ExpResampleSample n) :=
  {ω | |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k ∧
    |expMatchedCost (k - 1) ω - expMean n (k - 1)| ≤ concRadius n κ (k - 1)}

theorem concEvent_def (n κ k : ℕ) :
    concEvent n κ k =
      {ω | |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k ∧
        |expMatchedCost (k - 1) ω - expMean n (k - 1)| ≤ concRadius n κ (k - 1)} := by rfl

@[simp]
theorem mem_concEvent_iff {n κ k : ℕ} {ω : ExpResampleSample n} :
    ω ∈ concEvent n κ k ↔
      |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k ∧
        |expMatchedCost (k - 1) ω - expMean n (k - 1)| ≤ concRadius n κ (k - 1) := by rfl

/-- Incomplete beta integral $I_a(t) = \int_a^t x^{1 - 1/d}(1 - x)^{1/d - 1}\,\mathrm{d}x$. -/
noncomputable def incompleteBeta (d a t : ℝ) : ℝ :=
  ∫ x in a..t, x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1)

theorem incompleteBeta_def (d a t : ℝ) :
    incompleteBeta d a t = ∫ x in a..t, x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1) := by rfl

/-- Limiting variance constant
$\gamma(d) = d^{-2} \int_0^1 t^{-4} \bigl(\int_0^t s^{1 - 1/d}(1 - s)^{1/d - 1}\,\mathrm{d}s\bigr)^2
\,\mathrm{d}t$. -/
noncomputable def gammaConst (d : ℝ) : ℝ :=
  1 / d ^ 2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2

theorem gammaConst_def (d : ℝ) :
    gammaConst d =
      1 / d ^ 2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2 := by rfl

/-! ### Section 6: Quantile Coupling Between Weibull$(d)$ and General Density $\rho$ -/

/-- Uniform probability measure on $(0, 1)$, matching `Measure.map_quantile_volume_Ioo`. -/
noncomputable def uniformIooMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

theorem uniformIooMeasure_def : uniformIooMeasure = volume.restrict (Ioo (0 : ℝ) 1) := by rfl

scoped instance instIsProbabilityMeasureUniformIoo : IsProbabilityMeasure uniformIooMeasure := by
  rw [uniformIooMeasure_def]
  refine ⟨by simp [Real.volume_Ioo]⟩

/-- Product uniform probability measure on `(0, 1)^{E_n}` driving the quantile coupling of
Section 6. -/
noncomputable def quantileCouplingMeasure (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ ↦ uniformIooMeasure

theorem quantileCouplingMeasure_def (n : ℕ) :
    quantileCouplingMeasure n = Measure.pi fun _ ↦ uniformIooMeasure := by rfl

scoped instance instIsProbabilityMeasureQuantileCoupling (n : ℕ) :
    IsProbabilityMeasure (quantileCouplingMeasure n) := by
  rw [quantileCouplingMeasure_def]
  infer_instance

/-- Quantile-coupled Weibull$(d)$ edge costs $\omega^{\mathrm{Wei}}(e) = Q_{\mathrm{Wei}(d)}(U(e))$
for uniform variables $U : E_n \to \mathbb{R}$. -/
noncomputable def weibullCoupledWeights (d : ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) :
    Fin n × Fin n → ℝ :=
  fun e ↦ (TauCeti.Probability.weibullMeasure d 1).quantile (u e)

@[simp]
theorem weibullCoupledWeights_apply (d : ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) (e : Fin n × Fin n) :
    weibullCoupledWeights d u e = (TauCeti.Probability.weibullMeasure d 1).quantile (u e) := by
  rfl

/-- Quantile-coupled $\rho$-distributed edge costs $\omega^\rho(e) = Q_\rho(U(e))$ for uniform
variables $U : E_n \to \mathbb{R}$. -/
noncomputable def densityCoupledWeights (ρ : ℝ → ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) :
    Fin n × Fin n → ℝ :=
  fun e ↦ (costMeasure ρ).quantile (u e)

@[simp]
theorem densityCoupledWeights_apply (ρ : ℝ → ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ)
    (e : Fin n × Fin n) :
    densityCoupledWeights ρ u e = (costMeasure ρ).quantile (u e) := by rfl

/-- Quantile-coupled $k$-th cheapest matched edge cost $\widetilde{Y}_k$ in
$K_{n,n}^{\mathrm{Wei}}$. -/
noncomputable def weibullCoupledSortedCost (d : ℝ) {n : ℕ} (k : ℕ) (u : Fin n × Fin n → ℝ) : ℝ :=
  sortedMatchedCost (weibullCoupledWeights d u) k

theorem weibullCoupledSortedCost_def (d : ℝ) {n : ℕ} (k : ℕ) (u : Fin n × Fin n → ℝ) :
    weibullCoupledSortedCost d k u = sortedMatchedCost (weibullCoupledWeights d u) k := by rfl

/-- Quantile-coupled $k$-th cheapest matched edge cost $\widehat{Y}_k$ in $K_{n,n}^\rho$. -/
noncomputable def densityCoupledSortedCost (ρ : ℝ → ℝ) {n : ℕ} (k : ℕ)
    (u : Fin n × Fin n → ℝ) : ℝ :=
  sortedMatchedCost (densityCoupledWeights ρ u) k

theorem densityCoupledSortedCost_def (ρ : ℝ → ℝ) {n : ℕ} (k : ℕ) (u : Fin n × Fin n → ℝ) :
    densityCoupledSortedCost ρ k u = sortedMatchedCost (densityCoupledWeights ρ u) k := by rfl

/-- Quantile-coupled total matching cost $C_{n,n}^{\mathrm{Wei}}$ on $K_{n,n}^{\mathrm{Wei}}$. -/
noncomputable def weibullCoupledTotalCost (d : ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) : ℝ :=
  totalMatchingCost (weibullCoupledWeights d u)

theorem weibullCoupledTotalCost_def (d : ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) :
    weibullCoupledTotalCost d u = totalMatchingCost (weibullCoupledWeights d u) := by rfl

/-- Quantile-coupled total matching cost $C_{n,n}^\rho$ on $K_{n,n}^\rho$. -/
noncomputable def densityCoupledTotalCost (ρ : ℝ → ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) : ℝ :=
  totalMatchingCost (densityCoupledWeights ρ u)

theorem densityCoupledTotalCost_def (ρ : ℝ → ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) :
    densityCoupledTotalCost ρ u = totalMatchingCost (densityCoupledWeights ρ u) := by rfl

end Papers.arxiv_2510_22701
