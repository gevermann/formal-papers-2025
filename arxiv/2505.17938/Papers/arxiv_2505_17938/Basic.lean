module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen
   Wen, "LMask: Learn to Solve Constrained Routing Problems with Lazy Masking",
   arXiv:2505.17938, https://arxiv.org/abs/2505.17938. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic

/-!
# Unified Constrained Routing Formulation, Gibbs Distributions, and Masked Autoregressive Policies

This module formalizes Section 2 and Section 3.1 of Li, Zou, Wu, and Wen,
*LMask: Learn to Solve Constrained Routing Problems with Lazy Masking* (`arXiv:2505.17938`):

1. **Unified constrained routing formulation** (`eq:route`): finite node set `Fin (n + 1)` with
   depot `0`, route space `Fin T → Fin (n + 1)`, objective `obj`, inequality constraints `ineq`,
   equality constraints `eq`, feasible set `feasibleSet`, optimal value `optVal`, optimal set
   `optSet`, suboptimality gap `suboptGap`, and prefix potential set `potentialSet`.
2. **Distribution approximation view** (Section 2.2): target uniform optimal distribution
   `targetDist` ($q^*$), constrained Gibbs distribution `gibbsDist` ($q_\lambda$) with partition
   function `gibbsPartition` ($Z_\lambda$), zero-temperature convergence `q_\lambda → q^*` as
   `\lambda → 0⁺`, repaired KL divergence expansion (`eq:KLmin`), and entropy-regularized loss
   `entropyRegLoss`.
3. **Constrained auto-regressive model** (Section 3.1): masked softmax conditional distribution
   `maskedSoftmax`, autoregressive route distribution `autoRegDist` (`eq:auto`), and exact
   feasibility-mask characterization.

## Main declarations

- `Papers.arxiv_2505_17938.RoutingProblem`, `feasibleSet`, `optVal`, `optSet`, `suboptGap`
- `Papers.arxiv_2505_17938.RouteExtends`, `RoutingProblem.potentialSet`
- `Papers.arxiv_2505_17938.RoutingProblem.targetDist`, `gibbsPartition`, `gibbsDist`, `gibbsPMF`
- `Papers.arxiv_2505_17938.RoutingProblem.tendsto_gibbsDist_nhdsWithin_zero`
- `Papers.arxiv_2505_17938.maskedSoftmax`, `autoRegDist`, `isProbDist_autoRegDist`
- `Papers.arxiv_2505_17938.RoutingProblem.entropyRegLoss`, `discreteKLDiv_gibbsDist`

## Source correspondence

- `camera_ready.tex`: Section 2.1 (`eq:route`), Section 2.2
  (`eq:auto`, `eq:KLmin`), Section 3.1 (`subsec: AR`).

## Formalization Notes

- In `camera_ready.tex` (`eq:KLmin`, Section 2.2), the expansion of `\mathrm{KL}(p_\theta \|
  q_\lambda)` omits the factor `1 / \lambda` on the constant term `-f^*(\mathcal{P})`. Here
  `discreteKLDiv_gibbsDist` proves the exact identity with `-f^*(\mathcal{P}) / \lambda`; a
  counterexample to the unscaled formula is recorded in `Papers/arxiv_2505_17938/Errata.lean`.
-/

public section

open Filter Finset InformationTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2505_17938

section UnifiedFormulation

/-- A constrained routing problem instance on node set `V = {0, 1, …, n}` with route length `T`,
`J` inequality constraints `c_j(π) ≤ 0`, and `K` equality constraints `d_k(π) = 0`. -/
@[ext]
structure RoutingProblem (n T J K : ℕ) where
  /-- Objective function `f(π; P)` to be minimized. -/
  obj : (Fin T → Fin (n + 1)) → ℝ
  /-- Inequality constraint functions `c_j(π; P) ≤ 0`. -/
  ineq : (Fin T → Fin (n + 1)) → Fin J → ℝ
  /-- Equality constraint functions `d_k(π; P) = 0`. -/
  eq : (Fin T → Fin (n + 1)) → Fin K → ℝ

variable {n T J K : ℕ}

/-- The feasible route set `C = {π ∈ V^T : c(π) ≤ 0 ∧ d(π) = 0}` of a routing problem. -/
noncomputable def RoutingProblem.feasibleSet (P : RoutingProblem n T J K) :
    Finset (Fin T → Fin (n + 1)) :=
  by classical exact Finset.univ.filter fun π ↦
    (∀ j : Fin J, P.ineq π j ≤ 0) ∧ (∀ k : Fin K, P.eq π k = 0)

/-- Characterization of membership in `RoutingProblem.feasibleSet`. -/
@[simp]
lemma RoutingProblem.mem_feasibleSet_iff (P : RoutingProblem n T J K)
    (π : Fin T → Fin (n + 1)) :
    π ∈ P.feasibleSet ↔ (∀ j : Fin J, P.ineq π j ≤ 0) ∧ (∀ k : Fin K, P.eq π k = 0) := by
  classical simp [RoutingProblem.feasibleSet]

/-- The optimal objective value `f*(P) = min_{π ∈ C} f(π; P)` of a feasible routing problem. -/
noncomputable def RoutingProblem.optVal (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) : ℝ :=
  P.feasibleSet.inf' hC P.obj

lemma RoutingProblem.optVal_def (P : RoutingProblem n T J K) (hC : P.feasibleSet.Nonempty) :
    P.optVal hC = P.feasibleSet.inf' hC P.obj := by rfl

/-- The optimal objective value is a lower bound on every feasible route. -/
theorem RoutingProblem.optVal_le (P : RoutingProblem n T J K) (hC : P.feasibleSet.Nonempty)
    {π : Fin T → Fin (n + 1)} (hπ : π ∈ P.feasibleSet) :
    P.optVal hC ≤ P.obj π :=
  Finset.inf'_le P.obj hπ

/-- Every feasible routing problem attains its optimal objective value. -/
theorem RoutingProblem.exists_optVal_eq (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) :
    ∃ π ∈ P.feasibleSet, P.obj π = P.optVal hC := by
  obtain ⟨π, hπ, heq⟩ := Finset.exists_mem_eq_inf' hC P.obj
  exact ⟨π, hπ, heq.symm⟩

/-- The optimal solution set `Π* = {π ∈ C : f(π; P) = f*(P)}`. -/
noncomputable def RoutingProblem.optSet (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) : Finset (Fin T → Fin (n + 1)) :=
  by classical exact P.feasibleSet.filter fun π ↦ P.obj π = P.optVal hC

/-- Characterization of membership in `RoutingProblem.optSet`. -/
@[simp]
lemma RoutingProblem.mem_optSet_iff (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (π : Fin T → Fin (n + 1)) :
    π ∈ P.optSet hC ↔ π ∈ P.feasibleSet ∧ P.obj π = P.optVal hC := by
  classical simp [RoutingProblem.optSet]

/-- The optimal set is a subset of the feasible set. -/
theorem RoutingProblem.optSet_subset_feasibleSet (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) :
    P.optSet hC ⊆ P.feasibleSet := by
  intro π hπ
  exact ((P.mem_optSet_iff hC π).mp hπ).1

/-- The optimal set is nonempty whenever the feasible set is nonempty. -/
theorem RoutingProblem.optSet_nonempty (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) :
    (P.optSet hC).Nonempty := by
  obtain ⟨π, hπC, hπeq⟩ := P.exists_optVal_eq hC
  exact ⟨π, (P.mem_optSet_iff hC π).mpr ⟨hπC, hπeq⟩⟩

/-- Cardinality of the optimal set is strictly positive. -/
theorem RoutingProblem.card_optSet_pos (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) :
    0 < (P.optSet hC).card :=
  Finset.card_pos.mpr (P.optSet_nonempty hC)

/-- Cardinality of the optimal set is at most that of the feasible set. -/
theorem RoutingProblem.card_optSet_le_feasibleSet (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) :
    (P.optSet hC).card ≤ P.feasibleSet.card :=
  Finset.card_le_card (P.optSet_subset_feasibleSet hC)

/-- Every suboptimal feasible route has objective strictly greater than `optVal`. -/
theorem RoutingProblem.optVal_lt_of_mem_sdiff (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) {π : Fin T → Fin (n + 1)}
    (hπ : π ∈ P.feasibleSet \ P.optSet hC) :
    P.optVal hC < P.obj π := by
  rw [Finset.mem_sdiff, P.mem_optSet_iff] at hπ
  have hle := P.optVal_le hC hπ.1
  have hne : P.obj π ≠ P.optVal hC := fun heq ↦ hπ.2 ⟨hπ.1, heq⟩
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- The suboptimality gap `Δ(P) = min_{π ∈ C \ Π*} (f(π; P) - f*(P))` when suboptimal feasible
routes exist. -/
noncomputable def RoutingProblem.suboptGap (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty) : ℝ :=
  (P.feasibleSet \ P.optSet hC).inf' hSub fun π ↦ P.obj π - P.optVal hC

lemma RoutingProblem.suboptGap_def (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty) :
    P.suboptGap hC hSub =
      (P.feasibleSet \ P.optSet hC).inf' hSub fun π ↦ P.obj π - P.optVal hC := by rfl

/-- The suboptimality gap is strictly positive. -/
theorem RoutingProblem.suboptGap_pos (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty) :
    0 < P.suboptGap hC hSub := by
  rw [RoutingProblem.suboptGap_def, Finset.lt_inf'_iff]
  intro π hπ
  exact sub_pos.mpr (P.optVal_lt_of_mem_sdiff hC hπ)

/-- Every suboptimal feasible route exceeds the optimal value by at least `suboptGap`. -/
theorem RoutingProblem.suboptGap_le (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    {π : Fin T → Fin (n + 1)} (hπ : π ∈ P.feasibleSet \ P.optSet hC) :
    P.suboptGap hC hSub ≤ P.obj π - P.optVal hC :=
  Finset.inf'_le (fun σ ↦ P.obj σ - P.optVal hC) hπ

/-- The suboptimality gap is attained by some suboptimal feasible route. -/
theorem RoutingProblem.exists_suboptGap_eq (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty) :
    ∃ π ∈ P.feasibleSet \ P.optSet hC, P.obj π - P.optVal hC = P.suboptGap hC hSub := by
  obtain ⟨π, hπ, heq⟩ := Finset.exists_mem_eq_inf' hSub (fun σ ↦ P.obj σ - P.optVal hC)
  exact ⟨π, hπ, heq.symm⟩

end UnifiedFormulation

section PrefixAndPotentialSet

variable {n T J K : ℕ}

/-- A complete route `π : Fin T → Fin (n + 1)` extends the partial route `pref` if
`pref.length ≤ T` and `π` agrees with `pref` on all indices `< pref.length`. -/
def RouteExtends (pref : List (Fin (n + 1))) (π : Fin T → Fin (n + 1)) : Prop :=
  pref.length ≤ T ∧ ∀ (i : Fin T) (hi : i.1 < pref.length), π i = pref[i.1]

lemma routeExtends_def (pref : List (Fin (n + 1))) (π : Fin T → Fin (n + 1)) :
    RouteExtends pref π =
      (pref.length ≤ T ∧ ∀ (i : Fin T) (hi : i.1 < pref.length), π i = pref[i.1]) := by rfl

@[simp]
lemma routeExtends_iff (pref : List (Fin (n + 1))) (π : Fin T → Fin (n + 1)) :
    RouteExtends pref π ↔
      pref.length ≤ T ∧ ∀ (i : Fin T) (hi : i.1 < pref.length), π i = pref[i.1] := by rfl

/-- Extending a singleton prefix `[v]` is equivalent to `1 ≤ T` and `π 0 = v`. -/
lemma routeExtends_singleton_iff (v : Fin (n + 1)) (π : Fin T → Fin (n + 1)) :
    RouteExtends [v] π ↔ ∃ hT : 0 < T, π ⟨0, hT⟩ = v := by
  constructor
  · rintro ⟨hlen, hall⟩
    have hT : 0 < T := by simp at hlen; omega
    exact ⟨hT, hall ⟨0, hT⟩ (by simp)⟩
  · rintro ⟨hT, h0⟩
    refine ⟨by simp; omega, fun i hi ↦ ?_⟩
    have hi0 : i.1 = 0 := by simp at hi; omega
    have hieq : i = ⟨0, hT⟩ := Fin.ext hi0
    subst hieq
    simpa using h0

/-- Extending `pref ++ [v]` decomposes into extending `pref` and visiting `v` at index
`pref.length`. -/
lemma routeExtends_append_singleton_iff (pref : List (Fin (n + 1))) (v : Fin (n + 1))
    (π : Fin T → Fin (n + 1)) :
    RouteExtends (pref ++ [v]) π ↔
      ∃ hlt : pref.length < T, RouteExtends pref π ∧ π ⟨pref.length, hlt⟩ = v := by
  constructor
  · rintro ⟨hlen, hall⟩
    have hlt : pref.length < T := by simpa using hlen
    refine ⟨hlt, ⟨Nat.le_of_lt hlt, fun i hi ↦ ?_⟩, ?_⟩
    · have h1 := hall i (by simp; omega)
      simpa [List.getElem_append_left hi] using h1
    · have h2 := hall ⟨pref.length, hlt⟩ (by simp)
      simpa using h2
  · rintro ⟨hlt, ⟨_, hall⟩, hv⟩
    refine ⟨by simpa using hlt, fun i hi ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt' : i.1 < pref.length
    · rw [List.getElem_append_left hlt']
      exact hall i hlt'
    · have heq : i.1 = pref.length := by omega
      have hfin : i = ⟨pref.length, hlt⟩ := Fin.ext heq
      subst hfin
      simpa using hv

/-- If `pref` has full length `T`, a route extending `pref` is uniquely determined by `pref`. -/
lemma routeExtends_of_length_eq {pref : List (Fin (n + 1))} (hlen : pref.length = T)
    (π : Fin T → Fin (n + 1)) :
    RouteExtends pref π ↔ π = fun i : Fin T ↦ pref[i.1]'(by omega) := by
  constructor
  · rintro ⟨_, hall⟩
    funext i
    exact hall i (by omega)
  · rintro rfl
    exact ⟨hlen.le, fun _ _ ↦ rfl⟩

/-- The potential set `S(π_{1:t})` of next nodes `v` for which `[pref, v]` can be extended to a
feasible complete route in `P.feasibleSet`. -/
noncomputable def RoutingProblem.potentialSet (P : RoutingProblem n T J K)
    (pref : List (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  by classical exact Finset.univ.filter fun v ↦
    ∃ π ∈ P.feasibleSet, RouteExtends (pref ++ [v]) π

/-- Characterization of membership in `RoutingProblem.potentialSet`. -/
@[simp]
lemma RoutingProblem.mem_potentialSet_iff (P : RoutingProblem n T J K)
    (pref : List (Fin (n + 1))) (v : Fin (n + 1)) :
    v ∈ P.potentialSet pref ↔ ∃ π ∈ P.feasibleSet, RouteExtends (pref ++ [v]) π := by
  classical simp [RoutingProblem.potentialSet]

/-- Recursive characterization of the potential set before the last decision step:
`v ∈ S(pref)` iff `S(pref ++ [v])` is nonempty. -/
theorem RoutingProblem.mem_potentialSet_iff_nonempty_append (P : RoutingProblem n T J K)
    {pref : List (Fin (n + 1))} (hlt : pref.length + 1 < T) (v : Fin (n + 1)) :
    v ∈ P.potentialSet pref ↔ (P.potentialSet (pref ++ [v])).Nonempty := by
  constructor
  · intro hv
    obtain ⟨π, hπC, hπext⟩ := (P.mem_potentialSet_iff pref v).mp hv
    refine ⟨π ⟨pref.length + 1, hlt⟩, (P.mem_potentialSet_iff (pref ++ [v]) _).mpr ?_⟩
    refine ⟨π, hπC, (routeExtends_append_singleton_iff (pref ++ [v]) _ π).mpr ?_⟩
    exact ⟨by simpa using hlt, hπext, by simp⟩
  · rintro ⟨w, hw⟩
    obtain ⟨π, hπC, hπext⟩ := (P.mem_potentialSet_iff (pref ++ [v]) w).mp hw
    obtain ⟨_, hprefv, _⟩ := (routeExtends_append_singleton_iff (pref ++ [v]) w π).mp hπext
    exact (P.mem_potentialSet_iff pref v).mpr ⟨π, hπC, hprefv⟩

/-- At the last decision step `pref.length + 1 = T`, `v ∈ S(pref)` iff the completed route
`pref ++ [v]` is feasible. -/
theorem RoutingProblem.mem_potentialSet_iff_last (P : RoutingProblem n T J K)
    {pref : List (Fin (n + 1))} (hlen : pref.length + 1 = T) (v : Fin (n + 1)) :
    v ∈ P.potentialSet pref ↔
      (fun i : Fin T ↦ (pref ++ [v])[i.1]'(by simp; omega)) ∈ P.feasibleSet := by
  have hlen' : (pref ++ [v]).length = T := by simp; omega
  rw [P.mem_potentialSet_iff]
  constructor
  · rintro ⟨π, hπC, hπext⟩
    have hEq := (routeExtends_of_length_eq hlen' π).mp hπext
    rwa [← hEq]
  · intro hfeas
    exact ⟨fun i ↦ (pref ++ [v])[i.1]'(by omega), hfeas,
      (routeExtends_of_length_eq hlen' _).mpr rfl⟩

/-- Nonemptiness of `S([0])` when `1 < T` is equivalent to the existence of a feasible route
starting at the depot `0`. -/
theorem RoutingProblem.potentialSet_depot_nonempty_iff (P : RoutingProblem n T J K)
    (hT : 1 < T) :
    (P.potentialSet [0]).Nonempty ↔
      ∃ π ∈ P.feasibleSet, π ⟨0, Nat.zero_lt_of_lt hT⟩ = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨π, hπC, hπext⟩ := (P.mem_potentialSet_iff [0] v).mp hv
    obtain ⟨_, h0, _⟩ := (routeExtends_append_singleton_iff [0] v π).mp hπext
    obtain ⟨_, hπ0⟩ := (routeExtends_singleton_iff 0 π).mp h0
    exact ⟨π, hπC, hπ0⟩
  · rintro ⟨π, hπC, hπ0⟩
    refine ⟨π ⟨1, hT⟩, (P.mem_potentialSet_iff [0] _).mpr ⟨π, hπC, ?_⟩⟩
    exact (routeExtends_append_singleton_iff [0] _ π).mpr
      ⟨by simpa using hT, (routeExtends_singleton_iff 0 π).mpr ⟨Nat.zero_lt_of_lt hT, hπ0⟩,
        by simp⟩

end PrefixAndPotentialSet

section DistributionApproximation

variable {n T J K : ℕ}

/-- The target uniform distribution `q*(π; P) = (1 / |Π*|) 1_{Π*}(π)` over optimal routes. -/
noncomputable def RoutingProblem.targetDist (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (π : Fin T → Fin (n + 1)) : ℝ :=
  by classical exact if π ∈ P.optSet hC then ((P.optSet hC).card : ℝ)⁻¹ else 0

lemma RoutingProblem.targetDist_def (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) :
    P.targetDist hC = fun π ↦
      by classical exact if π ∈ P.optSet hC then ((P.optSet hC).card : ℝ)⁻¹ else 0 := by rfl

lemma RoutingProblem.targetDist_of_mem (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) {π : Fin T → Fin (n + 1)} (hπ : π ∈ P.optSet hC) :
    P.targetDist hC π = ((P.optSet hC).card : ℝ)⁻¹ := by
  classical simp [RoutingProblem.targetDist, hπ]

lemma RoutingProblem.targetDist_of_not_mem (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) {π : Fin T → Fin (n + 1)} (hπ : π ∉ P.optSet hC) :
    P.targetDist hC π = 0 := by
  classical simp [RoutingProblem.targetDist, hπ]

/-- The target distribution `q*` is a valid probability distribution on `V^T`. -/
theorem RoutingProblem.isProbDist_targetDist (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) :
    IsProbDist (P.targetDist hC) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun π ↦ ?_, ?_⟩
  · unfold RoutingProblem.targetDist
    split_ifs <;> positivity
  · simp only [RoutingProblem.targetDist, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (P.optSet hC).card := Nat.cast_pos.mpr (P.card_optSet_pos hC)
    exact mul_inv_cancel₀ hpos.ne'

/-- The target distribution `q*` bundled as a `PMF`. -/
noncomputable def RoutingProblem.targetPMF (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) : PMF (Fin T → Fin (n + 1)) :=
  (P.isProbDist_targetDist hC).toPMF

/-- The partition function `Z_λ = ∑_{π ∈ C} exp(-(f(π; P) - f*(P)) / λ)` of the constrained
Gibbs distribution. -/
noncomputable def RoutingProblem.gibbsPartition (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) : ℝ :=
  ∑ π ∈ P.feasibleSet, Real.exp (-(P.obj π - P.optVal hC) / lam)

lemma RoutingProblem.gibbsPartition_def (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    P.gibbsPartition hC lam =
      ∑ π ∈ P.feasibleSet, Real.exp (-(P.obj π - P.optVal hC) / lam) := by rfl

/-- The Gibbs partition function is strictly positive. -/
theorem RoutingProblem.gibbsPartition_pos (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    0 < P.gibbsPartition hC lam :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hC

/-- The Gibbs partition function splits into `|Π*|` plus the suboptimal Boltzmann weights. -/
theorem RoutingProblem.gibbsPartition_eq_card_optSet_add (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    P.gibbsPartition hC lam =
      ((P.optSet hC).card : ℝ) +
        ∑ π ∈ P.feasibleSet \ P.optSet hC, Real.exp (-(P.obj π - P.optVal hC) / lam) := by
  classical
  rw [RoutingProblem.gibbsPartition_def,
    ← Finset.sum_sdiff (P.optSet_subset_feasibleSet hC), add_comm]
  congr 1
  have h1 : ∑ π ∈ P.optSet hC, Real.exp (-(P.obj π - P.optVal hC) / lam) =
      ∑ _π ∈ P.optSet hC, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    have hEq := ((P.mem_optSet_iff hC π).mp hπ).2
    simp [hEq]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The Gibbs partition function is bounded below by `|Π*|`. -/
theorem RoutingProblem.card_optSet_le_gibbsPartition (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    ((P.optSet hC).card : ℝ) ≤ P.gibbsPartition hC lam := by
  rw [P.gibbsPartition_eq_card_optSet_add hC lam]
  have hnn : 0 ≤ ∑ π ∈ P.feasibleSet \ P.optSet hC, Real.exp (-(P.obj π - P.optVal hC) / lam) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  linarith

/-- The constrained Gibbs distribution
`q_λ(π; P) = (1 / Z_λ) exp(-(f(π; P) - f*(P)) / λ) 1_C(π)`. -/
noncomputable def RoutingProblem.gibbsDist (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) (π : Fin T → Fin (n + 1)) : ℝ := by
  classical
  exact if π ∈ P.feasibleSet then
    Real.exp (-(P.obj π - P.optVal hC) / lam) / P.gibbsPartition hC lam
  else 0

lemma RoutingProblem.gibbsDist_of_mem (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) {π : Fin T → Fin (n + 1)} (hπ : π ∈ P.feasibleSet) :
    P.gibbsDist hC lam π =
      Real.exp (-(P.obj π - P.optVal hC) / lam) / P.gibbsPartition hC lam := by
  classical simp [RoutingProblem.gibbsDist, hπ]

lemma RoutingProblem.gibbsDist_of_not_mem (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) {π : Fin T → Fin (n + 1)} (hπ : π ∉ P.feasibleSet) :
    P.gibbsDist hC lam π = 0 := by
  classical simp [RoutingProblem.gibbsDist, hπ]

/-- On `P.feasibleSet`, `gibbsDist` coincides with `Finset.softmax` at inverse temperature `λ⁻¹`. -/
theorem RoutingProblem.gibbsDist_eq_softmax_of_mem (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) {π : Fin T → Fin (n + 1)} (hπ : π ∈ P.feasibleSet) :
    P.gibbsDist hC lam π = P.feasibleSet.softmax (fun σ ↦ -(lam⁻¹ * P.obj σ)) π := by
  rw [P.gibbsDist_of_mem hC lam hπ]
  have hshift : P.feasibleSet.softmax (fun σ ↦ -(lam⁻¹ * P.obj σ) + lam⁻¹ * P.optVal hC) =
      P.feasibleSet.softmax (fun σ ↦ -(lam⁻¹ * P.obj σ)) :=
    Finset.softmax_add_const P.feasibleSet (fun σ ↦ -(lam⁻¹ * P.obj σ)) (lam⁻¹ * P.optVal hC)
  rw [← hshift, Finset.softmax_apply, RoutingProblem.gibbsPartition_def]
  have harg : ∀ σ, -(P.obj σ - P.optVal hC) / lam = -(lam⁻¹ * P.obj σ) + lam⁻¹ * P.optVal hC :=
    fun σ ↦ by ring
  simp_rw [harg]

/-- `gibbsDist` is strictly positive precisely on `P.feasibleSet`. -/
theorem RoutingProblem.gibbsDist_pos_iff (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) (π : Fin T → Fin (n + 1)) :
    0 < P.gibbsDist hC lam π ↔ π ∈ P.feasibleSet := by
  by_cases hπ : π ∈ P.feasibleSet
  · simp [P.gibbsDist_of_mem hC lam hπ, div_pos (Real.exp_pos _) (P.gibbsPartition_pos hC lam),
      hπ]
  · simp [P.gibbsDist_of_not_mem hC lam hπ, hπ]

/-- The constrained Gibbs distribution `q_λ` is a valid probability distribution on `V^T`. -/
theorem RoutingProblem.isProbDist_gibbsDist (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    IsProbDist (P.gibbsDist hC lam) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun π ↦ ?_, ?_⟩
  · by_cases hπ : π ∈ P.feasibleSet
    · exact (P.gibbsDist_pos_iff hC lam π |>.mpr hπ).le
    · simp [P.gibbsDist_of_not_mem hC lam hπ]
  · simp only [RoutingProblem.gibbsDist, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
      ← RoutingProblem.gibbsPartition_def]
    exact div_self (P.gibbsPartition_pos hC lam).ne'

/-- The constrained Gibbs distribution `q_λ` bundled as a `PMF`. -/
noncomputable def RoutingProblem.gibbsPMF (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) : PMF (Fin T → Fin (n + 1)) :=
  (P.isProbDist_gibbsDist hC lam).toPMF

/-- Support of `gibbsPMF` is exactly `P.feasibleSet`. -/
theorem RoutingProblem.support_gibbsPMF (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    (P.gibbsPMF hC lam).support = (P.feasibleSet : Set (Fin T → Fin (n + 1))) := by
  ext π
  rw [PMF.mem_support_iff, RoutingProblem.gibbsPMF, IsProbDist.toPMF_apply]
  by_cases hπ : π ∈ P.feasibleSet
  · have hpos := (P.gibbsDist_pos_iff hC lam π).mpr hπ
    simp [hπ, ENNReal.ofReal_eq_zero, not_le.mpr hpos]
  · simp [hπ, P.gibbsDist_of_not_mem hC lam hπ]

/-- Zero-temperature convergence: `q_λ(π; P) → q*(π; P)` as `λ → 0⁺` for every route `π`. -/
theorem RoutingProblem.tendsto_gibbsDist_nhdsWithin_zero (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (π : Fin T → Fin (n + 1)) :
    Tendsto (fun lam : ℝ ↦ P.gibbsDist hC lam π) (𝓝[>] 0) (𝓝 (P.targetDist hC π)) := by
  by_cases hπ : π ∈ P.feasibleSet
  · have hEq : (fun lam : ℝ ↦ P.gibbsDist hC lam π) =
        (fun β : ℝ ↦ P.feasibleSet.softmax (fun σ ↦ -(β * P.obj σ)) π) ∘ Inv.inv := by
      funext lam
      exact P.gibbsDist_eq_softmax_of_mem hC lam hπ
    rw [hEq]
    by_cases hopt : π ∈ P.optSet hC
    · have hmin : P.obj π = P.feasibleSet.inf' hC P.obj := ((P.mem_optSet_iff hC π).mp hopt).2
      have hncard : Set.ncard {σ ∈ (P.feasibleSet : Set (Fin T → Fin (n + 1))) |
          P.obj σ = P.feasibleSet.inf' hC P.obj} = (P.optSet hC).card := by
        have hset : {σ ∈ (P.feasibleSet : Set (Fin T → Fin (n + 1))) |
            P.obj σ = P.feasibleSet.inf' hC P.obj} = (P.optSet hC : Set _) := by
          ext σ
          simp [P.mem_optSet_iff hC σ, RoutingProblem.optVal_def]
        rw [hset, Set.ncard_coe_finset]
      rw [P.targetDist_of_mem hC hopt, ← hncard]
      exact (Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' hC P.obj hmin).comp
        tendsto_inv_nhdsGT_zero
    · have hgt : P.feasibleSet.inf' hC P.obj < P.obj π := by
        rw [← RoutingProblem.optVal_def]
        exact P.optVal_lt_of_mem_sdiff hC (Finset.mem_sdiff.mpr ⟨hπ, hopt⟩)
      rw [P.targetDist_of_not_mem hC hopt]
      exact (Finset.tendsto_softmax_neg_mul_atTop_of_gt hC P.obj hgt).comp
        tendsto_inv_nhdsGT_zero
  · have hnotopt : π ∉ P.optSet hC := fun h ↦ hπ (P.optSet_subset_feasibleSet hC h)
    simp_rw [P.gibbsDist_of_not_mem hC _ hπ, P.targetDist_of_not_mem hC hnotopt]
    exact tendsto_const_nhds

/-- The entropy-regularized variational objective
`L(p; P, λ) = E_{p}[f(π; P)] + λ E_{p}[log p(π)]`. -/
noncomputable def RoutingProblem.entropyRegLoss (P : RoutingProblem n T J K) (lam : ℝ)
    (p : (Fin T → Fin (n + 1)) → ℝ) : ℝ :=
  (∑ π, p π * P.obj π) + lam * ∑ π, p π * Real.log (p π)

lemma RoutingProblem.entropyRegLoss_def (P : RoutingProblem n T J K) (lam : ℝ)
    (p : (Fin T → Fin (n + 1)) → ℝ) :
    P.entropyRegLoss lam p = (∑ π, p π * P.obj π) + lam * ∑ π, p π * Real.log (p π) := by rfl

/-- Exact KL divergence expansion against the constrained Gibbs distribution: for any probability
distribution `p` supported on `P.feasibleSet` and `λ > 0`,
`KL(p ‖ q_λ) = E_p[log p] + λ⁻¹ E_p[f] + log Z_λ - f*(P) / λ`. -/
theorem RoutingProblem.discreteKLDiv_gibbsDist (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) {lam : ℝ} (hlam : 0 < lam)
    {p : (Fin T → Fin (n + 1)) → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ π, p π ≠ 0 → π ∈ P.feasibleSet) :
    discreteKLDiv p (P.gibbsDist hC lam) =
      (∑ π, p π * Real.log (p π)) + lam⁻¹ * (∑ π, p π * P.obj π) +
        Real.log (P.gibbsPartition hC lam) - P.optVal hC / lam := by
  rw [discreteKLDiv_eq_sum]
  have hZpos : 0 < P.gibbsPartition hC lam := P.gibbsPartition_pos hC lam
  have hterm : ∀ π, p π * Real.log (p π / P.gibbsDist hC lam π) =
      p π * Real.log (p π) + lam⁻¹ * (p π * P.obj π) +
        p π * (Real.log (P.gibbsPartition hC lam) - P.optVal hC / lam) := by
    intro π
    by_cases hp0 : p π = 0
    · simp [hp0]
    · have hπC : π ∈ P.feasibleSet := hsupp π hp0
      have hqpos : 0 < P.gibbsDist hC lam π := (P.gibbsDist_pos_iff hC lam π).mpr hπC
      rw [Real.log_div hp0 hqpos.ne', P.gibbsDist_of_mem hC lam hπC,
        Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
      field_simp [hlam.ne']
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.sum_eq_one,
    one_mul]
  ring

/-- Scaled relation between KL divergence and the entropy-regularized loss:
`λ · KL(p ‖ q_λ) = L(p; P, λ) + λ log Z_λ - f*(P)`. -/
theorem RoutingProblem.mul_discreteKLDiv_gibbsDist (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) {lam : ℝ} (hlam : 0 < lam)
    {p : (Fin T → Fin (n + 1)) → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ π, p π ≠ 0 → π ∈ P.feasibleSet) :
    lam * discreteKLDiv p (P.gibbsDist hC lam) =
      P.entropyRegLoss lam p + lam * Real.log (P.gibbsPartition hC lam) - P.optVal hC := by
  rw [P.discreteKLDiv_gibbsDist hC hlam hp hsupp, RoutingProblem.entropyRegLoss_def]
  field_simp [hlam.ne']
  ring

/-- Variational lower bound: `L(p; P, λ) ≥ f*(P) - λ log Z_λ`, attained at `p = q_λ`. -/
theorem RoutingProblem.optVal_sub_mul_log_gibbsPartition_le_entropyRegLoss
    (P : RoutingProblem n T J K) (hC : P.feasibleSet.Nonempty) {lam : ℝ} (hlam : 0 < lam)
    {p : (Fin T → Fin (n + 1)) → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ π, p π ≠ 0 → π ∈ P.feasibleSet) :
    P.optVal hC - lam * Real.log (P.gibbsPartition hC lam) ≤ P.entropyRegLoss lam p := by
  have hkl_nn : 0 ≤ discreteKLDiv p (P.gibbsDist hC lam) :=
    discreteKLDiv_nonneg hp.nonneg (P.isProbDist_gibbsDist hC lam).nonneg hp.sum_eq_one
      (P.isProbDist_gibbsDist hC lam).sum_eq_one fun π hq0 ↦ by
        by_contra hp0
        have hpos := (P.gibbsDist_pos_iff hC lam π).mpr (hsupp π hp0)
        linarith
  have hmul := P.mul_discreteKLDiv_gibbsDist hC hlam hp hsupp
  have h0 : 0 ≤ lam * discreteKLDiv p (P.gibbsDist hC lam) := mul_nonneg hlam.le hkl_nn
  linarith

/-- At the constrained Gibbs distribution `q_λ`, the entropy-regularized loss attains its exact
minimum `f*(P) - λ log Z_λ`. -/
theorem RoutingProblem.entropyRegLoss_gibbsDist (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) {lam : ℝ} (hlam : 0 < lam) :
    P.entropyRegLoss lam (P.gibbsDist hC lam) =
      P.optVal hC - lam * Real.log (P.gibbsPartition hC lam) := by
  have hq := P.isProbDist_gibbsDist hC lam
  have hsupp : ∀ π, P.gibbsDist hC lam π ≠ 0 → π ∈ P.feasibleSet := fun π hne ↦ by
    by_contra hnot
    exact hne (P.gibbsDist_of_not_mem hC lam hnot)
  have hmul := P.mul_discreteKLDiv_gibbsDist hC hlam hq hsupp
  rw [discreteKLDiv_self, mul_zero] at hmul
  linarith

end DistributionApproximation

section MaskedAutoregressive

variable {n T J K : ℕ}

/-- Masked softmax conditional distribution over a candidate subset `A ⊆ V` given logits `φ`:
`e^{φ(v)} 1_A(v) / ∑_{k ∈ A} e^{φ(k)}`. -/
noncomputable def maskedSoftmax (A : Finset (Fin (n + 1))) (logits : Fin (n + 1) → ℝ)
    (v : Fin (n + 1)) : ℝ :=
  by classical exact if v ∈ A then A.softmax logits v else 0

lemma maskedSoftmax_of_mem {A : Finset (Fin (n + 1))} {logits : Fin (n + 1) → ℝ}
    {v : Fin (n + 1)} (hv : v ∈ A) :
    maskedSoftmax A logits v = A.softmax logits v := by
  classical simp [maskedSoftmax, hv]

lemma maskedSoftmax_of_not_mem {A : Finset (Fin (n + 1))} {logits : Fin (n + 1) → ℝ}
    {v : Fin (n + 1)} (hv : v ∉ A) :
    maskedSoftmax A logits v = 0 := by
  classical simp [maskedSoftmax, hv]

/-- `maskedSoftmax A logits v` is strictly positive iff `v ∈ A`. -/
theorem maskedSoftmax_pos_iff (A : Finset (Fin (n + 1))) (logits : Fin (n + 1) → ℝ)
    (v : Fin (n + 1)) :
    0 < maskedSoftmax A logits v ↔ v ∈ A := by
  by_cases hv : v ∈ A
  · simp [maskedSoftmax_of_mem hv, Finset.softmax_pos ⟨v, hv⟩ logits v, hv]
  · simp [maskedSoftmax_of_not_mem hv, hv]

/-- For any nonempty mask `A`, `maskedSoftmax A logits` is a valid probability distribution on
`Fin (n + 1)`. -/
theorem isProbDist_maskedSoftmax {A : Finset (Fin (n + 1))} (hA : A.Nonempty)
    (logits : Fin (n + 1) → ℝ) :
    IsProbDist (maskedSoftmax A logits) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun v ↦ ?_, ?_⟩
  · by_cases hv : v ∈ A
    · exact (maskedSoftmax_pos_iff A logits v |>.mpr hv).le
    · simp [maskedSoftmax_of_not_mem hv]
  · simp only [maskedSoftmax, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_softmax hA logits

/-- The masked softmax conditional distribution bundled as a `PMF`. -/
noncomputable def maskedSoftmaxPMF {A : Finset (Fin (n + 1))} (hA : A.Nonempty)
    (logits : Fin (n + 1) → ℝ) : PMF (Fin (n + 1)) :=
  (isProbDist_maskedSoftmax hA logits).toPMF

@[simp]
lemma maskedSoftmaxPMF_apply {A : Finset (Fin (n + 1))} (hA : A.Nonempty)
    (logits : Fin (n + 1) → ℝ) (v : Fin (n + 1)) :
    maskedSoftmaxPMF hA logits v = ENNReal.ofReal (maskedSoftmax A logits v) :=
  IsProbDist.toPMF_apply (isProbDist_maskedSoftmax hA logits) v

/-- Support of `maskedSoftmaxPMF hA logits` is precisely `A`. -/
theorem support_maskedSoftmaxPMF {A : Finset (Fin (n + 1))} (hA : A.Nonempty)
    (logits : Fin (n + 1) → ℝ) :
    (maskedSoftmaxPMF hA logits).support = (A : Set (Fin (n + 1))) := by
  ext v
  rw [PMF.mem_support_iff, maskedSoftmaxPMF_apply]
  by_cases hv : v ∈ A
  · have hpos := (maskedSoftmax_pos_iff A logits v).mpr hv
    simp [hv, ENNReal.ofReal_eq_zero, not_le.mpr hpos]
  · simp [hv, maskedSoftmax_of_not_mem hv]

/-- Prefix list `π_{1:k}` of length `k ≤ T` extracted from a route `π : Fin T → Fin (n + 1)`. -/
def routePrefix (π : Fin T → Fin (n + 1)) {k : ℕ} (hk : k ≤ T) : List (Fin (n + 1)) :=
  List.ofFn fun i : Fin k ↦ π ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

@[simp]
lemma length_routePrefix (π : Fin T → Fin (n + 1)) {k : ℕ} (hk : k ≤ T) :
    (routePrefix π hk).length = k := by
  simp [routePrefix]

lemma routeExtends_routePrefix (π : Fin T → Fin (n + 1)) {k : ℕ} (hk : k ≤ T) :
    RouteExtends (routePrefix π hk) π := by
  refine ⟨by simp [hk], fun i hi ↦ ?_⟩
  simp [routePrefix]

@[simp]
lemma getElem_routePrefix (π : Fin T → Fin (n + 1)) {k : ℕ} (hk : k ≤ T) (i : ℕ)
    (hi : i < (routePrefix π hk).length) :
    (routePrefix π hk)[i] = π ⟨i, Nat.lt_of_lt_of_le (by simpa using hi) hk⟩ := by
  simp only [routePrefix, List.getElem_ofFn]

@[simp]
lemma routePrefix_zero (π : Fin T → Fin (n + 1)) (h0 : 0 ≤ T) :
    routePrefix π h0 = [] := by
  simp [routePrefix]

/-- Appending the next route node extends `routePrefix` by one step. -/
lemma routePrefix_append_singleton (π : Fin T → Fin (n + 1)) {k : ℕ} (hk : k + 1 ≤ T) :
    routePrefix π (Nat.le_of_succ_le hk) ++ [π ⟨k, hk⟩] = routePrefix π hk := by
  apply List.ext_getElem
  · simp [length_routePrefix]
  · intro i hi1 hi2
    simp only [List.length_append, length_routePrefix, List.length_singleton] at hi1
    rw [getElem_routePrefix]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik]), getElem_routePrefix]
    · have hieq : i = k := by omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp

lemma routePrefix_one (π : Fin T → Fin (n + 1)) (h1 : 1 ≤ T) :
    routePrefix π h1 = [π ⟨0, h1⟩] := by
  simpa using (routePrefix_append_singleton π h1).symm

/-- Auto-regressive route distribution starting at depot `0`:
`p(π) = 1_{π_1 = 0} ∏_{t=1}^{T-1} pCond(π_{1:t}, π_{t+1})`. -/
noncomputable def autoRegDist (hT : 1 ≤ T) (pCond : List (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (π : Fin T → Fin (n + 1)) : ℝ :=
  if π ⟨0, hT⟩ = 0 then
    ∏ t : Fin (T - 1),
      pCond (routePrefix π (k := t.1 + 1) (by omega)) (π ⟨t.1 + 1, by omega⟩)
  else 0

lemma autoRegDist_of_start_zero (hT : 1 ≤ T) (pCond : List (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {π : Fin T → Fin (n + 1)} (h0 : π ⟨0, hT⟩ = 0) :
    autoRegDist hT pCond π =
      ∏ t : Fin (T - 1),
        pCond (routePrefix π (k := t.1 + 1) (by omega)) (π ⟨t.1 + 1, by omega⟩) := by
  simp [autoRegDist, h0]

lemma autoRegDist_of_start_ne_zero (hT : 1 ≤ T) (pCond : List (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {π : Fin T → Fin (n + 1)} (h0 : π ⟨0, hT⟩ ≠ 0) :
    autoRegDist hT pCond π = 0 := by
  simp [autoRegDist, h0]

/-- Factorizing `autoRegDist` over a valid conditional policy yields a probability distribution
on `V^T`. -/
theorem isProbDist_autoRegDist :
    ∀ {T : ℕ} (hT : 1 ≤ T) (pCond : List (Fin (n + 1)) → Fin (n + 1) → ℝ),
      (∀ pref : List (Fin (n + 1)), 1 ≤ pref.length → pref.length < T → IsProbDist (pCond pref)) →
      IsProbDist (autoRegDist hT pCond)
  | 0, hT, _, _ => absurd hT (by omega)
  | 1, hT, pCond, _ => by
      rw [isProbDist_iff]
      refine ⟨fun π ↦ ?_, ?_⟩
      · unfold autoRegDist
        split_ifs <;> simp
      · have huniq : ∀ π : Fin 1 → Fin (n + 1),
            autoRegDist hT pCond π = if π = fun _ ↦ 0 then 1 else 0 := by
          intro π
          by_cases h0 : π ⟨0, hT⟩ = 0
          · have hEq : π = fun _ ↦ 0 := by
              funext i
              have hi : i = ⟨0, hT⟩ := Fin.ext (by omega)
              rw [hi, h0]
            rw [autoRegDist_of_start_zero hT pCond h0]
            simp [hEq]
          · have hNe : π ≠ fun _ ↦ 0 := fun h ↦ h0 (congrFun h ⟨0, hT⟩)
            rw [autoRegDist_of_start_ne_zero hT pCond h0]
            simp [hNe]
        simp [huniq]
  | T + 2, hT, pCond, hcond => by
      have hT' : 1 ≤ T + 1 := by omega
      have hih : IsProbDist (autoRegDist hT' pCond) :=
        isProbDist_autoRegDist hT' pCond fun pref h1 hlt ↦ hcond pref h1 (by omega)
      rw [isProbDist_iff]
      refine ⟨fun π ↦ ?_, ?_⟩
      · unfold autoRegDist
        split_ifs
        · exact Finset.prod_nonneg fun t _ ↦
            (hcond _ (by simp) (by simp; omega)).nonneg _
        · exact le_rfl
      · let e : (Fin (T + 2) → Fin (n + 1)) ≃ Fin (n + 1) × (Fin (T + 1) → Fin (n + 1)) :=
          (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ Fin (n + 1))).symm
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
        have hstep : ∀ (σ : Fin (T + 1) → Fin (n + 1)) (v : Fin (n + 1)),
            autoRegDist hT pCond (e.symm (v, σ)) =
              autoRegDist hT' pCond σ *
                pCond (routePrefix σ (k := T + 1) le_rfl) v := by
          intro σ v
          let π : Fin (T + 2) → Fin (n + 1) := Fin.snoc σ v
          have hsnoc : e.symm (v, σ) = π := rfl
          rw [hsnoc]
          have h0eq : π ⟨0, hT⟩ = σ ⟨0, hT'⟩ := by
            simp [π]
          by_cases h0 : σ ⟨0, hT'⟩ = 0
          · rw [autoRegDist_of_start_zero hT pCond (h0eq.trans h0),
              autoRegDist_of_start_zero hT' pCond h0]
            have hprod : ∏ t : Fin (T + 1),
                pCond (routePrefix π (k := t.1 + 1) (by omega)) (π ⟨t.1 + 1, by omega⟩) =
                (∏ t : Fin T,
                  pCond (routePrefix π (k := t.1 + 1) (by omega)) (π ⟨t.1 + 1, by omega⟩)) *
                  pCond (routePrefix π (k := T + 1) (by omega)) (π ⟨T + 1, by omega⟩) :=
              Fin.prod_univ_castSucc (fun t : Fin (T + 1) ↦
                pCond (routePrefix π (k := t.1 + 1) (by omega)) (π ⟨t.1 + 1, by omega⟩))
            refine hprod.trans ?_
            congr 1
            · refine Finset.prod_congr rfl fun t _ ↦ ?_
              have htT : t.1 < T := t.2
              have hpref : routePrefix π (k := t.1 + 1) (by omega) =
                  routePrefix σ (k := t.1 + 1) (by omega) := by
                simp only [routePrefix, π]
                congr 1
                funext i
                have hi : i.1 < T + 1 := by have := i.2; omega
                simp [Fin.snoc, hi]
              have hval : π ⟨t.1 + 1, by omega⟩ = σ ⟨t.1 + 1, by omega⟩ := by
                have hlt : t.1 + 1 < T + 1 := by omega
                simp [π, Fin.snoc, hlt]
              rw [hpref, hval]
            · have hpref : routePrefix π (k := T + 1) (by omega) =
                  routePrefix σ (k := T + 1) le_rfl := by
                simp only [routePrefix, π]
                congr 1
                funext i
                simp [Fin.snoc, i.2]
              have hval : π ⟨T + 1, by omega⟩ = v := by simp [π, Fin.snoc]
              rw [hpref, hval]
          · rw [autoRegDist_of_start_ne_zero hT pCond (by rwa [h0eq]),
              autoRegDist_of_start_ne_zero hT' pCond h0, zero_mul]
        simp_rw [hstep, ← Finset.mul_sum]
        have hsum1 : ∀ σ : Fin (T + 1) → Fin (n + 1),
            ∑ v : Fin (n + 1), pCond (routePrefix σ (k := T + 1) le_rfl) v = 1 :=
          fun σ ↦ (hcond _ (by simp) (by simp)).sum_eq_one
        simp_rw [hsum1, mul_one]
        exact hih.sum_eq_one

/-- Exact-mask conditional policy: applies `maskedSoftmax` to `P.potentialSet pref` whenever it is
nonempty, and falls back to uniform softmax on `Finset.univ` on unreachable empty prefixes. -/
noncomputable def RoutingProblem.exactMaskedCond (P : RoutingProblem n T J K)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ)
    (pref : List (Fin (n + 1))) (v : Fin (n + 1)) : ℝ :=
  by classical exact
    if (P.potentialSet pref).Nonempty then
      maskedSoftmax (P.potentialSet pref) (logits pref) v
    else
      maskedSoftmax Finset.univ (logits pref) v

lemma RoutingProblem.exactMaskedCond_of_nonempty (P : RoutingProblem n T J K)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ)
    {pref : List (Fin (n + 1))} (hne : (P.potentialSet pref).Nonempty) (v : Fin (n + 1)) :
    P.exactMaskedCond logits pref v = maskedSoftmax (P.potentialSet pref) (logits pref) v := by
  classical
  simp [RoutingProblem.exactMaskedCond, hne]

/-- For every prefix, `exactMaskedCond` is a valid probability distribution over `Fin (n + 1)`. -/
theorem RoutingProblem.isProbDist_exactMaskedCond (P : RoutingProblem n T J K)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) (pref : List (Fin (n + 1))) :
    IsProbDist (P.exactMaskedCond logits pref) := by
  classical
  unfold RoutingProblem.exactMaskedCond
  split_ifs with hne
  · exact isProbDist_maskedSoftmax hne (logits pref)
  · exact isProbDist_maskedSoftmax Finset.univ_nonempty (logits pref)

/-- The constrained auto-regressive model using the exact potential set `S(π_{1:t})` assigns
strictly positive probability to a route `π` iff `π` is feasible and starts at depot `0`. -/
theorem RoutingProblem.autoRegDist_exactMaskedCond_pos_iff (P : RoutingProblem n T J K)
    (hT : 1 < T) (hFeas0 : ∃ π ∈ P.feasibleSet, π ⟨0, Nat.zero_lt_of_lt hT⟩ = 0)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) (π : Fin T → Fin (n + 1)) :
    0 < autoRegDist (Nat.le_of_lt hT) (P.exactMaskedCond logits) π ↔
      π ∈ P.feasibleSet ∧ π ⟨0, Nat.zero_lt_of_lt hT⟩ = 0 := by
  have hT1 : 1 ≤ T := Nat.le_of_lt hT
  constructor
  · intro hpos
    by_cases h0 : π ⟨0, hT1⟩ = 0
    · rw [autoRegDist_of_start_zero hT1 _ h0] at hpos
      have hfac : ∀ t : Fin (T - 1),
          0 < P.exactMaskedCond logits (routePrefix π (k := t.1 + 1) (by omega))
            (π ⟨t.1 + 1, by omega⟩) := by
        intro t
        by_contra hle
        have hnn : ∀ s : Fin (T - 1),
            0 ≤ P.exactMaskedCond logits (routePrefix π (k := s.1 + 1) (by omega))
              (π ⟨s.1 + 1, by omega⟩) :=
          fun s ↦ (P.isProbDist_exactMaskedCond logits _).nonneg _
        have hzero : P.exactMaskedCond logits (routePrefix π (k := t.1 + 1) (by omega))
            (π ⟨t.1 + 1, by omega⟩) = 0 := le_antisymm (not_lt.mp hle) (hnn t)
        have hprod0 : ∏ s : Fin (T - 1),
            P.exactMaskedCond logits (routePrefix π (k := s.1 + 1) (by omega))
              (π ⟨s.1 + 1, by omega⟩) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) hzero
        linarith
      have hmem : ∀ (k : ℕ) (hk : k < T - 1),
          π ⟨k + 1, by omega⟩ ∈ P.potentialSet (routePrefix π (k := k + 1) (by omega)) := by
        intro k
        induction k with
        | zero =>
            intro hk
            have hne0 : (P.potentialSet (routePrefix π (k := 1) (by omega))).Nonempty := by
              have hpref0 : routePrefix π (k := 1) (by omega) = [0] := by
                simp [routePrefix, h0]
              rw [hpref0]
              exact (P.potentialSet_depot_nonempty_iff hT).mpr hFeas0
            have hf := hfac ⟨0, hk⟩
            classical
            simp only [RoutingProblem.exactMaskedCond, hne0, ↓reduceIte] at hf
            exact (maskedSoftmax_pos_iff _ _ _).mp hf
        | succ m ih =>
            intro hk
            have hprev := ih (by omega)
            have hne : (P.potentialSet (routePrefix π (k := m + 2) (by omega))).Nonempty := by
              rw [← routePrefix_append_singleton π (k := m + 1) (by omega)]
              exact (P.mem_potentialSet_iff_nonempty_append (by simp; omega) _).mp hprev
            have hf := hfac ⟨m + 1, hk⟩
            classical
            simp only [RoutingProblem.exactMaskedCond, hne, ↓reduceIte] at hf
            exact (maskedSoftmax_pos_iff _ _ _).mp hf
      have hlast := hmem (T - 2) (by omega)
      have hlen : (routePrefix π (k := T - 2 + 1) (by omega)).length + 1 = T := by
        simp; omega
      have hfeas := (P.mem_potentialSet_iff_last hlen _).mp hlast
      have hpiEq : (fun i : Fin T ↦
          (routePrefix π (k := T - 2 + 1) (by omega) ++
            [π ⟨T - 2 + 1, by omega⟩])[i.1]'(by simp; omega)) = π := by
        funext i
        have hfull : routePrefix π (k := T - 2 + 1) (by omega) ++
            [π ⟨T - 2 + 1, by omega⟩] = routePrefix π (k := T - 2 + 2) (by omega) :=
          routePrefix_append_singleton π (k := T - 2 + 1) (by omega)
        have hget : (routePrefix π (k := T - 2 + 1) (by omega) ++
            [π ⟨T - 2 + 1, by omega⟩])[i.1]'(by simp; omega) =
            (routePrefix π (k := T - 2 + 2) (by omega))[i.1]'(by simp; omega) := by
          congr 1
        rw [hget, getElem_routePrefix]
      rw [hpiEq] at hfeas
      exact ⟨hfeas, h0⟩
    · rw [autoRegDist_of_start_ne_zero hT1 _ h0] at hpos
      exact absurd hpos (lt_irrefl 0)
  · rintro ⟨hπC, h0⟩
    rw [autoRegDist_of_start_zero hT1 _ h0]
    refine Finset.prod_pos fun t _ ↦ ?_
    have hmem : π ⟨t.1 + 1, by omega⟩ ∈
        P.potentialSet (routePrefix π (k := t.1 + 1) (by omega)) := by
      rw [P.mem_potentialSet_iff]
      refine ⟨π, hπC, (routeExtends_append_singleton_iff _ _ π).mpr ?_⟩
      exact ⟨by simp; omega, routeExtends_routePrefix π (k := t.1 + 1) (by omega), by simp⟩
    have hne : (P.potentialSet (routePrefix π (k := t.1 + 1) (by omega))).Nonempty :=
      ⟨_, hmem⟩
    classical
    simp only [RoutingProblem.exactMaskedCond, hne, ↓reduceIte]
    exact (maskedSoftmax_pos_iff _ _ _).mpr hmem

end MaskedAutoregressive

end Papers.arxiv_2505_17938

end
