module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2505_20927.PerformanceBounds

import PaperLib.Optimization.Conic.DiagDominantCone.Basic

/-!
# Tractable Robust Reformulations and Piecewise-Affine MPC Rollout Modeling

Formalization of Sections V.A and V.B.1 of Francesco Cordiano, Matin Jafarian, and Bart De
Schutter, *"Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
for Chance-Constrained Optimization"* (`arXiv:2505.20927v1`), under standard Lean axioms
(Lipschitz constants and uncertainty partitioning constructions continue in
`Papers.arxiv_2505_20927.PwaPartitioning`):

1. **Tractable robust constraints and greedy cell selection (Section V.A)**:
   Bauer's extreme-point reformulation for continuous convex functions on compact convex cells,
   finite-vertex convex-hull equivalence, coordinatewise monotone box reformulation, uniform
   Lipschitz constraint tightening, and greedy probability-ordered cell-prefix selection with
   prefix-sum optimality under antitone ordering.
2. **Discrete-time PWA system rollout and stacked MPC formulation (Section V.B.1)**:
   modewise affine dynamics, horizon trajectories via `Dynamics.stateRollout`, stacked block
   operators `pwaStateMat`, `pwaInputMat`, `pwaDisturbanceMat`, and propagated affine offset
   `pwaOffsetVec`, exact equivalence between stacked affine trajectories and `pwaModeRollout`,
   equivalence between nonlinear PWA trajectories and mode-sequence disjunctions, and exact
   reduction of chance-constrained PWA optimal control to `chanceFeasibleSet`.

## Main declarations

- `Papers.arxiv_2505_20927.forall_le_zero_iff_extremePoints`,
  `Papers.arxiv_2505_20927.isCellRobustSatisfied_iff_extremePoints`,
  `Papers.arxiv_2505_20927.forall_convexHull_le_zero_iff`,
  `Papers.arxiv_2505_20927.isCellRobustSatisfied_convexHull_iff`,
  `Papers.arxiv_2505_20927.forall_pi_Icc_le_zero_iff_of_monotone`,
  `Papers.arxiv_2505_20927.forall_le_zero_of_lipschitz_tightening`,
  `Papers.arxiv_2505_20927.greedyCellSubset`, `Papers.arxiv_2505_20927.greedyFeasibleSet`,
  `Papers.arxiv_2505_20927.greedyFeasibleSet_subset_partitionFeasibleSet`,
  `Papers.arxiv_2505_20927.sum_le_sum_greedyCellSubset_of_antitone`.
- `Papers.arxiv_2505_20927.pwaModeStep`, `Papers.arxiv_2505_20927.pwaModeRollout`,
  `Papers.arxiv_2505_20927.pwaSysRollout`, `Papers.arxiv_2505_20927.pwaTransBlock`,
  `Papers.arxiv_2505_20927.pwaStateMat`, `Papers.arxiv_2505_20927.pwaInputMat`,
  `Papers.arxiv_2505_20927.pwaDisturbanceMat`, `Papers.arxiv_2505_20927.pwaOffsetVec`,
  `Papers.arxiv_2505_20927.stackVec_pwaModeRollout_eq`,
  `Papers.arxiv_2505_20927.exists_counterexample_raw_pwa_offset`,
  `Papers.arxiv_2505_20927.IsPwaDynamicsOn`,
  `Papers.arxiv_2505_20927.pwaSysRollout_mem_iff_exists_modeSeq`,
  `Papers.arxiv_2505_20927.mem_pwaOcpChanceFeasible_iff`.

## Source correspondence

- `root.tex`:
  - Section V.A (`\label{sec:discussions}`, `\eqref{eq:constr_recap}`, lines 561–571):
    `forall_le_zero_iff_extremePoints`, `isCellRobustSatisfied_iff_extremePoints`,
    `forall_convexHull_le_zero_iff`, `forall_pi_Icc_le_zero_iff_of_monotone`,
    `forall_le_zero_of_lipschitz_tightening`, `greedyCellSubset`, `greedyFeasibleSet`,
    `greedyFeasibleSet_subset_partitionFeasibleSet`, `sum_le_sum_greedyCellSubset_of_antitone`.
  - Section V.B.1 (`\label{subsec:pwa_details}`, `\eqref{eq:pwa_sys}`–`\eqref{ocp}`,
    lines 578–644): `pwaModeStep`, `pwaModeRollout`, `pwaSysRollout`, `pwaStateMat`,
    `pwaInputMat`, `pwaDisturbanceMat`, `pwaOffsetVec`, `stackVec_pwaModeRollout_eq`,
    `IsPwaDynamicsOn`, `pwaSysRollout_mem_iff_exists_modeSeq`, `mem_pwaOcpChanceFeasible_iff`.

## Formalization notes

In `arXiv:2505.20927v1`, Section V.B.1 contains two discrepancies:

1. **Stacked affine offset $\boldsymbol{v}_h$ (Section V.B.1, p. 6, line 604)**:
   For $\boldsymbol{s}_t = [s_t^\top \ \dots \ s_{t+N_{\mathrm{pred}}}^\top]^\top \in
   \mathbb{R}^{(N_{\mathrm{pred}}+1) n_s}$, the unpropagated vector
   $[v_{h_0}^\top \ \dots \ v_{h_{N_{\mathrm{pred}}-1}}^\top]^\top$ has dimension
   $N_{\mathrm{pred}} n_s$ rather than $(N_{\mathrm{pred}}+1) n_s$ and omits both the initial
   $0_{n_s}$ block at step $0$ and the lower-triangular transition propagation
   $\sum_{j=0}^{k-1} (\prod_{r=j+1}^{k-1} A_{h_r}) v_{h_j}$ (`pwaOffsetVec`); see
   `exists_counterexample_raw_pwa_offset` and `stackVec_pwaModeRollout_eq`.
2. **Mode-sequence count $m^{N_{\mathrm{pred}}}$ vs $m^{N_{\mathrm{pred}}-1}$ (Section V.B.1,
   p. 6, lines 626 and 643)**:
   A horizon-$N_{\mathrm{pred}}$ mode sequence $(h_0, \dots, h_{N_{\mathrm{pred}}-1})$ over $m$
   modes has $m^{N_{\mathrm{pred}}}$ sequences (`card_modeSeq`,
   `exists_modeSeq_card_ne_pred_pow`).
-/

@[expose] public section

noncomputable section

open Bornology Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_20927

/-! ### 1. Robust constraint tractability and greedy cell selection (Section V.A) -/

section TractabilityAndGreedy

/-- **Bauer extreme-point reformulation**: on a compact subset `s` of a Hausdorff locally convex
real topological vector space, a continuous convex function `f` is nonpositive throughout `s` if
and only if it is nonpositive at every extreme point of `s`. -/
theorem forall_le_zero_iff_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {s : Set E} {f : E → ℝ} (hs : IsCompact s)
    (hconv : ConvexOn ℝ s f) (hcont : ContinuousOn f s) :
    (∀ θ ∈ s, f θ ≤ 0) ↔ ∀ v ∈ s.extremePoints ℝ, f v ≤ 0 := by
  refine ⟨fun h v hv ↦ h v (extremePoints_subset hv), fun h ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨v₀, hv₀, hmax⟩ :=
      PaperLib.IsCompact.exists_mem_extremePoints_isMaxOn_of_convexOn hs hne hconv hcont
    exact fun θ hθ ↦ (hmax hθ).trans (h v₀ hv₀)

/-- Disjunctive cell robust satisfaction `IsCellRobustSatisfied` reduces to extreme points when
`Dcell j` is compact and every branch `g h x` is convex and continuous on `Dcell j`. -/
theorem isCellRobustSatisfied_iff_extremePoints {K Z : ℕ} {X E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {Dcell : Fin K → Set E} {g : Fin Z → X → E → ℝ} {x : X} {j : Fin K}
    (hcomp : IsCompact (Dcell j)) (hconv : ∀ h : Fin Z, ConvexOn ℝ (Dcell j) (g h x))
    (hcont : ∀ h : Fin Z, ContinuousOn (g h x) (Dcell j)) :
    IsCellRobustSatisfied Dcell g x j ↔
      ∃ h : Fin Z, ∀ v ∈ (Dcell j).extremePoints ℝ, g h x v ≤ 0 :=
  exists_congr fun h ↦ forall_le_zero_iff_extremePoints hcomp (hconv h) (hcont h)

/-- **Convex-hull vertex reformulation**: a function `f` that is convex on `convexHull ℝ V` is
nonpositive on `convexHull ℝ V` if and only if `f v ≤ 0` for every generator `v ∈ V`. -/
theorem forall_convexHull_le_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Set E} {f : E → ℝ} (hconv : ConvexOn ℝ (_root_.convexHull ℝ V) f) :
    (∀ θ ∈ _root_.convexHull ℝ V, f θ ≤ 0) ↔ ∀ v ∈ V, f v ≤ 0 := by
  refine ⟨fun h v hv ↦ h v (subset_convexHull ℝ V hv), fun h ↦ ?_⟩
  let S : Set E := {θ ∈ _root_.convexHull ℝ V | f θ ≤ 0}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨(convex_convexHull ℝ V) hx.1 hy.1 ha hb hab, ?_⟩
    have hle := hconv.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hle
    nlinarith [hx.2, hy.2]
  have hsub : _root_.convexHull ℝ V ⊆ S :=
    convexHull_min (fun v hv ↦ ⟨subset_convexHull ℝ V hv, h v hv⟩) hS_conv
  exact fun θ hθ ↦ (hsub hθ).2

/-- Finite-vertex polytope specialization of `IsCellRobustSatisfied` for cells
`convexHull ℝ (V j : Set E)`. -/
theorem isCellRobustSatisfied_convexHull_iff {K Z : ℕ} {X E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Fin K → Finset E) {g : Fin Z → X → E → ℝ} {x : X} {j : Fin K}
    (hconv : ∀ h : Fin Z, ConvexOn ℝ (_root_.convexHull ℝ (V j : Set E)) (g h x)) :
    IsCellRobustSatisfied (fun k ↦ _root_.convexHull ℝ (V k : Set E)) g x j ↔
      ∃ h : Fin Z, ∀ v ∈ V j, g h x v ≤ 0 :=
  exists_congr fun h ↦ by
    simpa using forall_convexHull_le_zero_iff (V := (V j : Set E)) (hconv h)

/-- **Coordinatewise monotone box reformulation**: on a nonempty coordinate box
`Set.pi Set.univ (fun i ↦ Icc (lo i) (hi i))` (`lo ≤ hi`), any monotone function `f` is
nonpositive throughout the box if and only if `f hi ≤ 0`. -/
theorem forall_pi_Icc_le_zero_iff_of_monotone {ι : Type*} {lo hi : ι → ℝ} (hle : lo ≤ hi)
    {f : (ι → ℝ) → ℝ} (hmono : Monotone f) :
    (∀ θ ∈ Set.pi Set.univ (fun i ↦ Set.Icc (lo i) (hi i)), f θ ≤ 0) ↔ f hi ≤ 0 := by
  refine ⟨fun h ↦ h hi fun i _ ↦ ⟨hle i, le_rfl⟩, fun h θ hθ ↦ ?_⟩
  exact (hmono fun i ↦ (hθ i (Set.mem_univ i)).2).trans h

/-- **Lipschitz constraint tightening**: if `θ ↦ f θ` is `L`-Lipschitz on `S` (`0 ≤ L`) and `S`
lies within radius `r` of `θ_rep ∈ S`, then `f θ_rep + L * r ≤ 0` implies `f θ ≤ 0` on `S`. -/
theorem forall_le_zero_of_lipschitz_tightening {Y : Type*} [PseudoMetricSpace Y]
    {S : Set Y} {f : Y → ℝ} {L r : ℝ} {θ_rep : Y} (hL : 0 ≤ L) (hrep : θ_rep ∈ S)
    (hrad : ∀ θ ∈ S, dist θ θ_rep ≤ r)
    (hlip : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, |f θ₁ - f θ₂| ≤ L * dist θ₁ θ₂)
    (htight : f θ_rep + L * r ≤ 0) :
    ∀ θ ∈ S, f θ ≤ 0 := fun θ hθ ↦ by
  have h1 := (le_abs_self (f θ - f θ_rep)).trans (hlip θ hθ θ_rep hrep)
  have h2 := mul_le_mul_of_nonneg_left (hrad θ hθ) hL
  linarith

/-- Cell-level corollary of `forall_le_zero_of_lipschitz_tightening` for `IsCellRobustSatisfied`. -/
theorem isCellRobustSatisfied_of_lipschitz_tightening {K Z : ℕ} {X Y : Type*}
    [PseudoMetricSpace Y] {Dcell : Fin K → Set Y} {g : Fin Z → X → Y → ℝ} {L r : ℝ}
    {htheta : Fin K → Y} {x : X} {j : Fin K} {h : Fin Z} (hL : 0 ≤ L)
    (hrep : htheta j ∈ Dcell j) (hrad : ∀ θ ∈ Dcell j, dist θ (htheta j) ≤ r)
    (hlip : ∀ θ₁ ∈ Dcell j, ∀ θ₂ ∈ Dcell j, |g h x θ₁ - g h x θ₂| ≤ L * dist θ₁ θ₂)
    (htight : g h x (htheta j) + L * r ≤ 0) :
    IsCellRobustSatisfied Dcell g x j :=
  ⟨h, forall_le_zero_of_lipschitz_tightening hL hrep hrad hlip htight⟩

/-- Greedy prefix of `m_sel` cells along an ordering permutation `σ : Equiv.Perm (Fin K)`. -/
def greedyCellSubset {K : ℕ} (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun j ↦ (σ.symm j : ℕ) < m_sel

/-- Definitional unfolding of `greedyCellSubset`. -/
theorem greedyCellSubset_def {K : ℕ} (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) :
    greedyCellSubset σ m_sel = Finset.univ.filter (fun j ↦ (σ.symm j : ℕ) < m_sel) := rfl

/-- Membership characterization for `greedyCellSubset`. -/
@[simp, grind =]
theorem mem_greedyCellSubset_iff {K : ℕ} (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) (j : Fin K) :
    j ∈ greedyCellSubset σ m_sel ↔ (σ.symm j : ℕ) < m_sel := by
  simp [greedyCellSubset]

/-- Exact cardinality `min m_sel K` of `greedyCellSubset σ m_sel`. -/
theorem card_greedyCellSubset {K : ℕ} (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) :
    (greedyCellSubset σ m_sel).card = min m_sel K := by
  have heq : (greedyCellSubset σ m_sel).card =
      (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < m_sel).card := by
    refine Finset.card_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ σ.symm.injective h) fun i hi ↦ ⟨σ i, ?_, σ.symm_apply_apply i⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_greedyCellSubset_iff σ m_sel j).mp hj⟩
    · simp [(Finset.mem_filter.mp hi).2]
  rw [heq]
  by_cases hm : m_sel ≤ K
  · rw [Nat.min_eq_left hm]
    let f : {p // p ∈ Finset.range m_sel} → Fin K :=
      fun p ↦ ⟨p.1, lt_of_lt_of_le (Finset.mem_range.mp p.2) hm⟩
    have hbij : (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < m_sel) =
        (Finset.range m_sel).attach.image f := by
      ext ⟨v, hv⟩
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.mk.injEq]
      exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨w, hw, he⟩ ↦ he ▸ hw⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Finset.card_range]
  · rw [Nat.min_eq_right (le_of_not_ge hm)]
    have huniv : (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < m_sel) = Finset.univ := by
      ext i; simp [lt_of_lt_of_le i.isLt (le_of_not_ge hm)]
    rw [huniv, Finset.card_fin]

/-- Suboptimal inner feasible set enforcing `IsCellRobustSatisfied` on the fixed prefix
`greedyCellSubset σ m_sel`. -/
def greedyFeasibleSet {K Z : ℕ} {X Y : Type*} (𝒳 : Set X) (Dcell : Fin K → Set Y)
    (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) (g : Fin Z → X → Y → ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ j ∈ greedyCellSubset σ m_sel, IsCellRobustSatisfied Dcell g x j}

/-- Definitional unfolding of `greedyFeasibleSet`. -/
theorem greedyFeasibleSet_def {K Z : ℕ} {X Y : Type*} (𝒳 : Set X) (Dcell : Fin K → Set Y)
    (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) (g : Fin Z → X → Y → ℝ) :
    greedyFeasibleSet 𝒳 Dcell σ m_sel g =
      {x ∈ 𝒳 | ∀ j ∈ greedyCellSubset σ m_sel, IsCellRobustSatisfied Dcell g x j} := rfl

/-- Membership characterization for `greedyFeasibleSet`. -/
@[simp, grind =]
theorem mem_greedyFeasibleSet_iff {K Z : ℕ} {X Y : Type*} (𝒳 : Set X) (Dcell : Fin K → Set Y)
    (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) (g : Fin Z → X → Y → ℝ) (x : X) :
    x ∈ greedyFeasibleSet 𝒳 Dcell σ m_sel g ↔
      x ∈ 𝒳 ∧ ∀ j ∈ greedyCellSubset σ m_sel, IsCellRobustSatisfied Dcell g x j := Iff.rfl

/-- **Greedy feasibility inclusion**: when `hp ≥ 0` and the selected prefix `greedyCellSubset σ
m_sel` accumulates weight at least `1 - ε`, every point in `greedyFeasibleSet` lies in
`partitionFeasibleSet`. -/
theorem greedyFeasibleSet_subset_partitionFeasibleSet {K Z : ℕ} {X Y : Type*}
    (𝒳 : Set X) (Dcell : Fin K → Set Y) {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j)
    (σ : Equiv.Perm (Fin K)) (m_sel : ℕ) (g : Fin Z → X → Y → ℝ) {ε : ℝ}
    (hcov : 1 - ε ≤ ∑ j ∈ greedyCellSubset σ m_sel, hp j) :
    greedyFeasibleSet 𝒳 Dcell σ m_sel g ⊆ partitionFeasibleSet 𝒳 Dcell hp g ε := by
  classical
  rintro x ⟨hx𝒳, hrob⟩
  rw [mem_partitionFeasibleSet_iff]
  refine ⟨hx𝒳, hcov.trans ?_⟩
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrob j hj⟩) (fun j _ _ ↦ hhp j)

/-- **Greedy suboptimality bound**: under the hypotheses of
`greedyFeasibleSet_subset_partitionFeasibleSet`, the optimal value of $\mathrm{PP}_\varepsilon$ is
at most the infimum of `partitionObj` over `greedyFeasibleSet`. -/
theorem partitionOptVal_le_greedyOptVal {K Z : ℕ} {X Y : Type*}
    (𝒳 : Set X) (Dcell : Fin K → Set Y) {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j)
    (htheta : Fin K → Y) (J : X → Y → ℝ) (σ : Equiv.Perm (Fin K)) (m_sel : ℕ)
    (g : Fin Z → X → Y → ℝ) {ε : ℝ} (hcov : 1 - ε ≤ ∑ j ∈ greedyCellSubset σ m_sel, hp j)
    (hne : (greedyFeasibleSet 𝒳 Dcell σ m_sel g).Nonempty)
    (hbdd : BddBelow (partitionObj hp htheta J '' partitionFeasibleSet 𝒳 Dcell hp g ε)) :
    partitionOptVal 𝒳 Dcell hp htheta J g ε ≤
      sInf (partitionObj hp htheta J '' greedyFeasibleSet 𝒳 Dcell σ m_sel g) :=
  csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (greedyFeasibleSet_subset_partitionFeasibleSet 𝒳 Dcell hhp σ m_sel g hcov))

/-- **Optimality of decreasing-probability greedy selection**: if `σ` orders `hp` in nonincreasing
order (`Antitone (hp ∘ σ)`) and `hp ≥ 0`, then `greedyCellSubset σ m_sel` maximizes `∑ j ∈ S, hp j`
among all subsets `S : Finset (Fin K)` of cardinality at most `m_sel`. -/
theorem sum_le_sum_greedyCellSubset_of_antitone {K : ℕ} {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j)
    {σ : Equiv.Perm (Fin K)} (hanti : Antitone (hp ∘ σ)) {m_sel : ℕ} {S : Finset (Fin K)}
    (hcard : S.card ≤ m_sel) :
    ∑ j ∈ S, hp j ≤ ∑ j ∈ greedyCellSubset σ m_sel, hp j := by
  classical
  set G := greedyCellSubset σ m_sel
  by_cases hm : K ≤ m_sel
  · have hG_univ : G = Finset.univ := by
      ext j; simp [G, lt_of_lt_of_le (σ.symm j).isLt hm]
    rw [hG_univ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ ↦ hhp j)
  · have hG_card : G.card = m_sel := by
      rw [card_greedyCellSubset, Nat.min_eq_left (le_of_not_ge hm)]
    rcases Nat.eq_zero_or_pos m_sel with rfl | hm_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      rw [hS0, Finset.sum_empty]; exact Finset.sum_nonneg fun j _ ↦ hhp j
    · let piv : Fin K :=
        ⟨m_sel - 1, lt_of_lt_of_le (Nat.sub_lt hm_pos Nat.one_pos) (lt_of_not_ge hm).le⟩
      have h_in_G : ∀ j ∈ G \ S, hp (σ piv) ≤ hp j := fun j hj ↦ by
        have hlt : (σ.symm j : ℕ) < m_sel :=
          (mem_greedyCellSubset_iff σ m_sel j).mp (Finset.mem_sdiff.mp hj).1
        have hle_fin : σ.symm j ≤ piv := Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt)
        simpa using hanti hle_fin
      have h_out_G : ∀ j ∈ S \ G, hp j ≤ hp (σ piv) := fun j hj ↦ by
        have hge : m_sel ≤ (σ.symm j : ℕ) :=
          not_lt.mp ((mem_greedyCellSubset_iff σ m_sel j).not.mp (Finset.mem_sdiff.mp hj).2)
        have hle_fin : piv ≤ σ.symm j := Fin.le_def.mpr (le_trans (Nat.sub_le m_sel 1) hge)
        simpa using hanti hle_fin
      have hcard_diff : (S \ G).card ≤ (G \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S G
        have h2 := Finset.card_sdiff_add_card_inter G S
        rw [Finset.inter_comm] at h2; omega
      have hsum_diff : ∑ j ∈ S \ G, hp j ≤ ∑ j ∈ G \ S, hp j := calc
        ∑ j ∈ S \ G, hp j ≤ ∑ _j ∈ S \ G, hp (σ piv) := Finset.sum_le_sum h_out_G
        _ = ((S \ G).card : ℝ) * hp (σ piv) := by simp [Finset.sum_const]
        _ ≤ ((G \ S).card : ℝ) * hp (σ piv) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) (hhp (σ piv))
        _ = ∑ _j ∈ G \ S, hp (σ piv) := by simp [Finset.sum_const]
        _ ≤ ∑ j ∈ G \ S, hp j := Finset.sum_le_sum h_in_G
      have hS_decomp : ∑ j ∈ S \ G, hp j + ∑ j ∈ S ∩ G, hp j = ∑ j ∈ S, hp j := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S G), Finset.sdiff_union_inter]
      have hG_decomp : ∑ j ∈ G \ S, hp j + ∑ j ∈ S ∩ G, hp j = ∑ j ∈ G, hp j := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter G S),
          Finset.sdiff_union_inter]
      linarith

end TractabilityAndGreedy

/-! ### 2. Discrete-time PWA system rollout and compact stacked MPC formulation (Section V.B.1) -/

section PwaModeling

/-- Flatten a horizon-indexed vector sequence `Fin N → Fin d → ℝ` into `Fin (N * d) → ℝ` via
`finProdFinEquiv`. -/
def stackVec {N d : ℕ} (w : Fin N → Fin d → ℝ) (p : Fin (N * d)) : ℝ :=
  w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Unpack a stacked vector `Fin (N * d) → ℝ` into `Fin N → Fin d → ℝ` via `finProdFinEquiv`. -/
def unstackVec {N d : ℕ} (v : Fin (N * d) → ℝ) (k : Fin N) (i : Fin d) : ℝ :=
  v (finProdFinEquiv (k, i))

theorem stackVec_def {N d : ℕ} (w : Fin N → Fin d → ℝ) (p : Fin (N * d)) :
    stackVec w p = w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

theorem unstackVec_def {N d : ℕ} (v : Fin (N * d) → ℝ) (k : Fin N) (i : Fin d) :
    unstackVec v k i = v (finProdFinEquiv (k, i)) := rfl

@[simp, grind =]
theorem stackVec_finProdFinEquiv {N d : ℕ} (w : Fin N → Fin d → ℝ) (k : Fin N) (i : Fin d) :
    stackVec w (finProdFinEquiv (k, i)) = w k i := by simp [stackVec]

@[simp, grind =]
theorem unstackVec_stackVec {N d : ℕ} (w : Fin N → Fin d → ℝ) : unstackVec (stackVec w) = w := by
  ext k i; simp [unstackVec]

@[simp, grind =]
theorem stackVec_unstackVec {N d : ℕ} (v : Fin (N * d) → ℝ) : stackVec (unstackVec v) = v := by
  ext p
  change v (finProdFinEquiv (finProdFinEquiv.symm p)) = v p
  rw [finProdFinEquiv.apply_symm_apply]

/-- Single-step affine transition $A_l s + B_l u + v_l + C_l \eta$ in mode `l : Fin m`. -/
def pwaModeStep {m n_s n_u n_η : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (l : Fin m) (s : Fin n_s → ℝ) (u : Fin n_u → ℝ) (η : Fin n_η → ℝ) : Fin n_s → ℝ :=
  A l *ᵥ s + B l *ᵥ u + v l + C l *ᵥ η

theorem pwaModeStep_def {m n_s n_u n_η : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (l : Fin m) (s : Fin n_s → ℝ) (u : Fin n_u → ℝ) (η : Fin n_η → ℝ) :
    pwaModeStep A B C v l s u η = A l *ᵥ s + B l *ᵥ u + v l + C l *ᵥ η := rfl

/-- State-only polyhedral region lifted to the joint `(s, u, η)` space. -/
def stateOnlyRegions {m n_s n_u n_η : ℕ} (Ω_s : Fin m → Set (Fin n_s → ℝ)) (l : Fin m) :
    Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ)) :=
  {p | p.1 ∈ Ω_s l}

@[simp, grind =]
theorem mem_stateOnlyRegions_iff {m n_s n_u n_η : ℕ} (Ω_s : Fin m → Set (Fin n_s → ℝ))
    (l : Fin m) (p : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ)) :
    p ∈ stateOnlyRegions Ω_s l ↔ p.1 ∈ Ω_s l := Iff.rfl

/-- Discrete-time state trajectory along a prescribed mode sequence `h : Fin N_pred → Fin m`,
defined via `Dynamics.stateRollout`. -/
def pwaModeRollout {m n_s n_u n_η N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ)
    (k : Fin (N_pred + 1)) : Fin n_s → ℝ :=
  Dynamics.stateRollout
    (fun t s p ↦ if ht : t < N_pred then pwaModeStep A B C v (h ⟨t, ht⟩) s p.1 p.2 else s)
    s₀ (fun t ↦ if ht : t < N_pred then (u ⟨t, ht⟩, η ⟨t, ht⟩) else (0, 0)) k.val

theorem pwaModeRollout_def {m n_s n_u n_η N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ)
    (k : Fin (N_pred + 1)) :
    pwaModeRollout A B C v h s₀ u η k =
      Dynamics.stateRollout
        (fun t s p ↦ if ht : t < N_pred then pwaModeStep A B C v (h ⟨t, ht⟩) s p.1 p.2 else s)
        s₀ (fun t ↦ if ht : t < N_pred then (u ⟨t, ht⟩, η ⟨t, ht⟩) else (0, 0)) k.val := rfl

@[simp, grind =]
theorem pwaModeRollout_zero {m n_s n_u n_η N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ) :
    pwaModeRollout A B C v h s₀ u η 0 = s₀ := rfl

@[simp, grind =]
theorem pwaModeRollout_succ {m n_s n_u n_η N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ) (k : Fin N_pred) :
    pwaModeRollout A B C v h s₀ u η k.succ =
      pwaModeStep A B C v (h k) (pwaModeRollout A B C v h s₀ u η k.castSucc) (u k) (η k) := by
  simp only [pwaModeRollout, Fin.val_succ, Dynamics.stateRollout_succ, dite_eq_left k.isLt,
    Fin.eta, Fin.val_castSucc]

/-- Closed-loop nonlinear state trajectory under a joint state-input-disturbance transition law `f`,
defined via `Dynamics.stateRollout`. -/
def pwaSysRollout {n_s n_u n_η N_pred : ℕ}
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ)
    (k : Fin (N_pred + 1)) : Fin n_s → ℝ :=
  Dynamics.stateRollout (fun _ s p ↦ f (s, p.1, p.2)) s₀
    (fun t ↦ if ht : t < N_pred then (u ⟨t, ht⟩, η ⟨t, ht⟩) else (0, 0)) k.val

theorem pwaSysRollout_def {n_s n_u n_η N_pred : ℕ}
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ)
    (k : Fin (N_pred + 1)) :
    pwaSysRollout f s₀ u η k =
      Dynamics.stateRollout (fun _ s p ↦ f (s, p.1, p.2)) s₀
        (fun t ↦ if ht : t < N_pred then (u ⟨t, ht⟩, η ⟨t, ht⟩) else (0, 0)) k.val := rfl

@[simp, grind =]
theorem pwaSysRollout_zero {n_s n_u n_η N_pred : ℕ}
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ) :
    pwaSysRollout f s₀ u η 0 = s₀ := rfl

@[simp, grind =]
theorem pwaSysRollout_succ {n_s n_u n_η N_pred : ℕ}
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ)
    (k : Fin N_pred) :
    pwaSysRollout f s₀ u η k.succ = f (pwaSysRollout f s₀ u η k.castSucc, u k, η k) := by
  simp only [pwaSysRollout, Fin.val_succ, Dynamics.stateRollout_succ, dite_eq_left k.isLt,
    Fin.eta, Fin.val_castSucc]

/-- Recursive helper computing the ordered state-transition product $\prod_{r=j}^{k-1} A_{h_r}$. -/
def pwaTransAux {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (h : Fin N_pred → Fin m) (j : ℕ) :
    ∀ r : ℕ, r ≤ N_pred → Matrix (Fin n_s) (Fin n_s) ℝ
  | 0, _ => 1
  | r + 1, hr => if j ≤ r then A (h ⟨r, hr⟩) * pwaTransAux A h j r (Nat.le_of_succ_le hr) else 1

/-- State-transition product $\prod_{r=j}^{k-1} A_{h_r}$ (ordered with $A_{h_{k-1}}$ on the left)
from time `j` to `k : Fin (N_pred + 1)`. -/
def pwaTransBlock {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (h : Fin N_pred → Fin m) (j : ℕ)
    (k : Fin (N_pred + 1)) : Matrix (Fin n_s) (Fin n_s) ℝ :=
  pwaTransAux A h j k.val (Nat.le_of_lt_succ k.isLt)

@[simp, grind =]
theorem pwaTransBlock_zero {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (h : Fin N_pred → Fin m) (j : ℕ) :
    pwaTransBlock A h j 0 = 1 := rfl

@[simp, grind =]
theorem pwaTransBlock_succ {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (h : Fin N_pred → Fin m) (j : ℕ)
    (r : Fin N_pred) :
    pwaTransBlock A h j r.succ =
      if j ≤ r.val then A (h r) * pwaTransBlock A h j r.castSucc else 1 := rfl

/-- Strictly lower-triangular block $(\prod_{r=j+1}^{k-1} A_{h_r}) M_{h_j}$ (zero for $j \ge k$).
-/
def pwaPropBlock {m n_s d N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (M : Fin m → Matrix (Fin n_s) (Fin d) ℝ)
    (h : Fin N_pred → Fin m) (k : Fin (N_pred + 1)) (j : Fin N_pred) :
    Matrix (Fin n_s) (Fin d) ℝ :=
  if j.val < k.val then pwaTransBlock A h (j.val + 1) k * M (h j) else 0

/-- Definitional unfolding of `pwaPropBlock`. -/
theorem pwaPropBlock_def {m n_s d N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (M : Fin m → Matrix (Fin n_s) (Fin d) ℝ)
    (h : Fin N_pred → Fin m) (k : Fin (N_pred + 1)) (j : Fin N_pred) :
    pwaPropBlock A M h k j =
      if j.val < k.val then pwaTransBlock A h (j.val + 1) k * M (h j) else 0 := rfl

private lemma sum_pwaPropBlock_zero_mulVec {m n_s d N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (M : Fin m → Matrix (Fin n_s) (Fin d) ℝ)
    (h : Fin N_pred → Fin m) (w : Fin N_pred → Fin d → ℝ) :
    (∑ j : Fin N_pred, pwaPropBlock A M h 0 j *ᵥ w j) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by simp [pwaPropBlock]

private lemma sum_pwaPropBlock_succ_mulVec {m n_s d N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (M : Fin m → Matrix (Fin n_s) (Fin d) ℝ)
    (h : Fin N_pred → Fin m) (w : Fin N_pred → Fin d → ℝ) (r : Fin N_pred) :
    (∑ j : Fin N_pred, pwaPropBlock A M h r.succ j *ᵥ w j) =
      A (h r) *ᵥ (∑ j : Fin N_pred, pwaPropBlock A M h r.castSucc j *ᵥ w j) +
        M (h r) *ᵥ w r := by
  have hterm : ∀ j : Fin N_pred,
      pwaPropBlock A M h r.succ j *ᵥ w j =
        A (h r) *ᵥ (pwaPropBlock A M h r.castSucc j *ᵥ w j) +
          if j = r then M (h r) *ᵥ w r else 0 := fun j ↦ by
    rcases lt_trichotomy j.val r.val with hlt | heq | hgt
    · have hne : j ≠ r := fun e ↦ hlt.ne (congrArg Fin.val e)
      simp only [pwaPropBlock, Fin.val_succ, Fin.val_castSucc,
        ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt, pwaTransBlock_succ,
        ite_eq_left (Nat.succ_le_of_lt hlt), Matrix.mul_assoc, Matrix.mulVec_mulVec,
        ite_eq_right hne, add_zero]
    · obtain rfl : j = r := Fin.ext heq
      simp only [pwaPropBlock, Fin.val_succ, Fin.val_castSucc,
        ite_eq_left (Nat.lt_succ_self j.val), ite_eq_right (lt_irrefl j.val), pwaTransBlock_succ,
        ite_eq_right (Nat.not_succ_le_self j.val), Matrix.one_mul, Matrix.zero_mulVec,
        Matrix.mulVec_zero, zero_add, ite_true]
    · have hne : j ≠ r := fun e ↦ hgt.ne' (congrArg Fin.val e)
      have hn1 : ¬ (j.val < r.val + 1) := not_lt.mpr (Nat.succ_le_of_lt hgt)
      simp only [pwaPropBlock, Fin.val_succ, Fin.val_castSucc, ite_eq_right hn1,
        ite_eq_right (not_lt.mpr hgt.le), Matrix.zero_mulVec, Matrix.mulVec_zero,
        ite_eq_right hne, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, ← Matrix.mulVec_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Stacked free-response state matrix $\boldsymbol{F}_h \in \mathbb{R}^{(N_{\mathrm{pred}}+1)n_s
\times n_s}$. -/
def pwaStateMat {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (h : Fin N_pred → Fin m) :
    Matrix (Fin ((N_pred + 1) * n_s)) (Fin n_s) ℝ :=
  Matrix.of fun p i' ↦
    pwaTransBlock A h 0 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 i'

theorem pwaStateMat_def {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (h : Fin N_pred → Fin m) :
    pwaStateMat A h = Matrix.of fun p i' ↦
      pwaTransBlock A h 0 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 i' := rfl

/-- Stacked input matrix $\boldsymbol{G}_h \in \mathbb{R}^{(N_{\mathrm{pred}}+1)n_s \times
N_{\mathrm{pred}} n_u}$. -/
def pwaInputMat {m n_s n_u N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (h : Fin N_pred → Fin m) :
    Matrix (Fin ((N_pred + 1) * n_s)) (Fin (N_pred * n_u)) ℝ :=
  Matrix.of fun p q ↦
    pwaPropBlock A B h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

theorem pwaInputMat_def {m n_s n_u N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (h : Fin N_pred → Fin m) :
    pwaInputMat A B h = Matrix.of fun p q ↦
      pwaPropBlock A B h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := rfl

/-- Stacked disturbance matrix $\boldsymbol{\Gamma}_h \in \mathbb{R}^{(N_{\mathrm{pred}}+1)n_s
\times N_{\mathrm{pred}} n_\eta}$. -/
def pwaDisturbanceMat {m n_s n_η N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ)
    (h : Fin N_pred → Fin m) :
    Matrix (Fin ((N_pred + 1) * n_s)) (Fin (N_pred * n_η)) ℝ :=
  Matrix.of fun p q ↦
    pwaPropBlock A C h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

theorem pwaDisturbanceMat_def {m n_s n_η N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ)
    (h : Fin N_pred → Fin m) :
    pwaDisturbanceMat A C h = Matrix.of fun p q ↦
      pwaPropBlock A C h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := rfl

/-- Propagated stacked affine offset vector $\boldsymbol{v}_h \in
\mathbb{R}^{(N_{\mathrm{pred}}+1)n_s}$ with block $0$ equal to $0$ and block $k$ equal to
$\sum_{j < k} (\prod_{r=j+1}^{k-1} A_{h_r}) v_{h_j}$. -/
def pwaOffsetVec {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) : Fin ((N_pred + 1) * n_s) → ℝ :=
  stackVec fun k ↦
    ∑ j : Fin N_pred, if j.val < k.val then pwaTransBlock A h (j.val + 1) k *ᵥ v (h j) else 0

theorem pwaOffsetVec_def {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) :
    pwaOffsetVec A v h = stackVec fun k ↦
      ∑ j : Fin N_pred, if j.val < k.val then pwaTransBlock A h (j.val + 1) k *ᵥ v (h j)
      else 0 := rfl

@[simp]
theorem pwaOffsetVec_zero {m n_s N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (h : Fin N_pred → Fin m) :
    pwaOffsetVec A 0 h = 0 := by
  ext p; simp [pwaOffsetVec, stackVec]

private lemma unstackVec_propMat_mulVec {m n_s d N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (M : Fin m → Matrix (Fin n_s) (Fin d) ℝ)
    (h : Fin N_pred → Fin m) (w : Fin N_pred → Fin d → ℝ) (k : Fin (N_pred + 1)) :
    unstackVec ((Matrix.of fun p q ↦
      pwaPropBlock A M h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2) *ᵥ stackVec w) k =
      ∑ j : Fin N_pred, pwaPropBlock A M h k j *ᵥ w j := by
  ext i
  simp only [unstackVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply,
    Finset.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, stackVec_finProdFinEquiv, Fintype.sum_prod_type]

/-- **Exact stacked horizon trajectory identity**: for every mode sequence `h`, initial state
`s₀`, input sequence `u`, and disturbance sequence `η`, the stacked rollout equals
`pwaStateMat A h *ᵥ s₀ + pwaInputMat A B h *ᵥ stackVec u + pwaOffsetVec A v h +
pwaDisturbanceMat A C h *ᵥ stackVec η`. -/
theorem stackVec_pwaModeRollout_eq {m n_s n_u n_η N_pred : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ) :
    stackVec (pwaModeRollout A B C v h s₀ u η) =
      pwaStateMat A h *ᵥ s₀ + pwaInputMat A B h *ᵥ stackVec u + pwaOffsetVec A v h +
        pwaDisturbanceMat A C h *ᵥ stackVec η := by
  let Vmat : Fin m → Matrix (Fin n_s) (Fin 1) ℝ := fun l ↦ Matrix.of fun i _ ↦ v l i
  have hv_eq : ∀ k : Fin (N_pred + 1), unstackVec (pwaOffsetVec A v h) k =
      ∑ j : Fin N_pred, pwaPropBlock A Vmat h k j *ᵥ (fun _ ↦ (1 : ℝ)) := fun k ↦ by
    ext i
    simp only [pwaOffsetVec, unstackVec_stackVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.val < k.val
    · simp [pwaPropBlock, hjk, Vmat, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    · simp [pwaPropBlock, hjk]
  suffices hblock : ∀ k : Fin (N_pred + 1),
      pwaModeRollout A B C v h s₀ u η k =
        pwaTransBlock A h 0 k *ᵥ s₀ +
          (∑ j : Fin N_pred, pwaPropBlock A B h k j *ᵥ u j) +
          (∑ j : Fin N_pred, pwaPropBlock A Vmat h k j *ᵥ (fun _ ↦ (1 : ℝ))) +
          (∑ j : Fin N_pred, pwaPropBlock A C h k j *ᵥ η j) by
    ext p
    have hp : finProdFinEquiv (finProdFinEquiv.symm p) = p := finProdFinEquiv.apply_symm_apply p
    set k := (finProdFinEquiv.symm p).1
    set i := (finProdFinEquiv.symm p).2
    have hki : finProdFinEquiv (k, i) = p := hp
    rw [← hki]
    have hF : (pwaStateMat A h *ᵥ s₀) (finProdFinEquiv (k, i)) =
        (pwaTransBlock A h 0 k *ᵥ s₀) i := by
      simp only [pwaStateMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
    have hG := congrFun (unstackVec_propMat_mulVec A B h u k) i
    have hGam := congrFun (unstackVec_propMat_mulVec A C h η k) i
    have hOff := congrFun (hv_eq k) i
    simp only [unstackVec] at hG hGam hOff
    rw [stackVec_finProdFinEquiv, hblock k]
    simp only [Pi.add_apply, hF, pwaInputMat, hG, hOff, pwaDisturbanceMat, hGam]
  intro k
  refine Fin.induction ?_ ?_ k
  · simp [sum_pwaPropBlock_zero_mulVec]
  · intro r ih
    have hv_step : Vmat (h r) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = v (h r) := by
      ext i; simp [Vmat, Matrix.mulVec, dotProduct]
    rw [pwaModeRollout_succ, pwaModeStep_def, ih, pwaTransBlock_succ, ite_eq_left (Nat.zero_le _),
      ← Matrix.mulVec_mulVec, sum_pwaPropBlock_succ_mulVec A B h u r,
      sum_pwaPropBlock_succ_mulVec A Vmat h _ r, sum_pwaPropBlock_succ_mulVec A C h η r, hv_step]
    ext i; simp only [Pi.add_apply, Matrix.mulVec_add]; ring

/-- **Counterexample to unpropagated affine offset**: for the scalar system $s_{t+1} = 2 s_t + 1$
over horizon $N_{\mathrm{pred}} = 2$ from $s_0 = 0$ with $u = 0, \eta = 0$, the true rollout and
`pwaOffsetVec` at $k = 2$ equal $3$, whereas the raw offset entry $v_{h_1}$ is $1 \ne 3$. -/
theorem exists_counterexample_raw_pwa_offset :
    ∃ (A B C : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → Fin 1 → ℝ) (h : Fin 2 → Fin 1),
      pwaModeRollout A B C v h 0 0 0 2 0 = 3 ∧
        pwaOffsetVec A v h (finProdFinEquiv ((2 : Fin 3), (0 : Fin 1))) = 3 ∧
        v (h 1) 0 = 1 ∧
        pwaModeRollout A B C v h 0 0 0 2 0 ≠ v (h 1) 0 := by
  let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![2]
  let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let C : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let v : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1]
  let h : Fin 2 → Fin 1 := fun _ ↦ 0
  have h1 : pwaModeRollout A B C v h 0 0 0 1 0 = 1 := by
    change pwaModeRollout A B C v h 0 0 0 (0 : Fin 2).succ 0 = 1
    rw [pwaModeRollout_succ, show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      pwaModeRollout_zero, pwaModeStep_def]
    simp [A, B, C, v]
  have h2 : pwaModeRollout A B C v h 0 0 0 2 0 = 3 := by
    change pwaModeRollout A B C v h 0 0 0 (1 : Fin 2).succ 0 = 3
    rw [pwaModeRollout_succ, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, pwaModeStep_def]
    simp only [A, B, C, v, h, Pi.zero_apply, Matrix.zero_mulVec, add_zero,
      Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, h1]
    norm_num
  have hoff : pwaOffsetVec A v h (finProdFinEquiv ((2 : Fin 3), (0 : Fin 1))) = 3 := by
    have hvec := congrFun (stackVec_pwaModeRollout_eq A B C v h 0 0 0)
      (finProdFinEquiv ((2 : Fin 3), (0 : Fin 1)))
    rw [stackVec_finProdFinEquiv, h2] at hvec
    have hz : stackVec (0 : Fin 2 → Fin 1 → ℝ) = 0 := by ext; simp [stackVec]
    simpa [hz] using hvec.symm
  refine ⟨A, B, C, v, h, h2, hoff, by simp [v], ?_⟩
  rw [h2]; simp [v]

/-- Exact cardinality $m^{N_{\mathrm{pred}}}$ of horizon-$N_{\mathrm{pred}}$ mode sequences. -/
theorem card_modeSeq (m N_pred : ℕ) : Fintype.card (Fin N_pred → Fin m) = m ^ N_pred := by simp

/-- Witness that $m^{N_{\mathrm{pred}}} \ne m^{N_{\mathrm{pred}} - 1}$ for $m = 2, N_{\mathrm{pred}}
= 2$. -/
theorem exists_modeSeq_card_ne_pred_pow :
    Fintype.card (Fin 2 → Fin 2) = 4 ∧ Fintype.card (Fin 2 → Fin 2) ≠ 2 ^ (2 - 1) := by decide

/-- Predicate stating that `Ω : Fin m → Set (...)` covers the joint state-input-disturbance space
and `f` coincides with `pwaModeStep A B C v l` on each cell `Ω l`. -/
def IsPwaDynamicsOn {m n_s n_u n_η : ℕ}
    (Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ)))
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ) : Prop :=
  (⋃ l : Fin m, Ω l) = Set.univ ∧
    ∀ l : Fin m, ∀ p ∈ Ω l, f p = pwaModeStep A B C v l p.1 p.2.1 p.2.2

theorem isPwaDynamicsOn_iff {m n_s n_u n_η : ℕ}
    (Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ)))
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ) :
    IsPwaDynamicsOn Ω A B C v f ↔
      (⋃ l : Fin m, Ω l) = Set.univ ∧
        ∀ l : Fin m, ∀ p ∈ Ω l, f p = pwaModeStep A B C v l p.1 p.2.1 p.2.2 := Iff.rfl

/-- If `pwaModeRollout` along `h` stays in `Ω (h k)` at each step `k`, then `pwaSysRollout f`
coincides with `pwaModeRollout` throughout the horizon. -/
theorem pwaSysRollout_eq_pwaModeRollout_of_mem {m n_s n_u n_η N_pred : ℕ}
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) {h : Fin N_pred → Fin m} {s₀ : Fin n_s → ℝ}
    {u : Fin N_pred → Fin n_u → ℝ} {η : Fin N_pred → Fin n_η → ℝ}
    (hmem : ∀ k : Fin N_pred, (pwaModeRollout A B C v h s₀ u η k.castSucc, u k, η k) ∈ Ω (h k)) :
    pwaSysRollout f s₀ u η = pwaModeRollout A B C v h s₀ u η := by
  funext k
  refine Fin.induction (by simp) (fun r ih ↦ ?_) k
  rw [pwaSysRollout_succ, pwaModeRollout_succ, ih, hf.2 (h r) _ (hmem r)]

/-- Under `IsPwaDynamicsOn`, every `(s₀, u, η)` activates at least one mode sequence `h` along
which `pwaSysRollout` equals `pwaModeRollout`. -/
theorem exists_modeSeq_pwaSysRollout {m n_s n_u n_η N_pred : ℕ}
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ) :
    ∃ h : Fin N_pred → Fin m,
      (∀ k : Fin N_pred, (pwaSysRollout f s₀ u η k.castSucc, u k, η k) ∈ Ω (h k)) ∧
        pwaSysRollout f s₀ u η = pwaModeRollout A B C v h s₀ u η := by
  have hex : ∀ k : Fin N_pred, ∃ l : Fin m,
      (pwaSysRollout f s₀ u η k.castSucc, u k, η k) ∈ Ω l := fun k ↦
    Set.mem_iUnion.mp (hf.1.symm ▸ Set.mem_univ _)
  choose h hh using hex
  have heq : pwaSysRollout f s₀ u η = pwaModeRollout A B C v h s₀ u η := by
    funext k
    refine Fin.induction (by simp) (fun r ih ↦ ?_) k
    rw [pwaSysRollout_succ, pwaModeRollout_succ, ← ih, hf.2 (h r) _ (hh r)]
  exact ⟨h, hh, heq⟩

/-- **Disjunctive mode-sequence characterization of state safety**: under `IsPwaDynamicsOn`,
`pwaSysRollout` stays in `𝒮` at steps `1..N_pred` if and only if some mode sequence `h` both
validates `Ω (h k)` at steps `0..N_pred - 1` and keeps `pwaModeRollout` in `𝒮` at steps
`1..N_pred`. -/
theorem pwaSysRollout_mem_iff_exists_modeSeq {m n_s n_u n_η N_pred : ℕ}
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) (𝒮 : Set (Fin n_s → ℝ)) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η : Fin N_pred → Fin n_η → ℝ) :
    (∀ k : Fin N_pred, pwaSysRollout f s₀ u η k.succ ∈ 𝒮) ↔
      ∃ h : Fin N_pred → Fin m,
        (∀ k : Fin N_pred, (pwaModeRollout A B C v h s₀ u η k.castSucc, u k, η k) ∈ Ω (h k)) ∧
          ∀ k : Fin N_pred, pwaModeRollout A B C v h s₀ u η k.succ ∈ 𝒮 := by
  constructor
  · intro hsafe
    obtain ⟨h, hmem, heq⟩ := exists_modeSeq_pwaSysRollout hf s₀ u η
    exact ⟨h, fun k ↦ heq ▸ hmem k, fun k ↦ heq ▸ hsafe k⟩
  · rintro ⟨h, hmem, hsafe⟩
    have heq := pwaSysRollout_eq_pwaModeRollout_of_mem hf hmem
    exact fun k ↦ heq.symm ▸ hsafe k

/-- Stacked state-constraint matrix $\boldsymbol{L}_{s,h}$ combining state-only region inequalities
$E_{h_k} s_{t+k} \le e_{h_k}$ ($0 \le k < N_{\mathrm{pred}}$) and safety inequalities
$H_s s_{t+k+1} \le d_s$ ($0 \le k < N_{\mathrm{pred}}$). -/
def pwaStackedStateConstraintMat {m n_s n_r n_cs N_pred : ℕ}
    (E_reg : Fin m → Matrix (Fin n_r) (Fin n_s) ℝ) (H_s : Matrix (Fin n_cs) (Fin n_s) ℝ)
    (h : Fin N_pred → Fin m) :
    Matrix (Fin (N_pred * (n_r + n_cs))) (Fin ((N_pred + 1) * n_s)) ℝ :=
  Matrix.of fun r_idx c_idx ↦
    let kp := finProdFinEquiv.symm r_idx
    let tp := finProdFinEquiv.symm c_idx
    (finSumFinEquiv.symm kp.2).casesOn
      (fun ir ↦ if tp.1 = kp.1.castSucc then E_reg (h kp.1) ir tp.2 else 0)
      (fun ic ↦ if tp.1 = kp.1.succ then H_s ic tp.2 else 0)

/-- Stacked state-constraint right-hand side $\boldsymbol{l}_{s,h}$ paired with
`pwaStackedStateConstraintMat`. -/
def pwaStackedStateConstraintRhs {m n_r n_cs N_pred : ℕ}
    (e_reg : Fin m → Fin n_r → ℝ) (d_s : Fin n_cs → ℝ) (h : Fin N_pred → Fin m) :
    Fin (N_pred * (n_r + n_cs)) → ℝ :=
  fun r_idx ↦
    let kp := finProdFinEquiv.symm r_idx
    (finSumFinEquiv.symm kp.2).casesOn (fun ir ↦ e_reg (h kp.1) ir) (fun ic ↦ d_s ic)

/-- Region-row evaluation of `pwaStackedStateConstraintMat *ᵥ stackVec s_seq`. -/
theorem pwaStackedStateConstraintMat_mulVec_inl {m n_s n_r n_cs N_pred : ℕ}
    (E_reg : Fin m → Matrix (Fin n_r) (Fin n_s) ℝ) (H_s : Matrix (Fin n_cs) (Fin n_s) ℝ)
    (h : Fin N_pred → Fin m) (s_seq : Fin (N_pred + 1) → Fin n_s → ℝ)
    (k : Fin N_pred) (ir : Fin n_r) :
    (pwaStackedStateConstraintMat E_reg H_s h *ᵥ stackVec s_seq)
      (finProdFinEquiv (k, finSumFinEquiv (Sum.inl ir))) =
      (E_reg (h k) *ᵥ s_seq k.castSucc) ir := by
  simp only [pwaStackedStateConstraintMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, stackVec_finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k.castSucc
    (fun t _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hne])
    (fun hc ↦ absurd (Finset.mem_univ _) hc)]
  simp

/-- Safety-row evaluation of `pwaStackedStateConstraintMat *ᵥ stackVec s_seq`. -/
theorem pwaStackedStateConstraintMat_mulVec_inr {m n_s n_r n_cs N_pred : ℕ}
    (E_reg : Fin m → Matrix (Fin n_r) (Fin n_s) ℝ) (H_s : Matrix (Fin n_cs) (Fin n_s) ℝ)
    (h : Fin N_pred → Fin m) (s_seq : Fin (N_pred + 1) → Fin n_s → ℝ)
    (k : Fin N_pred) (ic : Fin n_cs) :
    (pwaStackedStateConstraintMat E_reg H_s h *ᵥ stackVec s_seq)
      (finProdFinEquiv (k, finSumFinEquiv (Sum.inr ic))) =
      (H_s *ᵥ s_seq k.succ) ic := by
  simp only [pwaStackedStateConstraintMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, stackVec_finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k.succ
    (fun t _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hne])
    (fun hc ↦ absurd (Finset.mem_univ _) hc)]
  simp

/-- Region-row evaluation of `pwaStackedStateConstraintRhs`. -/
theorem pwaStackedStateConstraintRhs_inl {m n_r n_cs N_pred : ℕ}
    (e_reg : Fin m → Fin n_r → ℝ) (d_s : Fin n_cs → ℝ) (h : Fin N_pred → Fin m)
    (k : Fin N_pred) (ir : Fin n_r) :
    pwaStackedStateConstraintRhs e_reg d_s h
      (finProdFinEquiv (k, finSumFinEquiv (Sum.inl ir))) = e_reg (h k) ir := by
  simp [pwaStackedStateConstraintRhs]

/-- Safety-row evaluation of `pwaStackedStateConstraintRhs`. -/
theorem pwaStackedStateConstraintRhs_inr {m n_r n_cs N_pred : ℕ}
    (e_reg : Fin m → Fin n_r → ℝ) (d_s : Fin n_cs → ℝ) (h : Fin N_pred → Fin m)
    (k : Fin N_pred) (ic : Fin n_cs) :
    pwaStackedStateConstraintRhs e_reg d_s h
      (finProdFinEquiv (k, finSumFinEquiv (Sum.inr ic))) = d_s ic := by
  simp [pwaStackedStateConstraintRhs]

private lemma pwaStackedStateConstraint_le_iff {m n_s n_r n_cs N_pred : ℕ}
    (E_reg : Fin m → Matrix (Fin n_r) (Fin n_s) ℝ) (e_reg : Fin m → Fin n_r → ℝ)
    (H_s : Matrix (Fin n_cs) (Fin n_s) ℝ) (d_s : Fin n_cs → ℝ)
    (h : Fin N_pred → Fin m) (s_seq : Fin (N_pred + 1) → Fin n_s → ℝ) :
    pwaStackedStateConstraintMat E_reg H_s h *ᵥ stackVec s_seq ≤
      pwaStackedStateConstraintRhs e_reg d_s h ↔
      (∀ k : Fin N_pred, E_reg (h k) *ᵥ s_seq k.castSucc ≤ e_reg (h k)) ∧
        ∀ k : Fin N_pred, H_s *ᵥ s_seq k.succ ≤ d_s := by
  constructor
  · intro hle
    refine ⟨fun k ir ↦ ?_, fun k ic ↦ ?_⟩
    · have h0 := hle (finProdFinEquiv (k, finSumFinEquiv (Sum.inl ir)))
      rwa [pwaStackedStateConstraintMat_mulVec_inl, pwaStackedStateConstraintRhs_inl] at h0
    · have h0 := hle (finProdFinEquiv (k, finSumFinEquiv (Sum.inr ic)))
      rwa [pwaStackedStateConstraintMat_mulVec_inr, pwaStackedStateConstraintRhs_inr] at h0
  · rintro ⟨hreg, hsafe⟩ r_idx
    have hr : finProdFinEquiv (finProdFinEquiv.symm r_idx) = r_idx :=
      finProdFinEquiv.apply_symm_apply r_idx
    set k := (finProdFinEquiv.symm r_idx).1
    set s_idx := (finProdFinEquiv.symm r_idx).2
    have hks : finProdFinEquiv (k, s_idx) = r_idx := hr
    rw [← hks]
    have hs_eq : finSumFinEquiv (finSumFinEquiv.symm s_idx) = s_idx :=
      finSumFinEquiv.apply_symm_apply s_idx
    cases hsum : finSumFinEquiv.symm s_idx with
    | inl ir =>
      have hs : finSumFinEquiv (Sum.inl ir) = s_idx := hsum ▸ hs_eq
      rw [← hs, pwaStackedStateConstraintMat_mulVec_inl, pwaStackedStateConstraintRhs_inl]
      exact hreg k ir
    | inr ic =>
      have hs : finSumFinEquiv (Sum.inr ic) = s_idx := hsum ▸ hs_eq
      rw [← hs, pwaStackedStateConstraintMat_mulVec_inr, pwaStackedStateConstraintRhs_inr]
      exact hsafe k ic

/-- Canonical bijection `Fin (m ^ N_pred) ≃ (Fin N_pred → Fin m)` indexing mode sequences. -/
def modeSeqEquiv (m N_pred : ℕ) : Fin (m ^ N_pred) ≃ (Fin N_pred → Fin m) :=
  (Fintype.equivFinOfCardEq (card_modeSeq m N_pred)).symm

/-- **Exact reduction of chance-constrained PWA MPC to $\mathrm{CP}_\varepsilon$**: under
state-only polyhedral regions $\Omega_l = \{s \mid E_l s \le e_l\}$ and polyhedral safety set
$\mathcal{S} = \{s \mid H_s s \le d_s\}$, the chance-constrained optimal control feasible set
coincides with `chanceFeasibleSet P 𝒳 (minConstraint (fun z ↦ maxConstraint (g_row z))) ε`. -/
theorem mem_pwaOcpChanceFeasible_iff {m n_s n_u n_η n_r n_cs N_pred : ℕ}
    [NeZero m] [NeZero N_pred] [NeZero (n_r + n_cs)]
    [MeasurableSpace (Fin (N_pred * n_η) → ℝ)] (P : Measure (Fin (N_pred * n_η) → ℝ))
    (𝒳 : Set (EuclideanSpace ℝ (Fin (N_pred * n_u))))
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (E_reg : Fin m → Matrix (Fin n_r) (Fin n_s) ℝ) (e_reg : Fin m → Fin n_r → ℝ)
    (H_s : Matrix (Fin n_cs) (Fin n_s) ℝ) (d_s : Fin n_cs → ℝ)
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn (stateOnlyRegions fun l ↦ {s | E_reg l *ᵥ s ≤ e_reg l}) A B C v f)
    (s₀ : Fin n_s → ℝ) (ε : ℝ) (u : EuclideanSpace ℝ (Fin (N_pred * n_u))) :
    let Z := m ^ N_pred
    let _ : NeZero Z := ⟨pow_ne_zero N_pred (NeZero.ne m)⟩
    let _ : NeZero (N_pred * (n_r + n_cs)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne N_pred) (NeZero.ne (n_r + n_cs))⟩
    let L_sh := fun z : Fin Z ↦
      pwaStackedStateConstraintMat E_reg H_s (modeSeqEquiv m N_pred z)
    let l_sh := fun z : Fin Z ↦
      pwaStackedStateConstraintRhs e_reg d_s (modeSeqEquiv m N_pred z)
    let C_ocp := fun z : Fin Z ↦ L_sh z * pwaInputMat A B (modeSeqEquiv m N_pred z)
    let D_ocp := fun z : Fin Z ↦ L_sh z * pwaDisturbanceMat A C (modeSeqEquiv m N_pred z)
    let b_ocp := fun z : Fin Z ↦
      L_sh z *ᵥ (pwaStateMat A (modeSeqEquiv m N_pred z) *ᵥ s₀ +
        pwaOffsetVec A v (modeSeqEquiv m N_pred z)) - l_sh z
    let g_row : Fin Z → Fin (N_pred * (n_r + n_cs)) →
        EuclideanSpace ℝ (Fin (N_pred * n_u)) → (Fin (N_pred * n_η) → ℝ) → ℝ :=
      fun z l x η ↦ (C_ocp z *ᵥ x.ofLp + D_ocp z *ᵥ η + b_ocp z) l
    u ∈ chanceFeasibleSet P 𝒳 (minConstraint (fun z ↦ maxConstraint (g_row z))) ε ↔
      u ∈ 𝒳 ∧ 1 - ε ≤ P.real {η | ∀ k : Fin N_pred,
        H_s *ᵥ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η) k.succ ≤ d_s} := by
  intro Z _ _ L_sh l_sh C_ocp D_ocp b_ocp g_row
  rw [mem_chanceFeasibleSet_iff]
  have hset : {η | minConstraint (fun z ↦ maxConstraint (g_row z)) u η ≤ 0} =
      {η | ∀ k : Fin N_pred,
        H_s *ᵥ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η) k.succ ≤ d_s} := by
    ext η
    simp only [Set.mem_ofPred_eq, minConstraint_le_zero_iff, maxConstraint_le_zero_iff]
    rw [(modeSeqEquiv m N_pred).exists_congr_left]
    have hmem_safe := pwaSysRollout_mem_iff_exists_modeSeq hf {s | H_s *ᵥ s ≤ d_s} s₀
      (unstackVec u.ofLp) (unstackVec η)
    simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq] at hmem_safe
    rw [hmem_safe]
    refine exists_congr fun h ↦ ?_
    let z := (modeSeqEquiv m N_pred).symm h
    have hz : modeSeqEquiv m N_pred z = h := (modeSeqEquiv m N_pred).apply_symm_apply h
    have hlin : C_ocp z *ᵥ u.ofLp + D_ocp z *ᵥ η + b_ocp z =
        pwaStackedStateConstraintMat E_reg H_s h *ᵥ
          stackVec (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η)) -
          pwaStackedStateConstraintRhs e_reg d_s h := by
      dsimp only [C_ocp, D_ocp, b_ocp, L_sh, l_sh]
      rw [hz, stackVec_pwaModeRollout_eq, stackVec_unstackVec, stackVec_unstackVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
      ext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
    change (∀ l, (C_ocp z *ᵥ u.ofLp + D_ocp z *ᵥ η + b_ocp z) l ≤ 0) ↔ _
    rw [hlin]
    change (pwaStackedStateConstraintMat E_reg H_s h *ᵥ
        stackVec (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η)) -
        pwaStackedStateConstraintRhs e_reg d_s h ≤ 0) ↔ _
    rw [sub_nonpos, pwaStackedStateConstraint_le_iff]
  rw [hset]

end PwaModeling


end Papers.arxiv_2505_20927
