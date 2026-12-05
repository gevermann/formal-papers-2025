module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang-liang Zhang, Yun-cheng Liu, Nan-jing
   Huang, "Approximate solutions in multiobjective interval-valued optimization problems:
   Existence theorems and optimality conditions", arXiv:2502.12506 (v1),
   https://arxiv.org/abs/2502.12506v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.CenterWidth
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2502_12506.Existence
public import Papers.arxiv_2502_12506.KKTOptimality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import PaperLib.Analysis.IntervalCalculus.Topology

/-!
# Multiobjective Interval-Valued Noncooperative Games and Worked Examples

This module formalizes Section 5 (noncooperative games and approximate Nash equilibria), the worked
examples from Section 4, and the Remark 4.1(i) counterexample of Zhang, Liu, and Huang
(`arXiv:2502.12506v1`):

1. **Game formulation and approximate Nash equilibria**: `playerStrategySet`, `jointStrategySpace`,
   `IsWeakEpsNashEquilibrium`, `IsWeakEpsQuasiNashEquilibrium`, and unilateral characterizations.
2. **KKT necessary conditions for approximate equilibria**: `kkt_necessary_weakEpsNashEquilibrium`
   and `kkt_necessary_weakEpsQuasiNashEquilibrium`.
3. **Playerwise generalized convexity and KKT sufficient condition**: `IsPlayerGeneralizedConvexAt`
   and `isWeakEpsQuasiNashEquilibrium_of_kkt`.
4. **Worked examples and non-vacuity witnesses**: `example_4_1_kkt`,
   `example_4_2_generalizedConvex`, `remark_4_1_i_counterexample`, and
   `exists_nontrivial_weakEpsQuasiNashEquilibrium`.

## Main declarations

* `playerStrategySet`, `jointStrategySpace`, `IsWeakEpsNashEquilibrium`,
  `IsWeakEpsQuasiNashEquilibrium`, `isWeakEpsNashEquilibrium_iff_forall_weakEpsMinimalSet`,
  `isWeakEpsQuasiNashEquilibrium_iff_forall_weakEpsQuasiMinimalSet`.
* `kkt_necessary_weakEpsNashEquilibrium`, `kkt_necessary_weakEpsQuasiNashEquilibrium`.
* `IsPlayerGeneralizedConvexAt`, `isWeakEpsQuasiNashEquilibrium_of_kkt`.
* `ex41F`, `ex41g`, `example_4_1_kkt`, `ex42F`, `ex42g`, `example_4_2_generalizedConvex`,
  `remark_4_1_i_counterexample`, `gameWitnessF`, `gameWitnessG`,
  `exists_nontrivial_weakEpsQuasiNashEquilibrium`.

## Source correspondence

Anchored to `main.tex`:

* `\label{de5.1}`, `\label{re5.1}` (Definition 5.1, Remark 5.1) -> `playerStrategySet`,
  `jointStrategySpace`, `IsWeakEpsNashEquilibrium`, `IsWeakEpsQuasiNashEquilibrium`,
  `isWeakEpsNashEquilibrium_iff_forall_weakEpsMinimalSet`,
  `isWeakEpsQuasiNashEquilibrium_iff_forall_weakEpsQuasiMinimalSet`.
* `\label{th5.1}`, `\label{th5.2}` (Theorems 5.1–5.2) -> `kkt_necessary_weakEpsNashEquilibrium`,
  `kkt_necessary_weakEpsQuasiNashEquilibrium`.
* `\label{de5.2}`, `\label{th5.3}` (Definition 5.2, Theorem 5.3) -> `IsPlayerGeneralizedConvexAt`,
  `isWeakEpsQuasiNashEquilibrium_of_kkt`, `exists_nontrivial_weakEpsQuasiNashEquilibrium`.
* Section 4 Examples 4.1–4.2 -> `example_4_1_kkt`, `example_4_2_generalizedConvex`.

## Formalization Notes

`remark_4_1_i_counterexample` constructs a genuine counterexample refuting Remark 4.1(i)
(`main.tex:518-519`), where `HoldsBCQ` holds at an interior point `0` with empty active set
`activeIndices = ∅`. See `README.md#formalization-notes`.

All results are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise IntervalCalculus InnerProductSpace

namespace Papers.arxiv_2502_12506

/-! ### Multiobjective Interval-Valued Noncooperative Games (Definition 5.1, Remark 5.1) -/

section GameSetup

variable {Λ K : Type*} {H : Λ → Type*} {J : Λ → Type*}

/-- The individual strategy set `S^i = {u_i : H i | ∀ j, g i j u_i ≤ 0}` of player `i`. -/
def playerStrategySet (g : ∀ i : Λ, J i → H i → ℝ) (i : Λ) : Set (H i) :=
  feasibleSet (g i)

/-- Definitional unfolding of `playerStrategySet`. -/
theorem playerStrategySet_def (g : ∀ i : Λ, J i → H i → ℝ) (i : Λ) :
    playerStrategySet g i = feasibleSet (g i) := rfl

/-- The joint strategy space `\widehat{S} = \prod_{i \in \Lambda} S^i`. -/
def jointStrategySpace (g : ∀ i : Λ, J i → H i → ℝ) : Set (∀ i : Λ, H i) :=
  {u | ∀ i : Λ, u i ∈ playerStrategySet g i}

/-- Definitional unfolding of `jointStrategySpace`. -/
theorem jointStrategySpace_def (g : ∀ i : Λ, J i → H i → ℝ) :
    jointStrategySpace g = {u | ∀ i : Λ, u i ∈ playerStrategySet g i} := rfl

/-- Membership characterization for `jointStrategySpace`. -/
@[simp, grind =]
theorem mem_jointStrategySpace_iff {g : ∀ i : Λ, J i → H i → ℝ} {u : ∀ i : Λ, H i} :
    u ∈ jointStrategySpace g ↔ ∀ i : Λ, u i ∈ playerStrategySet g i := Iff.rfl

/-- Definition 5.1(i): Given `ε ∈ ℝ^K_+`, a strategy profile `u_bar ∈ \widehat{S}` is a
*weak `ε`-Nash equilibrium* (`wε-NE`) of `(Λ, {S^i}, {F^i})` if for every player `i : Λ`, there
is no `y_i ∈ S^i` such that `F^i_k(y_i, u_bar_{-i}) + [0, ε_k] ≺cw F^i_k(u_bar)` for all
`k : K`. -/
def IsWeakEpsNashEquilibrium [DecidableEq Λ]
    (F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ)
    (g : ∀ i : Λ, J i → H i → ℝ) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (u_bar : ∀ i : Λ, H i) : Prop :=
  u_bar ∈ jointStrategySpace g ∧
    ∀ i : Λ, ¬ ∃ y_i ∈ playerStrategySet g i, ∀ k : K,
      NonemptyInterval.ltCW
        (F i k (Function.update u_bar i y_i) + NonemptyInterval.ofZeroRight (ε k) (hε k))
        (F i k u_bar)

/-- Definition 5.1(ii): Given `ε ∈ ℝ^K_+`, a strategy profile `u_bar ∈ \widehat{S}` is a
*weak `ε`-quasi Nash equilibrium* (`wε-QNE`) of `(Λ, {S^i}, {F^i})` if for every player `i : Λ`,
there is no `y_i ∈ S^i` such that
`F^i_k(y_i, u_bar_{-i}) + [0, ε_k * dist (u_bar i) y_i] ≺cw F^i_k(u_bar)` for all `k : K`. -/
def IsWeakEpsQuasiNashEquilibrium [DecidableEq Λ] [∀ i : Λ, PseudoMetricSpace (H i)]
    (F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ)
    (g : ∀ i : Λ, J i → H i → ℝ) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (u_bar : ∀ i : Λ, H i) : Prop :=
  u_bar ∈ jointStrategySpace g ∧
    ∀ i : Λ, ¬ ∃ y_i ∈ playerStrategySet g i, ∀ k : K,
      NonemptyInterval.ltCW
        (F i k (Function.update u_bar i y_i) +
          NonemptyInterval.ofZeroRight (ε k * dist (u_bar i) y_i)
            (mul_nonneg (hε k) dist_nonneg))
        (F i k u_bar)

/-- Remark 5.1 (for `wε-NE`): `u_bar` is a weak `ε`-Nash equilibrium iff `u_bar ∈ \widehat{S}`
and for every `i : Λ`, `u_bar i` is a weak `ε`-minimal solution of player `i`'s unilateral
optimization problem `Min_{u_i ∈ S^i} F^i(u_i, u_bar_{-i})`. -/
theorem isWeakEpsNashEquilibrium_iff_forall_weakEpsMinimalSet [DecidableEq Λ]
    (F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ)
    (g : ∀ i : Λ, J i → H i → ℝ) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (u_bar : ∀ i : Λ, H i) :
    IsWeakEpsNashEquilibrium F g ε hε u_bar ↔
      u_bar ∈ jointStrategySpace g ∧
        ∀ i : Λ, u_bar i ∈
          weakEpsMinimalSet (fun k x_i ↦ F i k (Function.update u_bar i x_i))
            (playerStrategySet g i) ε hε := by
  simp only [IsWeakEpsNashEquilibrium, mem_weakEpsMinimalSet_iff, Function.update_eq_self]
  exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun i ↦ ⟨hu i, h i⟩⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun i ↦ (h i).2⟩⟩

/-- Remark 5.1 (for `wε-QNE`): `u_bar` is a weak `ε`-quasi Nash equilibrium iff
`u_bar ∈ \widehat{S}` and for every `i : Λ`, `u_bar i` is a weak `ε`-quasi-minimal solution of
player `i`'s unilateral optimization problem `Min_{u_i ∈ S^i} F^i(u_i, u_bar_{-i})`. -/
theorem isWeakEpsQuasiNashEquilibrium_iff_forall_weakEpsQuasiMinimalSet [DecidableEq Λ]
    [∀ i : Λ, PseudoMetricSpace (H i)]
    (F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ)
    (g : ∀ i : Λ, J i → H i → ℝ) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (u_bar : ∀ i : Λ, H i) :
    IsWeakEpsQuasiNashEquilibrium F g ε hε u_bar ↔
      u_bar ∈ jointStrategySpace g ∧
        ∀ i : Λ, u_bar i ∈
          weakEpsQuasiMinimalSet (fun k x_i ↦ F i k (Function.update u_bar i x_i))
            (playerStrategySet g i) ε hε := by
  simp only [IsWeakEpsQuasiNashEquilibrium, mem_weakEpsQuasiMinimalSet_iff,
    Function.update_eq_self, dist_comm]
  exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun i ↦ ⟨hu i, h i⟩⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun i ↦ (h i).2⟩⟩

end GameSetup

/-! ### KKT Optimality Conditions for Approximate Nash Equilibria (Theorems 5.1–5.3) -/

section GameKKT

variable {Λ K : Type*} {H : Λ → Type*} {J : Λ → Type*}
  [∀ i : Λ, NormedAddCommGroup (H i)] [∀ i : Λ, InnerProductSpace ℝ (H i)]
  [∀ i : Λ, FiniteDimensional ℝ (H i)]

/-- Theorem 5.1: Let `ε ∈ ℝ^K_+ \ {0}` and let `u_bar ∈ \widehat{S}` be a weak `ε`-Nash
equilibrium of `G`. Suppose for each `i : Λ`, `F^i_k(·, u_bar_{-i})` and `g^i_j` are locally
Lipschitz and BCQ holds on `feasibleClosedBall (g i) (u_bar i) δ` (`δ > 0`). Then for every
`i : Λ`, there exists `x^i_δ ∈ feasibleClosedBall (g i) (u_bar i) δ` satisfying `(5.1)`. -/
theorem kkt_necessary_weakEpsNashEquilibrium [DecidableEq Λ] [Fintype K] [Nonempty K]
    [∀ i : Λ, Fintype (J i)]
    {F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ}
    {g : ∀ i : Λ, J i → H i → ℝ}
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_pos : ∃ k, 0 < ε k)
    {u_bar : ∀ i : Λ, H i}
    (hF : ∀ i k, LocallyLipschitz (fun x_i ↦ F i k (Function.update u_bar i x_i)))
    (hg : ∀ i j, LocallyLipschitz (g i j))
    (hu_bar : IsWeakEpsNashEquilibrium F g ε hε_nonneg u_bar)
    {δ : ℝ} (hδ : 0 < δ)
    (hbcq : ∀ i : Λ, ∀ x_i ∈ feasibleClosedBall (g i) (u_bar i) δ, HoldsBCQ (g i) x_i) :
    ∀ i : Λ, ∃ x_δ ∈ feasibleClosedBall (g i) (u_bar i) δ,
      ‖x_δ - u_bar i‖ ≤ δ / 2 ∧
      IsApproxKKTPoint (fun k x_i ↦ F i k (Function.update u_bar i x_i)) (g i)
        ((1 / δ) * (Finset.univ.sup' Finset.univ_nonempty ε)) x_δ := by
  intro i
  have hmin_i :=
    ((isWeakEpsNashEquilibrium_iff_forall_weakEpsMinimalSet F g ε hε_nonneg u_bar).1 hu_bar).2 i
  exact kkt_necessary_weakEpsMinimalSet (hF i) (hg i) hε_nonneg hε_pos hmin_i hδ (hbcq i)

/-- Theorem 5.2: Let `ε ∈ ℝ^K_+` and let `u_bar ∈ \widehat{S}` be a weak `ε`-quasi Nash
equilibrium of `G`. Suppose for each `i : Λ`, `F^i_k(·, u_bar_{-i})` and `g^i_j` are locally
Lipschitz and BCQ holds at `u_bar i`. Then for every `i : Λ`, `u_bar i` satisfies `(5.2)`. -/
theorem kkt_necessary_weakEpsQuasiNashEquilibrium [DecidableEq Λ] [Fintype K] [Nonempty K]
    [∀ i : Λ, Fintype (J i)]
    {F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ}
    {g : ∀ i : Λ, J i → H i → ℝ}
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k)
    {u_bar : ∀ i : Λ, H i}
    (hF : ∀ i k, LocallyLipschitz (fun x_i ↦ F i k (Function.update u_bar i x_i)))
    (hg : ∀ i j, LocallyLipschitz (g i j))
    (hu_bar : IsWeakEpsQuasiNashEquilibrium F g ε hε_nonneg u_bar)
    (hbcq : ∀ i : Λ, HoldsBCQ (g i) (u_bar i)) :
    ∀ i : Λ, IsEpsQuasiKKTPoint
      (fun k x_i ↦ F i k (Function.update u_bar i x_i)) (g i) ε (u_bar i) := by
  intro i
  have hqmin_i :=
    ((isWeakEpsQuasiNashEquilibrium_iff_forall_weakEpsQuasiMinimalSet
      F g ε hε_nonneg u_bar).1 hu_bar).2 i
  exact kkt_necessary_weakEpsQuasiMinimalSet (hF i) (hg i) hε_nonneg hqmin_i (hbcq i)

/-- Definition 5.2: Player `i`'s objective and constraints `(F^i(·, u_bar_{-i}), g^i)` are
generalized convex at `x₀^i ∈ S^i` if `IsGeneralizedConvexAt` holds for
`x_i ↦ F i k (Function.update u_bar i x_i)` and `g i` on `playerStrategySet g i`. -/
def IsPlayerGeneralizedConvexAt [DecidableEq Λ]
    (F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ)
    (g : ∀ i : Λ, J i → H i → ℝ) (u_bar : ∀ i : Λ, H i) (i : Λ) (x₀_i : H i) : Prop :=
  IsGeneralizedConvexAt (fun k x_i ↦ F i k (Function.update u_bar i x_i)) (g i)
    (playerStrategySet g i) x₀_i

/-- Theorem 5.3: If `u_bar ∈ \widehat{S}` satisfies `(5.2)` (`IsEpsQuasiKKTPoint` for every player
`i : Λ`) and `(F^i(·, u_bar_{-i}), g^i)` is generalized convex at `u_bar i` for every `i : Λ`,
then `u_bar` is a weak `ε`-quasi Nash equilibrium of `G`. -/
theorem isWeakEpsQuasiNashEquilibrium_of_kkt [DecidableEq Λ] [Fintype K]
    {F : Λ → K → (∀ i : Λ, H i) → NonemptyInterval ℝ}
    {g : ∀ i : Λ, J i → H i → ℝ} (hg : ∀ i j, LocallyLipschitz (g i j))
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k)
    {u_bar : ∀ i : Λ, H i}
    (hkkt : ∀ i : Λ, IsEpsQuasiKKTPoint
      (fun k x_i ↦ F i k (Function.update u_bar i x_i)) (g i) ε (u_bar i))
    (hconv : ∀ i : Λ, IsPlayerGeneralizedConvexAt F g u_bar i (u_bar i)) :
    IsWeakEpsQuasiNashEquilibrium F g ε hε_nonneg u_bar := by
  rw [isWeakEpsQuasiNashEquilibrium_iff_forall_weakEpsQuasiMinimalSet]
  refine ⟨fun i ↦ (hkkt i).1, fun i ↦ ?_⟩
  exact mem_weakEpsQuasiMinimalSet_of_isEpsQuasiKKTPoint (hg i) hε_nonneg (hkkt i) (hconv i)

end GameKKT

/-! ### Worked Examples and Non-Vacuity Witnesses -/

section Examples

private lemma mem_clarkeGradSubdiff_real_of_sub_mul_isLocalMin {f : ℝ → ℝ} {c x₀ : ℝ}
    (hmin : IsLocalMin (fun x : ℝ ↦ f x - c * x) x₀) :
    c ∈ VariationalAnalysis.clarkeGradSubdiff f x₀ := by
  have heq : (fun x : ℝ ↦ f x - c * x) = f + fun x : ℝ ↦ -c * x := by
    ext x; simp [sub_eq_add_neg]
  rw [heq] at hmin
  have h0 := VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hmin
  have hstrict : HasStrictFDerivAt (fun x : ℝ ↦ -c * x) (innerSL ℝ (-c)) x₀ :=
    ((hasStrictFDerivAt_id x₀).const_mul (-c)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply]; ring)
  rw [VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict,
    Set.mem_add] at h0
  obtain ⟨g, hg, y, hy, hsum⟩ := h0
  rw [Set.mem_singleton_iff] at hy
  have hgc : g = c := by linarith
  rwa [← hgc]

/-- Objective map `F` for Example 4.1: `F_1(u) = [|u|, |u| + 1]` and `F_2(u) = [2|u|, 2|u| + 2]`. -/
noncomputable def ex41F : Fin 2 → ℝ → NonemptyInterval ℝ
  | 0, u => NonemptyInterval.ofCenterWidth (|u| + 1 / 2) (1 / 2) (by norm_num)
  | 1, u => NonemptyInterval.ofCenterWidth (2 * |u| + 1) 1 zero_le_one

/-- Constraint map `g` for Example 4.1: `g_1(u) = -u` and `g_2(u) = -u - 1`. -/
def ex41g : Fin 2 → ℝ → ℝ
  | 0, u => -u
  | 1, u => -u - 1

/-- Example 4.1: On `ℝ` with `F_1(u) = [|u|, |u| + 1]`, `F_2(u) = [2|u|, 2|u| + 2]`,
`g_1(u) = -u`, and `g_2(u) = -u - 1`, `u_bar = 0` is a global weak minimal solution of MIOP
(`0 ∈ M(F, S)`) and satisfies the KKT optimality condition `(4.2)` (`IsKKTPoint F g 0`) with
multipliers `λ = (1/2, 1/2)` and `μ = (1/2, 0)`. -/
theorem example_4_1_kkt :
    (0 : ℝ) ∈ weakMinimalSet ex41F (feasibleSet ex41g) ∧
      IsKKTPoint ex41F ex41g (0 : ℝ) := by
  have h0S : (0 : ℝ) ∈ feasibleSet ex41g := by
    intro j
    fin_cases j <;> simp [ex41g]
  have hmin : (0 : ℝ) ∈ weakMinimalSet ex41F (feasibleSet ex41g) := by
    refine ⟨h0S, ?_⟩
    rintro ⟨u, _, hlt⟩
    have h0 := hlt 0
    rw [NonemptyInterval.ltCW_def] at h0
    have hc_u : (ex41F 0 u).center = |u| + 1 / 2 := by
      simp [ex41F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def]; ring
    have hc_0 : (ex41F 0 0).center = 1 / 2 := by
      simp [ex41F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def]
    have habs : 0 ≤ |u| := abs_nonneg u
    linarith [h0.1]
  have hsub_F0 : (0 : ℝ) ∈ ivfWeakGenGrad (ex41F 0) (0 : ℝ) := by
    apply clarkeGradSubdiff_width_subset_ivfWeakGenGrad (ex41F 0) (0 : ℝ)
    have heq : (fun x : ℝ ↦ (ex41F 0 x).width) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
      ext x; simp [ex41F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.width_def]; ring
    rw [heq, VariationalAnalysis.clarkeGradSubdiff_const]
    exact Set.mem_singleton 0
  have hsub_F1 : (1 : ℝ) ∈ ivfWeakGenGrad (ex41F 1) (0 : ℝ) := by
    apply clarkeGradSubdiff_center_subset_ivfWeakGenGrad (ex41F 1) (0 : ℝ)
    have heq : (fun x : ℝ ↦ (ex41F 1 x).center) = fun x : ℝ ↦ 2 * |x| + 1 := by
      ext x; simp [ex41F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def]; ring
    rw [heq]
    refine mem_clarkeGradSubdiff_real_of_sub_mul_isLocalMin (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp
    have h1 : x ≤ |x| := le_abs_self x
    have h2 : 0 ≤ |x| := abs_nonneg x
    simp only [abs_zero]
    linarith
  have hsub_g0 : (-1 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (ex41g 0) (0 : ℝ) := by
    have hstrict : HasStrictFDerivAt (ex41g 0) (innerSL ℝ (-1 : ℝ)) (0 : ℝ) :=
      ((hasStrictFDerivAt_id (0 : ℝ)).neg).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])
    rw [hstrict.clarkeGradSubdiff_eq_singleton]
    exact Set.mem_singleton (-1)
  refine ⟨hmin, h0S, ![1 / 2, 1 / 2], ![1 / 2, 0], ![0, 1], ![-1, -1],
    fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
    fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> simp [ex41g],
    fun k ↦ by fin_cases k <;> simp [hsub_F0, hsub_F1],
    fun j hj ↦ by
      fin_cases j
      · exact hsub_g0
      · simp [ex41g] at hj,
    {0}, fun j ↦ by fin_cases j <;> simp [ex41g], ?_⟩
  rw [Fin.sum_univ_two, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  norm_num

/-- Objective map `F` for Example 4.2: `F_1(u) = [|u|, |u| + 1]` and `F_2(u) = [2|u|, 2|u| + 1]`. -/
noncomputable def ex42F : Fin 2 → ℝ → NonemptyInterval ℝ
  | 0, u => NonemptyInterval.ofCenterWidth (|u| + 1 / 2) (1 / 2) (by norm_num)
  | 1, u => NonemptyInterval.ofCenterWidth (2 * |u| + 1 / 2) (1 / 2) (by norm_num)

/-- Constraint map `g` for Example 4.2: `g_1(u) = -u`. -/
def ex42g : Fin 1 → ℝ → ℝ
  | 0, u => -u

/-- Example 4.2: On `ℝ` with `F_1(u) = [|u|, |u| + 1]`, `F_2(u) = [2|u|, 2|u| + 1]`, and
`g(u) = -u`, `(F, g)` is generalized convex at `u₀ = 0` on `ℝ` (`IsGeneralizedConvexAt`). -/
theorem example_4_2_generalizedConvex :
    IsGeneralizedConvexAt ex42F ex42g Set.univ (0 : ℝ) := by
  intro u _ u_star z_star hu_star hz_star
  have hsub0 : ivfWeakGenGrad (ex42F 0) (0 : ℝ) ⊆ Metric.closedBall (0 : ℝ) 1 := by
    refine convexHull_min ?_ (convex_closedBall (0 : ℝ) 1)
    rintro g (hg | hg)
    · have heq : (fun x : ℝ ↦ (ex42F 0 x).center) = fun x : ℝ ↦ |x| + 1 / 2 := by
        ext x; simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def]; ring
      rw [heq] at hg
      have hlip : VariationalAnalysis.IsLocallyLipschitzWithAt 1 (fun x : ℝ ↦ |x| + 1 / 2) 0 := by
        refine ⟨zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
        rw [one_mul, Real.norm_eq_abs]
        simpa [add_sub_add_right_eq_sub] using abs_abs_sub_abs_le y z
      simpa [Metric.mem_closedBall] using hlip.norm_le_of_mem_clarkeGradSubdiff hg
    · have heq : (fun x : ℝ ↦ (ex42F 0 x).width) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
        ext x; simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.width_def]; ring
      rw [heq, VariationalAnalysis.clarkeGradSubdiff_const, Set.mem_singleton_iff] at hg
      simp [hg]
  have hsub1 : ivfWeakGenGrad (ex42F 1) (0 : ℝ) ⊆ Metric.closedBall (0 : ℝ) 2 := by
    refine convexHull_min ?_ (convex_closedBall (0 : ℝ) 2)
    rintro g (hg | hg)
    · have heq : (fun x : ℝ ↦ (ex42F 1 x).center) = fun x : ℝ ↦ 2 * |x| + 1 / 2 := by
        ext x; simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def]; ring
      rw [heq] at hg
      have hlip : VariationalAnalysis.IsLocallyLipschitzWithAt 2
          (fun x : ℝ ↦ 2 * |x| + 1 / 2) 0 := by
        refine ⟨by norm_num, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
        have h1 : |(2 * |y| + 1 / 2) - (2 * |z| + 1 / 2)| = 2 * |(|y| - |z|)| := by
          rw [show (2 * |y| + 1 / 2) - (2 * |z| + 1 / 2) = 2 * (|y| - |z|) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h1, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le y z) (by norm_num)
      simpa [Metric.mem_closedBall] using hlip.norm_le_of_mem_clarkeGradSubdiff hg
    · have heq : (fun x : ℝ ↦ (ex42F 1 x).width) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
        ext x; simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.width_def]; ring
      rw [heq, VariationalAnalysis.clarkeGradSubdiff_const, Set.mem_singleton_iff] at hg
      simp [hg]
  have hz0_eq : z_star 0 = -1 := by
    have hstrict : HasStrictFDerivAt (ex42g 0) (innerSL ℝ (-1 : ℝ)) (0 : ℝ) :=
      ((hasStrictFDerivAt_id (0 : ℝ)).neg).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])
    have hz := hz_star 0
    rw [hstrict.clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff] at hz
    exact hz
  refine ⟨ex42g 0 0 - ex42g 0 u, fun k ↦ ?_, fun j ↦ ?_, fun y_star hy ↦ ?_⟩
  · have hv_eq : ex42g 0 0 - ex42g 0 u = u := by simp [ex42g]
    rw [hv_eq]
    fin_cases k <;> dsimp
    · have hu0 : |u_star 0| ≤ 1 := by simpa [Metric.mem_closedBall] using hsub0 (hu_star 0)
      have hc0 : (ex42F 0 u).center - (ex42F 0 0).center +
          ((ex42F 0 u).width - (ex42F 0 0).width) = |u| := by
        simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def,
          NonemptyInterval.width_def]; ring
      rw [hc0]
      simp only [conj_trivial]
      calc u * u_star 0 ≤ |u * u_star 0| := le_abs_self _
        _ = |u_star 0| * |u| := by rw [abs_mul, mul_comm]
        _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hu0 (abs_nonneg u)
        _ = |u| := one_mul _
    · have hu1 : |u_star 1| ≤ 2 := by simpa [Metric.mem_closedBall] using hsub1 (hu_star 1)
      have hc1 : (ex42F 1 u).center - (ex42F 1 0).center +
          ((ex42F 1 u).width - (ex42F 1 0).width) = 2 * |u| := by
        simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def,
          NonemptyInterval.width_def]; ring
      rw [hc1]
      simp only [conj_trivial]
      calc u * u_star 1 ≤ |u * u_star 1| := le_abs_self _
        _ = |u_star 1| * |u| := by rw [abs_mul, mul_comm]
        _ ≤ 2 * |u| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg u)
  · fin_cases j
    dsimp
    rw [hz0_eq]
    simp only [ex42g, starRingEnd_apply, star_trivial]
    linarith
  · have hv_eq : ex42g 0 0 - ex42g 0 u = u := by simp [ex42g]
    have hy1 : |y_star| ≤ 1 := by simpa [Metric.mem_closedBall] using hy
    rw [hv_eq, sub_zero, Real.norm_eq_abs]
    calc u * y_star ≤ |u * y_star| := le_abs_self _
      _ = |y_star| * |u| := by rw [abs_mul, mul_comm]
      _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hy1 (abs_nonneg u)
      _ = |u| := one_mul _

/-- Counterexample to Remark 4.1(i): on `ℝ` with the single constraint `g_1(u) = u - 1`,
BCQ (Definition 4.1) holds at `u_bar = 0 ∈ S = (-∞, 1]`, yet the active index set `I(0)` is
empty. -/
theorem remark_4_1_i_counterexample :
    HoldsBCQ (fun (_ : Fin 1) (u : ℝ) ↦ u - 1) (0 : ℝ) ∧
      activeIndices (fun (_ : Fin 1) (u : ℝ) ↦ u - 1) (0 : ℝ) = ∅ := by
  have hact : activeIndices (fun (_ : Fin 1) (u : ℝ) ↦ u - 1) (0 : ℝ) = ∅ := by
    ext j
    fin_cases j
    simp
  refine ⟨⟨fun j ↦ by fin_cases j; norm_num, ?_⟩, hact⟩
  rintro ⟨μ, _, _, ⟨j, hj_ne⟩, hμ_out, _, _⟩
  fin_cases j
  exact hj_ne (hμ_out 0 (by simp [hact]))

/-- Two-player, two-objective interval-valued payoff functions for the Section 5 non-vacuity
witness `exists_nontrivial_weakEpsQuasiNashEquilibrium`. -/
noncomputable def gameWitnessF :
    Fin 2 → Fin 2 → (Fin 2 → ℝ) → NonemptyInterval ℝ
  | i, 0, u =>
      NonemptyInterval.ofCenterWidth
        (|u i| + (u (1 - i)) ^ 2 + 1 / 2) (1 / 2) (by norm_num)
  | i, 1, u =>
      NonemptyInterval.ofCenterWidth (2 * |u i| + 1 / 2) (1 / 2) (by norm_num)

/-- Two-player strategy constraint functions `g^i(x_i) = -x_i` (`x_i ≥ 0`) for the Section 5
non-vacuity witness `exists_nontrivial_weakEpsQuasiNashEquilibrium`. -/
def gameWitnessG : Fin 2 → Fin 1 → ℝ → ℝ
  | _, 0, x => -x

/-- Non-vacuity witness for Section 5 (Theorem 5.3): in a 2-player, 2-objective constrained
interval-valued game on `[0, ∞) × [0, ∞)` with `ε = (1/2, 1/2)`, the origin `(0, 0)` is a
weak `ε`-quasi Nash equilibrium (`IsWeakEpsQuasiNashEquilibrium`). -/
theorem exists_nontrivial_weakEpsQuasiNashEquilibrium :
    ∃ u_bar : Fin 2 → ℝ,
      IsWeakEpsQuasiNashEquilibrium gameWitnessF gameWitnessG
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun k ↦ by fin_cases k <;> norm_num) u_bar := by
  let u_bar : Fin 2 → ℝ := fun _ ↦ 0
  have hg_lip : ∀ (i : Fin 2) (j : Fin 1), LocallyLipschitz (gameWitnessG i j) := by
    intro i j
    fin_cases j
    exact (LipschitzWith.id.neg).locallyLipschitz
  have hF_slice : ∀ (i : Fin 2) (k : Fin 2) (x : ℝ),
      gameWitnessF i k (Function.update u_bar i x) = ex42F k x := by
    intro i k x
    have hother : Function.update u_bar i x (1 - i) = 0 := by
      have hne : 1 - i ≠ i := by fin_cases i <;> decide
      simp [u_bar, hne]
    fin_cases k <;> simp [gameWitnessF, ex42F, hother]
  have hkkt : ∀ i : Fin 2, IsEpsQuasiKKTPoint
      (fun k x_i ↦ gameWitnessF i k (Function.update u_bar i x_i))
      (gameWitnessG i) (![1 / 2, 1 / 2] : Fin 2 → ℝ) (u_bar i) := by
    intro i
    have hslice_eq : (fun k x_i ↦ gameWitnessF i k (Function.update u_bar i x_i)) = ex42F := by
      funext k x_i; exact hF_slice i k x_i
    rw [hslice_eq]
    have hsub0 : (0 : ℝ) ∈ ivfWeakGenGrad (ex42F 0) (0 : ℝ) := by
      apply clarkeGradSubdiff_width_subset_ivfWeakGenGrad (ex42F 0) (0 : ℝ)
      have heq : (fun x : ℝ ↦ (ex42F 0 x).width) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
        ext x; simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.width_def]; ring
      rw [heq, VariationalAnalysis.clarkeGradSubdiff_const]
      exact Set.mem_singleton 0
    have hsub1 : (1 / 2 : ℝ) ∈ ivfWeakGenGrad (ex42F 1) (0 : ℝ) := by
      apply clarkeGradSubdiff_center_subset_ivfWeakGenGrad (ex42F 1) (0 : ℝ)
      have heq : (fun x : ℝ ↦ (ex42F 1 x).center) = fun x : ℝ ↦ 2 * |x| + 1 / 2 := by
        ext x; simp [ex42F, NonemptyInterval.ofCenterWidth_def, NonemptyInterval.center_def]; ring
      rw [heq]
      refine mem_clarkeGradSubdiff_real_of_sub_mul_isLocalMin
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp
      have h1 : x ≤ |x| := le_abs_self x
      have h2 : 0 ≤ |x| := abs_nonneg x
      simp only [abs_zero]
      linarith
    have hsub_g : (-1 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (gameWitnessG i 0) (0 : ℝ) := by
      have hstrict : HasStrictFDerivAt (gameWitnessG i 0) (innerSL ℝ (-1 : ℝ)) (0 : ℝ) :=
        ((hasStrictFDerivAt_id (0 : ℝ)).neg).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply])
      rw [hstrict.clarkeGradSubdiff_eq_singleton]
      exact Set.mem_singleton (-1)
    refine ⟨fun j ↦ by fin_cases j; simp [u_bar, gameWitnessG],
      ![1 / 2, 1 / 2], ![1 / 4], ![0, 1 / 2], ![-1], (0 : ℝ),
      fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
      fun j ↦ by fin_cases j; norm_num,
      fun j ↦ by fin_cases j; simp [u_bar, gameWitnessG],
      fun k ↦ by
        fin_cases k
        · simpa [u_bar] using hsub0
        · simpa [u_bar] using hsub1,
      fun j _ ↦ by fin_cases j; simpa [u_bar] using hsub_g,
      by simp, {0}, fun j ↦ by fin_cases j; simp [u_bar, gameWitnessG], ?_⟩
    rw [Fin.sum_univ_two, Finset.sum_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    norm_num
  have hconv : ∀ i : Fin 2,
      IsPlayerGeneralizedConvexAt gameWitnessF gameWitnessG u_bar i (u_bar i) := by
    intro i
    dsimp [IsPlayerGeneralizedConvexAt, playerStrategySet]
    have hslice_eq : (fun k x_i ↦ gameWitnessF i k (Function.update u_bar i x_i)) = ex42F := by
      funext k x_i; exact hF_slice i k x_i
    have hg_eq : gameWitnessG i = ex42g := by
      ext j x; fin_cases j; rfl
    rw [hslice_eq, hg_eq]
    intro u _ u_star z_star hu_star hz_star
    exact example_4_2_generalizedConvex u (Set.mem_univ u) u_star z_star hu_star hz_star
  exact ⟨u_bar, isWeakEpsQuasiNashEquilibrium_of_kkt hg_lip
    (fun k ↦ by fin_cases k <;> norm_num) hkkt hconv⟩

end Examples

end Papers.arxiv_2502_12506
