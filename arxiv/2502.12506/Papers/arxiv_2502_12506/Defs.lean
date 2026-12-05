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

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory
import PaperLib.Analysis.IntervalCalculus.Topology

/-!
# Core Definitions and Approximate Solution Notions for MIOP

This module formalizes the foundational definitions, weakly generalized gradient of interval-valued
functions, and approximate solution notions of multiobjective interval-valued optimization
problems (MIOPs) from Section 2 of Zhang, Liu, and Huang (`arXiv:2502.12506v1`):

1. **Feasible set and closed-ball neighborhoods**: `feasibleSet g` (`S = {u | ∀ j, g_j(u) ≤ 0}`)
   and `feasibleClosedBall g u₀ r` (`S ∩ \overline{B}(u₀, r)`).
2. **Weakly generalized gradient of interval-valued functions**: `ivfWeakGenGrad f u`
   (`\partial^0 f(u) = co(\partial^0 f^c(u) \cup \partial^0 f^w(u))`), convexity, compactness in
   finite dimensions, and the perturbation inclusion `ivfWeakGenGrad_add_ofZeroRight_norm_subset`.
3. **Approximate solutions of MIOPs**: local and global weak minimal, weak `\varepsilon`-minimal,
   and weak `\varepsilon`-quasi-minimal solutions, their `\varepsilon = 0` reduction, and the
   local-to-global `\sqrt{\varepsilon_0}` ball reduction.

## Main declarations

* `feasibleSet`, `isClosed_feasibleSet`, `feasibleClosedBall`.
* `ivfWeakGenGrad`, `convex_ivfWeakGenGrad`, `nonempty_ivfWeakGenGrad_of_locallyLipschitz`,
  `isCompact_ivfWeakGenGrad_of_locallyLipschitz`, `ivfWeakGenGrad_add_ofZeroRight_norm_subset`.
* `IsLocallyWeakMinimal`, `IsLocallyWeakEpsMinimal`, `IsLocallyWeakEpsQuasiMinimal`,
  `weakMinimalSet`, `weakEpsMinimalSet`, `weakEpsQuasiMinimalSet`.
* `weakEpsMinimalSet_zero`, `weakEpsQuasiMinimalSet_zero`, `isLocallyWeakEpsMinimal_zero_iff`,
  `isLocallyWeakEpsQuasiMinimal_zero_iff`,
  `mem_weakEpsMinimalSet_closedBall_of_mem_weakEpsQuasiMinimalSet`.

## Source correspondence

Anchored to `main.tex`:

* `\label{re2.3}` (Remark 2.3) -> `ivfWeakGenGrad_add_ofZeroRight_norm_subset`.
* `\label{de2.5}` (Definition 2.5) -> `IsLocallyWeakMinimal`, `IsLocallyWeakEpsMinimal`,
  `IsLocallyWeakEpsQuasiMinimal`, `weakMinimalSet`, `weakEpsMinimalSet`, `weakEpsQuasiMinimalSet`.
* `\label{re2.4}` (Remark 2.4) -> `weakEpsMinimalSet_zero`, `weakEpsQuasiMinimalSet_zero`,
  `isLocallyWeakEpsMinimal_zero_iff`, `isLocallyWeakEpsQuasiMinimal_zero_iff`.
* `\label{p2.1}` (Proposition 2.1) ->
  `mem_weakEpsMinimalSet_closedBall_of_mem_weakEpsQuasiMinimalSet`.

## Formalization Notes

None.

All results are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise IntervalCalculus InnerProductSpace

namespace Papers.arxiv_2502_12506

/-! ### Feasible Set and Closed Ball Intersections -/

section FeasibleSet

variable {E J : Type*}

/-- The inequality-constrained feasible set `{u : E | ∀ j : J, g j u ≤ 0}`. -/
def feasibleSet (g : J → E → ℝ) : Set E := {u | ∀ j, g j u ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (g : J → E → ℝ) : feasibleSet g = {u | ∀ j, g j u ≤ 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {g : J → E → ℝ} {u : E} :
    u ∈ feasibleSet g ↔ ∀ j, g j u ≤ 0 := Iff.rfl

/-- If every constraint `g j` is lower semicontinuous, then `feasibleSet g` is closed. -/
theorem isClosed_feasibleSet [TopologicalSpace E] {g : J → E → ℝ}
    (hg : ∀ j, LowerSemicontinuous (g j)) : IsClosed (feasibleSet g) := by
  have heq : feasibleSet g = ⋂ j : J, {u : E | g j u ≤ 0} := by ext u; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ (hg j).isClosed_preimage 0

/-- The intersection `feasibleSet g ∩ {u | dist u u₀ ≤ r}` of the feasible set with a closed ball.
-/
def feasibleClosedBall [PseudoMetricSpace E] (g : J → E → ℝ) (u₀ : E) (r : ℝ) : Set E :=
  {u ∈ feasibleSet g | dist u u₀ ≤ r}

/-- Definitional unfolding of `feasibleClosedBall`. -/
theorem feasibleClosedBall_def [PseudoMetricSpace E] (g : J → E → ℝ) (u₀ : E) (r : ℝ) :
    feasibleClosedBall g u₀ r = {u ∈ feasibleSet g | dist u u₀ ≤ r} := rfl

/-- Membership characterization for `feasibleClosedBall`. -/
@[simp, grind =]
theorem mem_feasibleClosedBall_iff [PseudoMetricSpace E] {g : J → E → ℝ} {u₀ u : E} {r : ℝ} :
    u ∈ feasibleClosedBall g u₀ r ↔ u ∈ feasibleSet g ∧ dist u u₀ ≤ r := Iff.rfl

/-- The center `u₀` belongs to `feasibleClosedBall g u₀ r` whenever `u₀ ∈ feasibleSet g` and
`0 ≤ r`. -/
theorem self_mem_feasibleClosedBall [PseudoMetricSpace E] {g : J → E → ℝ} {u₀ : E} {r : ℝ}
    (hu₀ : u₀ ∈ feasibleSet g) (hr : 0 ≤ r) : u₀ ∈ feasibleClosedBall g u₀ r :=
  ⟨hu₀, by simpa using hr⟩

/-- `feasibleClosedBall g u₀ r` is a subset of `feasibleSet g`. -/
theorem feasibleClosedBall_subset_feasibleSet [PseudoMetricSpace E] (g : J → E → ℝ) (u₀ : E)
    (r : ℝ) : feasibleClosedBall g u₀ r ⊆ feasibleSet g := fun _ h ↦ h.1

end FeasibleSet

/-! ### Weakly Generalized Gradient of Interval-Valued Functions -/

section WeakGenGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weakly generalized gradient `\partial^0 f(u)` of an interval-valued function
`f : H → NonemptyInterval ℝ`, defined as the convex hull of `\partial^0 f^c(u) \cup
\partial^0 f^w(u)`. -/
noncomputable def ivfWeakGenGrad (f : H → NonemptyInterval ℝ) (u : H) : Set H :=
  convexHull ℝ
    (VariationalAnalysis.clarkeGradSubdiff (fun x ↦ (f x).center) u ∪
      VariationalAnalysis.clarkeGradSubdiff (fun x ↦ (f x).width) u)

/-- Definitional unfolding of `ivfWeakGenGrad`. -/
theorem ivfWeakGenGrad_def (f : H → NonemptyInterval ℝ) (u : H) :
    ivfWeakGenGrad f u =
      convexHull ℝ
        (VariationalAnalysis.clarkeGradSubdiff (fun x ↦ (f x).center) u ∪
          VariationalAnalysis.clarkeGradSubdiff (fun x ↦ (f x).width) u) := rfl

/-- The Clarke subdifferential of the center function is contained in `ivfWeakGenGrad f u`. -/
theorem clarkeGradSubdiff_center_subset_ivfWeakGenGrad (f : H → NonemptyInterval ℝ) (u : H) :
    VariationalAnalysis.clarkeGradSubdiff (fun x ↦ (f x).center) u ⊆ ivfWeakGenGrad f u :=
  Set.subset_union_left.trans (subset_convexHull ℝ _)

/-- The Clarke subdifferential of the width function is contained in `ivfWeakGenGrad f u`. -/
theorem clarkeGradSubdiff_width_subset_ivfWeakGenGrad (f : H → NonemptyInterval ℝ) (u : H) :
    VariationalAnalysis.clarkeGradSubdiff (fun x ↦ (f x).width) u ⊆ ivfWeakGenGrad f u :=
  Set.subset_union_right.trans (subset_convexHull ℝ _)

/-- `ivfWeakGenGrad f u` is always convex. -/
theorem convex_ivfWeakGenGrad (f : H → NonemptyInterval ℝ) (u : H) :
    Convex ℝ (ivfWeakGenGrad f u) :=
  convex_convexHull ℝ _

/-- If `f` is locally Lipschitz, then `ivfWeakGenGrad f u` is nonempty at every `u`. -/
theorem nonempty_ivfWeakGenGrad_of_locallyLipschitz [CompleteSpace H]
    {f : H → NonemptyInterval ℝ} (hf : LocallyLipschitz f) (u : H) :
    (ivfWeakGenGrad f u).Nonempty := by
  have hc : VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ (f x).center) u :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (NonemptyInterval.locallyLipschitz_iff_center_and_width.1 hf).1 u
  exact hc.nonempty_clarkeGradSubdiff.mono (clarkeGradSubdiff_center_subset_ivfWeakGenGrad f u)

/-- In finite dimensions, `ivfWeakGenGrad f u` is compact whenever `f` is locally Lipschitz. -/
theorem isCompact_ivfWeakGenGrad_of_locallyLipschitz [FiniteDimensional ℝ H]
    {f : H → NonemptyInterval ℝ} (hf : LocallyLipschitz f) (u : H) :
    IsCompact (ivfWeakGenGrad f u) := by
  have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 hf
  obtain ⟨Kc, hKc⟩ :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.1 u
  obtain ⟨Kw, hKw⟩ :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.2 u
  exact IsCompact.convexHull
    (hKc.isCompact_clarkeGradSubdiff.union hKw.isCompact_clarkeGradSubdiff)

private lemma clarkeGradSubdiff_half_smul_norm_sub_subset
    (u₀ u : H) {δ : ℝ} (hδ : 0 ≤ δ) :
    VariationalAnalysis.clarkeGradSubdiff (fun x : H ↦ (δ / 2) * ‖x - u₀‖) u ⊆
      Metric.closedBall (0 : H) δ := by
  intro g hg
  have hhalf : 0 ≤ δ / 2 := by linarith
  have hlip : VariationalAnalysis.IsLocallyLipschitzWithAt (δ / 2)
      (fun x : H ↦ (δ / 2) * ‖x - u₀‖) u := by
    refine ⟨hhalf, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hhalf]
    refine mul_le_mul_of_nonneg_left ?_ hhalf
    calc |‖y - u₀‖ - ‖z - u₀‖| ≤ ‖(y - u₀) - (z - u₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖y - z‖ := by rw [sub_sub_sub_cancel_right]
  have hnorm : ‖g‖ ≤ δ / 2 := hlip.norm_le_of_mem_clarkeGradSubdiff hg
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

/-- Perturbation inclusion for the weakly generalized gradient (Remark 2.3): for `u₀ ∈ H` and
`δ ≥ 0`, `\partial^0(f(·) + [0, δ‖· - u₀‖])(u) ⊆ \partial^0 f(u) + \overline{B}(0, δ)`. -/
theorem ivfWeakGenGrad_add_ofZeroRight_norm_subset [CompleteSpace H]
    {f : H → NonemptyInterval ℝ} (hf : LocallyLipschitz f) (u₀ u : H) {δ : ℝ} (hδ : 0 ≤ δ) :
    ivfWeakGenGrad
        (fun x ↦
          f x + NonemptyInterval.ofZeroRight (δ * ‖x - u₀‖) (mul_nonneg hδ (norm_nonneg _)))
        u ⊆
      ivfWeakGenGrad f u + Metric.closedBall (0 : H) δ := by
  have hhalf : 0 ≤ δ / 2 := by linarith
  have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 hf
  have hcl_c : VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ (f x).center) u :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.1 u
  have hcl_w : VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ (f x).width) u :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.2 u
  have hpen_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun x : H ↦ (δ / 2) * ‖x - u₀‖) u := by
    refine ⟨δ / 2, hhalf, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hhalf]
    refine mul_le_mul_of_nonneg_left ?_ hhalf
    calc |‖y - u₀‖ - ‖z - u₀‖| ≤ ‖(y - u₀) - (z - u₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖y - z‖ := by rw [sub_sub_sub_cancel_right]
  have hconv : Convex ℝ (ivfWeakGenGrad f u + Metric.closedBall (0 : H) δ) :=
    (convex_ivfWeakGenGrad f u).add (convex_closedBall (0 : H) δ)
  refine convexHull_min ?_ hconv
  rintro g (hg | hg)
  · have heq : (fun x ↦
        (f x + NonemptyInterval.ofZeroRight (δ * ‖x - u₀‖)
          (mul_nonneg hδ (norm_nonneg _))).center) =
        (fun x ↦ (f x).center) + (fun x ↦ (δ / 2) * ‖x - u₀‖) := by
      ext x
      simp only [Pi.add_apply, NonemptyInterval.center_add, NonemptyInterval.center_ofZeroRight,
        div_eq_mul_inv]
      ring
    rw [heq] at hg
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ :=
      Set.mem_add.1 (VariationalAnalysis.clarkeGradSubdiff_add_subset hcl_c hpen_lip hg)
    exact Set.add_mem_add (clarkeGradSubdiff_center_subset_ivfWeakGenGrad f u hg₁)
      (clarkeGradSubdiff_half_smul_norm_sub_subset u₀ u hδ hg₂)
  · have heq : (fun x ↦
        (f x + NonemptyInterval.ofZeroRight (δ * ‖x - u₀‖)
          (mul_nonneg hδ (norm_nonneg _))).width) =
        (fun x ↦ (f x).width) + (fun x ↦ (δ / 2) * ‖x - u₀‖) := by
      ext x
      simp only [Pi.add_apply, NonemptyInterval.width_add, NonemptyInterval.width_ofZeroRight,
        div_eq_mul_inv]
      ring
    rw [heq] at hg
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ :=
      Set.mem_add.1 (VariationalAnalysis.clarkeGradSubdiff_add_subset hcl_w hpen_lip hg)
    exact Set.add_mem_add (clarkeGradSubdiff_width_subset_ivfWeakGenGrad f u hg₁)
      (clarkeGradSubdiff_half_smul_norm_sub_subset u₀ u hδ hg₂)

end WeakGenGrad

/-! ### Approximate Solutions of MIOP (Definition 2.5, Remark 2.4, Proposition 2.1) -/

section SolutionConcepts

variable {E K : Type*}

/-- A point `z₀ ∈ S` is a *locally weak minimal solution* of the multiobjective interval-valued
optimization problem `(F, S)` if there is a neighborhood `U` of `z₀` such that no `z ∈ S ∩ U`
satisfies `F k z ≺cw F k z₀` for all `k : K` (Definition 2.5(i)). -/
def IsLocallyWeakMinimal [TopologicalSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (z₀ : E) : Prop :=
  z₀ ∈ S ∧ ∃ U ∈ 𝓝 z₀, ¬ ∃ z ∈ S ∩ U, ∀ k : K, NonemptyInterval.ltCW (F k z) (F k z₀)

/-- Definitional unfolding of `IsLocallyWeakMinimal`. -/
theorem isLocallyWeakMinimal_def [TopologicalSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (z₀ : E) :
    IsLocallyWeakMinimal F S z₀ ↔
      z₀ ∈ S ∧ ∃ U ∈ 𝓝 z₀, ¬ ∃ z ∈ S ∩ U, ∀ k : K, NonemptyInterval.ltCW (F k z) (F k z₀) :=
  Iff.rfl

/-- A point `z₀ ∈ S` is a *locally weak `ε`-minimal solution* of `(F, S)` if there is a
neighborhood `U` of `z₀` such that no `z ∈ S ∩ U` satisfies `F k z + [0, ε k] ≺cw F k z₀`
for all `k : K` (Definition 2.5(ii)). -/
def IsLocallyWeakEpsMinimal [TopologicalSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) (z₀ : E) : Prop :=
  z₀ ∈ S ∧ ∃ U ∈ 𝓝 z₀, ¬ ∃ z ∈ S ∩ U, ∀ k : K,
    NonemptyInterval.ltCW (F k z + NonemptyInterval.ofZeroRight (ε k) (hε k)) (F k z₀)

/-- Definitional unfolding of `IsLocallyWeakEpsMinimal`. -/
theorem isLocallyWeakEpsMinimal_def [TopologicalSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) (z₀ : E) :
    IsLocallyWeakEpsMinimal F S ε hε z₀ ↔
      z₀ ∈ S ∧ ∃ U ∈ 𝓝 z₀, ¬ ∃ z ∈ S ∩ U, ∀ k : K,
        NonemptyInterval.ltCW (F k z + NonemptyInterval.ofZeroRight (ε k) (hε k)) (F k z₀) :=
  Iff.rfl

/-- A point `z₀ ∈ S` is a *locally weak `ε`-quasi-minimal solution* of `(F, S)` if there is a
neighborhood `U` of `z₀` such that no `z ∈ S ∩ U` satisfies
`F k z + [0, ε k * dist z z₀] ≺cw F k z₀` for all `k : K` (Definition 2.5(iii)). -/
def IsLocallyWeakEpsQuasiMinimal [PseudoMetricSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) (z₀ : E) : Prop :=
  z₀ ∈ S ∧ ∃ U ∈ 𝓝 z₀, ¬ ∃ z ∈ S ∩ U, ∀ k : K,
    NonemptyInterval.ltCW
      (F k z + NonemptyInterval.ofZeroRight (ε k * dist z z₀) (mul_nonneg (hε k) dist_nonneg))
      (F k z₀)

/-- Definitional unfolding of `IsLocallyWeakEpsQuasiMinimal`. -/
theorem isLocallyWeakEpsQuasiMinimal_def [PseudoMetricSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) (z₀ : E) :
    IsLocallyWeakEpsQuasiMinimal F S ε hε z₀ ↔
      z₀ ∈ S ∧ ∃ U ∈ 𝓝 z₀, ¬ ∃ z ∈ S ∩ U, ∀ k : K,
        NonemptyInterval.ltCW
          (F k z + NonemptyInterval.ofZeroRight (ε k * dist z z₀) (mul_nonneg (hε k) dist_nonneg))
          (F k z₀) :=
  Iff.rfl

/-- The global weak minimal solution set `M(F, S)` of `(F, S)` (Definition 2.5). -/
def weakMinimalSet (F : K → E → NonemptyInterval ℝ) (S : Set E) : Set E :=
  {z₀ ∈ S | ¬ ∃ z ∈ S, ∀ k : K, NonemptyInterval.ltCW (F k z) (F k z₀)}

/-- Definitional unfolding of `weakMinimalSet`. -/
theorem weakMinimalSet_def (F : K → E → NonemptyInterval ℝ) (S : Set E) :
    weakMinimalSet F S =
      {z₀ ∈ S | ¬ ∃ z ∈ S, ∀ k : K, NonemptyInterval.ltCW (F k z) (F k z₀)} := rfl

/-- Membership characterization for `weakMinimalSet`. -/
@[simp, grind =]
theorem mem_weakMinimalSet_iff {F : K → E → NonemptyInterval ℝ} {S : Set E} {z₀ : E} :
    z₀ ∈ weakMinimalSet F S ↔
      z₀ ∈ S ∧ ¬ ∃ z ∈ S, ∀ k : K, NonemptyInterval.ltCW (F k z) (F k z₀) := Iff.rfl

/-- The global weak `ε`-minimal solution set `M(F, S, ε)` of `(F, S)` (Definition 2.5). -/
def weakEpsMinimalSet (F : K → E → NonemptyInterval ℝ) (S : Set E)
    (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) : Set E :=
  {z₀ ∈ S | ¬ ∃ z ∈ S, ∀ k : K,
    NonemptyInterval.ltCW (F k z + NonemptyInterval.ofZeroRight (ε k) (hε k)) (F k z₀)}

/-- Definitional unfolding of `weakEpsMinimalSet`. -/
theorem weakEpsMinimalSet_def (F : K → E → NonemptyInterval ℝ) (S : Set E)
    (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) :
    weakEpsMinimalSet F S ε hε =
      {z₀ ∈ S | ¬ ∃ z ∈ S, ∀ k : K,
        NonemptyInterval.ltCW (F k z + NonemptyInterval.ofZeroRight (ε k) (hε k)) (F k z₀)} :=
  rfl

/-- Membership characterization for `weakEpsMinimalSet`. -/
@[simp, grind =]
theorem mem_weakEpsMinimalSet_iff {F : K → E → NonemptyInterval ℝ} {S : Set E}
    {ε : K → ℝ} {hε : ∀ k, 0 ≤ ε k} {z₀ : E} :
    z₀ ∈ weakEpsMinimalSet F S ε hε ↔
      z₀ ∈ S ∧ ¬ ∃ z ∈ S, ∀ k : K,
        NonemptyInterval.ltCW (F k z + NonemptyInterval.ofZeroRight (ε k) (hε k)) (F k z₀) :=
  Iff.rfl

/-- The global weak `ε`-quasi-minimal solution set `QM(F, S, ε)` of `(F, S)` (Definition 2.5). -/
def weakEpsQuasiMinimalSet [PseudoMetricSpace E] (F : K → E → NonemptyInterval ℝ) (S : Set E)
    (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) : Set E :=
  {z₀ ∈ S | ¬ ∃ z ∈ S, ∀ k : K,
    NonemptyInterval.ltCW
      (F k z + NonemptyInterval.ofZeroRight (ε k * dist z z₀) (mul_nonneg (hε k) dist_nonneg))
      (F k z₀)}

/-- Definitional unfolding of `weakEpsQuasiMinimalSet`. -/
theorem weakEpsQuasiMinimalSet_def [PseudoMetricSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (ε : K → ℝ) (hε : ∀ k, 0 ≤ ε k) :
    weakEpsQuasiMinimalSet F S ε hε =
      {z₀ ∈ S | ¬ ∃ z ∈ S, ∀ k : K,
        NonemptyInterval.ltCW
          (F k z + NonemptyInterval.ofZeroRight (ε k * dist z z₀) (mul_nonneg (hε k) dist_nonneg))
          (F k z₀)} := rfl

/-- Membership characterization for `weakEpsQuasiMinimalSet`. -/
@[simp, grind =]
theorem mem_weakEpsQuasiMinimalSet_iff [PseudoMetricSpace E] {F : K → E → NonemptyInterval ℝ}
    {S : Set E} {ε : K → ℝ} {hε : ∀ k, 0 ≤ ε k} {z₀ : E} :
    z₀ ∈ weakEpsQuasiMinimalSet F S ε hε ↔
      z₀ ∈ S ∧ ¬ ∃ z ∈ S, ∀ k : K,
        NonemptyInterval.ltCW
          (F k z + NonemptyInterval.ofZeroRight (ε k * dist z z₀) (mul_nonneg (hε k) dist_nonneg))
          (F k z₀) := Iff.rfl

/-- Local weak minimality is equivalent to weak minimality on `S ∩ U` for some neighborhood `U`.
-/
theorem isLocallyWeakMinimal_iff_exists_nhds [TopologicalSpace E]
    {F : K → E → NonemptyInterval ℝ} {S : Set E} {z₀ : E} :
    IsLocallyWeakMinimal F S z₀ ↔ ∃ U ∈ 𝓝 z₀, z₀ ∈ weakMinimalSet F (S ∩ U) := by
  rw [isLocallyWeakMinimal_def]
  refine ⟨fun ⟨hz₀, U, hU, hno⟩ ↦ ⟨U, hU, ⟨hz₀, mem_of_mem_nhds hU⟩, hno⟩, ?_⟩
  rintro ⟨U, hU, ⟨hz₀, _⟩, hno⟩
  exact ⟨hz₀, U, hU, hno⟩

/-- A point `z₀ ∈ S` lies in `QM(F, S, ε)` if and only if it is a global weak minimal solution
of the perturbed objective `z ↦ F k z + [0, ε k * dist z z₀]` on `S`. -/
theorem mem_weakEpsQuasiMinimalSet_iff_mem_weakMinimalSet_perturbed [PseudoMetricSpace E]
    {F : K → E → NonemptyInterval ℝ} {S : Set E} {ε : K → ℝ} {hε : ∀ k, 0 ≤ ε k} {z₀ : E} :
    z₀ ∈ weakEpsQuasiMinimalSet F S ε hε ↔
      z₀ ∈ weakMinimalSet
        (fun k z ↦ F k z +
          NonemptyInterval.ofZeroRight (ε k * dist z z₀) (mul_nonneg (hε k) dist_nonneg))
        S := by
  simp [NonemptyInterval.ofZeroRight_zero]

/-- A point `z₀ ∈ S` is locally weak `ε`-quasi-minimal on `S` if and only if it is locally weak
minimal for the perturbed objective `z ↦ F k z + [0, ε k * dist z z₀]` on `S`. -/
theorem isLocallyWeakEpsQuasiMinimal_iff_isLocallyWeakMinimal_perturbed [PseudoMetricSpace E]
    {F : K → E → NonemptyInterval ℝ} {S : Set E} {ε : K → ℝ} {hε : ∀ k, 0 ≤ ε k} {z₀ : E} :
    IsLocallyWeakEpsQuasiMinimal F S ε hε z₀ ↔
      IsLocallyWeakMinimal
        (fun k z ↦ F k z +
          NonemptyInterval.ofZeroRight (ε k * dist z z₀) (mul_nonneg (hε k) dist_nonneg))
        S z₀ := by
  simp [isLocallyWeakEpsQuasiMinimal_def, isLocallyWeakMinimal_def,
    NonemptyInterval.ofZeroRight_zero]

/-- For `ε = 0`, `weakEpsMinimalSet` coincides with `weakMinimalSet` (Remark 2.4). -/
@[simp]
theorem weakEpsMinimalSet_zero (F : K → E → NonemptyInterval ℝ) (S : Set E) :
    weakEpsMinimalSet F S 0 (fun _ ↦ le_rfl) = weakMinimalSet F S := by
  ext z₀; simp [NonemptyInterval.ofZeroRight_zero]

/-- For `ε = 0`, `weakEpsQuasiMinimalSet` coincides with `weakMinimalSet` (Remark 2.4). -/
@[simp]
theorem weakEpsQuasiMinimalSet_zero [PseudoMetricSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) :
    weakEpsQuasiMinimalSet F S 0 (fun _ ↦ le_rfl) = weakMinimalSet F S := by
  ext z₀; simp [NonemptyInterval.ofZeroRight_zero]

/-- For `ε = 0`, `IsLocallyWeakEpsMinimal` reduces to `IsLocallyWeakMinimal` (Remark 2.4). -/
@[simp]
theorem isLocallyWeakEpsMinimal_zero_iff [TopologicalSpace E] (F : K → E → NonemptyInterval ℝ)
    (S : Set E) (z₀ : E) :
    IsLocallyWeakEpsMinimal F S 0 (fun _ ↦ le_rfl) z₀ ↔ IsLocallyWeakMinimal F S z₀ := by
  simp [isLocallyWeakEpsMinimal_def, isLocallyWeakMinimal_def, NonemptyInterval.ofZeroRight_zero]

/-- For `ε = 0`, `IsLocallyWeakEpsQuasiMinimal` reduces to `IsLocallyWeakMinimal` (Remark 2.4).
-/
@[simp]
theorem isLocallyWeakEpsQuasiMinimal_zero_iff [PseudoMetricSpace E]
    (F : K → E → NonemptyInterval ℝ) (S : Set E) (z₀ : E) :
    IsLocallyWeakEpsQuasiMinimal F S 0 (fun _ ↦ le_rfl) z₀ ↔ IsLocallyWeakMinimal F S z₀ := by
  simp [isLocallyWeakEpsQuasiMinimal_def, isLocallyWeakMinimal_def,
    NonemptyInterval.ofZeroRight_zero]

/-- Every global weak minimal solution is locally weak minimal. -/
theorem IsLocallyWeakMinimal.of_mem_weakMinimalSet [TopologicalSpace E]
    {F : K → E → NonemptyInterval ℝ} {S : Set E} {z₀ : E} (hz₀ : z₀ ∈ weakMinimalSet F S) :
    IsLocallyWeakMinimal F S z₀ :=
  ⟨hz₀.1, Set.univ, Filter.univ_mem, fun ⟨z, ⟨hzS, _⟩, hlt⟩ ↦ hz₀.2 ⟨z, hzS, hlt⟩⟩

/-- Proposition 2.1: If `ε₀ > 0` and `u₀ ∈ QM(F, S, (√ε₀, ..., √ε₀))`, then
`u₀ ∈ M(F, {z ∈ S | dist z u₀ ≤ √ε₀}, (ε₀, ..., ε₀))`. -/
theorem mem_weakEpsMinimalSet_closedBall_of_mem_weakEpsQuasiMinimalSet [PseudoMetricSpace E]
    {F : K → E → NonemptyInterval ℝ} {S : Set E} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {u₀ : E}
    (hu₀ : u₀ ∈ weakEpsQuasiMinimalSet F S (fun _ ↦ Real.sqrt ε₀) (fun _ ↦ Real.sqrt_nonneg _)) :
    u₀ ∈ weakEpsMinimalSet F {z ∈ S | dist z u₀ ≤ Real.sqrt ε₀}
      (fun _ ↦ ε₀) (fun _ ↦ hε₀.le) := by
  refine ⟨⟨hu₀.1, by simp [Real.sqrt_nonneg]⟩, ?_⟩
  rintro ⟨z', ⟨hz'S, hz'ball⟩, hlt⟩
  refine hu₀.2 ⟨z', hz'S, fun k ↦ ?_⟩
  have hk := hlt k
  rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
    NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at hk ⊢
  have hmul : Real.sqrt ε₀ * dist z' u₀ ≤ ε₀ := by
    calc Real.sqrt ε₀ * dist z' u₀ ≤ Real.sqrt ε₀ * Real.sqrt ε₀ :=
          mul_le_mul_of_nonneg_left hz'ball (Real.sqrt_nonneg ε₀)
      _ = ε₀ := Real.mul_self_sqrt hε₀.le
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

end SolutionConcepts

end Papers.arxiv_2502_12506
