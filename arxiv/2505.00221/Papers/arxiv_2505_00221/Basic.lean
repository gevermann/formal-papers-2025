/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Christian Kroer,
   "Strongly Convex Maximization via the Frank-Wolfe Algorithm with the Kurdyka-Łojasiewicz
   Inequality", arXiv:2505.00221, https://arxiv.org/abs/2505.00221. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Convex.Strong

/-!
# Greedy Frank-Wolfe Algorithm for Strongly Convex Maximization

This module formalizes the core definitions and classical convergence analysis for the Greedy
Frank-Wolfe (`GFW`, also known as `ConGradU`) unit-step-size conditional gradient algorithm for
maximizing a strongly convex, smooth function over a nonempty compact set
(Aktaş and Kroer, `arXiv:2505.00221`, Sections 1 and 2.2):

1. **Algorithm and optimality measures**: `IsGFWSequence`, `exists_isGFWSequence`, the
   Frank-Wolfe duality gap `fwGap`, `IsStationaryOn`, and `IsStrictlyStationaryOn`.
2. **Convex-hull invariance and extreme-point attainment**: `convexHull_sup_eq`,
   `exists_extremePoint_isMaxOn_of_isCompact`, and `isGFWSequence_convexHull_iff`.
3. **One-step strong-convexity ascent and classical convergence**: `gfw_iterate_connection` and
   `gfw_classic_convergence` (monotonicity of objective values, summability and $O(1/k)$ decay of
   $\gamma(x_k) + \frac{m}{2} \|x_{k+1} - x_k\|^2$, dichotomy between finite stationarity and
   strict ascent, and first-order stationarity of every cluster point).

## Main declarations

- `Papers.arxiv_2505_00221.IsGFWSequence`,
  `Papers.arxiv_2505_00221.exists_isGFWSequence`,
  `Papers.arxiv_2505_00221.fwGap`,
  `Papers.arxiv_2505_00221.IsStationaryOn`,
  `Papers.arxiv_2505_00221.IsStrictlyStationaryOn`.
- `Papers.arxiv_2505_00221.convexHull_sup_eq`,
  `Papers.arxiv_2505_00221.exists_extremePoint_isMaxOn_of_isCompact`,
  `Papers.arxiv_2505_00221.isGFWSequence_convexHull_iff`.
- `Papers.arxiv_2505_00221.gfw_iterate_connection`,
  `Papers.arxiv_2505_00221.gfw_classic_convergence`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.00221`):
- `\label{eq:optimization_model}` and `\label{as:convex_smooth_compact}`: blanket model
  $\max_{x \in \mathcal{X}} g(x)$ with strongly convex smooth $g$ and nonempty compact
  $\mathcal{X}$.
- `\label{prop:cvx_hull_sup}`: `convexHull_sup_eq`,
  `exists_extremePoint_isMaxOn_of_isCompact`.
- `\label{alg:gfw}`: `IsGFWSequence`, `exists_isGFWSequence`.
- `\label{prop:cvx_hull_iterate}`: `isGFWSequence_convexHull_iff`.
- `\label{eq:fw_gap}`: `fwGap`.
- `\label{lemma:iterate_connection}`:
  `gfw_iterate_connection`.
- `\label{thm:classic_convergence}`:
  `gfw_classic_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2505_00221

/-! ### Greedy Frank-Wolfe Sequences, Duality Gap, and Stationarity -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A sequence `x : ℕ → E` is a **Greedy Frank-Wolfe (`GFW`) sequence** for maximizing `g : E → ℝ`
over `X : Set E` if `x 0 ∈ X` and for every `k : ℕ`, `x (k + 1)` maximizes the linearized
objective `y ↦ ⟪gradient g (x k), y⟫_ℝ` over `X`. -/
def IsGFWSequence (g : E → ℝ) (X : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ X ∧ ∀ k : ℕ, IsMaxOn (fun y ↦ ⟪gradient g (x k), y⟫_ℝ) X (x (k + 1)) ∧ x (k + 1) ∈ X

/-- Definitional unfolding of `IsGFWSequence`. -/
theorem isGFWSequence_def (g : E → ℝ) (X : Set E) (x : ℕ → E) :
    IsGFWSequence g X x =
      (x 0 ∈ X ∧
        ∀ k : ℕ, IsMaxOn (fun y ↦ ⟪gradient g (x k), y⟫_ℝ) X (x (k + 1)) ∧ x (k + 1) ∈ X) :=
  rfl

/-- Simplification equivalence for `IsGFWSequence`. -/
@[simp, grind =]
theorem isGFWSequence_iff {g : E → ℝ} {X : Set E} {x : ℕ → E} :
    IsGFWSequence g X x ↔
      x 0 ∈ X ∧
        ∀ k : ℕ, IsMaxOn (fun y ↦ ⟪gradient g (x k), y⟫_ℝ) X (x (k + 1)) ∧ x (k + 1) ∈ X :=
  Iff.rfl

/-- Every iterate of a GFW sequence belongs to the feasible set `X`. -/
theorem IsGFWSequence.mem {g : E → ℝ} {X : Set E} {x : ℕ → E}
    (hx : IsGFWSequence g X x) : ∀ k : ℕ, x k ∈ X
  | 0 => hx.1
  | k + 1 => (hx.2 k).2

/-- At step `k`, `x (k + 1)` maximizes `y ↦ ⟪gradient g (x k), y⟫_ℝ` on `X`. -/
theorem IsGFWSequence.isMaxOn_step {g : E → ℝ} {X : Set E} {x : ℕ → E}
    (hx : IsGFWSequence g X x) (k : ℕ) :
    IsMaxOn (fun y ↦ ⟪gradient g (x k), y⟫_ℝ) X (x (k + 1)) :=
  (hx.2 k).1

/-- Linear optimality inequality for a GFW step:
`⟪gradient g (x k), y⟫_ℝ ≤ ⟪gradient g (x k), x (k + 1)⟫_ℝ` for all `y ∈ X`. -/
theorem IsGFWSequence.inner_grad_le {g : E → ℝ} {X : Set E} {x : ℕ → E}
    (hx : IsGFWSequence g X x) (k : ℕ) {y : E} (hy : y ∈ X) :
    ⟪gradient g (x k), y⟫_ℝ ≤ ⟪gradient g (x k), x (k + 1)⟫_ℝ :=
  (hx.2 k).1 hy

/-- Existence of a Greedy Frank-Wolfe sequence starting from any `x₀ ∈ X` when `X` is compact. -/
theorem exists_isGFWSequence {g : E → ℝ} {X : Set E} (hX : IsCompact X)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsGFWSequence g X x := by
  have hstep : ∀ u : E, ∃ v ∈ X, IsMaxOn (fun y ↦ ⟪gradient g u, y⟫_ℝ) X v := fun u ↦ by
    have hcont : Continuous (fun y : E ↦ ⟪gradient g u, y⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact hX.exists_isMaxOn ⟨x₀, hx₀⟩ hcont.continuousOn
  choose next hnext_mem hnext_max using hstep
  refine ⟨Nat.rec x₀ (fun _ prev ↦ next prev), rfl, hx₀, fun k ↦ ?_⟩
  exact ⟨hnext_max _, hnext_mem _⟩

/-- The **Frank-Wolfe duality gap**
$\gamma(x) := \sup \{ \langle \nabla g(x), y - x \rangle : y \in X \}$
for maximizing `g` over `X`. -/
noncomputable def fwGap (g : E → ℝ) (X : Set E) (x : E) : ℝ :=
  sSup ((fun y ↦ ⟪gradient g x, y - x⟫_ℝ) '' X)

/-- Definitional unfolding of `fwGap`. -/
theorem fwGap_def (g : E → ℝ) (X : Set E) (x : E) :
    fwGap g X x = sSup ((fun y ↦ ⟪gradient g x, y - x⟫_ℝ) '' X) :=
  rfl

/-- On a compact set `X`, `⟪gradient g x, y - x⟫_ℝ ≤ fwGap g X x` for all `y ∈ X`. -/
theorem inner_grad_sub_le_fwGap (g : E → ℝ) {X : Set E} (hX : IsCompact X)
    (x : E) {y : E} (hy : y ∈ X) :
    ⟪gradient g x, y - x⟫_ℝ ≤ fwGap g X x := by
  have hcont : Continuous (fun z : E ↦ ⟪gradient g x, z - x⟫_ℝ) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hbdd : BddAbove ((fun z ↦ ⟪gradient g x, z - x⟫_ℝ) '' X) :=
    (hX.image hcont).bddAbove
  exact le_csSup hbdd ⟨y, hy, rfl⟩

/-- If `x ∈ X` and `X` is compact, then `0 ≤ fwGap g X x`. -/
theorem fwGap_nonneg (g : E → ℝ) {X : Set E} (hX : IsCompact X) {x : E} (hx : x ∈ X) :
    0 ≤ fwGap g X x := by
  have h := inner_grad_sub_le_fwGap g hX x hx
  simpa using h

/-- Along a GFW sequence on a compact set `X`, `fwGap g X (x k)` is attained at `x (k + 1)`. -/
theorem fwGap_eq_inner_succ {g : E → ℝ} {X : Set E} (hX : IsCompact X)
    {x : ℕ → E} (hx : IsGFWSequence g X x) (k : ℕ) :
    fwGap g X (x k) = ⟪gradient g (x k), x (k + 1) - x k⟫_ℝ := by
  apply le_antisymm
  · refine csSup_le (Nonempty.image _ ⟨x 0, hx.1⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [inner_sub_right, inner_sub_right]
    linarith [hx.inner_grad_le k hy]
  · exact inner_grad_sub_le_fwGap g hX (x k) (hx.mem (k + 1))

/-- First-order stationarity of `x ∈ X` for maximizing `g` over `X`:
$\langle \nabla g(x), z - x \rangle \le 0$ for all $z \in X$. -/
def IsStationaryOn (g : E → ℝ) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∀ z ∈ X, ⟪gradient g x, z - x⟫_ℝ ≤ 0

/-- Simplification equivalence for `IsStationaryOn`. -/
@[simp, grind =]
theorem isStationaryOn_iff {g : E → ℝ} {X : Set E} {x : E} :
    IsStationaryOn g X x ↔ x ∈ X ∧ ∀ z ∈ X, ⟪gradient g x, z - x⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- On a compact set `X`, `x ∈ X` is stationary iff `fwGap g X x = 0`. -/
theorem isStationaryOn_iff_fwGap_eq_zero {g : E → ℝ} {X : Set E} (hX : IsCompact X)
    {x : E} (hx : x ∈ X) :
    IsStationaryOn g X x ↔ fwGap g X x = 0 := by
  constructor
  · intro hstat
    apply le_antisymm _ (fwGap_nonneg g hX hx)
    refine csSup_le (Nonempty.image _ ⟨x, hx⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hstat.2 z hz
  · intro hgap
    refine ⟨hx, fun z hz ↦ ?_⟩
    linarith [inner_grad_sub_le_fwGap g hX x hz]

/-- Strict first-order stationarity of `x ∈ X` for maximizing `g` over `X`:
$\langle \nabla g(x), z - x \rangle < 0$ for all $z \in X$ with $z \neq x$. -/
def IsStrictlyStationaryOn (g : E → ℝ) (X : Set E) (x : E) : Prop :=
  x ∈ X ∧ ∀ z ∈ X, z ≠ x → ⟪gradient g x, z - x⟫_ℝ < 0

/-- Simplification equivalence for `IsStrictlyStationaryOn`. -/
@[simp, grind =]
theorem isStrictlyStationaryOn_iff {g : E → ℝ} {X : Set E} {x : E} :
    IsStrictlyStationaryOn g X x ↔ x ∈ X ∧ ∀ z ∈ X, z ≠ x → ⟪gradient g x, z - x⟫_ℝ < 0 :=
  Iff.rfl

end Definitions

/-! ### Convex Hull Supremum and Extreme-Point Attainment (Propositions 2.1 and 2.2) -/

section ConvexHullProp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every point of `convexHull ℝ S` is bounded above under a convex function `g : E → ℝ` by `g z`
for some `z ∈ S`. -/
private lemma exists_mem_le_of_mem_convexHull {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {S : Set E} {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ z ∈ S, g x ≤ g z := by
  rw [convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, rfl⟩
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw_sum
  have hconv := hg.map_sum_le (p := z) hw_nn hw_sum (fun _ _ ↦ trivial)
  simp only [smul_eq_mul] at hconv
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image t (fun i ↦ g (z i)) ht_ne
  refine ⟨z i₀, hz_mem i₀ hi₀, hconv.trans ?_⟩
  calc ∑ i ∈ t, w i * g (z i)
      ≤ ∑ i ∈ t, w i * g (z i₀) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmax i hi) (hw_nn i hi)
    _ = (∑ i ∈ t, w i) * g (z i₀) := (Finset.sum_mul t w (g (z i₀))).symm
    _ = g (z i₀) := by rw [hw_sum, one_mul]

/-- **Proposition 2.1(1) (`prop:cvx_hull_sup`)**: For a convex function `g : E → ℝ` and any
nonempty set `S ⊆ E`, the supremum of `g` over `convexHull ℝ S` equals the supremum of `g` over `S`,
and if `g` attains its supremum on `convexHull ℝ S`, it also attains its supremum on `S`. -/
theorem convexHull_sup_eq {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {S : Set E} (hS : S.Nonempty) :
    sSup (g '' convexHull ℝ S) = sSup (g '' S) ∧
      ((∃ x ∈ convexHull ℝ S, IsMaxOn g (convexHull ℝ S) x) →
        ∃ z ∈ S, IsMaxOn g S z) := by
  have hsub : g '' S ⊆ g '' convexHull ℝ S := Set.image_mono (subset_convexHull ℝ S)
  have hbdd_iff : BddAbove (g '' convexHull ℝ S) ↔ BddAbove (g '' S) := by
    refine ⟨fun h ↦ h.mono hsub, ?_⟩
    rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hle⟩ := exists_mem_le_of_mem_convexHull hg hx
    exact hle.trans (hM ⟨z, hz, rfl⟩)
  have hsup : sSup (g '' convexHull ℝ S) = sSup (g '' S) := by
    by_cases hbdd : BddAbove (g '' S)
    · apply le_antisymm
      · refine csSup_le (hS.image g |>.mono hsub) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨z, hz, hle⟩ := exists_mem_le_of_mem_convexHull hg hx
        exact hle.trans (le_csSup hbdd ⟨z, hz, rfl⟩)
      · exact csSup_le_csSup (hbdd_iff.2 hbdd) (hS.image g) hsub
    · have hbdd' : ¬ BddAbove (g '' convexHull ℝ S) := fun h ↦ hbdd (hbdd_iff.1 h)
      rw [Real.sSup_of_not_bddAbove hbdd', Real.sSup_of_not_bddAbove hbdd]
  refine ⟨hsup, ?_⟩
  rintro ⟨x, hx, hxmax⟩
  obtain ⟨z, hz, hle⟩ := exists_mem_le_of_mem_convexHull hg hx
  refine ⟨z, hz, fun y hy ↦ ?_⟩
  exact (hxmax (subset_convexHull ℝ S hy)).trans hle

/-- **Proposition 2.1(2) (`prop:cvx_hull_sup`)**: If `g : E → ℝ` is convex and continuous on a
nonempty compact set `S` whose convex hull is compact (automatic in finite dimensions), then `g`
attains its maximum over `S` at an extreme point of `convexHull ℝ S` belonging to `S` (which is
also an extreme point of `S`). -/
theorem exists_extremePoint_isMaxOn_of_isCompact {g : E → ℝ} {S : Set E} (hg : ConvexOn ℝ univ g)
    (hg_cont : ContinuousOn g (convexHull ℝ S))
    (hS_ne : S.Nonempty) (hconv_comp : IsCompact (convexHull ℝ S)) :
    ∃ x ∈ (convexHull ℝ S).extremePoints ℝ, x ∈ S ∧ IsMaxOn g S x := by
  let K := convexHull ℝ S
  have hK_ne : K.Nonempty := hS_ne.mono (subset_convexHull ℝ S)
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hconv_comp.exists_isMaxOn hK_ne hg_cont
  let M := g x₀
  let F : Set E := {y ∈ K | M ≤ g y}
  have hF_sub : F ⊆ K := fun _ hy ↦ hy.1
  have hF_ne : F.Nonempty := ⟨x₀, hx₀K, le_rfl⟩
  have hF_closed : IsClosed F :=
    hg_cont.preimage_isClosed_of_isClosed hconv_comp.isClosed isClosed_Ici
  have hF_comp : IsCompact F := hconv_comp.of_isClosed_subset hF_closed hF_sub
  obtain ⟨xStar, hxStarF⟩ := hF_comp.extremePoints_nonempty hF_ne
  have hF_ext : IsExtreme ℝ K F := by
    refine ⟨hF_sub, fun y₁ hy₁ y₂ hy₂ z hzF hz_seg ↦ ?_⟩
    rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have hconv := hg.2 (mem_univ y₁) (mem_univ y₂) ha.le hb.le hab
    simp only [smul_eq_mul] at hconv
    have hy₁_le : g y₁ ≤ M := hx₀max hy₁
    have hy₂_le : g y₂ ≤ M := hx₀max hy₂
    have h1 : M ≤ g y₁ := by
      by_contra hlt
      push Not at hlt
      have hlt1 : a * g y₁ < a * M := mul_lt_mul_of_pos_left hlt ha
      have hle2 : b * g y₂ ≤ b * M := mul_le_mul_of_nonneg_left hy₂_le hb.le
      have hsum : a * M + b * M = M := by linear_combination M * hab
      linarith [hzF.2]
    have h2 : M ≤ g y₂ := by
      by_contra hlt
      push Not at hlt
      have hle1 : a * g y₁ ≤ a * M := mul_le_mul_of_nonneg_left hy₁_le ha.le
      have hlt2 : b * g y₂ < b * M := mul_lt_mul_of_pos_left hlt hb
      have hsum : a * M + b * M = M := by linear_combination M * hab
      linarith [hzF.2]
    exact ⟨hy₁, h1⟩
  have hxStar_extK : xStar ∈ K.extremePoints ℝ :=
    hF_ext.extremePoints_subset_extremePoints hxStarF
  have hxStar_S : xStar ∈ S := extremePoints_convexHull_subset hxStar_extK
  refine ⟨xStar, hxStar_extK, hxStar_S, fun y hy ↦ ?_⟩
  exact (hx₀max (subset_convexHull ℝ S hy)).trans hxStarF.1.2

end ConvexHullProp

section ConvexHullIterate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Proposition 2.2 (`prop:cvx_hull_iterate`)**: Given `x₀ ∈ X`, every Greedy Frank-Wolfe
sequence for `g` on `X` is also a Greedy Frank-Wolfe sequence for `g` on `convexHull ℝ X`; and
conversely, any Greedy Frank-Wolfe sequence for `g` on `convexHull ℝ X` starting in `X` whose
iterates are selected at extreme points of `convexHull ℝ X` (which always exist when
`convexHull ℝ X` is compact) is a Greedy Frank-Wolfe sequence for `g` on `X`. -/
theorem isGFWSequence_convexHull_iff {g : E → ℝ} {X : Set E} {x : ℕ → E}
    (hx₀ : x 0 ∈ X) :
    (IsGFWSequence g X x → IsGFWSequence g (convexHull ℝ X) x) ∧
      ((∀ k : ℕ, x (k + 1) ∈ (convexHull ℝ X).extremePoints ℝ) →
        IsGFWSequence g (convexHull ℝ X) x → IsGFWSequence g X x) := by
  refine ⟨fun hx ↦ ⟨subset_convexHull ℝ X hx.1, fun k ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩, ?_⟩
  · have hlin : ConvexOn ℝ univ (fun z : E ↦ ⟪gradient g (x k), z⟫_ℝ) :=
      (innerSL ℝ (gradient g (x k))).toLinearMap.convexOn convex_univ
    obtain ⟨z, hzX, hle⟩ := exists_mem_le_of_mem_convexHull hlin hy
    exact hle.trans (hx.inner_grad_le k hzX)
  · exact subset_convexHull ℝ X (hx.mem (k + 1))
  · intro hext hx
    refine ⟨hx₀, fun k ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
    · exact (hx.2 k).1 (subset_convexHull ℝ X hy)
    · exact extremePoints_convexHull_subset (hext k)

end ConvexHullIterate

/-! ### Strong Convexity Ascent Lemma and Classical Convergence (Lemma 2.3 and Theorem 2.4) -/

section ClassicalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 2.3 (`lemma:iterate_connection`)**: Let `g : E → ℝ` be `m`-strongly convex (`m > 0`,
corresponding to strong convexity modulus $\alpha = m / 2$) and differentiable on `X`, and let
`X` be compact. Then every GFW sequence `{x k}` satisfies:
1. `0 ≤ fwGap g X (x k)` for all `k : ℕ`, and
2. `fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ g (x (k + 1)) - g (x k)` for all `k : ℕ`.
-/
theorem gfw_iterate_connection {g : E → ℝ} {X : Set E} {m : ℝ}
    (hX : IsCompact X) (hg_sc : StrongConvexOn univ m g)
    (hg_diff : ∀ x ∈ X, DifferentiableAt ℝ g x)
    {x : ℕ → E} (hx : IsGFWSequence g X x) (k : ℕ) :
    0 ≤ fwGap g X (x k) ∧
      fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ g (x (k + 1)) - g (x k) := by
  refine ⟨fwGap_nonneg g hX (hx.mem k), ?_⟩
  have hfderiv : HasFDerivWithinAt g (InnerProductSpace.toDual ℝ E (gradient g (x k))) univ (x k) :=
    HasFDerivAt.hasFDerivWithinAt (hg_diff (x k) (hx.mem k)).hasGradientAt
  have hsc := hg_sc.add_add_le_of_hasFDerivWithinAt (mem_univ (x k)) (mem_univ (x (k + 1))) hfderiv
  simp only [InnerProductSpace.toDual_apply_apply] at hsc
  rw [fwGap_eq_inner_succ hX hx k]
  linarith

/-- Helper: partial sum bound for the nonnegative ascent increments of GFW. -/
private lemma gfw_sum_increment_le {g : E → ℝ} {X : Set E} {m : ℝ}
    (hX : IsCompact X) (hg_sc : StrongConvexOn univ m g)
    (hg_diff : ∀ x ∈ X, DifferentiableAt ℝ g x)
    {x : ℕ → E} (hx : IsGFWSequence g X x) (N : ℕ) :
    ∑ k ∈ Finset.range N, (fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2) ≤
      g (x N) - g (x 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := (gfw_iterate_connection hX hg_sc hg_diff hx N).2
    linarith

/-- **Theorem 2.4 (`thm:classic_convergence`)**: Let `g : E → ℝ` be `m`-strongly convex (`m > 0`)
and differentiable with `L`-Lipschitz gradient on a nonempty compact set `X`, and let `{x k}` be a
GFW sequence. Then:
1. `{g (x k)}` is monotone non-decreasing, the series
   `∑' k, (fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2)` is summable with limit `0` for its
   terms, and for every `k : ℕ`, there exists `i ≤ k` with
   `fwGap g X (x i) + (m / 2) * ‖x (i + 1) - x i‖ ^ 2 ≤ (sSup (g '' X) - g (x 0)) / (k + 1)`.
2. Either there exists `k : ℕ` with `fwGap g X (x k) = 0` (so `x k` is stationary and repeating
   `x k` indefinitely is a valid GFW sequence), or `g (x k) < g (x (k + 1))` strictly for all `k`.
3. Every cluster point `xBar` of `{x k}` lies in `X` and satisfies `IsStationaryOn g X xBar`. -/
theorem gfw_classic_convergence {g : E → ℝ} {X : Set E} {m : ℝ} {L : NNReal}
    (hX : IsCompact X) (hm : 0 < m) (hg_sc : StrongConvexOn univ m g)
    (hg_diff : ∀ x ∈ X, DifferentiableAt ℝ g x)
    (hg_lip : LipschitzWith L (gradient g))
    {x : ℕ → E} (hx : IsGFWSequence g X x) :
    (Monotone (fun k ↦ g (x k)) ∧
      Summable (fun k ↦ fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) ∧
      ∀ k : ℕ, ∃ i ∈ Finset.range (k + 1),
        fwGap g X (x i) + (m / 2) * ‖x (i + 1) - x i‖ ^ 2 ≤
          (sSup (g '' X) - g (x 0)) / (k + 1 : ℝ)) ∧
    ((∃ k : ℕ, fwGap g X (x k) = 0 ∧ IsStationaryOn g X (x k) ∧
        IsGFWSequence g X (fun n ↦ if n ≤ k then x n else x k)) ∨
      (∀ k : ℕ, g (x k) < g (x (k + 1)))) ∧
    (∀ xBar : E, MapClusterPt xBar atTop x → IsStationaryOn g X xBar) := by
  have hX_ne : X.Nonempty := ⟨x 0, hx.1⟩
  have hg_cont : ContinuousOn g X := fun y hy ↦ (hg_diff y hy).continuousAt.continuousWithinAt
  have hbdd : BddAbove (g '' X) := (hX.image_of_continuousOn hg_cont).bddAbove
  let gStar : ℝ := sSup (g '' X)
  have hterm_nn : ∀ k : ℕ, 0 ≤ fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2 := fun k ↦ by
    have h1 := (gfw_iterate_connection hX hg_sc hg_diff hx k).1
    have h2 : 0 ≤ (m / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
    linarith
  have hmono : Monotone (fun k ↦ g (x k)) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hstep := (gfw_iterate_connection hX hg_sc hg_diff hx k).2
    have hnn := hterm_nn k
    linarith
  have hsum_bdd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2) ≤
        gStar - g (x 0) := fun N ↦ by
    have h1 := gfw_sum_increment_le hX hg_sc hg_diff hx N
    have h2 : g (x N) ≤ gStar := le_csSup hbdd ⟨x N, hx.mem N, rfl⟩
    linarith
  have hsumm : Summable (fun k ↦ fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2) :=
    summable_of_sum_range_le hterm_nn hsum_bdd
  have htend0 : Tendsto (fun k ↦ fwGap g X (x k) + (m / 2) * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hrate_min : ∀ k : ℕ, ∃ i ∈ Finset.range (k + 1),
      fwGap g X (x i) + (m / 2) * ‖x (i + 1) - x i‖ ^ 2 ≤ (gStar - g (x 0)) / (k + 1 : ℝ) := by
    intro k
    have hne : (Finset.range (k + 1)).Nonempty := Finset.nonempty_range_add_one
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (k + 1))
      (fun j ↦ fwGap g X (x j) + (m / 2) * ‖x (j + 1) - x j‖ ^ 2) hne
    refine ⟨i, hi, ?_⟩
    have hsum_ge : ((k + 1 : ℕ) : ℝ) * (fwGap g X (x i) + (m / 2) * ‖x (i + 1) - x i‖ ^ 2) ≤
        ∑ j ∈ Finset.range (k + 1), (fwGap g X (x j) + (m / 2) * ‖x (j + 1) - x j‖ ^ 2) := by
      calc ((k + 1 : ℕ) : ℝ) * (fwGap g X (x i) + (m / 2) * ‖x (i + 1) - x i‖ ^ 2)
          = ∑ _ ∈ Finset.range (k + 1),
              (fwGap g X (x i) + (m / 2) * ‖x (i + 1) - x i‖ ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_add]
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              (fwGap g X (x j) + (m / 2) * ‖x (j + 1) - x j‖ ^ 2) :=
            Finset.sum_le_sum fun j hj ↦ hmin j hj
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hk1_pos]
    have h1 := hsum_bdd (k + 1)
    push_cast at hsum_ge
    linarith
  refine ⟨⟨hmono, hsumm, htend0, hrate_min⟩, ?_, ?_⟩
  · by_cases hzero : ∃ k : ℕ, fwGap g X (x k) = 0
    · left
      obtain ⟨k, hk⟩ := hzero
      have hstat : IsStationaryOn g X (x k) :=
        (isStationaryOn_iff_fwGap_eq_zero hX (hx.mem k)).2 hk
      refine ⟨k, hk, hstat, ?_⟩
      refine ⟨by simp [hx.1], fun n ↦ ?_⟩
      by_cases hnk : n < k
      · have hle1 : n ≤ k := hnk.le
        have hle2 : n + 1 ≤ k := hnk
        simp only [hle1, hle2, ↓reduceIte]
        exact hx.2 n
      · push Not at hnk
        have hn1 : ¬ (n + 1 ≤ k) := by omega
        by_cases heq : n = k
        · subst heq
          simp only [le_refl, ↓reduceIte, hn1]
          refine ⟨fun y hy ↦ ?_, hx.mem n⟩
          have hle := hstat.2 y hy
          rw [inner_sub_right] at hle
          change ⟪gradient g (x n), y⟫_ℝ ≤ ⟪gradient g (x n), x n⟫_ℝ
          linarith
        · have hn0 : ¬ (n ≤ k) := by omega
          simp only [hn0, hn1, ↓reduceIte]
          refine ⟨fun y hy ↦ ?_, hx.mem k⟩
          have hle := hstat.2 y hy
          rw [inner_sub_right] at hle
          change ⟪gradient g (x k), y⟫_ℝ ≤ ⟪gradient g (x k), x k⟫_ℝ
          linarith
    · right
      push Not at hzero
      intro k
      have hpos : 0 < fwGap g X (x k) :=
        lt_of_le_of_ne (fwGap_nonneg g hX (hx.mem k)) (Ne.symm (hzero k))
      have hstep := (gfw_iterate_connection hX hg_sc hg_diff hx k).2
      have hsq : 0 ≤ (m / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
      linarith
  · intro xBar hcl
    have hgap_tend0 : Tendsto (fun k ↦ fwGap g X (x k)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
        (fun k ↦ fwGap_nonneg g hX (hx.mem k)) (fun k ↦ ?_)
      have hsq : 0 ≤ (m / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
      linarith
    have hxBar_mem : xBar ∈ X :=
      hX.isClosed.mem_of_mapClusterPt hcl (Eventually.of_forall hx.mem)
    rw [isStationaryOn_iff_fwGap_eq_zero hX hxBar_mem]
    apply le_antisymm _ (fwGap_nonneg g hX hxBar_mem)
    by_contra hpos
    push Not at hpos
    have hex_z : ∃ z ∈ X, fwGap g X xBar / 2 < ⟪gradient g xBar, z - xBar⟫_ℝ := by
      by_contra hall
      push Not at hall
      have hle : fwGap g X xBar ≤ fwGap g X xBar / 2 := by
        refine csSup_le (Nonempty.image _ hX_ne) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hall z hz
      linarith
    obtain ⟨z, hzX, hz_gt⟩ := hex_z
    let φ : E → ℝ := fun u ↦ ⟪gradient g u, z - u⟫_ℝ
    have hφ_cont : Continuous φ :=
      hg_lip.continuous.inner (continuous_const.sub continuous_id)
    have hnhds : {u : E | fwGap g X xBar / 2 < φ u} ∈ 𝓝 xBar :=
      (isOpen_lt continuous_const hφ_cont).mem_nhds hz_gt
    have hfreq : ∃ᶠ k in atTop, fwGap g X xBar / 2 < φ (x k) :=
      hcl.frequently hnhds
    have hev : ∀ᶠ k in atTop, fwGap g X (x k) < fwGap g X xBar / 2 :=
      hgap_tend0 (Iio_mem_nhds (half_pos hpos))
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
    have hle_gap : φ (x k) ≤ fwGap g X (x k) := inner_grad_sub_le_fwGap g hX (x k) hzX
    linarith

end ClassicalConvergence

end Papers.arxiv_2505_00221
