module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Heon Lee, "Projected
   Subgradient Ascent for Convex Maximization", arXiv:2511.00741,
   https://arxiv.org/abs/2511.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2511_00741.LinearProjection

import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.Convex.Strong

/-!
# Conditional Gradient, Infinite-Step PGA, and Iterated Linear Optimization

Formalization under standard Lean axioms of the infinite-step-size limit of projected subgradient
ascent (PGA) on real Hilbert spaces and its connections to the conditional gradient (Frank–Wolfe)
method and iterated linear optimization:

1. **Differentiable convex subdifferentials and infinite-step PGA**: singleton identification
   $\partial f(x) = \{\nabla f(x)\}$ at points of differentiability of convex
   $f : H \to \mathbb{R}$, strong convergence
   $\lim_{\eta \to \infty} P_S(x_k + \eta g_k) = P_{\mathcal{M}(g_k)}(x_k)$ with subgradient ascent
   inequality for general subgradients $g_k \in \partial f(x_k)$, the deterministic infinite-step
   PGA recursion $x_{k+1} = P_{\mathcal{M}(\nabla f(x_k))}(x_k)$ (`infiniteStepPGAIter`,
   `IsInfiniteStepPGASeq`), closest-maximizer optimality, and objective monotonicity
   $f(x_k) \le f(x_{k+1})$.
2. **Conditional gradient (Frank–Wolfe) and its unit-step variant**: the conditional gradient
   recurrence $x_{k+1} = x_k + \eta_k (z_k - x_k)$ with $\eta_k \in [0, 1]$ and
   $z_k \in \mathcal{M}(\nabla f(x_k))$ (`IsConditionalGradientSeq`), feasibility invariance,
   objective monotonicity, the unit-step variant $x_{k+1} \in \mathcal{M}(\nabla f(x_k))$
   (`IsUnitConditionalGradientSeq`) and its equivalence to $\eta_k = 1$, inclusion of infinite-step
   PGA inside unit-step conditional gradient, exact coincidence whenever
   $|\mathcal{M}(\nabla f(x_k))| = 1$, and singleton linear maximizers on smooth closed Hilbert
   balls $B(0, R)$ ($R > 0$) for nonzero gradients.
3. **Iterated linear optimization (ILO)**: the half-squared-norm potential
   $f(x) = \frac{1}{2}\|x\|^2$ (`halfNormSq`) with gradient $\nabla f(x) = x$, equivalence between
   unit-step conditional gradient on `halfNormSq` and iterated linear optimization
   $x_{k+1} \in \mathcal{M}(x_k)$ (`IsIteratedLinearOptSeq`), deterministic selection via
   infinite-step PGA, and norm monotonicity $\|x_k\| \le \|x_{k+1}\|$.
4. **Intended-domain coincidence and separation witnesses**: infinite-dimensional coincidence of
   unit-step conditional gradient, ILO, and infinite-step PGA on the closed unit ball of
   $\ell^2(\mathbb{N}, \mathbb{R})$, contrasted with non-uniqueness of unit-step conditional
   gradient and ILO versus unique minimum-distance selection by infinite-step PGA on the nonsmooth
   planar square $[-1, 1]^2 \subseteq \mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2511_00741.hilbertSubdiff_eq_singleton_gradient`,
  `Papers.arxiv_2511_00741.mem_hilbertSubdiff_iff_eq_gradient`
- `Papers.arxiv_2511_00741.tendsto_nearestPointProj_pga_step_atTop`,
  `Papers.arxiv_2511_00741.tendsto_nearestPointProj_subgrad_step_atTop`,
  `Papers.arxiv_2511_00741.tendsto_nearestPointProj_of_mem_hilbertSubdiff_atTop`
- `Papers.arxiv_2511_00741.infiniteStepPGAIter`,
  `Papers.arxiv_2511_00741.IsInfiniteStepPGASeq`,
  `Papers.arxiv_2511_00741.monotone_eval_of_isInfiniteStepPGASeq`
- `Papers.arxiv_2511_00741.IsConditionalGradientSeq`,
  `Papers.arxiv_2511_00741.IsUnitConditionalGradientSeq`,
  `Papers.arxiv_2511_00741.isUnitConditionalGradientSeq_iff_exists_isConditionalGradientSeq_one`,
  `Papers.arxiv_2511_00741.isUnitConditionalGradientSeq_of_isInfiniteStepPGASeq`,
  `Papers.arxiv_2511_00741.isInfiniteStepPGASeq_iff_isUnitConditionalGradientSeq_of_subsingleton`,
  `Papers.arxiv_2511_00741.linearMaximizerSet_closedBall_eq_singleton`
- `Papers.arxiv_2511_00741.halfNormSq`, `Papers.arxiv_2511_00741.gradient_halfNormSq`,
  `Papers.arxiv_2511_00741.IsIteratedLinearOptSeq`,
  `Papers.arxiv_2511_00741.isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq`,
  `Papers.arxiv_2511_00741.isIteratedLinearOptSeq_of_isInfiniteStepPGASeq_halfNormSq`,
  `Papers.arxiv_2511_00741.monotone_norm_of_isIteratedLinearOptSeq`
- `Papers.arxiv_2511_00741.lpTwo_closedBall_halfNormSq_coincidence_witness`,
  `Papers.arxiv_2511_00741.planarUnitSquare_cgu_ilo_pga_separation_witness`

## Source correspondence

Anchored to `projection.tex` (`\label{sec:CG-PGA-ILO}`, Subsection
3.3, lines 713–765):
- Subgradient-gradient identity and infinite-step limit (lines 720–730, Equation (5)):
  `hilbertSubdiff_eq_singleton_gradient`,
  `mem_hilbertSubdiff_iff_eq_gradient`, `tendsto_nearestPointProj_pga_step_atTop`,
  `tendsto_nearestPointProj_subgrad_step_atTop`,
  `tendsto_nearestPointProj_of_mem_hilbertSubdiff_atTop`, `infiniteStepPGAIter`,
  `IsInfiniteStepPGASeq`, `IsInfiniteStepPGASeq.tendsto_step_atTop`,
  `IsInfiniteStepPGASeq.closest_mem_linearMaximizerSet`, `monotone_eval_of_isInfiniteStepPGASeq`.
- Definition 3.15 (Conditional Gradient / Frank–Wolfe, lines 738–745): `IsConditionalGradientSeq`,
  `IsConditionalGradientSeq.mem`, `monotone_eval_of_isConditionalGradientSeq`.
- Unit-step conditional gradient (CGU), deterministic PGA selection, and singleton coincidence on
  smooth sets (lines 747–755): `IsUnitConditionalGradientSeq`, `IsUnitConditionalGradientSeq.mem`,
  `isConditionalGradientSeq_one_iff_isUnitConditionalGradientSeq`,
  `isUnitConditionalGradientSeq_iff_exists_isConditionalGradientSeq_one`,
  `isUnitConditionalGradientSeq_of_isInfiniteStepPGASeq`,
  `isUnitConditionalGradientSeq_infiniteStepPGAIter`,
  `isInfiniteStepPGASeq_iff_isUnitConditionalGradientSeq_of_subsingleton`,
  `eq_infiniteStepPGAIter_of_isUnitConditionalGradientSeq_of_subsingleton`,
  `linearMaximizerSet_closedBall_eq_singleton`, `subsingleton_linearMaximizerSet_closedBall`.
- Iterated linear optimization for $f(x) = \frac{1}{2}\|x\|^2$ (lines 757–765): `halfNormSq`,
  `convexOn_halfNormSq`, `differentiable_halfNormSq`, `gradient_halfNormSq`,
  `IsIteratedLinearOptSeq`, `isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq`,
  `isIteratedLinearOptSeq_of_isInfiniteStepPGASeq_halfNormSq`,
  `isInfiniteStepPGASeq_halfNormSq_iff_isIteratedLinearOptSeq_of_subsingleton`,
  `monotone_norm_of_isIteratedLinearOptSeq`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00741

/-! ### Differentiable Convex Subdifferentials and Infinite-Step PGA -/

section SubdiffAndInfiniteStepPGA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $f : H \to \mathbb{R}$ is convex on $H$ and has gradient $g$ at $x$, then $g$ belongs to the
Hilbert-space subdifferential $\partial f(x)$. -/
theorem mem_hilbertSubdiff_of_hasGradientAt {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {x g : H} (hg : HasGradientAt f g x) :
    g ∈ Optimization.hilbertSubdiff f x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  have hfd : HasFDerivAt f (innerSL ℝ g) x :=
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have hfderiv : HasFDerivWithinAt f (innerSL ℝ g) Set.univ x := hfd.hasFDerivWithinAt
  have hstrong : StrongConvexOn Set.univ (0 : ℝ) f :=
    (strongConvexOn_zero (s := Set.univ) (f := f)).mpr hf_conv
  have htan := hstrong.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x) (Set.mem_univ y) hfderiv
  simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using htan

/-- If $f : H \to \mathbb{R}$ has gradient $g$ at $x$, then every subgradient
$p \in \partial f(x)$ equals $g$. -/
theorem eq_of_mem_hilbertSubdiff_of_hasGradientAt {f : H → ℝ} {x p g : H}
    (hp : p ∈ Optimization.hilbertSubdiff f x) (hg : HasGradientAt f g x) :
    p = g := by
  have hsub : ∀ y : H, ⟪p, y - x⟫_ℝ ≤ f y - f x := fun y ↦ by
    linarith [Optimization.mem_hilbertSubdiff_iff.mp hp y]
  have hfderiv : HasFDerivAt f (innerSL ℝ g) x :=
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have hle : ∀ v : H, ⟪p - g, v⟫_ℝ ≤ 0 := by
    intro v
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfderiv0 : HasFDerivAt f (innerSL ℝ g) (x + (0 : ℝ) • v) := by
      simpa using hfderiv
    have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪g, v⟫_ℝ 0 := by
      simpa [Function.comp_def, innerSL_apply_apply] using hfderiv0.comp_hasDerivAt (0 : ℝ) hγ
    have hslope_tendsto : Tendsto (slope (fun t : ℝ ↦ f (x + t • v)) 0) (𝓝[>] 0) (𝓝 ⟪g, v⟫_ℝ) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
    have hslope_ge : ∀ t ∈ Set.Ioi (0 : ℝ),
        ⟪p, v⟫_ℝ ≤ slope (fun t : ℝ ↦ f (x + t • v)) 0 t := by
      intro t ht
      have ht_pos : 0 < t := ht
      have h1 := hsub (x + t • v)
      rw [add_sub_cancel_left, real_inner_smul_right] at h1
      simp only [slope_def_field, sub_zero, zero_smul, add_zero]
      exact (le_div_iff₀ ht_pos).mpr (by linarith)
    have hp_le_g : ⟪p, v⟫_ℝ ≤ ⟪g, v⟫_ℝ :=
      ge_of_tendsto hslope_tendsto
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hslope_ge))
    rw [inner_sub_left]
    linarith
  have hself := hle (p - g)
  rw [real_inner_self_eq_norm_sq] at hself
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - g)]))

/-- At a point $x \in H$ where a convex function $f : H \to \mathbb{R}$ is Fréchet differentiable,
membership in the subdifferential $\partial f(x)$ is equivalent to equality with $\nabla f(x)$. -/
theorem mem_hilbertSubdiff_iff_eq_gradient {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {x p : H} (hf_diff : DifferentiableAt ℝ f x) :
    p ∈ Optimization.hilbertSubdiff f x ↔ p = gradient f x :=
  ⟨fun hp ↦ eq_of_mem_hilbertSubdiff_of_hasGradientAt hp hf_diff.hasGradientAt,
    fun hp ↦ hp ▸ mem_hilbertSubdiff_of_hasGradientAt hf_conv hf_diff.hasGradientAt⟩

/-- At any point $x \in H$ where a convex function $f : H \to \mathbb{R}$ is Fréchet differentiable,
its Hilbert-space subdifferential reduces to the singleton $\{\nabla f(x)\}$. -/
theorem hilbertSubdiff_eq_singleton_gradient {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {x : H} (hf_diff : DifferentiableAt ℝ f x) :
    Optimization.hilbertSubdiff f x = {gradient f x} := by
  ext p
  rw [Set.mem_singleton_iff]
  exact mem_hilbertSubdiff_iff_eq_gradient hf_conv hf_diff

/-- Infinite-step single-iteration PGA limit and subgradient lower bound for general subgradients:
if $S \subseteq H$ is closed and convex, $g_k \in \partial f(x_k)$, and $\mathcal{M}(g_k)$ is
nonempty, then $\lim_{\eta \to \infty} P_S(x_k + \eta g_k) = P_{\mathcal{M}(g_k)}(x_k)$ and
$f(x_k) + \langle g_k, z - x_k \rangle \le f(P_{\mathcal{M}(g_k)}(x_k))$ for every $z \in S$. -/
theorem tendsto_nearestPointProj_subgrad_step_atTop {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {x_k g_k : H}
    (hg : g_k ∈ Optimization.hilbertSubdiff f x_k) (hMc : (linearMaximizerSet S g_k).Nonempty) :
    Tendsto (fun η : ℝ ↦ Metric.nearestPointProj S (x_k + η • g_k)) atTop
        (𝓝 (Metric.nearestPointProj (linearMaximizerSet S g_k) x_k)) ∧
      ∀ z ∈ S,
        f x_k + ⟪g_k, z - x_k⟫_ℝ ≤
          f (Metric.nearestPointProj (linearMaximizerSet S g_k) x_k) := by
  refine ⟨tendsto_nearestPointProj_add_smul_atTop hS_closed hS_conv hMc x_k, fun z hz ↦ ?_⟩
  set xNext : H := Metric.nearestPointProj (linearMaximizerSet S g_k) x_k
  have hxNext_mem : xNext ∈ linearMaximizerSet S g_k :=
    nearestPointProj_linearMaximizerSet_mem hS_closed hS_conv hMc x_k
  have hlin : ⟪g_k, z - x_k⟫_ℝ ≤ ⟪g_k, xNext - x_k⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right]
    linarith [mem_linearMaximizerSet_iff.mp hxNext_mem |>.2 z hz]
  linarith [Optimization.mem_hilbertSubdiff_iff.mp hg xNext]

/-- Infinite-step single-iteration PGA limit for a general subgradient $g_k \in \partial f(x_k)$:
if $S \subseteq H$ is closed and convex and $\mathcal{M}(g_k)$ is nonempty, then
$\lim_{\eta \to \infty} P_S(x_k + \eta g_k) = P_{\mathcal{M}(g_k)}(x_k)$. -/
theorem tendsto_nearestPointProj_pga_step_atTop {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {x_k g_k : H}
    (hg : g_k ∈ Optimization.hilbertSubdiff f x_k) (hMc : (linearMaximizerSet S g_k).Nonempty) :
    Tendsto (fun η : ℝ ↦ Metric.nearestPointProj S (x_k + η • g_k)) atTop
      (𝓝 (Metric.nearestPointProj (linearMaximizerSet S g_k) x_k)) :=
  (tendsto_nearestPointProj_subgrad_step_atTop hS_closed hS_conv hg hMc).1

/-- When $x_k \in S$ and $g_k \in \partial f(x_k)$ has nonempty linear maximizer set
$\mathcal{M}(g_k)$ on closed convex $S \subseteq H$, the infinite-step PGA target
$P_{\mathcal{M}(g_k)}(x_k)$ satisfies $f(x_k) \le f(P_{\mathcal{M}(g_k)}(x_k))$. -/
theorem le_eval_nearestPointProj_linearMaximizerSet_of_mem_hilbertSubdiff {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {f : H → ℝ} {x_k g_k : H} (hx_k : x_k ∈ S)
    (hg : g_k ∈ Optimization.hilbertSubdiff f x_k) (hMc : (linearMaximizerSet S g_k).Nonempty) :
    f x_k ≤ f (Metric.nearestPointProj (linearMaximizerSet S g_k) x_k) := by
  have hstep := (tendsto_nearestPointProj_subgrad_step_atTop hS_closed hS_conv hg hMc).2 x_k hx_k
  simpa using hstep

/-- Infinite-step single-iteration PGA limit at a point of differentiability: for any subgradient
$g_k \in \partial f(x_k)$ of a function $f$ differentiable at $x_k$, $g_k = \nabla f(x_k)$ and
$\lim_{\eta \to \infty} P_S(x_k + \eta g_k) = P_{\mathcal{M}(\nabla f(x_k))}(x_k)$. -/
theorem tendsto_nearestPointProj_of_mem_hilbertSubdiff_atTop {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {f : H → ℝ} {x_k g_k : H}
    (hf_diff : DifferentiableAt ℝ f x_k) (hg : g_k ∈ Optimization.hilbertSubdiff f x_k)
    (hMc : (linearMaximizerSet S (gradient f x_k)).Nonempty) :
    Tendsto (fun η : ℝ ↦ Metric.nearestPointProj S (x_k + η • g_k)) atTop
      (𝓝 (Metric.nearestPointProj (linearMaximizerSet S (gradient f x_k)) x_k)) := by
  rw [eq_of_mem_hilbertSubdiff_of_hasGradientAt hg hf_diff.hasGradientAt]
  exact tendsto_nearestPointProj_add_smul_atTop hS_closed hS_conv hMc x_k

/-- Deterministic infinite-step PGA trajectory starting from $x_0 \in H$, iterating
$x_{k+1} = P_{\mathcal{M}(\nabla f(x_k))}(x_k)$. -/
noncomputable def infiniteStepPGAIter (S : Set H) (f : H → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
      Metric.nearestPointProj
        (linearMaximizerSet S (gradient f (infiniteStepPGAIter S f x₀ k)))
        (infiniteStepPGAIter S f x₀ k)

/-- Initial iterate of `infiniteStepPGAIter`. -/
@[simp, grind =]
theorem infiniteStepPGAIter_zero (S : Set H) (f : H → ℝ) (x₀ : H) :
    infiniteStepPGAIter S f x₀ 0 = x₀ := rfl

/-- Step recursion of `infiniteStepPGAIter`. -/
@[simp, grind =]
theorem infiniteStepPGAIter_succ (S : Set H) (f : H → ℝ) (x₀ : H) (k : ℕ) :
    infiniteStepPGAIter S f x₀ (k + 1) =
      Metric.nearestPointProj
        (linearMaximizerSet S (gradient f (infiniteStepPGAIter S f x₀ k)))
        (infiniteStepPGAIter S f x₀ k) := rfl

/-- Definitional characterization of `infiniteStepPGAIter` by its initial value and recursion. -/
theorem infiniteStepPGAIter_def (S : Set H) (f : H → ℝ) (x₀ : H) :
    infiniteStepPGAIter S f x₀ 0 = x₀ ∧
      ∀ k, infiniteStepPGAIter S f x₀ (k + 1) =
        Metric.nearestPointProj
          (linearMaximizerSet S (gradient f (infiniteStepPGAIter S f x₀ k)))
          (infiniteStepPGAIter S f x₀ k) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Predicate characterizing sequences generated by infinite-step PGA on $S$ for $f$:
$x_0 \in S$ and $x_{k+1} = P_{\mathcal{M}(\nabla f(x_k))}(x_k)$ for all $k \in \mathbb{N}$. -/
def IsInfiniteStepPGASeq (S : Set H) (f : H → ℝ) (x : ℕ → H) : Prop :=
  x 0 ∈ S ∧
    ∀ k, x (k + 1) = Metric.nearestPointProj (linearMaximizerSet S (gradient f (x k))) (x k)

/-- Definitional unfolding of `IsInfiniteStepPGASeq`. -/
theorem isInfiniteStepPGASeq_def (S : Set H) (f : H → ℝ) (x : ℕ → H) :
    IsInfiniteStepPGASeq S f x =
      (x 0 ∈ S ∧
        ∀ k, x (k + 1) =
          Metric.nearestPointProj (linearMaximizerSet S (gradient f (x k))) (x k)) := rfl

/-- Unfolding equivalence for `IsInfiniteStepPGASeq`. -/
@[simp, grind =]
theorem isInfiniteStepPGASeq_iff {S : Set H} {f : H → ℝ} {x : ℕ → H} :
    IsInfiniteStepPGASeq S f x ↔
      x 0 ∈ S ∧
        ∀ k, x (k + 1) =
          Metric.nearestPointProj (linearMaximizerSet S (gradient f (x k))) (x k) := Iff.rfl

/-- Starting from any feasible point $x_0 \in S$, `infiniteStepPGAIter S f x₀` satisfies
`IsInfiniteStepPGASeq S f`. -/
theorem isInfiniteStepPGASeq_infiniteStepPGAIter {S : Set H} {f : H → ℝ} {x₀ : H} (hx₀ : x₀ ∈ S) :
    IsInfiniteStepPGASeq S f (infiniteStepPGAIter S f x₀) :=
  ⟨hx₀, fun _ ↦ rfl⟩

/-- Every sequence satisfying `IsInfiniteStepPGASeq S f x` coincides with
`infiniteStepPGAIter S f (x 0)`. -/
theorem IsInfiniteStepPGASeq.eq_infiniteStepPGAIter {S : Set H} {f : H → ℝ} {x : ℕ → H}
    (hpga : IsInfiniteStepPGASeq S f x) :
    x = infiniteStepPGAIter S f (x 0) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [hpga.2 k, infiniteStepPGAIter_succ, ih]

/-- Equivalence between `IsInfiniteStepPGASeq S f x` and feasibility of $x_0$ together with
equality with `infiniteStepPGAIter S f (x 0)`. -/
theorem isInfiniteStepPGASeq_iff_eq_infiniteStepPGAIter {S : Set H} {f : H → ℝ} {x : ℕ → H} :
    IsInfiniteStepPGASeq S f x ↔ x 0 ∈ S ∧ x = infiniteStepPGAIter S f (x 0) := by
  refine ⟨fun hpga ↦ ⟨hpga.1, hpga.eq_infiniteStepPGAIter⟩, ?_⟩
  rintro ⟨hx₀, heq⟩
  rw [heq]
  exact isInfiniteStepPGASeq_infiniteStepPGAIter hx₀

/-- Along an infinite-step PGA sequence on closed convex $S$, each next iterate $x_{k+1}$ belongs
to $\mathcal{M}(\nabla f(x_k))$ whenever $\mathcal{M}(\nabla f(x_k))$ is nonempty. -/
theorem IsInfiniteStepPGASeq.mem_linearMaximizerSet {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {x : ℕ → H} (hpga : IsInfiniteStepPGASeq S f x) {k : ℕ}
    (hMc : (linearMaximizerSet S (gradient f (x k))).Nonempty) :
    x (k + 1) ∈ linearMaximizerSet S (gradient f (x k)) := by
  rw [hpga.2 k]
  exact nearestPointProj_linearMaximizerSet_mem hS_closed hS_conv hMc (x k)

/-- Feasibility invariance of `IsInfiniteStepPGASeq` when all linear maximizer sets
$\mathcal{M}(\nabla f(x_k))$ are nonempty. -/
theorem IsInfiniteStepPGASeq.mem {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {f : H → ℝ} {x : ℕ → H} (hpga : IsInfiniteStepPGASeq S f x)
    (hMc : ∀ k, (linearMaximizerSet S (gradient f (x k))).Nonempty) (k : ℕ) :
    x k ∈ S := by
  induction k with
  | zero => exact hpga.1
  | succ k _ =>
      exact linearMaximizerSet_subset S _ (hpga.mem_linearMaximizerSet hS_closed hS_conv (hMc k))

/-- Along `IsInfiniteStepPGASeq`, $x_{k+1}$ is the unique maximizer of
$z \mapsto \langle \nabla f(x_k), z \rangle$ on $S$ closest in norm to $x_k$. -/
theorem IsInfiniteStepPGASeq.closest_mem_linearMaximizerSet {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {x : ℕ → H} (hpga : IsInfiniteStepPGASeq S f x) {k : ℕ}
    (hMc : (linearMaximizerSet S (gradient f (x k))).Nonempty) :
    (x (k + 1) ∈ linearMaximizerSet S (gradient f (x k)) ∧
        ∀ y ∈ linearMaximizerSet S (gradient f (x k)), ‖x (k + 1) - x k‖ ≤ ‖y - x k‖) ∧
      ∀ z : H,
        (z ∈ linearMaximizerSet S (gradient f (x k)) ∧
          ∀ y ∈ linearMaximizerSet S (gradient f (x k)), ‖z - x k‖ ≤ ‖y - x k‖) →
            z = x (k + 1) := by
  refine ⟨(closest_mem_linearMaximizerSet_iff_eq_nearestPointProj
      hS_closed hS_conv hMc (x k)).mpr (hpga.2 k), fun z hz ↦ ?_⟩
  rw [hpga.2 k]
  exact (closest_mem_linearMaximizerSet_iff_eq_nearestPointProj
    hS_closed hS_conv hMc (x k)).mp hz

/-- Along `IsInfiniteStepPGASeq` for convex $f$ differentiable at $x_k$, there is a unique
subgradient $g_k \in \partial f(x_k)$, and $\lim_{\eta \to \infty} P_S(x_k + \eta g_k) = x_{k+1}$.
-/
theorem IsInfiniteStepPGASeq.tendsto_step_atTop {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) {x : ℕ → H}
    (hpga : IsInfiniteStepPGASeq S f x) {k : ℕ} (hf_diff : DifferentiableAt ℝ f (x k))
    (hMc : (linearMaximizerSet S (gradient f (x k))).Nonempty) :
    ∃! g_k : H, g_k ∈ Optimization.hilbertSubdiff f (x k) ∧
      Tendsto (fun η : ℝ ↦ Metric.nearestPointProj S (x k + η • g_k)) atTop (𝓝 (x (k + 1))) := by
  refine ⟨gradient f (x k), ?_, ?_⟩
  · refine ⟨(mem_hilbertSubdiff_iff_eq_gradient hf_conv hf_diff).mpr rfl, ?_⟩
    rw [hpga.2 k]
    exact tendsto_nearestPointProj_add_smul_atTop hS_closed hS_conv hMc (x k)
  · rintro g_k ⟨hg, _⟩
    exact (mem_hilbertSubdiff_iff_eq_gradient hf_conv hf_diff).mp hg

/-- Single-step objective ascent along `IsInfiniteStepPGASeq`: if $S$ is closed and convex, $f$ is
convex on $H$ and differentiable at $x_k$, and $\mathcal{M}(\nabla f(x_k))$ is nonempty for every
iterate, then $f(x_k) \le f(x_{k+1})$. -/
theorem IsInfiniteStepPGASeq.eval_le_succ {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) {x : ℕ → H}
    (hpga : IsInfiniteStepPGASeq S f x)
    (hMc : ∀ j, (linearMaximizerSet S (gradient f (x j))).Nonempty) {k : ℕ}
    (hf_diff : DifferentiableAt ℝ f (x k)) :
    f (x k) ≤ f (x (k + 1)) := by
  have hx_k : x k ∈ S := hpga.mem hS_closed hS_conv hMc k
  have hg : gradient f (x k) ∈ Optimization.hilbertSubdiff f (x k) :=
    (mem_hilbertSubdiff_iff_eq_gradient hf_conv hf_diff).mpr rfl
  rw [hpga.2 k]
  exact le_eval_nearestPointProj_linearMaximizerSet_of_mem_hilbertSubdiff
    hS_closed hS_conv hx_k hg (hMc k)

/-- Objective monotonicity $k \mapsto f(x_k)$ along an infinite-step PGA trajectory for convex
differentiable $f$. -/
theorem monotone_eval_of_isInfiniteStepPGASeq {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) {x : ℕ → H}
    (hpga : IsInfiniteStepPGASeq S f x) (hf_diff : ∀ k, DifferentiableAt ℝ f (x k))
    (hMc : ∀ k, (linearMaximizerSet S (gradient f (x k))).Nonempty) :
    Monotone (fun k ↦ f (x k)) :=
  monotone_nat_of_le_succ fun k ↦ hpga.eval_le_succ hS_closed hS_conv hf_conv hMc (hf_diff k)

end SubdiffAndInfiniteStepPGA

/-! ### Conditional Gradient (Frank–Wolfe) and Unit-Step Conditional Gradient -/

section ConditionalGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section SmoothBallSingleton

/-- On a closed Hilbert ball $B(0, R) \subseteq H$ of positive radius $R > 0$, the linear maximizer
set of any nonzero vector $g \neq 0$ is the singleton $\{(R / \|g\|) g\}$. -/
theorem linearMaximizerSet_closedBall_eq_singleton {R : ℝ} (hR : 0 < R) {g : H} (hg : g ≠ 0) :
    linearMaximizerSet (Metric.closedBall (0 : H) R) g = {(R / ‖g‖) • g} := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hcoef_pos : 0 < R / ‖g‖ := div_pos hR hg_pos
  let xStar : H := (R / ‖g‖) • g
  have hxStar_norm : ‖xStar‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hcoef_pos.le, div_mul_cancel₀ R hg_pos.ne']
  have hxStar_mem : xStar ∈ Metric.closedBall (0 : H) R := by
    rw [Metric.mem_closedBall, dist_zero_right, hxStar_norm]
  have hxStar_inner : ⟪g, xStar⟫_ℝ = R * ‖g‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ R hg_pos.ne']
  ext z
  rw [mem_linearMaximizerSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz_ball, hmax⟩
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
    have hgz_ge : R * ‖g‖ ≤ ⟪g, z⟫_ℝ := by
      have h1 := hmax xStar hxStar_mem
      rwa [hxStar_inner] at h1
    have hzx_ge : R ^ 2 ≤ ⟪z, xStar⟫_ℝ := by
      rw [real_inner_comm, real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_left hgz_ge hcoef_pos.le
      have hR2 : (R / ‖g‖) * (R * ‖g‖) = R ^ 2 := by
        field_simp [hg_pos.ne']
      linarith
    have hsq_nonpos : ‖z - xStar‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hxStar_norm]
      nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz_norm 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z - xStar)]))
  · rintro rfl
    refine ⟨hxStar_mem, fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [hxStar_inner]
    calc
      ⟪g, y⟫_ℝ ≤ ‖g‖ * ‖y‖ := real_inner_le_norm g y
      _ ≤ ‖g‖ * R := mul_le_mul_of_nonneg_left hy_norm hg_pos.le
      _ = R * ‖g‖ := mul_comm _ _

/-- On any closed Hilbert ball $B(0, R)$ of positive radius $R > 0$, the linear maximizer set of a
nonzero direction $g \neq 0$ is a subsingleton. -/
theorem subsingleton_linearMaximizerSet_closedBall {R : ℝ} (hR : 0 < R) {g : H} (hg : g ≠ 0) :
    (linearMaximizerSet (Metric.closedBall (0 : H) R) g).Subsingleton := by
  rw [linearMaximizerSet_closedBall_eq_singleton hR hg]
  exact Set.subsingleton_singleton

end SmoothBallSingleton

variable [CompleteSpace H]

/-- The conditional gradient (Frank–Wolfe) algorithm for maximizing a differentiable objective
$f : H \to \mathbb{R}$ over $S \subseteq H$: starting from $x_0 \in S$, with step sizes
$\eta_k \in [0, 1]$ and linear maximizers $z_k \in \mathcal{M}(\nabla f(x_k))$, the iterates obey
$x_{k+1} = x_k + \eta_k (z_k - x_k)$. -/
def IsConditionalGradientSeq (S : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x z : ℕ → H) : Prop :=
  x 0 ∈ S ∧ (∀ k, η k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ k, z k ∈ linearMaximizerSet S (gradient f (x k))) ∧
    ∀ k, x (k + 1) = x k + η k • (z k - x k)

/-- Definitional unfolding of `IsConditionalGradientSeq`. -/
theorem isConditionalGradientSeq_def (S : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x z : ℕ → H) :
    IsConditionalGradientSeq S f η x z =
      (x 0 ∈ S ∧ (∀ k, η k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k, z k ∈ linearMaximizerSet S (gradient f (x k))) ∧
        ∀ k, x (k + 1) = x k + η k • (z k - x k)) := rfl

/-- Unfolding equivalence for `IsConditionalGradientSeq`. -/
@[simp, grind =]
theorem isConditionalGradientSeq_iff {S : Set H} {f : H → ℝ} {η : ℕ → ℝ} {x z : ℕ → H} :
    IsConditionalGradientSeq S f η x z ↔
      x 0 ∈ S ∧ (∀ k, η k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k, z k ∈ linearMaximizerSet S (gradient f (x k))) ∧
        ∀ k, x (k + 1) = x k + η k • (z k - x k) := Iff.rfl

/-- Feasibility invariance of the conditional gradient method on convex sets: since
$x_k + \eta_k (z_k - x_k) = (1 - \eta_k) x_k + \eta_k z_k$ with $\eta_k \in [0, 1]$, every iterate
$x_k$ remains in $S$. -/
theorem IsConditionalGradientSeq.mem {S : Set H} (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ}
    {x z : ℕ → H} (hcg : IsConditionalGradientSeq S f η x z) (k : ℕ) :
    x k ∈ S := by
  rcases hcg with ⟨hx₀, hη, hz, hstep⟩
  induction k with
  | zero => exact hx₀
  | succ k ih =>
      rw [hstep k]
      exact hS_conv.add_smul_sub_mem ih (linearMaximizerSet_subset S _ (hz k)) (hη k)

/-- Objective monotonicity $k \mapsto f(x_k)$ along any conditional gradient sequence when $S$ is
convex and $f$ is convex and differentiable at the iterates. -/
theorem monotone_eval_of_isConditionalGradientSeq {S : Set H} (hS_conv : Convex ℝ S) {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {η : ℕ → ℝ} {x z : ℕ → H}
    (hcg : IsConditionalGradientSeq S f η x z) (hf_diff : ∀ k, DifferentiableAt ℝ f (x k)) :
    Monotone (fun k ↦ f (x k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hx_k : x k ∈ S := hcg.mem hS_conv k
  rcases hcg with ⟨_, hη, hz, hstep⟩
  have hg : gradient f (x k) ∈ Optimization.hilbertSubdiff f (x k) :=
    (mem_hilbertSubdiff_iff_eq_gradient hf_conv (hf_diff k)).mpr rfl
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg (x (k + 1))
  have hdiff : x (k + 1) - x k = η k • (z k - x k) := by
    rw [hstep k, add_sub_cancel_left]
  have hlin : 0 ≤ ⟪gradient f (x k), z k - x k⟫_ℝ := by
    rw [inner_sub_right]
    linarith [(mem_linearMaximizerSet_iff.mp (hz k)).2 (x k) hx_k]
  rw [hdiff, real_inner_smul_right] at hsub
  nlinarith [(hη k).1]

/-- Unit-step conditional gradient (CGU) sequence on $S$ for $f$: $x_0 \in S$ and
$x_{k+1} \in \mathcal{M}(\nabla f(x_k))$ for every $k \in \mathbb{N}$. -/
def IsUnitConditionalGradientSeq (S : Set H) (f : H → ℝ) (x : ℕ → H) : Prop :=
  x 0 ∈ S ∧ ∀ k, x (k + 1) ∈ linearMaximizerSet S (gradient f (x k))

/-- Definitional unfolding of `IsUnitConditionalGradientSeq`. -/
theorem isUnitConditionalGradientSeq_def (S : Set H) (f : H → ℝ) (x : ℕ → H) :
    IsUnitConditionalGradientSeq S f x =
      (x 0 ∈ S ∧ ∀ k, x (k + 1) ∈ linearMaximizerSet S (gradient f (x k))) := rfl

/-- Unfolding equivalence for `IsUnitConditionalGradientSeq`. -/
@[simp, grind =]
theorem isUnitConditionalGradientSeq_iff {S : Set H} {f : H → ℝ} {x : ℕ → H} :
    IsUnitConditionalGradientSeq S f x ↔
      x 0 ∈ S ∧ ∀ k, x (k + 1) ∈ linearMaximizerSet S (gradient f (x k)) := Iff.rfl

/-- Every iterate of a unit-step conditional gradient sequence lies in $S$. -/
theorem IsUnitConditionalGradientSeq.mem {S : Set H} {f : H → ℝ} {x : ℕ → H}
    (hcgu : IsUnitConditionalGradientSeq S f x) (k : ℕ) :
    x k ∈ S := by
  cases k with
  | zero => exact hcgu.1
  | succ k => exact linearMaximizerSet_subset S _ (hcgu.2 k)

/-- Direct equivalence between `IsConditionalGradientSeq` with constant unit step size $\eta_k = 1$
and auxiliary sequence $z_k = x_{k+1}$ and `IsUnitConditionalGradientSeq`. -/
theorem isConditionalGradientSeq_one_iff_isUnitConditionalGradientSeq {S : Set H} {f : H → ℝ}
    {x : ℕ → H} :
    IsConditionalGradientSeq S f (fun _ ↦ 1) x (fun k ↦ x (k + 1)) ↔
      IsUnitConditionalGradientSeq S f x := by
  rw [isConditionalGradientSeq_iff, isUnitConditionalGradientSeq_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.2.1⟩, fun h ↦ ⟨h.1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, h.2, fun k ↦ ?_⟩⟩
  rw [one_smul, add_sub_cancel]

/-- Exact equivalence between `IsUnitConditionalGradientSeq` and existence of an auxiliary sequence
$z$ forming a conditional gradient trajectory with constant unit step size $\eta_k = 1$. -/
theorem isUnitConditionalGradientSeq_iff_exists_isConditionalGradientSeq_one {S : Set H}
    {f : H → ℝ} {x : ℕ → H} :
    IsUnitConditionalGradientSeq S f x ↔
      ∃ z : ℕ → H, IsConditionalGradientSeq S f (fun _ ↦ 1) x z := by
  refine ⟨fun hcgu ↦ ⟨fun k ↦ x (k + 1),
    isConditionalGradientSeq_one_iff_isUnitConditionalGradientSeq.mpr hcgu⟩, ?_⟩
  rintro ⟨z, hx₀, _, hz, hstep⟩
  refine ⟨hx₀, fun k ↦ ?_⟩
  have heq : x (k + 1) = z k := by
    rw [hstep k, one_smul, add_sub_cancel]
  rw [heq]
  exact hz k

/-- Objective monotonicity $k \mapsto f(x_k)$ along any unit-step conditional gradient sequence for
convex differentiable $f$. -/
theorem monotone_eval_of_isUnitConditionalGradientSeq {S : Set H} {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {x : ℕ → H} (hcgu : IsUnitConditionalGradientSeq S f x)
    (hf_diff : ∀ k, DifferentiableAt ℝ f (x k)) :
    Monotone (fun k ↦ f (x k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hx_k : x k ∈ S := hcgu.mem k
  have hg : gradient f (x k) ∈ Optimization.hilbertSubdiff f (x k) :=
    (mem_hilbertSubdiff_iff_eq_gradient hf_conv (hf_diff k)).mpr rfl
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg (x (k + 1))
  have hlin : 0 ≤ ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ := by
    rw [inner_sub_right]
    linarith [(mem_linearMaximizerSet_iff.mp (hcgu.2 k)).2 (x k) hx_k]
  linarith

/-- Infinite-step PGA is a deterministic selection of unit-step conditional gradient (CGU): when
$S \subseteq H$ is closed and convex and $\mathcal{M}(\nabla f(x_k))$ is nonempty at every iterate,
every infinite-step PGA trajectory satisfies `IsUnitConditionalGradientSeq`. -/
theorem isUnitConditionalGradientSeq_of_isInfiniteStepPGASeq {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {x : ℕ → H}
    (hMc : ∀ k, (linearMaximizerSet S (gradient f (x k))).Nonempty)
    (hpga : IsInfiniteStepPGASeq S f x) :
    IsUnitConditionalGradientSeq S f x :=
  ⟨hpga.1, fun k ↦ hpga.mem_linearMaximizerSet hS_closed hS_conv (hMc k)⟩

/-- On any weakly compact closed convex subset $S \subseteq H$, `infiniteStepPGAIter S f x₀`
starting from $x_0 \in S$ generates a valid unit-step conditional gradient sequence. -/
theorem isUnitConditionalGradientSeq_infiniteStepPGAIter_of_isCompact_toWeakSpace {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_wk : IsCompact (toWeakSpace ℝ H '' S))
    {f : H → ℝ} {x₀ : H} (hx₀ : x₀ ∈ S) :
    IsUnitConditionalGradientSeq S f (infiniteStepPGAIter S f x₀) :=
  isUnitConditionalGradientSeq_of_isInfiniteStepPGASeq hS_closed hS_conv
    (fun k ↦ linearMaximizerSet_nonempty_of_isCompact_toWeakSpace ⟨x₀, hx₀⟩ hS_wk
      (gradient f (infiniteStepPGAIter S f x₀ k)))
    (isInfiniteStepPGASeq_infiniteStepPGAIter hx₀)

/-- On any closed convex norm-bounded subset $S \subseteq H$, `infiniteStepPGAIter S f x₀`
starting from $x_0 \in S$ generates a valid unit-step conditional gradient sequence. -/
theorem isUnitConditionalGradientSeq_infiniteStepPGAIter {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hS_bdd : IsBounded S) {f : H → ℝ} {x₀ : H} (hx₀ : x₀ ∈ S) :
    IsUnitConditionalGradientSeq S f (infiniteStepPGAIter S f x₀) :=
  isUnitConditionalGradientSeq_of_isInfiniteStepPGASeq hS_closed hS_conv
    (fun k ↦ linearMaximizerSet_nonempty_of_isBounded ⟨x₀, hx₀⟩ hS_closed hS_conv hS_bdd
      (gradient f (infiniteStepPGAIter S f x₀ k)))
    (isInfiniteStepPGASeq_infiniteStepPGAIter hx₀)

/-- When each linear maximizer set $\mathcal{M}(\nabla f(x_k))$ is a singleton (nonempty and
subsingleton), infinite-step PGA and unit-step conditional gradient coincide. -/
theorem isInfiniteStepPGASeq_iff_isUnitConditionalGradientSeq_of_subsingleton {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {f : H → ℝ} {x : ℕ → H}
    (hMc_ne : ∀ k, (linearMaximizerSet S (gradient f (x k))).Nonempty)
    (hMc_sub : ∀ k, (linearMaximizerSet S (gradient f (x k))).Subsingleton) :
    IsInfiniteStepPGASeq S f x ↔ IsUnitConditionalGradientSeq S f x := by
  refine ⟨isUnitConditionalGradientSeq_of_isInfiniteStepPGASeq hS_closed hS_conv hMc_ne, ?_⟩
  rintro ⟨hx₀, hcgu⟩
  refine ⟨hx₀, fun k ↦ ?_⟩
  exact (hMc_sub k) (hcgu k)
    (nearestPointProj_linearMaximizerSet_mem hS_closed hS_conv (hMc_ne k) (x k))

/-- Trajectory uniqueness under singleton linear maximizers: if $\mathcal{M}(\nabla f(x_k))$ is a
subsingleton for every $k$, then any unit-step conditional gradient trajectory $x$ equals
`infiniteStepPGAIter S f (x 0)`. -/
theorem eq_infiniteStepPGAIter_of_isUnitConditionalGradientSeq_of_subsingleton {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {f : H → ℝ} {x : ℕ → H}
    (hcgu : IsUnitConditionalGradientSeq S f x)
    (hMc_sub : ∀ k, (linearMaximizerSet S (gradient f (x k))).Subsingleton) :
    x = infiniteStepPGAIter S f (x 0) := by
  have hMc_ne : ∀ k, (linearMaximizerSet S (gradient f (x k))).Nonempty :=
    fun k ↦ ⟨x (k + 1), hcgu.2 k⟩
  exact ((isInfiniteStepPGASeq_iff_isUnitConditionalGradientSeq_of_subsingleton
    hS_closed hS_conv hMc_ne hMc_sub).mpr hcgu).eq_infiniteStepPGAIter

end ConditionalGradient

/-! ### Iterated Linear Optimization (ILO) Equivalence for $f(x) = \frac{1}{2}\|x\|^2$ -/

section IteratedLinearOptimization

variable {H : Type*} [NormedAddCommGroup H]

/-- The half-squared-norm objective $f(x) = \frac{1}{2}\|x\|^2$ on a real normed space $H$. -/
noncomputable def halfNormSq (x : H) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `halfNormSq`. -/
theorem halfNormSq_def (x : H) :
    halfNormSq x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- At the origin, `halfNormSq 0 = 0`. -/
@[simp, grind =]
theorem halfNormSq_zero : halfNormSq (0 : H) = 0 := by
  simp [halfNormSq_def]

/-- Nonnegativity of `halfNormSq`. -/
theorem halfNormSq_nonneg (x : H) : 0 ≤ halfNormSq x := by
  rw [halfNormSq_def]
  positivity

variable [InnerProductSpace ℝ H]

/-- Fréchet derivative of `halfNormSq` at any $x \in H$: $Df(x) = \langle x, \cdot \rangle$. -/
theorem hasFDerivAt_halfNormSq (x : H) :
    HasFDerivAt (halfNormSq (H := H)) (innerSL ℝ x) x :=
  hasFDerivAt_half_norm_sq x

/-- `halfNormSq` is Fréchet differentiable everywhere on $H$. -/
theorem differentiable_halfNormSq : Differentiable ℝ (halfNormSq (H := H)) :=
  fun x ↦ (hasFDerivAt_halfNormSq x).differentiableAt

/-- `halfNormSq` is $1$-strongly convex on $H$. -/
theorem strongConvexOn_halfNormSq : StrongConvexOn Set.univ (1 : ℝ) (halfNormSq (H := H)) := by
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_halfNormSq x).hasFDerivWithinAt)]
  intro x _ y _
  simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left, real_inner_self_eq_norm_sq,
    one_mul, le_rfl]

/-- `halfNormSq` is convex on $H$. -/
theorem convexOn_halfNormSq : ConvexOn ℝ Set.univ (halfNormSq (H := H)) :=
  (strongConvexOn_zero.mp (strongConvexOn_halfNormSq.mono zero_le_one))

/-- On a real Hilbert space, `halfNormSq` has gradient $x$ at every $x \in H$. -/
theorem hasGradientAt_halfNormSq [CompleteSpace H] (x : H) :
    HasGradientAt (halfNormSq (H := H)) x x :=
  PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_halfNormSq x)

/-- The Hilbert-space gradient of `halfNormSq` is the identity map $\nabla f(x) = x$. -/
@[simp, grind =]
theorem gradient_halfNormSq [CompleteSpace H] (x : H) :
    gradient (halfNormSq (H := H)) x = x :=
  (hasGradientAt_halfNormSq x).gradient

/-- The Hilbert-space subdifferential of `halfNormSq` at $x$ is the singleton $\{x\}$. -/
theorem hilbertSubdiff_halfNormSq [CompleteSpace H] (x : H) :
    Optimization.hilbertSubdiff (halfNormSq (H := H)) x = {x} := by
  rw [hilbertSubdiff_eq_singleton_gradient convexOn_halfNormSq (differentiable_halfNormSq x),
    gradient_halfNormSq]

/-- Iterated linear optimization (ILO) sequence over $S \subseteq H$: $x_0 \in S$ and
$x_{k+1} \in \arg\max_{z \in S} \langle x_k, z \rangle = \mathcal{M}(x_k)$ for all
$k \in \mathbb{N}$. -/
def IsIteratedLinearOptSeq (S : Set H) (x : ℕ → H) : Prop :=
  x 0 ∈ S ∧ ∀ k, x (k + 1) ∈ linearMaximizerSet S (x k)

/-- Definitional unfolding of `IsIteratedLinearOptSeq`. -/
theorem isIteratedLinearOptSeq_def (S : Set H) (x : ℕ → H) :
    IsIteratedLinearOptSeq S x = (x 0 ∈ S ∧ ∀ k, x (k + 1) ∈ linearMaximizerSet S (x k)) := rfl

/-- Unfolding equivalence for `IsIteratedLinearOptSeq`. -/
@[simp, grind =]
theorem isIteratedLinearOptSeq_iff {S : Set H} {x : ℕ → H} :
    IsIteratedLinearOptSeq S x ↔ x 0 ∈ S ∧ ∀ k, x (k + 1) ∈ linearMaximizerSet S (x k) := Iff.rfl

/-- Every iterate of an iterated linear optimization sequence lies in $S$. -/
theorem IsIteratedLinearOptSeq.mem {S : Set H} {x : ℕ → H} (hilo : IsIteratedLinearOptSeq S x)
    (k : ℕ) :
    x k ∈ S := by
  cases k with
  | zero => exact hilo.1
  | succ k => exact linearMaximizerSet_subset S _ (hilo.2 k)

/-- Single-step norm growth along any iterated linear optimization sequence:
$\|x_k\| \le \|x_{k+1}\|$. -/
theorem IsIteratedLinearOptSeq.norm_le_succ {S : Set H} {x : ℕ → H}
    (hilo : IsIteratedLinearOptSeq S x) (k : ℕ) :
    ‖x k‖ ≤ ‖x (k + 1)‖ := by
  by_cases h0 : ‖x k‖ = 0
  · rw [h0]
    exact norm_nonneg _
  · have hpos : 0 < ‖x k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hxk_S : x k ∈ S := hilo.mem k
    have hmax := (mem_linearMaximizerSet_iff.mp (hilo.2 k)).2 (x k) hxk_S
    rw [real_inner_self_eq_norm_sq, sq] at hmax
    have hcs : ‖x k‖ * ‖x k‖ ≤ ‖x k‖ * ‖x (k + 1)‖ :=
      hmax.trans (real_inner_le_norm (x k) (x (k + 1)))
    exact le_of_mul_le_mul_left hcs hpos

/-- Monotonicity of iterate norms $k \mapsto \|x_k\|$ along any iterated linear optimization
sequence. -/
theorem monotone_norm_of_isIteratedLinearOptSeq {S : Set H} {x : ℕ → H}
    (hilo : IsIteratedLinearOptSeq S x) :
    Monotone (fun k ↦ ‖x k‖) :=
  monotone_nat_of_le_succ hilo.norm_le_succ

/-- Exact equivalence between unit-step conditional gradient (CGU) for
$f(x) = \frac{1}{2}\|x\|^2$ and iterated linear optimization (ILO). -/
theorem isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq [CompleteSpace H]
    {S : Set H} {x : ℕ → H} :
    IsUnitConditionalGradientSeq S halfNormSq x ↔ IsIteratedLinearOptSeq S x := by
  simp [isUnitConditionalGradientSeq_iff, isIteratedLinearOptSeq_iff]

/-- Infinite-step PGA on $f(x) = \frac{1}{2}\|x\|^2$ yields a deterministic iterated linear
optimization trajectory whenever each $\mathcal{M}(x_k)$ is nonempty. -/
theorem isIteratedLinearOptSeq_of_isInfiniteStepPGASeq_halfNormSq [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x : ℕ → H}
    (hMc : ∀ k, (linearMaximizerSet S (x k)).Nonempty)
    (hpga : IsInfiniteStepPGASeq S halfNormSq x) :
    IsIteratedLinearOptSeq S x := by
  rw [← isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq]
  refine isUnitConditionalGradientSeq_of_isInfiniteStepPGASeq hS_closed hS_conv ?_ hpga
  simpa using hMc

/-- On any closed convex norm-bounded subset $S \subseteq H$, `infiniteStepPGAIter S halfNormSq x₀`
starting from $x_0 \in S$ generates a deterministic iterated linear optimization trajectory. -/
theorem isIteratedLinearOptSeq_infiniteStepPGAIter_halfNormSq [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_bdd : IsBounded S) {x₀ : H}
    (hx₀ : x₀ ∈ S) :
    IsIteratedLinearOptSeq S (infiniteStepPGAIter S halfNormSq x₀) :=
  isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq.mp
    (isUnitConditionalGradientSeq_infiniteStepPGAIter hS_closed hS_conv hS_bdd hx₀)

/-- Norm monotonicity $k \mapsto \|x_k\|$ along any infinite-step PGA trajectory for `halfNormSq`.
-/
theorem monotone_norm_of_isInfiniteStepPGASeq_halfNormSq [CompleteSpace H] {S : Set H}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x : ℕ → H}
    (hMc : ∀ k, (linearMaximizerSet S (x k)).Nonempty)
    (hpga : IsInfiniteStepPGASeq S halfNormSq x) :
    Monotone (fun k ↦ ‖x k‖) :=
  monotone_norm_of_isIteratedLinearOptSeq
    (isIteratedLinearOptSeq_of_isInfiniteStepPGASeq_halfNormSq hS_closed hS_conv hMc hpga)

/-- Infinite-step PGA on `halfNormSq` coincides with iterated linear optimization whenever every
maximizer set $\mathcal{M}(x_k)$ is a singleton. -/
theorem isInfiniteStepPGASeq_halfNormSq_iff_isIteratedLinearOptSeq_of_subsingleton
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x : ℕ → H}
    (hMc_ne : ∀ k, (linearMaximizerSet S (x k)).Nonempty)
    (hMc_sub : ∀ k, (linearMaximizerSet S (x k)).Subsingleton) :
    IsInfiniteStepPGASeq S halfNormSq x ↔ IsIteratedLinearOptSeq S x := by
  rw [← isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq]
  refine isInfiniteStepPGASeq_iff_isUnitConditionalGradientSeq_of_subsingleton
    hS_closed hS_conv ?_ ?_
  · simpa using hMc_ne
  · simpa using hMc_sub

/-- Trajectory uniqueness for ILO under singleton linear maximizers: if $\mathcal{M}(x_k)$ is a
subsingleton for every $k$, then any ILO trajectory $x$ equals
`infiniteStepPGAIter S halfNormSq (x 0)`. -/
theorem eq_infiniteStepPGAIter_halfNormSq_of_isIteratedLinearOptSeq_of_subsingleton
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x : ℕ → H}
    (hilo : IsIteratedLinearOptSeq S x)
    (hMc_sub : ∀ k, (linearMaximizerSet S (x k)).Subsingleton) :
    x = infiniteStepPGAIter S halfNormSq (x 0) := by
  refine eq_infiniteStepPGAIter_of_isUnitConditionalGradientSeq_of_subsingleton hS_closed hS_conv
    (isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq.mpr hilo) ?_
  simpa using hMc_sub

end IteratedLinearOptimization

/-! ### Concrete Non-Vacuity Coincidence and Separation Witnesses -/

section Witnesses

/-- On the smooth infinite-dimensional closed unit ball $B(0, 1) \subseteq \ell^2(\mathbb{N},
\mathbb{R})$, starting from $x_0 = \frac{1}{2} e_0$, `infiniteStepPGAIter` for `halfNormSq` jumps
in one step to $e_0$ and stays at $e_0$ for all $k \ge 1$. -/
theorem infiniteStepPGAIter_lpTwo_closedBall_halfNormSq_succ (k : ℕ) :
    infiniteStepPGAIter (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) halfNormSq
      ((1 / 2 : ℝ) • lp.single 2 0 (1 : ℝ)) (k + 1) = lp.single 2 0 (1 : ℝ) := by
  set B : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have : ‖e₀‖ = 0 := by simp [h0]
    linarith
  have hproj_singleton : ∀ c : lp (fun _ : ℕ ↦ ℝ) 2, ∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
      Metric.nearestPointProj ({c} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) z = c := fun c z ↦ by
    exact Set.mem_singleton_iff.mp <|
      Metric.nearestPointProj_mem_of_mem_unpSet <| by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨c, rfl⟩ isClosed_singleton
          (convex_singleton c)]
        trivial
  induction k with
  | zero =>
      have hx₀_norm : ‖x₀‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        have : ‖x₀‖ = 0 := by simp [h0]
        linarith
      have hMc_x₀ : linearMaximizerSet B x₀ = {e₀} := by
        rw [linearMaximizerSet_closedBall_eq_singleton zero_lt_one hx₀_ne, hx₀_norm]
        congr 1
        dsimp [x₀]
        rw [smul_smul]
        norm_num
      rw [infiniteStepPGAIter_succ, infiniteStepPGAIter_zero, gradient_halfNormSq, hMc_x₀,
        hproj_singleton]
  | succ k ih =>
      have hMc_e₀ : linearMaximizerSet B e₀ = {e₀} := by
        rw [linearMaximizerSet_closedBall_eq_singleton zero_lt_one he₀_ne, he₀_norm, div_one,
          one_smul]
      rw [infiniteStepPGAIter_succ, ih, gradient_halfNormSq, hMc_e₀, hproj_singleton]

/-- Infinite-dimensional coincidence witness on $B(0, 1) \subseteq \ell^2(\mathbb{N}, \mathbb{R})$:
starting from $x_0 = \frac{1}{2} e_0$, unit-step conditional gradient, iterated linear
optimization, and infinite-step PGA for `halfNormSq` all coincide and jump in a single step to
$e_0 = \mathrm{lp.single}\;2\;0\;1$. -/
theorem lpTwo_closedBall_halfNormSq_coincidence_witness :
    let B : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • e₀
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      x₀ ∈ B ∧
      IsInfiniteStepPGASeq B halfNormSq (infiniteStepPGAIter B halfNormSq x₀) ∧
      (∀ k, infiniteStepPGAIter B halfNormSq x₀ (k + 1) = e₀) ∧
      ∀ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, x 0 = x₀ →
        (IsUnitConditionalGradientSeq B halfNormSq x ↔ IsIteratedLinearOptSeq B x) ∧
        (IsIteratedLinearOptSeq B x ↔ IsInfiniteStepPGASeq B halfNormSq x) ∧
        (IsInfiniteStepPGASeq B halfNormSq x ↔ ∀ k, x (k + 1) = e₀) := by
  dsimp only
  set B : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hx₀_mem : x₀ ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]
    norm_num
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have : ‖x₀‖ = 0 := by simp [h0]
    linarith
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have : ‖e₀‖ = 0 := by simp [h0]
    linarith
  have hMc_x₀ : linearMaximizerSet B x₀ = {e₀} := by
    rw [linearMaximizerSet_closedBall_eq_singleton zero_lt_one hx₀_ne, hx₀_norm]
    congr 1
    dsimp [x₀]
    rw [smul_smul]
    norm_num
  have hMc_e₀ : linearMaximizerSet B e₀ = {e₀} := by
    rw [linearMaximizerSet_closedBall_eq_singleton zero_lt_one he₀_ne, he₀_norm, div_one, one_smul]
  refine ⟨not_finiteDimensional_lpTwo, hx₀_mem, isInfiniteStepPGASeq_infiniteStepPGAIter hx₀_mem,
    infiniteStepPGAIter_lpTwo_closedBall_halfNormSq_succ, fun x hx0 ↦ ?_⟩
  have hilo_iff_jump : IsIteratedLinearOptSeq B x ↔ ∀ k, x (k + 1) = e₀ := by
    constructor
    · rintro ⟨_, hstep⟩ k
      induction k with
      | zero =>
          have h1 := hstep 0
          rwa [hx0, hMc_x₀, Set.mem_singleton_iff] at h1
      | succ k ih =>
          have h2 := hstep (k + 1)
          rwa [ih, hMc_e₀, Set.mem_singleton_iff] at h2
    · intro hjump
      refine ⟨hx0 ▸ hx₀_mem, fun k ↦ ?_⟩
      cases k with
      | zero =>
          rw [hx0, hjump 0, hMc_x₀]
          exact Set.mem_singleton e₀
      | succ k =>
          rw [hjump k, hjump (k + 1), hMc_e₀]
          exact Set.mem_singleton e₀
  have hpga_iff_jump : IsInfiniteStepPGASeq B halfNormSq x ↔ ∀ k, x (k + 1) = e₀ := by
    rw [isInfiniteStepPGASeq_iff_eq_infiniteStepPGAIter, hx0, and_iff_right hx₀_mem]
    constructor
    · intro heq k
      rw [heq]
      exact infiniteStepPGAIter_lpTwo_closedBall_halfNormSq_succ k
    · intro hjump
      funext k
      cases k with
      | zero => exact hx0
      | succ k =>
          rw [hjump k, infiniteStepPGAIter_lpTwo_closedBall_halfNormSq_succ k]
  exact ⟨isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq,
    hilo_iff_jump.trans hpga_iff_jump.symm, hpga_iff_jump⟩

/-- On `planarUnitSquare` $[-1, 1]^2 \subseteq \mathbb{R}^2$, the linear maximizer set of any
positively scaled vertical vector $(0, t)$ ($t > 0$) is the entire top edge $[-1, 1] \times \{1\}$.
-/
theorem linearMaximizerSet_planarUnitSquare_vertical {t : ℝ} (ht : 0 < t) :
    linearMaximizerSet planarUnitSquare !₂[(0 : ℝ), t] =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 1} := by
  let topMid : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have htopMid : topMid ∈ planarUnitSquare :=
    ⟨⟨by norm_num [topMid], by norm_num [topMid]⟩, ⟨by norm_num [topMid], by norm_num [topMid]⟩⟩
  ext p
  simp only [mem_linearMaximizerSet_iff, Set.mem_ofPred_eq, mem_planarUnitSquare_iff]
  constructor
  · rintro ⟨⟨hp0, hp1⟩, hmax⟩
    refine ⟨hp0, ?_⟩
    have hineq := hmax topMid htopMid
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hineq
    have hval : t ≤ p 1 * t := by
      simpa [topMid, RCLike.inner_apply, conj_trivial] using hineq
    nlinarith [hp1.2]
  · rintro ⟨hp0, hp1⟩
    refine ⟨⟨hp0, ⟨by linarith, by linarith⟩⟩, fun z hz ↦ ?_⟩
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, hp1]
    have hz1 : z 1 ≤ 1 := (mem_planarUnitSquare_iff.mp hz).2.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
    nlinarith

/-- Specialization of `linearMaximizerSet_planarUnitSquare_vertical` to $(0, 1)$:
$\mathcal{M}((0, 1)) = [-1, 1] \times \{1\}$. -/
theorem linearMaximizerSet_planarUnitSquare_zero_one :
    linearMaximizerSet planarUnitSquare !₂[(0 : ℝ), 1] =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 1} :=
  linearMaximizerSet_planarUnitSquare_vertical zero_lt_one

/-- Separation witness on `planarUnitSquare` $[-1, 1]^2 \subseteq \mathbb{R}^2$: starting from
$x_0 = (0, 1/2)$, $\mathcal{M}(\nabla f(x_0)) = [-1, 1] \times \{1\}$ is not a subsingleton, so
CGU and ILO for `halfNormSq` admit multiple distinct valid trajectories (jumping to $(0, 1)$ or to
the corner $(1, 1)$), whereas `infiniteStepPGAIter` deterministically selects the unique point
$(0, 1)$ on the top edge closest to $x_0$. -/
theorem planarUnitSquare_cgu_ilo_pga_separation_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := planarUnitSquare
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1 / 2]
    let xPGA : ℕ → EuclideanSpace ℝ (Fin 2) := infiniteStepPGAIter S halfNormSq x₀
    let xCorner : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then x₀ else !₂[(1 : ℝ), 1]
    linearMaximizerSet S !₂[(0 : ℝ), 1] =
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 1} ∧
      ¬ (linearMaximizerSet S (gradient halfNormSq x₀)).Subsingleton ∧
      IsInfiniteStepPGASeq S halfNormSq xPGA ∧
      IsUnitConditionalGradientSeq S halfNormSq xPGA ∧
      IsIteratedLinearOptSeq S xPGA ∧
      (∀ k, xPGA (k + 1) = !₂[(0 : ℝ), 1]) ∧
      IsUnitConditionalGradientSeq S halfNormSq xCorner ∧
      IsIteratedLinearOptSeq S xCorner ∧
      xCorner 0 = xPGA 0 ∧
      xCorner 1 ≠ xPGA 1 ∧
      ¬ IsInfiniteStepPGASeq S halfNormSq xCorner := by
  dsimp only
  set S : Set (EuclideanSpace ℝ (Fin 2)) := planarUnitSquare
  set x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1 / 2]
  set xPGA : ℕ → EuclideanSpace ℝ (Fin 2) := infiniteStepPGAIter S halfNormSq x₀
  set xCorner : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k = 0 then x₀ else !₂[(1 : ℝ), 1]
  let topEdge : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 1}
  have hx₀_S : x₀ ∈ S :=
    ⟨⟨by norm_num [x₀], by norm_num [x₀]⟩, ⟨by norm_num [x₀], by norm_num [x₀]⟩⟩
  have htop_x₀ : linearMaximizerSet S x₀ = topEdge :=
    linearMaximizerSet_planarUnitSquare_vertical (by norm_num : (0 : ℝ) < 1 / 2)
  have htop_01 : linearMaximizerSet S !₂[(0 : ℝ), 1] = topEdge :=
    linearMaximizerSet_planarUnitSquare_zero_one
  have hp01_top : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ topEdge :=
    ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hp11_top : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ topEdge :=
    ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hp_ne : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(0 : ℝ), 1] := by
    intro heq
    have h0 : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 =
        (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) heq
    norm_num at h0
  have hnot_sub : ¬ (linearMaximizerSet S (gradient halfNormSq x₀)).Subsingleton := by
    rw [gradient_halfNormSq, htop_x₀]
    intro hsub
    exact hp_ne (hsub hp11_top hp01_top)
  have hproj_x₀ : Metric.nearestPointProj (linearMaximizerSet S x₀) x₀ = !₂[(0 : ℝ), 1] := by
    symm
    refine (closest_mem_linearMaximizerSet_iff_eq_nearestPointProj
      isClosed_planarUnitSquare convex_planarUnitSquare
      (by rw [htop_x₀]; exact ⟨!₂[(0 : ℝ), 1], hp01_top⟩) x₀).mp ?_
    rw [htop_x₀]
    refine ⟨hp01_top, fun y hy ↦ ?_⟩
    have hsq : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) - x₀‖ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have hy1 : (y - x₀) 1 = 1 - 1 / 2 := by
        change y 1 - 1 / 2 = 1 - 1 / 2
        rw [hy.2]
      have hp0 : ((!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) - x₀) 0 = 0 := by
        change (0 : ℝ) - 0 = 0
        ring
      have hp1 : ((!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) - x₀) 1 = 1 - 1 / 2 := rfl
      rw [hy1, hp0, hp1]
      nlinarith [sq_nonneg ((y - x₀) 0)]
    nlinarith [norm_nonneg ((!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) - x₀),
      norm_nonneg (y - x₀)]
  have hproj_01 :
      Metric.nearestPointProj (linearMaximizerSet S !₂[(0 : ℝ), 1]) !₂[(0 : ℝ), 1] =
        !₂[(0 : ℝ), 1] := by
    symm
    refine (closest_mem_linearMaximizerSet_iff_eq_nearestPointProj
      isClosed_planarUnitSquare convex_planarUnitSquare
      (by rw [htop_01]; exact ⟨!₂[(0 : ℝ), 1], hp01_top⟩) !₂[(0 : ℝ), 1]).mp ?_
    rw [htop_01]
    refine ⟨hp01_top, fun y _ ↦ ?_⟩
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  have hxPGA_succ : ∀ k, xPGA (k + 1) = !₂[(0 : ℝ), 1] := by
    intro k
    induction k with
    | zero =>
        change infiniteStepPGAIter S halfNormSq x₀ 1 = !₂[(0 : ℝ), 1]
        rw [infiniteStepPGAIter_succ, infiniteStepPGAIter_zero, gradient_halfNormSq, hproj_x₀]
    | succ k ih =>
        change Metric.nearestPointProj (linearMaximizerSet S (gradient halfNormSq (xPGA (k + 1))))
          (xPGA (k + 1)) = !₂[(0 : ℝ), 1]
        rw [ih, gradient_halfNormSq, hproj_01]
  have hxPGA_pga : IsInfiniteStepPGASeq S halfNormSq xPGA :=
    isInfiniteStepPGASeq_infiniteStepPGAIter hx₀_S
  have hxPGA_cgu : IsUnitConditionalGradientSeq S halfNormSq xPGA :=
    isUnitConditionalGradientSeq_infiniteStepPGAIter isClosed_planarUnitSquare
      convex_planarUnitSquare isBounded_planarUnitSquare hx₀_S
  have hxPGA_ilo : IsIteratedLinearOptSeq S xPGA :=
    isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq.mp hxPGA_cgu
  have hxCorner_ilo : IsIteratedLinearOptSeq S xCorner := by
    refine ⟨hx₀_S, fun k ↦ ?_⟩
    cases k with
    | zero =>
        change !₂[(1 : ℝ), 1] ∈ linearMaximizerSet S x₀
        rw [htop_x₀]
        exact hp11_top
    | succ k =>
        change !₂[(1 : ℝ), 1] ∈ linearMaximizerSet S !₂[(1 : ℝ), 1]
        have hcost : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = squareExampleCost (1 / 2) := by
          ext i
          fin_cases i
          · change (1 : ℝ) = 1 / (2 * (1 / 2))
            norm_num
          · rfl
        rw [hcost, linearMaximizerSet_planarUnitSquare_squareExampleCost (by norm_num), ← hcost]
        exact Set.mem_singleton _
  have hxCorner_cgu : IsUnitConditionalGradientSeq S halfNormSq xCorner :=
    isUnitConditionalGradientSeq_halfNormSq_iff_isIteratedLinearOptSeq.mpr hxCorner_ilo
  have hxCorner_ne_pga1 : xCorner 1 ≠ xPGA 1 := by
    rw [hxPGA_succ 0]
    exact hp_ne
  have hxCorner_not_pga : ¬ IsInfiniteStepPGASeq S halfNormSq xCorner := by
    intro hpga
    have heq := hpga.eq_infiniteStepPGAIter
    have h1 : xCorner 1 = xPGA 1 := congrFun heq 1
    exact hxCorner_ne_pga1 h1
  exact ⟨htop_01, hnot_sub, hxPGA_pga, hxPGA_cgu, hxPGA_ilo, hxPGA_succ, hxCorner_cgu,
    hxCorner_ilo, rfl, hxCorner_ne_pga1, hxCorner_not_pga⟩

end Witnesses

end Papers.arxiv_2511_00741
