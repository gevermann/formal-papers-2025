module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Preliminaries: Lipschitz Gradients, Convexity, and Scalar Complexity Recurrences

This module formalizes Section 2 (`Preliminaries`) of R. Díaz Millán, O. P. Ferreira, and J. Ugon,
*"Frank–Wolfe algorithm for star-convex functions"* (`arXiv:2507.17272v1`), in Lean with standard
axioms. It establishes the Lipschitz-gradient regularity predicate on subsets of
`EuclideanSpace ℝ (Fin n)`, first-order gradient characterizations of global convexity and strict
convexity, the quadratic descent lemma along segments and convex domains (together with a
disconnected-domain counterexample when segment inclusion is omitted), and the two scalar sequence
iteration-complexity recurrences underlying the Armijo, adaptive, Lipschitz-based, and diminishing
Frank–Wolfe analyses.

## Main declarations

* `Papers.arxiv_2507_17272.HasLipschitzGradOn`: differentiability of `f : EuclideanSpace ℝ (Fin n)
  → ℝ`
  combined with a positive Lipschitz constant `0 < L` for `gradient f` on `C`, with API lemmas
  `Papers.arxiv_2507_17272.hasLipschitzGradOn_def`,
  `Papers.arxiv_2507_17272.hasLipschitzGradOn_iff`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.pos`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.differentiable`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.continuous`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.norm_gradient_sub_le`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.continuousOn_gradient`, and
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.mono`.
* `Papers.arxiv_2507_17272.convexOn_univ_iff_gradient_le`,
  `Papers.arxiv_2507_17272.strictConvexOn_univ_iff_gradient_lt`: first-order supporting-hyperplane
  characterizations of global convexity and strict convexity on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2507_17272.apply_add_smul_le_of_hasLipschitzGradOn`,
  `Papers.arxiv_2507_17272.apply_add_smul_le_of_convex`: quadratic upper bound
  `f (x + lam • v) ≤ f x + ⟪gradient f x, v⟫_ℝ * lam + L / 2 * ‖v‖ ^ 2 * lam ^ 2` when the line
  segment `segment ℝ x (x + lam • v)` is contained in `C` (and in particular when `C` is convex).
* `Papers.arxiv_2507_17272.exists_counterexample_descentLemma_disconnected`: counterexample on
  `EuclideanSpace ℝ (Fin 1)` showing that `x ∈ C` and `x + lam • v ∈ C` alone do not suffice when
  `C` is disconnected.
* `Papers.arxiv_2507_17272.seq_rate_quad_descent`,
  `Papers.arxiv_2507_17272.seq_rate_quad_descent_lt`,
  `Papers.arxiv_2507_17272.seq_rate_quad_descent_le`: `O(1 / ℓ)` rate bounds for nonnegative
  sequences
  satisfying `Γ * (a k) ^ 2 ≤ a k - a (k + 1)` for `k < ℓ`, paired with
  `Papers.arxiv_2507_17272.exists_counterexample_printed_lemma_taxa2` refuting the shifted index
  range
  `k ∈ Finset.Icc 1 ℓ`.
* `Papers.arxiv_2507_17272.seq_rate_diminishing_primal_sharp`,
  `Papers.arxiv_2507_17272.seq_rate_diminishing_primal`,
  `Papers.arxiv_2507_17272.nat_div_two_eq_floor_half`,
  `Papers.arxiv_2507_17272.seq_rate_diminishing_min_dual`,
  `Papers.arxiv_2507_17272.seq_rate_diminishing`: `O(1 / k)` primal and minimum dual-gap bounds
  for sequences
  driven by the diminishing Frank–Wolfe step size `TauCeti.frankWolfeStepSize k = 2 / (k + 2)`.

## Source correspondence

Read against `0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`):

* `\label{sec:Preliminares}` (Section 2, line 131) and Condition `(A)` (Section 4, lines 295–296):
  `Papers.arxiv_2507_17272.HasLipschitzGradOn`,
  `Papers.arxiv_2507_17272.hasLipschitzGradOn_def`,
  `Papers.arxiv_2507_17272.hasLipschitzGradOn_iff`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.pos`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.differentiable`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.continuous`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.norm_gradient_sub_le`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.continuousOn_gradient`,
  `Papers.arxiv_2507_17272.HasLipschitzGradOn.mono`.
* `\label{le:cc}` (Proposition 2.1, lines 131–134):
  `Papers.arxiv_2507_17272.convexOn_univ_iff_gradient_le`,
  `Papers.arxiv_2507_17272.strictConvexOn_univ_iff_gradient_lt`.
* `\label{pr:DescentLemma}` (Proposition 2.2, lines 135–140):
  `Papers.arxiv_2507_17272.apply_add_smul_le_of_hasLipschitzGradOn`,
  `Papers.arxiv_2507_17272.apply_add_smul_le_of_convex`,
  `Papers.arxiv_2507_17272.exists_counterexample_descentLemma_disconnected`.
* `\label{lemma taxa2}` (Lemma 2.3, lines 145–150):
  `Papers.arxiv_2507_17272.seq_rate_quad_descent`,
  `Papers.arxiv_2507_17272.seq_rate_quad_descent_lt`,
  `Papers.arxiv_2507_17272.seq_rate_quad_descent_le`,
  `Papers.arxiv_2507_17272.exists_counterexample_printed_lemma_taxa2`.
* `\label{lemma taxa}` (Lemma 2.4, lines 151–162; note that the introductory variable `p` on line
  152 does not appear in the recurrence or conclusions and is omitted from theorem binders):
  `Papers.arxiv_2507_17272.seq_rate_diminishing_primal_sharp`,
  `Papers.arxiv_2507_17272.seq_rate_diminishing_primal`,
  `Papers.arxiv_2507_17272.nat_div_two_eq_floor_half`,
  `Papers.arxiv_2507_17272.seq_rate_diminishing_min_dual`,
  `Papers.arxiv_2507_17272.seq_rate_diminishing`.

## Formalization Notes

Two statement discrepancies in Section 2 of `0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`)
are documented with counterexamples and repaired statements:

1. **Segment inclusion in Proposition 2.2 (`\label{pr:DescentLemma}`, lines 135–140)**: the printed
   statement assumes only `x ∈ C` and `x + λ v ∈ C` for an arbitrary subset `C ⊆ ℝ^n` on which `∇f`
   is `L`-Lipschitz (convexity of `C` is introduced later in Sections 3–4). When `C` is
   disconnected, `f` can vary freely off `C` while keeping `∇f` identically zero on `C`, violating
   the quadratic bound
   (`Papers.arxiv_2507_17272.exists_counterexample_descentLemma_disconnected`). Requiring
   `segment ℝ x (x + lam • v) ⊆ C`
   (`Papers.arxiv_2507_17272.apply_add_smul_le_of_hasLipschitzGradOn`), or
   convexity of `C` (`Papers.arxiv_2507_17272.apply_add_smul_le_of_convex`), restores the bound.
2. **Initial index `k = 0` in Lemma 2.3 (`\label{lemma taxa2}`, lines 145–150)**: the recurrence
   `Γ a_k^2 ≤ a_k - a_{k+1}` is stated for `k = 1, ..., ℓ` rather than `k = 0, ..., ℓ - 1`
   (cf. Polyak 1987, Ch. 2, Lemma 6, p. 48, and its application to `k = 0, 1, ...` on lines
   495–496). Without the `k = 0` step, `a_0` is decoupled from `a_1`, and both inequalities can fail
   simultaneously (`Papers.arxiv_2507_17272.exists_counterexample_printed_lemma_taxa2`). Requiring
   the step
   inequality for all `k < ℓ` with `1 ≤ ℓ` yields both bounds
   (`Papers.arxiv_2507_17272.seq_rate_quad_descent`).
-/

public section

noncomputable section

open Set BigOperators PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace RealInnerProductSpace NNReal

namespace Papers.arxiv_2507_17272

/-! ### Differentiable functions with Lipschitz gradient on a set -/

section LipschitzGrad

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` has an `L`-Lipschitz gradient on `C` if `0 < L`,
`f` is everywhere differentiable over `ℝ`, and `‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖` for
all `x, y ∈ C`. -/
def HasLipschitzGradOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- Defining equivalence for `Papers.arxiv_2507_17272.HasLipschitzGradOn`. -/
theorem hasLipschitzGradOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasLipschitzGradOn C L f ↔
      0 < L ∧ Differentiable ℝ f ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Simp and grind characterization of `Papers.arxiv_2507_17272.HasLipschitzGradOn`. -/
@[simp, grind =]
theorem hasLipschitzGradOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasLipschitzGradOn C L f ↔
      0 < L ∧ Differentiable ℝ f ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Strict positivity `0 < L` of the gradient Lipschitz constant. -/
theorem HasLipschitzGradOn.pos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasLipschitzGradOn C L f) : 0 < L :=
  h.1

/-- Global differentiability of `f` under `Papers.arxiv_2507_17272.HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.differentiable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasLipschitzGradOn C L f) : Differentiable ℝ f :=
  h.2.1

/-- Global continuity of `f` under `Papers.arxiv_2507_17272.HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.continuous {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasLipschitzGradOn C L f) : Continuous f :=
  h.differentiable.continuous

/-- Pairwise `L`-Lipschitz bound for `gradient f` on `C`. -/
theorem HasLipschitzGradOn.norm_gradient_sub_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasLipschitzGradOn C L f)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  h.2.2 x hx y hy

/-- Continuity of `gradient f` on `C` under `Papers.arxiv_2507_17272.HasLipschitzGradOn`. -/
theorem HasLipschitzGradOn.continuousOn_gradient {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasLipschitzGradOn C L f) :
    ContinuousOn (gradient f) C := by
  have hlip : LipschitzOnWith ⟨L, h.pos.le⟩ (gradient f) C :=
    lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact h.norm_gradient_sub_le hx hy
  exact hlip.continuousOn

/-- Monotonicity of `Papers.arxiv_2507_17272.HasLipschitzGradOn` under domain restriction `C' ⊆ C`
and
constant enlargement `L ≤ L'`. -/
theorem HasLipschitzGradOn.mono {n : ℕ} {C C' : Set (EuclideanSpace ℝ (Fin n))} {L L' : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasLipschitzGradOn C L f) (hsub : C' ⊆ C)
    (hle : L ≤ L') : HasLipschitzGradOn C' L' f :=
  ⟨h.pos.trans_le hle, h.differentiable, fun x hx y hy ↦
    (h.norm_gradient_sub_le (hsub hx) (hsub hy)).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg (x - y)))⟩

end LipschitzGrad

/-! ### First-order gradient characterizations of convexity and strict convexity -/

section ConvexityGradient

/-- A differentiable function `f : EuclideanSpace ℝ (Fin n) → ℝ` is convex on `Set.univ` if and
only if its first-order Taylor approximation `f x + ⟪gradient f x, y - x⟫_ℝ` globally underestimates
`f y`. -/
theorem convexOn_univ_iff_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  simpa using convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf z).hasGradientAt)

/-- A differentiable function `f : EuclideanSpace ℝ (Fin n) → ℝ` is strictly convex on `Set.univ`
if and only if `f x + ⟪gradient f x, y - x⟫_ℝ < f y` for all distinct points `x ≠ y`. -/
theorem strictConvexOn_univ_iff_gradient_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) :
    StrictConvexOn ℝ Set.univ f ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y → f x + ⟪gradient f x, y - x⟫_ℝ < f y := by
  simpa using strictConvexOn_iff_tangent_lt_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf z).hasGradientAt)

end ConvexityGradient

/-! ### Quadratic descent lemma and disconnected-domain counterexample -/

section DescentLemma

/-- **Quadratic descent bound along a feasible line segment.** If `f` has an `L`-Lipschitz gradient
on `C`, `x ∈ C`, `lam ∈ [0, 1]`, and `segment ℝ x (x + lam • v) ⊆ C`, then
`f (x + lam • v) ≤ f x + ⟪gradient f x, v⟫_ℝ * lam + L / 2 * ‖v‖ ^ 2 * lam ^ 2`. -/
theorem apply_add_smul_le_of_hasLipschitzGradOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hL : HasLipschitzGradOn C L f) (hx : x ∈ C) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hseg : segment ℝ x (x + lam • v) ⊆ C) :
    f (x + lam • v) ≤ f x + ⟪gradient f x, v⟫_ℝ * lam + L / 2 * ‖v‖ ^ 2 * lam ^ 2 := by
  let u : EuclideanSpace ℝ (Fin n) := lam • v
  let φ : ℝ → ℝ := fun t ↦
    f (x + t • u) - f x - t * ⟪gradient f x, u⟫_ℝ - L / 2 * ‖u‖ ^ 2 * t ^ 2
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (⟪gradient f (x + t • u) - gradient f x, u⟫_ℝ - L * ‖u‖ ^ 2 * t) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f (x + t • u))) (x + t • u) :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hL.differentiable (x + t • u)).hasGradientAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • u)) ⟪gradient f (x + t • u), u⟫_ℝ t := by
      simpa [Function.comp_def, innerSL_apply_apply] using (hfd.comp t hpath.hasFDerivAt).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, u⟫_ℝ) ⟪gradient f x, u⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient f x, u⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ L / 2 * ‖u‖ ^ 2 * s ^ 2) (L * ‖u‖ ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (L / 2 * ‖u‖ ^ 2) using 1
      ring
    convert ((hcomp.sub_const (f x)).sub hlin).sub hquad using 1
    rw [inner_sub_left]
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hφ_deriv t).deriv]
    have hxt_seg : x + t • u ∈ segment ℝ x (x + u) :=
      ⟨1 - t, t, sub_nonneg.2 ht_mem.2, ht_mem.1, sub_add_cancel 1 t, by module⟩
    have hgrad_le := hL.norm_gradient_sub_le (hseg hxt_seg) hx
    have hnorm_step : ‖(x + t • u) - x‖ = t * ‖u‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_mem.1]
    have hcs : ⟪gradient f (x + t • u) - gradient f x, u⟫_ℝ ≤ L * ‖u‖ ^ 2 * t := by
      calc
        ⟪gradient f (x + t • u) - gradient f x, u⟫_ℝ
            ≤ ‖gradient f (x + t • u) - gradient f x‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ (L * (t * ‖u‖)) * ‖u‖ := by
            rw [← hnorm_step]
            exact mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg u)
        _ = L * ‖u‖ ^ 2 * t := by ring
    linarith
  have h10 : φ 1 ≤ φ 0 :=
    hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have hu_norm : ‖u‖ = lam * ‖v‖ := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg hlam.1]
  have hu_inner : ⟪gradient f x, u⟫_ℝ = ⟪gradient f x, v⟫_ℝ * lam := by
    dsimp [u]
    rw [inner_smul_right, mul_comm]
  dsimp [φ] at h10
  simp only [zero_smul, add_zero, sub_self, zero_mul, one_smul, one_mul, one_pow,
    hu_norm, hu_inner] at h10
  dsimp [u] at h10
  linarith [show L / 2 * (lam * ‖v‖) ^ 2 = L / 2 * ‖v‖ ^ 2 * lam ^ 2 by ring]

/-- **Quadratic descent bound on a convex set.** When `C` is convex and `f` has an `L`-Lipschitz
gradient on `C`, `x ∈ C`, `lam ∈ [0, 1]`, and `x + lam • v ∈ C` imply
`f (x + lam • v) ≤ f x + ⟪gradient f x, v⟫_ℝ * lam + L / 2 * ‖v‖ ^ 2 * lam ^ 2`. -/
theorem apply_add_smul_le_of_convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hx : x ∈ C)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hx_mem : x + lam • v ∈ C) :
    f (x + lam • v) ≤ f x + ⟪gradient f x, v⟫_ℝ * lam + L / 2 * ‖v‖ ^ 2 * lam ^ 2 :=
  apply_add_smul_le_of_hasLipschitzGradOn hL hx hlam (hC.segment_subset hx hx_mem)

/-- Disconnected-domain counterexample on `EuclideanSpace ℝ (Fin 1)` showing that
`HasLipschitzGradOn C 1 f`, `x ∈ C`, `lam ∈ [0, 1]`, and `x + lam • v ∈ C` do not imply the
quadratic descent bound when the segment between `x` and `x + lam • v` is not required to lie in
`C`. -/
theorem exists_counterexample_descentLemma_disconnected :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x v : EuclideanSpace ℝ (Fin 1)) (lam : ℝ),
      HasLipschitzGradOn C 1 f ∧ x ∈ C ∧ lam ∈ Set.Icc (0 : ℝ) 1 ∧ x + lam • v ∈ C ∧
        ¬ (f (x + lam • v) ≤ f x + ⟪gradient f x, v⟫_ℝ * lam + 1 / 2 * ‖v‖ ^ 2 * lam ^ 2) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {0, e}
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 3 * ⟪e, z⟫_ℝ ^ 2 - 2 * ⟪e, z⟫_ℝ ^ 3
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasGradientAt f ((6 * ⟪e, z⟫_ℝ - 6 * ⟪e, z⟫_ℝ ^ 2) • e) z := by
    intro z
    let t : ℝ := ⟪e, z⟫_ℝ
    have hg : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t - 6 * t ^ 2) t := by
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul 3 using 1; ring
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (6 * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul 2 using 1; ring
      exact h2.sub h3
    have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ⟪e, w⟫_ℝ) (innerSL ℝ e) z :=
      (innerSL ℝ e).hasFDerivAt
    have hfd := hg.hasFDerivAt.comp z hproj
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    convert hfd using 1
    · rfl
    · ext w
      simp only [map_smul, smul_apply, coe_innerSL_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      ring
  have hgrad0 : gradient f 0 = 0 := by
    rw [(hgrad 0).gradient]
    simp
  have hgrade : gradient f e = 0 := by
    rw [(hgrad e).gradient, he_inner]
    norm_num
  have hgrad_C : ∀ z ∈ C, gradient f z = 0 := by
    rintro z (rfl | rfl)
    · exact hgrad0
    · exact hgrade
  refine ⟨C, f, 0, e, 1, ?_, mem_insert 0 {e}, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · refine ⟨zero_lt_one, fun z ↦ (hgrad z).differentiableAt, fun a ha b hb ↦ ?_⟩
    rw [hgrad_C a ha, hgrad_C b hb, sub_self, norm_zero, one_mul]
    exact norm_nonneg (a - b)
  · simp [C]
  · simp only [zero_add, one_smul, f, he_inner, inner_zero_right, hgrad0, inner_zero_left,
      mul_one, he_norm]
    norm_num

end DescentLemma

/-! ### Quadratic-descent scalar sequence rate and index-range counterexample -/

section QuadDescentSeq

/-- **Sublinear `O(1 / ℓ)` bound for nonnegative quadratic-descent sequences.** If `0 ≤ a k` for
all `k`, `0 < Γ`, `1 ≤ ℓ`, and `Γ * (a k) ^ 2 ≤ a k - a (k + 1)` for every `k < ℓ`, then
`a ℓ ≤ a 0 / (1 + ℓ * Γ * a 0) < 1 / (Γ * ℓ)`. -/
theorem seq_rate_quad_descent {a : ℕ → ℝ} {Γ : ℝ} {ℓ : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hΓ : 0 < Γ) (hℓ : 1 ≤ ℓ)
    (hstep : ∀ k < ℓ, Γ * (a k) ^ 2 ≤ a k - a (k + 1)) :
    a ℓ ≤ a 0 / (1 + (ℓ : ℝ) * Γ * a 0) ∧
      a 0 / (1 + (ℓ : ℝ) * Γ * a 0) < 1 / (Γ * (ℓ : ℝ)) := by
  have ha0 : 0 ≤ a 0 := ha 0
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (by omega)
  have hden_pos : 0 < 1 + (ℓ : ℝ) * Γ * a 0 := by positivity
  refine ⟨?_, ?_⟩
  · by_cases haℓ_pos : 0 < a ℓ
    · have hmono : ∀ j d, j + d ≤ ℓ → a (j + d) ≤ a j := by
        intro j d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hjd
          rw [← Nat.add_assoc]
          have h1 := hstep (j + d) (by omega)
          have hnn : 0 ≤ Γ * (a (j + d)) ^ 2 := by positivity
          linarith [ih (by omega)]
      have hpos : ∀ k ≤ ℓ, 0 < a k := fun k hk ↦
        haℓ_pos.trans_le (by simpa [Nat.add_sub_of_le hk] using hmono k (ℓ - k) (by omega))
      have hrec : ∀ k < ℓ, Γ ≤ 1 / a (k + 1) - 1 / a k := by
        intro k hk
        have hk0 : 0 < a k := hpos k (by omega)
        have hk1 : 0 < a (k + 1) := hpos (k + 1) (by omega)
        have hstep_k := hstep k hk
        have hle_next : a (k + 1) ≤ a k := by
          have hnn : 0 ≤ Γ * (a k) ^ 2 := by positivity
          linarith
        have hdiff : 1 / a (k + 1) - 1 / a k = (a k - a (k + 1)) / (a k * a (k + 1)) := by
          field_simp
        rw [hdiff, le_div_iff₀ (mul_pos hk0 hk1)]
        nlinarith
      have hsum : (ℓ : ℝ) * Γ ≤ 1 / a ℓ - 1 / a 0 := by
        have h1 : ∑ _k ∈ Finset.range ℓ, Γ ≤
            ∑ k ∈ Finset.range ℓ, (1 / a (k + 1) - 1 / a k) :=
          Finset.sum_le_sum fun k hk ↦ hrec k (Finset.mem_range.1 hk)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_sub (fun k ↦ 1 / a k) ℓ] at h1
        exact h1
      have ha0_pos : 0 < a 0 := hpos 0 (by omega)
      have hinv : (1 + (ℓ : ℝ) * Γ * a 0) / a 0 ≤ 1 / a ℓ := by
        have heq : (1 + (ℓ : ℝ) * Γ * a 0) / a 0 = 1 / a 0 + (ℓ : ℝ) * Γ := by field_simp
        linarith
      rw [le_div_iff₀ hden_pos]
      rw [div_le_div_iff₀ ha0_pos haℓ_pos] at hinv
      linarith
    · have haℓ_zero : a ℓ = 0 := le_antisymm (not_lt.1 haℓ_pos) (ha ℓ)
      rw [haℓ_zero]
      exact div_nonneg ha0 hden_pos.le
  · rw [div_lt_div_iff₀ hden_pos (mul_pos hΓ hℓ_pos)]
    linarith

/-- Strict `1 / (Γ * ℓ)` bound for nonnegative sequences satisfying the quadratic descent
recurrence on `k < ℓ`. -/
theorem seq_rate_quad_descent_lt {a : ℕ → ℝ} {Γ : ℝ} {ℓ : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hΓ : 0 < Γ) (hℓ : 1 ≤ ℓ)
    (hstep : ∀ k < ℓ, Γ * (a k) ^ 2 ≤ a k - a (k + 1)) :
    a ℓ < 1 / (Γ * (ℓ : ℝ)) := by
  have h := seq_rate_quad_descent ha hΓ hℓ hstep
  exact h.1.trans_lt h.2

/-- Non-strict `1 / (Γ * ℓ)` bound for nonnegative sequences satisfying the quadratic descent
recurrence on `k < ℓ`. -/
theorem seq_rate_quad_descent_le {a : ℕ → ℝ} {Γ : ℝ} {ℓ : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hΓ : 0 < Γ) (hℓ : 1 ≤ ℓ)
    (hstep : ∀ k < ℓ, Γ * (a k) ^ 2 ≤ a k - a (k + 1)) :
    a ℓ ≤ 1 / (Γ * (ℓ : ℝ)) :=
  (seq_rate_quad_descent_lt ha hΓ hℓ hstep).le

/-- Counterexample showing that if the step condition `Γ * (a k) ^ 2 ≤ a k - a (k + 1)` is assumed
only for `k ∈ Finset.Icc 1 ℓ` (omitting `k = 0`), then both `a ℓ ≤ a 0 / (1 + ℓ * Γ * a 0)` and
`a ℓ < 1 / (Γ * ℓ)` can fail simultaneously. -/
theorem exists_counterexample_printed_lemma_taxa2 :
    ∃ (a : ℕ → ℝ) (Γ : ℝ) (ℓ : ℕ),
      0 < Γ ∧ 1 ≤ ℓ ∧ (∀ k, 0 ≤ a k) ∧
        (∀ k ∈ Finset.Icc 1 ℓ, Γ * (a k) ^ 2 ≤ a k - a (k + 1)) ∧
        ¬ (a ℓ ≤ a 0 / (1 + (ℓ : ℝ) * Γ * a 0)) ∧
        ¬ (a ℓ < 1 / (Γ * (ℓ : ℝ))) := by
  let a : ℕ → ℝ := fun
    | 0 => 1 / 2
    | 1 => 1
    | _ + 2 => 0
  refine ⟨a, 1, 1, zero_lt_one, le_rfl, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | k) <;> norm_num [a]
  · intro k hk
    obtain rfl : k = 1 := by simpa using hk
    norm_num [a]
  · norm_num [a]
  · norm_num [a]

end QuadDescentSeq

/-! ### Diminishing-stepsize primal and minimum dual-gap sequence bounds -/

section DiminishingSeq

/-- **Sharp `2 * A / (k + 2)` primal bound under diminishing Frank–Wolfe stepsizes.** If `0 < A`,
`a (k + 1) ≤ a k - b k * β_k + A / 2 * β_k ^ 2` with `β_k = TauCeti.frankWolfeStepSize k`, and
`a k ≤ b k` for all `k`, then `a k ≤ 2 * A / (k + 2)` for every `k ≥ 1`. -/
theorem seq_rate_diminishing_primal_sharp {a b : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hstep : ∀ k, a (k + 1) ≤ a k - b k * TauCeti.frankWolfeStepSize k +
      A / 2 * TauCeti.frankWolfeStepSize k ^ 2)
    (hab : ∀ k, a k ≤ b k) {k : ℕ} (hk : 1 ≤ k) :
    a k ≤ 2 * A / ((k : ℝ) + 2) := by
  have hrec : ∀ n, a (n + 1) ≤ (1 - TauCeti.frankWolfeStepSize n) * a n +
      A / 2 * TauCeti.frankWolfeStepSize n ^ 2 := fun n ↦ by
    have hbn : a n * TauCeti.frankWolfeStepSize n ≤ b n * TauCeti.frankWolfeStepSize n :=
      mul_le_mul_of_nonneg_right (hab n) (TauCeti.frankWolfeStepSize_nonneg n)
    linarith [hstep n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have h0 := hrec 0
    rw [TauCeti.frankWolfeStepSize_zero] at h0
    norm_num at h0 ⊢
    linarith
  | succ m ihm =>
    have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
    have hnext := hrec (m + 1)
    set d : ℝ := ((m + 1 : ℕ) : ℝ) + 2
    have hd_pos : 0 < d := by positivity
    have hη_eq : TauCeti.frankWolfeStepSize (m + 1) = 2 / d :=
      TauCeti.frankWolfeStepSize_def (m + 1)
    have h1mη : 0 ≤ 1 - TauCeti.frankWolfeStepSize (m + 1) :=
      sub_nonneg.2 (TauCeti.frankWolfeStepSize_le_one (m + 1))
    have hcomb : a (m + 1 + 1) ≤ 2 * A * (d - 1) / d ^ 2 := by
      have hm_step := mul_le_mul_of_nonneg_left hprev h1mη
      have halg : (1 - 2 / d) * (2 * A / d) + A / 2 * (2 / d) ^ 2 =
          2 * A * (d - 1) / d ^ 2 := by field_simp; ring
      rw [hη_eq] at hnext hm_step
      linarith
    refine hcomb.trans ?_
    have hd_next : ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 := by simp only [d]; push_cast; ring
    rw [hd_next, div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    nlinarith

/-- **Sublinear `2 * A / k` primal bound under diminishing Frank–Wolfe stepsizes.** For `0 < A`,
`a (k + 1) ≤ a k - b k * β_k + A / 2 * β_k ^ 2`, and `a k ≤ b k`, one has `a k ≤ 2 * A / k` for
every `k ≥ 1`. -/
theorem seq_rate_diminishing_primal {a b : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hstep : ∀ k, a (k + 1) ≤ a k - b k * TauCeti.frankWolfeStepSize k +
      A / 2 * TauCeti.frankWolfeStepSize k ^ 2)
    (hab : ∀ k, a k ≤ b k) {k : ℕ} (hk : 1 ≤ k) :
    a k ≤ 2 * A / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  exact (seq_rate_diminishing_primal_sharp hA hstep hab hk).trans
    (div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith))

/-- Natural integer division `k / 2` coincides with the real floor `⌊(k : ℝ) / 2⌋₊`. -/
theorem nat_div_two_eq_floor_half (k : ℕ) : (k / 2 : ℕ) = Nat.floor ((k : ℝ) / 2) := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  have hmod : k % 2 < 2 := Nat.mod_lt k two_pos
  have hdiv_r : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast hdiv
  have hmod_le : ((k % 2 : ℕ) : ℝ) ≤ 1 := by
    have : k % 2 ≤ 1 := by omega
    exact_mod_cast this
  have hmod_nn : (0 : ℝ) ≤ ((k % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- **Minimum dual-gap `8 * A / (k - 2)` bound over the second half of diminishing-stepsize
iterates.** If `0 ≤ a k`, `0 < A`, `a (k + 1) ≤ a k - b k * β_k + A / 2 * β_k ^ 2`, and
`a k ≤ b k` for all `k`, then for every `k ≥ 3`,
`min_{ℓ ∈ {⌊k / 2⌋ + 2, ..., k}} b_ℓ ≤ 8 * A / (k - 2)`. -/
theorem seq_rate_diminishing_min_dual {a b : ℕ → ℝ} {A : ℝ} (ha : ∀ k, 0 ≤ a k) (hA : 0 < A)
    (hstep : ∀ k, a (k + 1) ≤ a k - b k * TauCeti.frankWolfeStepSize k +
      A / 2 * TauCeti.frankWolfeStepSize k ^ 2)
    (hab : ∀ k, a k ≤ b k) {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega)) b ≤
      8 * A / ((k : ℝ) - 2) := by
  set m : ℕ := k / 2 + 2
  have hmk : m ≤ k := by omega
  have hne : (Finset.Icc m k).Nonempty := Finset.nonempty_Icc.2 hmk
  set M : ℝ := (Finset.Icc m k).inf' hne b
  set N : ℕ := k + 1 - m
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hM_nn : 0 ≤ M := Finset.le_inf' hne _ fun ℓ _ ↦ (ha ℓ).trans (hab ℓ)
  have hsum_lhs : (N : ℝ) * (M * (2 / ((k : ℝ) + 2))) ≤
      ∑ ℓ ∈ Finset.Icc m k, b ℓ * TauCeti.frankWolfeStepSize ℓ := by
    have h1 : ∑ _ℓ ∈ Finset.Icc m k, M * (2 / ((k : ℝ) + 2)) ≤
        ∑ ℓ ∈ Finset.Icc m k, b ℓ * TauCeti.frankWolfeStepSize ℓ := by
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓ_hi : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hℓ).2
      have hβ_ge : 2 / ((k : ℝ) + 2) ≤ TauCeti.frankWolfeStepSize ℓ := by
        rw [TauCeti.frankWolfeStepSize_def]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      exact mul_le_mul (Finset.inf'_le b hℓ) hβ_ge (by positivity)
        ((ha ℓ).trans (hab ℓ))
    rwa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
  have hsum_rhs : ∑ ℓ ∈ Finset.Icc m k, b ℓ * TauCeti.frankWolfeStepSize ℓ ≤
      2 * A * ((k : ℝ) + 3) / ((m : ℝ) + 2) ^ 2 := by
    have hstep_sum : ∑ ℓ ∈ Finset.Icc m k, b ℓ * TauCeti.frankWolfeStepSize ℓ ≤
        ∑ ℓ ∈ Finset.Icc m k,
          ((a ℓ - a (ℓ + 1)) + A / 2 * TauCeti.frankWolfeStepSize ℓ ^ 2) :=
      Finset.sum_le_sum fun ℓ _ ↦ by linarith [hstep ℓ]
    refine hstep_sum.trans ?_
    rw [Finset.sum_add_distrib]
    have htel : ∑ ℓ ∈ Finset.Icc m k, (a ℓ - a (ℓ + 1)) = a m - a (k + 1) := by
      have hneg := Finset.sum_Icc_sub (m := m) (n := k) hmk (fun ℓ ↦ -a ℓ)
      simpa [sub_eq_add_neg, add_comm] using hneg
    rw [htel]
    have ham : a m ≤ 2 * A / ((m : ℝ) + 2) :=
      seq_rate_diminishing_primal_sharp hA hstep hab (by omega : 1 ≤ m)
    have hak1 : 0 ≤ a (k + 1) := ha (k + 1)
    have hsq_sum : ∑ ℓ ∈ Finset.Icc m k, A / 2 * TauCeti.frankWolfeStepSize ℓ ^ 2 ≤
        (N : ℝ) * (2 * A / ((m : ℝ) + 2) ^ 2) := by
      have hle_each : ∑ ℓ ∈ Finset.Icc m k, A / 2 * TauCeti.frankWolfeStepSize ℓ ^ 2 ≤
          ∑ _ℓ ∈ Finset.Icc m k, A / 2 * (2 / ((m : ℝ) + 2)) ^ 2 := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓ_lo : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hℓ).1
        have hβ_le : TauCeti.frankWolfeStepSize ℓ ≤ 2 / ((m : ℝ) + 2) := by
          rw [TauCeti.frankWolfeStepSize_def]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (TauCeti.frankWolfeStepSize_nonneg ℓ) hβ_le 2) (by positivity)
      refine hle_each.trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show k + 1 - m = N from rfl, nsmul_eq_mul]
      field_simp
    have hmN : (m : ℝ) + (N : ℝ) = (k : ℝ) + 1 := by
      have : m + N = k + 1 := by omega
      exact_mod_cast this
    have halg : 2 * A / ((m : ℝ) + 2) + (N : ℝ) * (2 * A / ((m : ℝ) + 2) ^ 2) =
        2 * A * ((k : ℝ) + 3) / ((m : ℝ) + 2) ^ 2 := by
      have hnum : (m : ℝ) + 2 + (N : ℝ) = (k : ℝ) + 3 := by linarith
      field_simp
      nlinarith
    linarith
  have hM_bound : M ≤ A * ((k : ℝ) + 2) * ((k : ℝ) + 3) / ((N : ℝ) * ((m : ℝ) + 2) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hcomb := mul_le_mul_of_nonneg_right (hsum_lhs.trans hsum_rhs)
      (by positivity : 0 ≤ ((k : ℝ) + 2) * ((m : ℝ) + 2) ^ 2 / 2)
    have lhs_eq : (N : ℝ) * (M * (2 / ((k : ℝ) + 2))) *
        (((k : ℝ) + 2) * ((m : ℝ) + 2) ^ 2 / 2) =
        M * ((N : ℝ) * ((m : ℝ) + 2) ^ 2) := by field_simp
    have rhs_eq : 2 * A * ((k : ℝ) + 3) / ((m : ℝ) + 2) ^ 2 *
        (((k : ℝ) + 2) * ((m : ℝ) + 2) ^ 2 / 2) =
        A * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by field_simp
    linarith
  refine hM_bound.trans ?_
  have hk2_pos : 0 < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [div_le_div_iff₀ (by positivity) hk2_pos]
  set q : ℕ := k / 2
  have hpar : k = 2 * q ∨ k = 2 * q + 1 := by omega
  rcases hpar with hkeven | hkodd
  · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      have : 2 ≤ q := by omega
      exact_mod_cast this
    have hk_r : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hkeven
    have hm_r : (m : ℝ) = (q : ℝ) + 2 := by simp [m, q]
    have hN_r : (N : ℝ) = (q : ℝ) - 1 := by
      have hN_eq : N + 1 = q := by omega
      have hN_cast : (N : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hN_eq
      linarith
    rw [hk_r, hm_r, hN_r]
    have hpoly : ((2 * (q : ℝ) + 2) * (2 * (q : ℝ) + 3)) * (2 * (q : ℝ) - 2) ≤
        8 * (((q : ℝ) - 1) * ((q : ℝ) + 2 + 2) ^ 2) := by
      nlinarith
    nlinarith
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have hk_r : (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hkodd
    have hm_r : (m : ℝ) = (q : ℝ) + 2 := by simp [m, q]
    have hN_r : (N : ℝ) = (q : ℝ) := by
      have hN_eq : N = q := by omega
      exact_mod_cast hN_eq
    rw [hk_r, hm_r, hN_r]
    have hpoly : ((2 * (q : ℝ) + 1 + 2) * (2 * (q : ℝ) + 1 + 3)) * (2 * (q : ℝ) + 1 - 2) ≤
        8 * ((q : ℝ) * ((q : ℝ) + 2 + 2) ^ 2) := by
      nlinarith
    nlinarith

/-- **Combined diminishing-stepsize primal and minimum dual-gap bounds.** For nonnegative sequences
`a, b : ℕ → ℝ` with `0 < A`, `a (k + 1) ≤ a k - b k * β_k + A / 2 * β_k ^ 2`, and `a k ≤ b k`,
both `a k ≤ 2 * A / k` (for `k ≥ 1`) and `min_{ℓ ∈ {⌊k / 2⌋ + 2, ..., k}} b_ℓ ≤ 8 * A / (k - 2)`
(for `k ≥ 3`) hold. -/
theorem seq_rate_diminishing {a b : ℕ → ℝ} {A : ℝ} (ha : ∀ k, 0 ≤ a k) (hA : 0 < A)
    (hstep : ∀ k, a (k + 1) ≤ a k - b k * TauCeti.frankWolfeStepSize k +
      A / 2 * TauCeti.frankWolfeStepSize k ^ 2)
    (hab : ∀ k, a k ≤ b k) :
    (∀ k, 1 ≤ k → a k ≤ 2 * A / (k : ℝ)) ∧
      ∀ k (hk : 3 ≤ k),
        (Finset.Icc (k / 2 + 2) k).inf' (Finset.nonempty_Icc.2 (by omega)) b ≤
          8 * A / ((k : ℝ) - 2) :=
  ⟨fun _ hk ↦ seq_rate_diminishing_primal hA hstep hab hk,
    fun _ hk ↦ seq_rate_diminishing_min_dual ha hA hstep hab hk⟩

end DiminishingSeq

end Papers.arxiv_2507_17272

end

end
