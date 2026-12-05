module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krisanu Sarkar, "Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning
Rates", arXiv:2506.22479 (v1), https://arxiv.org/abs/2506.22479v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2506_22479/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import TauCeti.Analysis.Convex.Differentiability

/-!
# Online Regret Linearization, Weighted Gradient Sums, and Normalized Moment Bounds

Formalization in Lean with standard axioms of the online convex regret linearization, coordinate
gradient history geometry, weighted gradient sums, exponential moving average (EMA) moment
recurrences, single-step moment-ratio bounds, and cumulative normalized first-moment bounds from
Section 5 and Appendix A of Krisanu Sarkar, *"Hindsight-Guided Momentum (HGM) Optimizer: An
Approach to Adaptive Learning Rates"*, `arXiv:2506.22479v1`.

All vector-valued regret and gradient statements are formulated directly on the canonical Euclidean
space `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Online regret and convex tangent-hyperplane linearization**: `convex_tangent_hyperplane_le`,
  `onlineRegret`, `onlineRegret_def`, `onlineRegret_zero`, `onlineRegret_succ`,
  `onlineRegret_le_sum_inner_gradient`, `onlineRegret_le_sum_coord_gradient`.
- **Coordinate gradient history and weighted gradient bounds**: `coordGradHistory`,
  `coordGradHistory_def`, `coordGradHistory_apply`, `norm_sq_coordGradHistory`,
  `norm_coordGradHistory`, `exists_counterexample_lemma_weighted_abs_grad`,
  `sum_sq_div_sqrt_le_two_mul_norm`, `sum_coord_sq_div_sqrt_le_two_mul_norm`,
  `sum_inv_sqrt_succ_le_two_mul_sqrt`, `harmonic_sum_le_one_add_log`,
  `sum_abs_div_sqrt_le_sqrt_one_add_log_mul_norm`,
  `sum_coord_abs_div_sqrt_le_sqrt_one_add_log_mul_norm`, `sum_abs_div_sqrt_le_two_mul_sqrt_mul`,
  `sum_coord_abs_div_sqrt_le_two_mul_sqrt_mul`.
- **EMA moment recurrences, envelopes, and Adam rollout bridges**: `emaFirstMoment`,
  `emaSecondMoment`, `emaFirstMomentHat`, `emaSecondMomentHat`, `emaDecayingFirstMoment`,
  `emaDecayingFirstMomentHat`, `emaSecondMoment_nonneg`, `emaSecondMomentHat_nonneg`,
  `emaFirstMoment_eq_sum`, `emaSecondMoment_eq_sum`, `abs_emaDecayingFirstMoment_le_sum`,
  `abs_emaDecayingFirstMoment_le_of_bdd`, `abs_emaDecayingFirstMomentHat_le_div_one_sub`,
  `adamRollout_init_firstMoment_eq_emaFirstMoment`,
  `adamRollout_init_secondMoment_eq_emaSecondMoment`,
  `adamFirstMomentHat_rollout_init_eq_emaFirstMomentHat`,
  `adamSecondMomentHat_rollout_init_eq_emaSecondMomentHat`.
- **Single-step moment-ratio and cumulative normalized moment bounds**:
  `emaFirstMomentHat_sq_div_emaSecondMomentHat_le`,
  `emaFirstMomentHat_sq_div_emaSecondMomentHat_le_paper`,
  `exists_counterexample_lemma_normalized_firstMoment`,
  `sum_emaFirstMomentHat_sq_div_sqrt_le_sum_abs`, `sum_emaFirstMomentHat_sq_div_sqrt_le_norm`,
  `sum_emaFirstMomentHat_sq_div_sqrt_le_coordGradHistory`,
  `sum_emaFirstMomentHat_sq_div_sqrt_le_sqrt_horizon`,
  `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sum_abs`,
  `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_norm`,
  `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_coordGradHistory`,
  `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sqrt_horizon`, `sum_mul_pow_le_inv_sq`.

## Source correspondence

Anchored to `arXiv:2506.22479v1` (`main.tex`):
- Section 5 Eq. (5), Appendix A Definition A.1, Lemma A.2, and Theorem A.6 regret linearization:
  `convex_tangent_hyperplane_le`, `onlineRegret`, `onlineRegret_le_sum_inner_gradient`,
  `onlineRegret_le_sum_coord_gradient`.
- Section 5 and Appendix A coordinate gradient history `g_{1:T,i}`: `coordGradHistory`,
  `norm_sq_coordGradHistory`, `norm_coordGradHistory`.
- Appendix A Lemma A.3 (discrepancy witness and squared/linear weighted gradient bounds):
  `exists_counterexample_lemma_weighted_abs_grad`, `sum_sq_div_sqrt_le_two_mul_norm`,
  `sum_coord_sq_div_sqrt_le_two_mul_norm`, `sum_abs_div_sqrt_le_sqrt_one_add_log_mul_norm`,
  `sum_coord_abs_div_sqrt_le_sqrt_one_add_log_mul_norm`, `sum_abs_div_sqrt_le_two_mul_sqrt_mul`.
- Section 3, Section 5, and Appendix A EMA moment definitions: `emaFirstMoment`,
  `emaSecondMoment`, `emaFirstMomentHat`, `emaSecondMomentHat`, `emaDecayingFirstMoment`,
  `emaDecayingFirstMomentHat`, and bridges to `Optimization.adamRollout`.
- Appendix A Theorem A.5 single-step bias-corrected moment-ratio bound:
  `emaFirstMomentHat_sq_div_emaSecondMomentHat_le` and
  `emaFirstMomentHat_sq_div_emaSecondMomentHat_le_paper`.
- Appendix A Lemma A.4 (discrepancy witness and repaired constant/decaying normalized moment
  bounds): `exists_counterexample_lemma_normalized_firstMoment`,
  `sum_emaFirstMomentHat_sq_div_sqrt_le_norm`,
  `sum_emaFirstMomentHat_sq_div_sqrt_le_coordGradHistory`,
  `sum_emaFirstMomentHat_sq_div_sqrt_le_sqrt_horizon`,
  `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_norm`,
  `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_coordGradHistory`,
  `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sqrt_horizon`.
- Appendix A Theorem A.6 decaying-momentum schedule sum: `sum_mul_pow_le_inv_sq`.

## Formalization Notes

Statement discrepancies documented and resolved in this module (see also
`README.md#formalization-notes`):
1. **Appendix A Lemma A.3 homogeneity discrepancy**: the printed bound
   `∑_{t=1}^T |g_{t,i}| / √t ≤ 2 G_∞ ‖g_{1:T,i}‖_2` mixes a degree-`1` left-hand side with a
   degree-`2` right-hand side in `(G_∞, g)` and fails for `G_∞ < 1 / 2` already at `T = 1`
   (`exists_counterexample_lemma_weighted_abs_grad`). Both the Kingma–Ba squared-gradient bound
   `∑_{t=1}^T g_{t,i}^2 / √t ≤ 2 G_∞ ‖g_{1:T,i}‖_2` (`sum_coord_sq_div_sqrt_le_two_mul_norm`) and
   the homogeneous linear-gradient bounds with factors `√(1 + log T)` and `2 √T G_∞`
   (`sum_coord_abs_div_sqrt_le_sqrt_one_add_log_mul_norm`, `sum_abs_div_sqrt_le_two_mul_sqrt_mul`)
   are proved.
2. **Appendix A Lemma A.4 accumulation discrepancy**: the printed bound
   `∑_{t=1}^T m̂_{t,i}^2 / √(t v̂_{t,i}) ≤ 2 G_∞ / ((1 - γ) √(1 - β_2)) ‖g_{1:T,i}‖_2` inherits
   the same scaling mismatch via its final invocation of Lemma A.3 and fails on smooth convex
   linear losses (`exists_counterexample_lemma_normalized_firstMoment`). Repaired bounds are
   established for both constant and decaying first-moment schedules in data-dependent
   `√(1 + log T) ‖g_{1:T,i}‖_2` and worst-case `2 G_∞ √T` forms.
3. **Appendix A Theorem A.5 bias-correction factor**: the step-ratio derivation bounds
   `((1 - β_1) / (1 - β_1^T))^2` by `1 / (1 - β_1)^2` instead of `1`; since `(1 - β_1)^2 ≤ 1`, the
   sharper bound without `(1 - β_1)^2` in the denominator holds
   (`emaFirstMomentHat_sq_div_emaSecondMomentHat_le`) and directly implies the printed expression
   (`emaFirstMomentHat_sq_div_emaSecondMomentHat_le_paper`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22479

open Optimization

/-! ### Online regret and convex tangent-hyperplane linearization -/

/-- Cumulative online regret over `T` rounds against a fixed comparator `θStar` in
`EuclideanSpace ℝ (Fin d)`: `∑ t ∈ Finset.range T, (f t (θ t) - f t θStar)`. -/
noncomputable def onlineRegret {d : ℕ} (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (θ t) - f t θStar)

/-- Definitional unfolding of `onlineRegret`. -/
theorem onlineRegret_def {d : ℕ} (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) :
    onlineRegret T f θ θStar = ∑ t ∈ Finset.range T, (f t (θ t) - f t θStar) := rfl

@[simp, grind =]
theorem onlineRegret_zero {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) :
    onlineRegret 0 f θ θStar = 0 := by
  simp [onlineRegret]

@[simp, grind =]
theorem onlineRegret_succ {d : ℕ} (T : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) :
    onlineRegret (T + 1) f θ θStar = onlineRegret T f θ θStar + (f T (θ T) - f T θStar) :=
  Finset.sum_range_succ _ T

/-- Appendix A, Lemma A.2 (Tangent Hyperplane Lower Bound): if `f : EuclideanSpace ℝ (Fin d) → ℝ`
is convex on `Set.univ` and differentiable at `x`, then
`f x + inner ℝ (gradient f x) (y - x) ≤ f y` for all `y`. -/
theorem convex_tangent_hyperplane_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : DifferentiableAt ℝ f x) (y : EuclideanSpace ℝ (Fin d)) :
    f x + inner ℝ (gradient f x) (y - x) ≤ f y := by
  linarith [hf_conv.inner_gradient_sub_le hf_diff y]

/-- First-order convex linearization bound on cumulative online regret: if every stage loss `f t`
(`t < T`) is convex on `Set.univ` and differentiable at `θ t`, then `onlineRegret T f θ θStar` is
at most `∑ t ∈ Finset.range T, inner ℝ (gradient (f t) (θ t)) (θ t - θStar)`. -/
theorem onlineRegret_le_sum_inner_gradient {d : ℕ} (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d))
    (hf_conv : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t) (θ t)) :
    onlineRegret T f θ θStar ≤
      ∑ t ∈ Finset.range T, inner ℝ (gradient (f t) (θ t)) (θ t - θStar) := by
  rw [onlineRegret_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht_lt : t < T := Finset.mem_range.mp ht
  have hconv := (hf_conv t ht_lt).inner_gradient_sub_le (hf_diff t ht_lt) θStar
  have hneg : θStar - θ t = -(θ t - θStar) := by abel
  rw [hneg, inner_neg_right] at hconv
  linarith

/-- Coordinatewise decomposition of the convex tangent-hyperplane online regret bound on
`EuclideanSpace ℝ (Fin d)`. -/
theorem onlineRegret_le_sum_coord_gradient {d : ℕ} (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d))
    (hf_conv : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hf_diff : ∀ t < T, DifferentiableAt ℝ (f t) (θ t)) :
    onlineRegret T f θ θStar ≤
      ∑ i : Fin d, ∑ t ∈ Finset.range T, gradient (f t) (θ t) i * (θ t i - θStar i) := by
  refine (onlineRegret_le_sum_inner_gradient T f θ θStar hf_conv hf_diff).trans ?_
  have hrewrite :
      ∑ t ∈ Finset.range T, inner ℝ (gradient (f t) (θ t)) (θ t - θStar) =
        ∑ t ∈ Finset.range T, ∑ i : Fin d, gradient (f t) (θ t) i * (θ t i - θStar i) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hrewrite, Finset.sum_comm]

/-! ### Coordinate gradient history and weighted gradient sums -/

/-- Coordinate gradient history vector `[g 0 i, g 1 i, ..., g (T - 1) i]` in
`EuclideanSpace ℝ (Fin T)` for coordinate `i : Fin d` over horizon `T`. -/
noncomputable def coordGradHistory {d : ℕ} (T : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (i : Fin d) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun t : Fin T ↦ g t.1 i)

/-- Definitional unfolding of `coordGradHistory`. -/
theorem coordGradHistory_def {d : ℕ} (T : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordGradHistory T g i = WithLp.toLp 2 (fun t : Fin T ↦ g t.1 i) := rfl

@[simp, grind =]
theorem coordGradHistory_apply {d : ℕ} (T : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (t : Fin T) :
    coordGradHistory T g i t = g t.1 i := rfl

/-- Squared Euclidean norm of `coordGradHistory T g i` as the cumulative sum of squared
coordinate gradients over `Finset.range T`. -/
theorem norm_sq_coordGradHistory {d : ℕ} (T : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ‖coordGradHistory T g i‖ ^ 2 = ∑ t ∈ Finset.range T, (g t i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [coordGradHistory_apply]
  exact Fin.sum_univ_eq_sum_range (fun t ↦ (g t i) ^ 2) T

/-- Euclidean norm of `coordGradHistory T g i` as `√(∑ t ∈ Finset.range T, (g t i) ^ 2)`. -/
theorem norm_coordGradHistory {d : ℕ} (T : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ‖coordGradHistory T g i‖ = Real.sqrt (∑ t ∈ Finset.range T, (g t i) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_coordGradHistory]

private noncomputable def constLinearFin1 (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) x

private lemma constLinearFin1_props {r : ℝ} (hr : 0 ≤ r) :
    ConvexOn ℝ Set.univ (constLinearFin1 r) ∧ Differentiable ℝ (constLinearFin1 r) ∧
      (∀ x, ‖gradient (constLinearFin1 r) x‖ ≤ r ∧ ‖(gradient (constLinearFin1 r) x).ofLp‖ ≤ r) ∧
      (∀ x, gradient (constLinearFin1 r) x 0 = r) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) c
  have hφ_eq : constLinearFin1 r = ⇑L := by
    ext x
    simp [constLinearFin1, L, c]
  have hgrad : ∀ x, gradient (constLinearFin1 r) x = c := fun x ↦ by
    have hfderiv : HasFDerivAt (constLinearFin1 r) L x := hφ_eq ▸ L.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient
  have hnorm_c : ‖c‖ = r := by
    have hsq : ‖c‖ ^ 2 = r ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, c]
    rw [← Real.sqrt_sq (norm_nonneg c), hsq, Real.sqrt_sq hr]
  have hnorm_inf : ‖c.ofLp‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr).mpr fun _ ↦ by simp [c, abs_of_nonneg hr]
  refine ⟨hφ_eq ▸ L.toLinearMap.convexOn convex_univ, hφ_eq ▸ L.differentiable, fun x ↦ ?_,
    fun x ↦ by simp [hgrad x, c]⟩
  rw [hgrad x, hnorm_c]
  exact ⟨le_rfl, hnorm_inf⟩

/-- Counterexample showing that the unhomogenized linear-gradient inequality
`∑ t ∈ Finset.range T, |g t 0| / √(t + 1) ≤ 2 * GInf * ‖coordGradHistory T g 0‖` fails on smooth
convex functions with bounded Euclidean and supremum gradient norms: for `T = 1`,
`G = GInf = 1 / 4`, and `f _ x = (1 / 4) * x 0`, the sum equals `1 / 4` whereas
`2 * GInf * ‖g_{1:1,0}‖ = 1 / 8`. -/
theorem exists_counterexample_lemma_weighted_abs_grad :
    ∃ (T : ℕ) (G GInf : ℝ) (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : ℕ → EuclideanSpace ℝ (Fin 1)),
      1 ≤ T ∧ 0 < G ∧ 0 < GInf ∧
      (∀ t, ConvexOn ℝ Set.univ (f t) ∧ Differentiable ℝ (f t) ∧
        (∀ x, ‖gradient (f t) x‖ ≤ G ∧ ‖(gradient (f t) x).ofLp‖ ≤ GInf)) ∧
      2 * GInf * ‖coordGradHistory T (fun t ↦ gradient (f t) (θ t)) 0‖ <
        ∑ t ∈ Finset.range T, |gradient (f t) (θ t) 0| / Real.sqrt ((t : ℝ) + 1) := by
  obtain ⟨hconv, hdiff, hbdd, hval⟩ := constLinearFin1_props (r := (1 / 4 : ℝ)) (by norm_num)
  refine ⟨1, 1 / 4, 1 / 4, fun _ ↦ constLinearFin1 (1 / 4), fun _ ↦ 0,
    le_rfl, by norm_num, by norm_num, fun _ ↦ ⟨hconv, hdiff, hbdd⟩, ?_⟩
  rw [norm_coordGradHistory]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Real.sqrt_one,
    div_one]
  rw [hval 0]
  have hsqrt : Real.sqrt ((1 / 4 : ℝ) ^ 2) = 1 / 4 := Real.sqrt_sq (by norm_num)
  rw [hsqrt]
  norm_num

/-- Cumulative weighted squared-gradient bound: if `0 ≤ GInf` and `|g t| ≤ GInf` for all `t < T`,
then `∑ t ∈ Finset.range T, (g t) ^ 2 / √(t + 1) ≤
2 * GInf * √(∑ t ∈ Finset.range T, (g t) ^ 2)`. -/
theorem sum_sq_div_sqrt_le_two_mul_norm (T : ℕ) {GInf : ℝ} (hG : 0 ≤ GInf) (g : ℕ → ℝ)
    (hbdd : ∀ t < T, |g t| ≤ GInf) :
    ∑ t ∈ Finset.range T, (g t) ^ 2 / Real.sqrt ((t : ℝ) + 1) ≤
      2 * GInf * Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hih := ih fun t ht ↦ hbdd t (Nat.lt_succ_of_lt ht)
    set S : ℝ := ∑ t ∈ Finset.range n, (g t) ^ 2
    set x : ℝ := (g n) ^ 2
    set r : ℝ := Real.sqrt ((n : ℝ) + 1)
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ sq_nonneg (g t)
    have hx_nonneg : 0 ≤ x := sq_nonneg (g n)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hx_le : x ≤ GInf ^ 2 := by
      have hgn := hbdd n (Nat.lt_succ_self n)
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hG])
    have hS_le : S ≤ (n : ℝ) * GInf ^ 2 := by
      calc S ≤ ∑ _t ∈ Finset.range n, GInf ^ 2 := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hgt := hbdd t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg hG])
        _ = (n : ℝ) * GInf ^ 2 := by simp
    have hstep_mul : 2 * GInf * r * Real.sqrt S + x ≤ 2 * GInf * r * Real.sqrt (S + x) := by
      have hS_sq : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS_nonneg
      have hSx_sq : (Real.sqrt (S + x)) ^ 2 = S + x := Real.sq_sqrt (add_nonneg hS_nonneg hx_nonneg)
      have hmid_sq :
          (4 * GInf * r * Real.sqrt S) ^ 2 ≤ (GInf ^ 2 * (4 * (n : ℝ) + 3)) ^ 2 := by
        calc (4 * GInf * r * Real.sqrt S) ^ 2
            = 16 * GInf ^ 2 * r ^ 2 * (Real.sqrt S) ^ 2 := by ring
          _ = 16 * GInf ^ 2 * ((n : ℝ) + 1) * S := by rw [hr_sq, hS_sq]
          _ ≤ 16 * GInf ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) * GInf ^ 2) := by
              have : 0 ≤ 16 * GInf ^ 2 * ((n : ℝ) + 1) := by positivity
              exact mul_le_mul_of_nonneg_left hS_le this
          _ ≤ (GInf ^ 2 * (4 * (n : ℝ) + 3)) ^ 2 := by
              have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith [sq_nonneg (GInf ^ 2)]
      have hmid : 4 * GInf * r * Real.sqrt S ≤ GInf ^ 2 * (4 * (n : ℝ) + 3) := by
        have h1 : 0 ≤ 4 * GInf * r * Real.sqrt S := by positivity
        have h2 : 0 ≤ GInf ^ 2 * (4 * (n : ℝ) + 3) := by positivity
        exact (sq_le_sq₀ h1 h2).mp hmid_sq
      have hlin : 4 * GInf * r * Real.sqrt S + x ≤ 4 * GInf ^ 2 * r ^ 2 := by
        rw [hr_sq]
        linarith
      have hmul_x : (4 * GInf * r * Real.sqrt S + x) * x ≤ 4 * GInf ^ 2 * r ^ 2 * x :=
        mul_le_mul_of_nonneg_right hlin hx_nonneg
      have hsq_le :
          (2 * GInf * r * Real.sqrt S + x) ^ 2 ≤ (2 * GInf * r * Real.sqrt (S + x)) ^ 2 := by
        have hlhs :
            (2 * GInf * r * Real.sqrt S + x) ^ 2 =
              4 * GInf ^ 2 * r ^ 2 * S + (4 * GInf * r * Real.sqrt S + x) * x := by
          nlinarith [hS_sq]
        have hrhs :
            (2 * GInf * r * Real.sqrt (S + x)) ^ 2 =
              4 * GInf ^ 2 * r ^ 2 * S + 4 * GInf ^ 2 * r ^ 2 * x := by
          nlinarith [hSx_sq]
        linarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
    have hstep : 2 * GInf * Real.sqrt S + x / r ≤ 2 * GInf * Real.sqrt (S + x) := by
      have hdiv : (2 * GInf * r * Real.sqrt S + x) / r ≤ 2 * GInf * Real.sqrt (S + x) := by
        rw [div_le_iff₀ hr_pos]
        linarith
      have hsplit : (2 * GInf * r * Real.sqrt S + x) / r = 2 * GInf * Real.sqrt S + x / r := by
        field_simp [hr_pos.ne']
      rwa [hsplit] at hdiv
    linarith

/-- Coordinate-history form of `sum_sq_div_sqrt_le_two_mul_norm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem sum_coord_sq_div_sqrt_le_two_mul_norm {d : ℕ} (T : ℕ) {GInf : ℝ} (hG : 0 ≤ GInf)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) (hbdd : ∀ t < T, |g t i| ≤ GInf) :
    ∑ t ∈ Finset.range T, (g t i) ^ 2 / Real.sqrt ((t : ℝ) + 1) ≤
      2 * GInf * ‖coordGradHistory T g i‖ := by
  rw [norm_coordGradHistory]
  exact sum_sq_div_sqrt_le_two_mul_norm T hG (fun t ↦ g t i) hbdd

/-- Upper bound `∑ t ∈ Finset.range T, 1 / √(t + 1) ≤ 2 * √T` for all `T : ℕ`. -/
theorem sum_inv_sqrt_succ_le_two_mul_sqrt (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt T := by
  have h := sum_sq_div_sqrt_le_two_mul_norm T zero_le_one (fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ by norm_num)
  simpa using h

/-- Harmonic sum logarithmic bound: for `1 ≤ T`,
`∑ t ∈ Finset.range T, 1 / (t + 1) ≤ 1 + Real.log T`. -/
theorem harmonic_sum_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Finset.sum_range_succ']
  have hshift :
      ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) =
        ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hshift]
  have hlog := sum_range_inv_add_two_le_log m
  have h0 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [h0, hcast]
  linarith

/-- Homogeneous Cauchy–Schwarz bound on `∑ t ∈ Finset.range T, |g t| / √(t + 1)` with factor
`√(1 + Real.log T)` for `1 ≤ T`. -/
theorem sum_abs_div_sqrt_le_sqrt_one_add_log_mul_norm {T : ℕ} (hT : 1 ≤ T) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range T, |g t| / Real.sqrt ((t : ℝ) + 1) ≤
      Real.sqrt (1 + Real.log T) * Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2) := by
  have hrew :
      ∑ t ∈ Finset.range T, |g t| / Real.sqrt ((t : ℝ) + 1) =
        ∑ t ∈ Finset.range T, (1 / Real.sqrt ((t : ℝ) + 1)) * |g t| := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hrew]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range T)
    (fun t : ℕ ↦ 1 / Real.sqrt ((t : ℝ) + 1)) (fun t : ℕ ↦ |g t|)
  have hsq1 :
      ∑ t ∈ Finset.range T, (1 / Real.sqrt ((t : ℝ) + 1)) ^ 2 =
        ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hsq2 : ∑ t ∈ Finset.range T, |g t| ^ 2 = ∑ t ∈ Finset.range T, (g t) ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ sq_abs (g t)
  rw [hsq1, hsq2] at hcs
  refine hcs.trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (harmonic_sum_le_one_add_log hT))
    (Real.sqrt_nonneg _)

/-- Coordinate-history form of `sum_abs_div_sqrt_le_sqrt_one_add_log_mul_norm` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem sum_coord_abs_div_sqrt_le_sqrt_one_add_log_mul_norm {d T : ℕ} (hT : 1 ≤ T)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∑ t ∈ Finset.range T, |g t i| / Real.sqrt ((t : ℝ) + 1) ≤
      Real.sqrt (1 + Real.log T) * ‖coordGradHistory T g i‖ := by
  rw [norm_coordGradHistory]
  exact sum_abs_div_sqrt_le_sqrt_one_add_log_mul_norm hT (fun t ↦ g t i)

/-- Worst-case `O(√T)` bound on `∑ t ∈ Finset.range T, |g t| / √(t + 1)` under `|g t| ≤ GInf`. -/
theorem sum_abs_div_sqrt_le_two_mul_sqrt_mul (T : ℕ) {GInf : ℝ} (hG : 0 ≤ GInf) (g : ℕ → ℝ)
    (hbdd : ∀ t < T, |g t| ≤ GInf) :
    ∑ t ∈ Finset.range T, |g t| / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt T * GInf := by
  calc ∑ t ∈ Finset.range T, |g t| / Real.sqrt ((t : ℝ) + 1)
      ≤ ∑ t ∈ Finset.range T, GInf * ((1 : ℝ) / Real.sqrt ((t : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hgt := hbdd t (Finset.mem_range.mp ht)
        have hinv : 0 ≤ (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) := by positivity
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hgt hinv
    _ = GInf * ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) := by
        rw [← Finset.mul_sum]
    _ ≤ GInf * (2 * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le_two_mul_sqrt T) hG
    _ = 2 * Real.sqrt T * GInf := by ring

/-- Coordinatewise `O(√T)` bound on `∑ t ∈ Finset.range T, |g t i| / √(t + 1)` under
`|g t i| ≤ GInf`. -/
theorem sum_coord_abs_div_sqrt_le_two_mul_sqrt_mul {d : ℕ} (T : ℕ) {GInf : ℝ} (hG : 0 ≤ GInf)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) (hbdd : ∀ t < T, |g t i| ≤ GInf) :
    ∑ t ∈ Finset.range T, |g t i| / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt T * GInf :=
  sum_abs_div_sqrt_le_two_mul_sqrt_mul T hG (fun t ↦ g t i) hbdd

/-! ### Scalar EMA moment recurrences, closed forms, envelopes, and Adam rollout bridges -/

/-- Scalar exponential moving average (EMA) first moment `m_t` initialized at `0`, updated by
`m_{t+1} = β1 * m_t + (1 - β1) * g t` where `g t` is the `0`-indexed gradient at step `t + 1`. -/
def emaFirstMoment (β1 : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β1 * emaFirstMoment β1 g t + (1 - β1) * g t

@[simp, grind =]
theorem emaFirstMoment_zero (β1 : ℝ) (g : ℕ → ℝ) : emaFirstMoment β1 g 0 = 0 := rfl

@[simp, grind =]
theorem emaFirstMoment_succ (β1 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaFirstMoment β1 g (t + 1) = β1 * emaFirstMoment β1 g t + (1 - β1) * g t := rfl

/-- Scalar exponential moving average (EMA) second moment `v_t` initialized at `0`, updated by
`v_{t+1} = β2 * v_t + (1 - β2) * (g t) ^ 2`. -/
def emaSecondMoment (β2 : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β2 * emaSecondMoment β2 g t + (1 - β2) * (g t) ^ 2

@[simp, grind =]
theorem emaSecondMoment_zero (β2 : ℝ) (g : ℕ → ℝ) : emaSecondMoment β2 g 0 = 0 := rfl

@[simp, grind =]
theorem emaSecondMoment_succ (β2 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaSecondMoment β2 g (t + 1) = β2 * emaSecondMoment β2 g t + (1 - β2) * (g t) ^ 2 := rfl

/-- Bias-corrected scalar first moment `m̂_t = m_t / (1 - β1 ^ t)`. Meaningful for `1 ≤ t` and
`β1 ∈ [0, 1)`; at `t = 0`, totalized real division returns `0`. -/
noncomputable def emaFirstMomentHat (β1 : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  emaFirstMoment β1 g t / (1 - β1 ^ t)

/-- Definitional unfolding of `emaFirstMomentHat`. -/
theorem emaFirstMomentHat_def (β1 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaFirstMomentHat β1 g t = emaFirstMoment β1 g t / (1 - β1 ^ t) := rfl

@[simp, grind =]
theorem emaFirstMomentHat_zero (β1 : ℝ) (g : ℕ → ℝ) : emaFirstMomentHat β1 g 0 = 0 := by
  simp [emaFirstMomentHat]

/-- Bias-corrected scalar second moment `v̂_t = v_t / (1 - β2 ^ t)`. Meaningful for `1 ≤ t` and
`β2 ∈ [0, 1)`; at `t = 0`, totalized real division returns `0`. -/
noncomputable def emaSecondMomentHat (β2 : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  emaSecondMoment β2 g t / (1 - β2 ^ t)

/-- Definitional unfolding of `emaSecondMomentHat`. -/
theorem emaSecondMomentHat_def (β2 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaSecondMomentHat β2 g t = emaSecondMoment β2 g t / (1 - β2 ^ t) := rfl

@[simp, grind =]
theorem emaSecondMomentHat_zero (β2 : ℝ) (g : ℕ → ℝ) : emaSecondMomentHat β2 g 0 = 0 := by
  simp [emaSecondMomentHat]

/-- Scalar first moment with exponentially decaying momentum coefficient `β_{1,t+1} = β1 * lam ^ t`:
initialized at `0` and updated by `m_{t+1} = (β1 * lam ^ t) * m_t + (1 - β1 * lam ^ t) * g t`. -/
def emaDecayingFirstMoment (β1 lam : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (β1 * lam ^ t) * emaDecayingFirstMoment β1 lam g t + (1 - β1 * lam ^ t) * g t

@[simp, grind =]
theorem emaDecayingFirstMoment_zero (β1 lam : ℝ) (g : ℕ → ℝ) :
    emaDecayingFirstMoment β1 lam g 0 = 0 := rfl

@[simp, grind =]
theorem emaDecayingFirstMoment_succ (β1 lam : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaDecayingFirstMoment β1 lam g (t + 1) =
      (β1 * lam ^ t) * emaDecayingFirstMoment β1 lam g t + (1 - β1 * lam ^ t) * g t := rfl

@[simp, grind =]
theorem emaDecayingFirstMoment_one (β1 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaDecayingFirstMoment β1 1 g t = emaFirstMoment β1 g t := by
  induction t with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Bias-corrected decaying first moment `m_t / (1 - β1 ^ t)` with geometric decay `lam`. -/
noncomputable def emaDecayingFirstMomentHat (β1 lam : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  emaDecayingFirstMoment β1 lam g t / (1 - β1 ^ t)

/-- Definitional unfolding of `emaDecayingFirstMomentHat`. -/
theorem emaDecayingFirstMomentHat_def (β1 lam : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaDecayingFirstMomentHat β1 lam g t = emaDecayingFirstMoment β1 lam g t / (1 - β1 ^ t) := rfl

@[simp, grind =]
theorem emaDecayingFirstMomentHat_zero (β1 lam : ℝ) (g : ℕ → ℝ) :
    emaDecayingFirstMomentHat β1 lam g 0 = 0 := by
  simp [emaDecayingFirstMomentHat]

@[simp, grind =]
theorem emaDecayingFirstMomentHat_one (β1 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaDecayingFirstMomentHat β1 1 g t = emaFirstMomentHat β1 g t := by
  simp [emaDecayingFirstMomentHat, emaFirstMomentHat]

/-- Nonnegativity of the EMA second moment `emaSecondMoment β2 g t` when `β2 ∈ [0, 1]`. -/
theorem emaSecondMoment_nonneg {β2 : ℝ} (hβ2_0 : 0 ≤ β2) (hβ2_1 : β2 ≤ 1) (g : ℕ → ℝ) (t : ℕ) :
    0 ≤ emaSecondMoment β2 g t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [emaSecondMoment_succ]
    exact add_nonneg (mul_nonneg hβ2_0 ih) (mul_nonneg (sub_nonneg.mpr hβ2_1) (sq_nonneg _))

/-- Nonnegativity of the bias-corrected EMA second moment `emaSecondMomentHat β2 g t` when
`β2 ∈ [0, 1)`. -/
theorem emaSecondMomentHat_nonneg {β2 : ℝ} (hβ2_0 : 0 ≤ β2) (hβ2_1 : β2 < 1) (g : ℕ → ℝ)
    (t : ℕ) :
    0 ≤ emaSecondMomentHat β2 g t := by
  cases t with
  | zero => simp
  | succ n =>
    rw [emaSecondMomentHat_def]
    have hden : 0 < 1 - β2 ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero n))
    exact div_nonneg (emaSecondMoment_nonneg hβ2_0 hβ2_1.le g (n + 1)) hden.le

/-- Closed-form geometric sum expansion of `emaFirstMoment`:
`emaFirstMoment β1 g t = (1 - β1) * ∑ k ∈ Finset.range t, β1 ^ (t - 1 - k) * g k`. -/
theorem emaFirstMoment_eq_sum (β1 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaFirstMoment β1 g t = (1 - β1) * ∑ k ∈ Finset.range t, β1 ^ (t - 1 - k) * g k := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [emaFirstMoment_succ, ih]
    simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hpow :
        ∑ k ∈ Finset.range n, β1 ^ (n - k) * g k =
          β1 * ∑ k ∈ Finset.range n, β1 ^ (n - 1 - k) * g k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - k = (n - 1 - k) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [hpow]
    ring

/-- Closed-form geometric sum expansion of `emaSecondMoment`:
`emaSecondMoment β2 g t = (1 - β2) * ∑ k ∈ Finset.range t, β2 ^ (t - 1 - k) * (g k) ^ 2`. -/
theorem emaSecondMoment_eq_sum (β2 : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    emaSecondMoment β2 g t = (1 - β2) * ∑ k ∈ Finset.range t, β2 ^ (t - 1 - k) * (g k) ^ 2 := by
  have heq : emaSecondMoment β2 g t = emaFirstMoment β2 (fun k ↦ (g k) ^ 2) t := by
    induction t with
    | zero => rfl
    | succ n ih => simp [ih]
  rw [heq, emaFirstMoment_eq_sum]

/-- Geometric envelope for `emaDecayingFirstMoment` when `β1 ∈ [0, 1)` and `lam ∈ [0, 1]`:
`|emaDecayingFirstMoment β1 lam g t| ≤ ∑ k ∈ Finset.range t, β1 ^ (t - 1 - k) * |g k|`. -/
theorem abs_emaDecayingFirstMoment_le_sum {β1 lam : ℝ} (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1)
    (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1) (g : ℕ → ℝ) (t : ℕ) :
    |emaDecayingFirstMoment β1 lam g t| ≤ ∑ k ∈ Finset.range t, β1 ^ (t - 1 - k) * |g k| := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [emaDecayingFirstMoment_succ]
    have hlam_pow_0 : 0 ≤ lam ^ n := pow_nonneg hlam_0 n
    have hlam_pow_1 : lam ^ n ≤ 1 := pow_le_one₀ hlam_0 hlam_1
    have hw_0 : 0 ≤ β1 * lam ^ n := mul_nonneg hβ1_0 hlam_pow_0
    have hw_le : β1 * lam ^ n ≤ β1 := by nlinarith
    have h1w_0 : 0 ≤ 1 - β1 * lam ^ n := by linarith
    have h1w_le : 1 - β1 * lam ^ n ≤ 1 := by linarith
    have hpow :
        ∑ k ∈ Finset.range (n + 1), β1 ^ ((n + 1) - 1 - k) * |g k| =
          β1 * (∑ k ∈ Finset.range n, β1 ^ (n - 1 - k) * |g k|) + |g n| := by
      simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - k = (n - 1 - k) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [hpow]
    calc |(β1 * lam ^ n) * emaDecayingFirstMoment β1 lam g n + (1 - β1 * lam ^ n) * g n|
        ≤ |(β1 * lam ^ n) * emaDecayingFirstMoment β1 lam g n| + |(1 - β1 * lam ^ n) * g n| :=
          abs_add_le _ _
      _ = (β1 * lam ^ n) * |emaDecayingFirstMoment β1 lam g n| + (1 - β1 * lam ^ n) * |g n| := by
          rw [abs_mul (β1 * lam ^ n), abs_mul (1 - β1 * lam ^ n),
            abs_of_nonneg hw_0, abs_of_nonneg h1w_0]
      _ ≤ β1 * (∑ k ∈ Finset.range n, β1 ^ (n - 1 - k) * |g k|) + 1 * |g n| := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right h1w_le (abs_nonneg _))
          exact mul_le_mul hw_le ih (abs_nonneg _) hβ1_0
      _ = β1 * (∑ k ∈ Finset.range n, β1 ^ (n - 1 - k) * |g k|) + |g n| := by ring

/-- Convex-combination infinity-norm envelope for `emaDecayingFirstMoment`: if `β1 ∈ [0, 1)`,
`lam ∈ [0, 1]`, `0 ≤ GInf`, and `|g k| ≤ GInf` for all `k < t`, then
`|emaDecayingFirstMoment β1 lam g t| ≤ GInf`. -/
theorem abs_emaDecayingFirstMoment_le_of_bdd {β1 lam GInf : ℝ} (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1)
    (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1) (hG : 0 ≤ GInf) (g : ℕ → ℝ) (t : ℕ)
    (hbdd : ∀ k < t, |g k| ≤ GInf) :
    |emaDecayingFirstMoment β1 lam g t| ≤ GInf := by
  induction t with
  | zero => simpa using hG
  | succ n ih =>
    rw [emaDecayingFirstMoment_succ]
    have hih := ih fun k hk ↦ hbdd k (Nat.lt_succ_of_lt hk)
    have hgn := hbdd n (Nat.lt_succ_self n)
    have hw_0 : 0 ≤ β1 * lam ^ n := mul_nonneg hβ1_0 (pow_nonneg hlam_0 n)
    have hw_le : β1 * lam ^ n ≤ β1 := by nlinarith [pow_le_one₀ (n := n) hlam_0 hlam_1]
    have h1w_0 : 0 ≤ 1 - β1 * lam ^ n := by linarith
    calc |(β1 * lam ^ n) * emaDecayingFirstMoment β1 lam g n + (1 - β1 * lam ^ n) * g n|
        ≤ |(β1 * lam ^ n) * emaDecayingFirstMoment β1 lam g n| + |(1 - β1 * lam ^ n) * g n| :=
          abs_add_le _ _
      _ = (β1 * lam ^ n) * |emaDecayingFirstMoment β1 lam g n| + (1 - β1 * lam ^ n) * |g n| := by
          rw [abs_mul (β1 * lam ^ n), abs_mul (1 - β1 * lam ^ n),
            abs_of_nonneg hw_0, abs_of_nonneg h1w_0]
      _ ≤ (β1 * lam ^ n) * GInf + (1 - β1 * lam ^ n) * GInf := by
          exact add_le_add (mul_le_mul_of_nonneg_left hih hw_0)
            (mul_le_mul_of_nonneg_left hgn h1w_0)
      _ = GInf := by ring

/-- Uniform bound on `emaDecayingFirstMomentHat` for bounded gradients: when `1 ≤ t`,
`|emaDecayingFirstMomentHat β1 lam g t| ≤ GInf / (1 - β1)`. -/
theorem abs_emaDecayingFirstMomentHat_le_div_one_sub {β1 lam GInf : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1)
    (hG : 0 ≤ GInf) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (hbdd : ∀ k < t, |g k| ≤ GInf) :
    |emaDecayingFirstMomentHat β1 lam g t| ≤ GInf / (1 - β1) := by
  have h1β : 0 < 1 - β1 := sub_pos.mpr hβ1_1
  have hpow : β1 ^ t ≤ β1 := by
    simpa [pow_one] using pow_le_pow_of_le_one hβ1_0 hβ1_1.le ht
  have hden_ge : 1 - β1 ≤ 1 - β1 ^ t := by linarith
  have hden_pos : 0 < 1 - β1 ^ t := lt_of_lt_of_le h1β hden_ge
  rw [emaDecayingFirstMomentHat_def, abs_div, abs_of_pos hden_pos]
  calc |emaDecayingFirstMoment β1 lam g t| / (1 - β1 ^ t)
      ≤ GInf / (1 - β1 ^ t) :=
        div_le_div_of_nonneg_right
          (abs_emaDecayingFirstMoment_le_of_bdd hβ1_0 hβ1_1 hlam_0 hlam_1 hG g t hbdd)
          hden_pos.le
    _ ≤ GInf / (1 - β1) := div_le_div_of_nonneg_left hG h1β hden_ge

/-- Coordinatewise bridge identifying the `firstMoment` field of `Optimization.adamRollout` from
`AdamState.init θ₀` with `emaFirstMoment`. -/
theorem adamRollout_init_firstMoment_eq_emaFirstMoment {ι : Type*} (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ) (i : ι) (t : ℕ) :
    (adamRollout cfg grad t (AdamState.init θ₀)).firstMoment i =
      emaFirstMoment cfg.beta1
        (fun k ↦ grad k (adamRollout cfg grad k (AdamState.init θ₀)).params i) t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [adamRollout_succ, adamStep_firstMoment, adamRollout_step, AdamState.init_step,
      Nat.zero_add, ih, emaFirstMoment_succ]

/-- Coordinatewise bridge identifying the `secondMoment` field of `Optimization.adamRollout` from
`AdamState.init θ₀` with `emaSecondMoment`. -/
theorem adamRollout_init_secondMoment_eq_emaSecondMoment {ι : Type*} (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ) (i : ι) (t : ℕ) :
    (adamRollout cfg grad t (AdamState.init θ₀)).secondMoment i =
      emaSecondMoment cfg.beta2
        (fun k ↦ grad k (adamRollout cfg grad k (AdamState.init θ₀)).params i) t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [adamRollout_succ, adamStep_secondMoment, adamRollout_step, AdamState.init_step,
      Nat.zero_add, ih, emaSecondMoment_succ]

/-- Coordinatewise bridge identifying `adamFirstMomentHat` along `adamRollout` from
`AdamState.init θ₀` with `emaFirstMomentHat`. -/
theorem adamFirstMomentHat_rollout_init_eq_emaFirstMomentHat {ι : Type*} (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ) (i : ι) (t : ℕ) :
    adamFirstMomentHat cfg (adamRollout cfg grad t (AdamState.init θ₀)) i =
      emaFirstMomentHat cfg.beta1
        (fun k ↦ grad k (adamRollout cfg grad k (AdamState.init θ₀)).params i) t := by
  rw [adamFirstMomentHat_def, adamRollout_step, AdamState.init_step, Nat.zero_add,
    adamRollout_init_firstMoment_eq_emaFirstMoment, emaFirstMomentHat_def]

/-- Coordinatewise bridge identifying `adamSecondMomentHat` along `adamRollout` from
`AdamState.init θ₀` with `emaSecondMomentHat`. -/
theorem adamSecondMomentHat_rollout_init_eq_emaSecondMomentHat {ι : Type*} (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ) (i : ι) (t : ℕ) :
    adamSecondMomentHat cfg (adamRollout cfg grad t (AdamState.init θ₀)) i =
      emaSecondMomentHat cfg.beta2
        (fun k ↦ grad k (adamRollout cfg grad k (AdamState.init θ₀)).params i) t := by
  rw [adamSecondMomentHat_def, adamRollout_step, AdamState.init_step, Nat.zero_add,
    adamRollout_init_secondMoment_eq_emaSecondMoment, emaSecondMomentHat_def]

/-! ### Single-step moment-ratio inequality and cumulative normalized first-moment bounds -/

private lemma geom_sum_mul_one_sub (ρ : ℝ) (t : ℕ) :
    (1 - ρ) * ∑ j ∈ Finset.range t, ρ ^ j = 1 - ρ ^ t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma geom_sum_reflect_eq (ρ : ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) = ∑ j ∈ Finset.range t, ρ ^ j := by
  simpa using Finset.sum_range_reflect (fun j ↦ ρ ^ j) t

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, ρ ^ j ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [le_div_iff₀' h1ρ, geom_sum_mul_one_sub]
  linarith [pow_nonneg hρ0 t]

/-- Sharp single-step bias-corrected moment-ratio inequality: for `0 ≤ β1 < 1`, `0 < β2 < 1`,
`β1 ^ 2 / β2 < 1`, and `1 ≤ t`,
`(emaFirstMomentHat β1 g t) ^ 2 / emaSecondMomentHat β2 g t ≤ (t : ℝ) / (1 - β1 ^ 2 / β2)`. -/
theorem emaFirstMomentHat_sq_div_emaSecondMomentHat_le {β1 β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (hγ : β1 ^ 2 / β2 < 1) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (emaFirstMomentHat β1 g t) ^ 2 / emaSecondMomentHat β2 g t ≤
      (t : ℝ) / (1 - β1 ^ 2 / β2) := by
  set γ : ℝ := β1 ^ 2 / β2
  have hγ_0 : 0 ≤ γ := div_nonneg (sq_nonneg β1) hβ2_0.le
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hv_nn : 0 ≤ emaSecondMomentHat β2 g t := emaSecondMomentHat_nonneg hβ2_0.le hβ2_1 g t
  rcases hv_nn.eq_or_lt with hv_zero | hv_pos
  · rw [← hv_zero, div_zero]
    exact div_nonneg ht_pos.le h1γ.le
  · have ht_ne : t ≠ 0 := by omega
    have hden1_pos : 0 < 1 - β1 ^ t := by linarith [pow_lt_one₀ hβ1_0 hβ1_1 ht_ne]
    have hden2_pos : 0 < 1 - β2 ^ t := by linarith [pow_lt_one₀ hβ2_0.le hβ2_1 ht_ne]
    have h1β2_pos : 0 < 1 - β2 := sub_pos.mpr hβ2_1
    set S1 : ℝ := ∑ k ∈ Finset.range t, β1 ^ (t - 1 - k) * g k
    set S2 : ℝ := ∑ k ∈ Finset.range t, β2 ^ (t - 1 - k) * (g k) ^ 2
    have hv_eq : emaSecondMomentHat β2 g t = ((1 - β2) / (1 - β2 ^ t)) * S2 := by
      rw [emaSecondMomentHat_def, emaSecondMoment_eq_sum]
      ring
    have hS2_pos : 0 < S2 := by
      have hfac_pos : 0 < (1 - β2) / (1 - β2 ^ t) := div_pos h1β2_pos hden2_pos
      rw [hv_eq] at hv_pos
      exact pos_of_mul_pos_right hv_pos hfac_pos.le
    have hcs : S1 ^ 2 ≤ (1 / (1 - γ)) * S2 := by
      have hsβ2_ne : Real.sqrt β2 ≠ 0 := (Real.sqrt_pos.mpr hβ2_0).ne'
      have hS1_eq :
          S1 = ∑ k ∈ Finset.range t,
            (β1 / Real.sqrt β2) ^ (t - 1 - k) * ((Real.sqrt β2) ^ (t - 1 - k) * g k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ β1 hsβ2_ne]
      rw [hS1_eq]
      have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
        (fun k ↦ (β1 / Real.sqrt β2) ^ (t - 1 - k))
        (fun k ↦ (Real.sqrt β2) ^ (t - 1 - k) * g k)
      have hsq_left :
          ∑ k ∈ Finset.range t, ((β1 / Real.sqrt β2) ^ (t - 1 - k)) ^ 2 =
            ∑ j ∈ Finset.range t, γ ^ j := by
        calc ∑ k ∈ Finset.range t, ((β1 / Real.sqrt β2) ^ (t - 1 - k)) ^ 2
            = ∑ k ∈ Finset.range t, γ ^ (t - 1 - k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← pow_mul, mul_comm, pow_mul, div_pow, Real.sq_sqrt hβ2_0.le]
          _ = ∑ j ∈ Finset.range t, γ ^ j := geom_sum_reflect_eq γ t
      have hsq_right :
          ∑ k ∈ Finset.range t, ((Real.sqrt β2) ^ (t - 1 - k) * g k) ^ 2 = S2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm (t - 1 - k) 2, pow_mul, Real.sq_sqrt hβ2_0.le]
      rw [hsq_left, hsq_right] at hcs_raw
      exact hcs_raw.trans
        (mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hγ_0 hγ t) hS2_pos.le)
    have hfac1 : ((1 - β1) / (1 - β1 ^ t)) ^ 2 ≤ 1 := by
      have hpow : β1 ^ t ≤ β1 := by simpa [pow_one] using pow_le_pow_of_le_one hβ1_0 hβ1_1.le ht
      have hle1 : (1 - β1) / (1 - β1 ^ t) ≤ 1 :=
        (div_le_one hden1_pos).mpr (by linarith)
      have hnn1 : 0 ≤ (1 - β1) / (1 - β1 ^ t) := div_nonneg (by linarith) hden1_pos.le
      nlinarith
    have hfac2 : (1 - β2 ^ t) / (1 - β2) ≤ (t : ℝ) := by
      have hid : (1 - β2 ^ t) / (1 - β2) = ∑ j ∈ Finset.range t, β2 ^ j := by
        rw [div_eq_iff h1β2_pos.ne', mul_comm]
        exact (geom_sum_mul_one_sub β2 t).symm
      rw [hid]
      calc ∑ j ∈ Finset.range t, β2 ^ j
          ≤ ∑ _j ∈ Finset.range t, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hβ2_0.le hβ2_1.le
        _ = (t : ℝ) := by simp
    have hfac2_nn : 0 ≤ (1 - β2 ^ t) / (1 - β2) := div_nonneg hden2_pos.le h1β2_pos.le
    have hratio_S : S1 ^ 2 / S2 ≤ 1 / (1 - γ) := (div_le_iff₀ hS2_pos).mpr hcs
    have hrew :
        (emaFirstMomentHat β1 g t) ^ 2 / emaSecondMomentHat β2 g t =
          ((1 - β1) / (1 - β1 ^ t)) ^ 2 * ((1 - β2 ^ t) / (1 - β2)) * (S1 ^ 2 / S2) := by
      rw [emaFirstMomentHat_def, emaFirstMoment_eq_sum, hv_eq]
      dsimp only [S1]
      field_simp [hden1_pos.ne', hden2_pos.ne', h1β2_pos.ne', hS2_pos.ne']
    rw [hrew]
    calc ((1 - β1) / (1 - β1 ^ t)) ^ 2 * ((1 - β2 ^ t) / (1 - β2)) * (S1 ^ 2 / S2)
        ≤ 1 * (t : ℝ) * (1 / (1 - γ)) := by
          have h12 : ((1 - β1) / (1 - β1 ^ t)) ^ 2 * ((1 - β2 ^ t) / (1 - β2)) ≤ 1 * (t : ℝ) :=
            mul_le_mul hfac1 hfac2 hfac2_nn zero_le_one
          exact mul_le_mul h12 hratio_S (div_nonneg (sq_nonneg _) hS2_pos.le) (by positivity)
      _ = (t : ℝ) / (1 - γ) := by ring

/-- Paper-denominator corollary of `emaFirstMomentHat_sq_div_emaSecondMomentHat_le` with an
additional `(1 - β1) ^ 2` factor in the denominator. -/
theorem emaFirstMomentHat_sq_div_emaSecondMomentHat_le_paper {β1 β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (hγ : β1 ^ 2 / β2 < 1) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (emaFirstMomentHat β1 g t) ^ 2 / emaSecondMomentHat β2 g t ≤
      (t : ℝ) / ((1 - β1) ^ 2 * (1 - β1 ^ 2 / β2)) := by
  refine (emaFirstMomentHat_sq_div_emaSecondMomentHat_le hβ1_0 hβ1_1 hβ2_0 hβ2_1 hγ g ht).trans ?_
  have h1β : 0 < 1 - β1 := sub_pos.mpr hβ1_1
  have h1β_le : (1 - β1) ^ 2 ≤ 1 := by nlinarith
  have h1γ : 0 < 1 - β1 ^ 2 / β2 := sub_pos.mpr hγ
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  exact div_le_div_of_nonneg_left ht_nn (mul_pos (sq_pos_of_pos h1β) h1γ)
    (by nlinarith)

/-- Counterexample showing that the unhomogenized normalized first-moment bound
`∑ t ∈ Finset.range T, m̂_{t+1}^2 / √((t + 1) * v̂_{t+1}) ≤
2 * GInf / ((1 - β1^2 / β2) * √(1 - β2)) * ‖coordGradHistory T g 0‖` fails under smooth convex
losses with bounded Euclidean and supremum gradient norms: for `T = 1`, `β1 = 1 / 4`,
`β2 = 1 / 2`, `G = GInf = 1 / 10`, and `f _ x = (1 / 10) * x 0`, the normalized moment sum equals
`1 / 10` whereas the right-hand side is `(2 / 10) / ((7 / 8) * √(1 / 2)) * (1 / 10) < 1 / 10`. -/
theorem exists_counterexample_lemma_normalized_firstMoment :
    ∃ (T : ℕ) (β1 β2 G GInf : ℝ) (f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : ℕ → EuclideanSpace ℝ (Fin 1)),
      1 ≤ T ∧ 0 < β1 ∧ β1 < 1 ∧ 0 < β2 ∧ β2 < 1 ∧ β1 ^ 2 / β2 < 1 ∧
      0 < G ∧ 0 < GInf ∧
      (∀ t, ConvexOn ℝ Set.univ (f t) ∧ Differentiable ℝ (f t) ∧
        (∀ x, ‖gradient (f t) x‖ ≤ G ∧ ‖(gradient (f t) x).ofLp‖ ≤ GInf)) ∧
      2 * GInf / ((1 - β1 ^ 2 / β2) * Real.sqrt (1 - β2)) *
          ‖coordGradHistory T (fun t ↦ gradient (f t) (θ t)) 0‖ <
        ∑ t ∈ Finset.range T,
          (emaFirstMomentHat β1 (fun k ↦ gradient (f k) (θ k) 0) (t + 1)) ^ 2 /
            Real.sqrt (((t : ℝ) + 1) *
              emaSecondMomentHat β2 (fun k ↦ gradient (f k) (θ k) 0) (t + 1)) := by
  obtain ⟨hconv, hdiff, hbdd, hval⟩ := constLinearFin1_props (r := (1 / 10 : ℝ)) (by norm_num)
  refine ⟨1, 1 / 4, 1 / 2, 1 / 10, 1 / 10, fun _ ↦ constLinearFin1 (1 / 10), fun _ ↦ 0,
    le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ ⟨hconv, hdiff, hbdd⟩, ?_⟩
  rw [norm_coordGradHistory]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, one_mul,
    emaFirstMomentHat_def, emaSecondMomentHat_def, emaFirstMoment_succ, emaFirstMoment_zero,
    emaSecondMoment_succ, emaSecondMoment_zero, mul_zero, pow_one]
  rw [hval 0]
  have hsqrt10 : Real.sqrt ((1 / 10 : ℝ) ^ 2) = 1 / 10 := Real.sqrt_sq (by norm_num)
  have hv_val : (1 - (1 / 2 : ℝ)) * (1 / 10 : ℝ) ^ 2 / (1 - 1 / 2) = (1 / 10 : ℝ) ^ 2 := by
    norm_num
  have hm_val : (1 - (1 / 4 : ℝ)) * (1 / 10 : ℝ) / (1 - 1 / 4) = 1 / 10 := by norm_num
  rw [hv_val, hm_val, hsqrt10]
  have hsub2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hgam : (1 : ℝ) - (1 / 4 : ℝ) ^ 2 / (1 / 2) = 7 / 8 := by norm_num
  rw [hsub2, hgam]
  have hs2_gt : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < (7 / 8 : ℝ) * Real.sqrt (1 / 2) := by positivity
  have hrhs : (1 / 10 : ℝ) ^ 2 / (1 / 10) = 1 / 10 := by norm_num
  rw [hrhs]
  have hlhs_eq :
      2 * (1 / 10 : ℝ) / ((7 / 8) * Real.sqrt (1 / 2)) * (1 / 10) =
        (1 / 50) / ((7 / 8) * Real.sqrt (1 / 2)) := by ring
  rw [hlhs_eq, div_lt_iff₀ hden_pos]
  nlinarith

private lemma emaFirstMomentHat_sq_div_sqrt_step_le {β1 β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (g : ℕ → ℝ) (t : ℕ) :
    (emaFirstMomentHat β1 g (t + 1)) ^ 2 / Real.sqrt (emaSecondMomentHat β2 g (t + 1)) ≤
      (1 / Real.sqrt (1 - β2)) *
        ∑ k ∈ Finset.range (t + 1), (Real.sqrt (β1 ^ 2 / β2)) ^ (t - k) * |g k| := by
  have h1β2_pos : 0 < 1 - β2 := sub_pos.mpr hβ2_1
  have hrhs_nn :
      0 ≤ (1 / Real.sqrt (1 - β2)) *
        ∑ k ∈ Finset.range (t + 1), (Real.sqrt (β1 ^ 2 / β2)) ^ (t - k) * |g k| := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    positivity
  have hv_nn : 0 ≤ emaSecondMomentHat β2 g (t + 1) :=
    emaSecondMomentHat_nonneg hβ2_0.le hβ2_1 g (t + 1)
  rcases hv_nn.eq_or_lt with hv_zero | hv_pos
  · rw [← hv_zero, Real.sqrt_zero, div_zero]
    exact hrhs_nn
  · set n : ℕ := t + 1
    have hn_ne : n ≠ 0 := Nat.succ_ne_zero t
    have hden1_pos : 0 < 1 - β1 ^ n := by linarith [pow_lt_one₀ hβ1_0 hβ1_1 hn_ne]
    have hden2_pos : 0 < 1 - β2 ^ n := by linarith [pow_lt_one₀ hβ2_0.le hβ2_1 hn_ne]
    set S2 : ℝ := ∑ j ∈ Finset.range n, β2 ^ (t - j) * (g j) ^ 2
    have hv_eq : emaSecondMomentHat β2 g n = ((1 - β2) * S2) / (1 - β2 ^ n) := by
      rw [emaSecondMomentHat_def, emaSecondMoment_eq_sum]
      simp only [n, Nat.add_sub_cancel]
      ring
    have hS2_pos : 0 < S2 := by
      rw [hv_eq, div_pos_iff_of_pos_right hden2_pos] at hv_pos
      exact pos_of_mul_pos_right hv_pos h1β2_pos.le
    have hv_ge : (1 - β2) * S2 ≤ emaSecondMomentHat β2 g n := by
      rw [hv_eq]
      have hden2_le : 1 - β2 ^ n ≤ 1 := by linarith [pow_nonneg hβ2_0.le n]
      simpa using div_le_div_of_nonneg_left (mul_nonneg h1β2_pos.le hS2_pos.le) hden2_pos hden2_le
    have hsqrt_v_ge :
        Real.sqrt (1 - β2) * Real.sqrt S2 ≤ Real.sqrt (emaSecondMomentHat β2 g n) := by
      rw [← Real.sqrt_mul h1β2_pos.le]
      exact Real.sqrt_le_sqrt hv_ge
    have hm_sq_le :
        (emaFirstMomentHat β1 g n) ^ 2 ≤ ∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2 := by
      have hcs_sum :
          (∑ k ∈ Finset.range n, β1 ^ (t - k) * g k) ^ 2 ≤
            ((1 - β1 ^ n) / (1 - β1)) * ∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2 := by
        have hrew_sum :
            ∑ k ∈ Finset.range n, β1 ^ (t - k) * g k =
              ∑ k ∈ Finset.range n,
                Real.sqrt (β1 ^ (t - k)) * (Real.sqrt (β1 ^ (t - k)) * g k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hβ1_0 _)]
        rw [hrew_sum]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
          (fun k ↦ Real.sqrt (β1 ^ (t - k)))
          (fun k ↦ Real.sqrt (β1 ^ (t - k)) * g k)
        have h1 :
            ∑ k ∈ Finset.range n, (Real.sqrt (β1 ^ (t - k))) ^ 2 = (1 - β1 ^ n) / (1 - β1) := by
          have hsq :
              ∑ k ∈ Finset.range n, (Real.sqrt (β1 ^ (t - k))) ^ 2 =
                ∑ j ∈ Finset.range n, β1 ^ j := by
            calc ∑ k ∈ Finset.range n, (Real.sqrt (β1 ^ (t - k))) ^ 2
                = ∑ k ∈ Finset.range n, β1 ^ (n - 1 - k) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp only [n, Nat.add_sub_cancel]
                  exact Real.sq_sqrt (pow_nonneg hβ1_0 _)
              _ = ∑ j ∈ Finset.range n, β1 ^ j := geom_sum_reflect_eq β1 n
          rw [hsq, eq_div_iff (sub_pos.mpr hβ1_1).ne', mul_comm]
          exact geom_sum_mul_one_sub β1 n
        have h2 :
            ∑ k ∈ Finset.range n, (Real.sqrt (β1 ^ (t - k)) * g k) ^ 2 =
              ∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ1_0 _)]
        rwa [h1, h2] at hcs
      have hm_eq :
          (emaFirstMomentHat β1 g n) ^ 2 =
            ((1 - β1) / (1 - β1 ^ n)) ^ 2 * (∑ k ∈ Finset.range n, β1 ^ (t - k) * g k) ^ 2 := by
        rw [emaFirstMomentHat_def, emaFirstMoment_eq_sum]
        simp only [n, Nat.add_sub_cancel]
        ring
      rw [hm_eq]
      have h1β_pos : 0 < 1 - β1 := sub_pos.mpr hβ1_1
      have hpow_le : β1 ^ n ≤ β1 := by
        simpa [pow_one] using pow_le_pow_of_le_one hβ1_0 hβ1_1.le (Nat.succ_pos t)
      have hratio_le : (1 - β1) / (1 - β1 ^ n) ≤ 1 :=
        (div_le_one hden1_pos).mpr (by linarith)
      calc ((1 - β1) / (1 - β1 ^ n)) ^ 2 * (∑ k ∈ Finset.range n, β1 ^ (t - k) * g k) ^ 2
          ≤ ((1 - β1) / (1 - β1 ^ n)) ^ 2 *
              (((1 - β1 ^ n) / (1 - β1)) * ∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg _)
        _ = ((1 - β1) / (1 - β1 ^ n)) * ∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2 := by
            field_simp [hden1_pos.ne', h1β_pos.ne']
        _ ≤ 1 * ∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2 :=
            mul_le_mul_of_nonneg_right hratio_le
              (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hβ1_0 _) (sq_nonneg _))
        _ = ∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2 := one_mul _
    have hsum_div :
        (∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2) / Real.sqrt S2 ≤
          ∑ k ∈ Finset.range n, (Real.sqrt (β1 ^ 2 / β2)) ^ (t - k) * |g k| := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hS2_pos), Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hsingle : β2 ^ (t - k) * (g k) ^ 2 ≤ S2 :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (pow_nonneg hβ2_0.le _) (sq_nonneg _)) hk
      have hsqrt_single : (Real.sqrt β2) ^ (t - k) * |g k| ≤ Real.sqrt S2 := by
        have hsqrt_pow : Real.sqrt (β2 ^ (t - k)) = (Real.sqrt β2) ^ (t - k) :=
          (Real.sqrt_eq_iff_eq_sq (pow_nonneg hβ2_0.le _)
            (pow_nonneg (Real.sqrt_nonneg _) _)).mpr
            (by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hβ2_0.le])
        have h := Real.sqrt_le_sqrt hsingle
        rwa [Real.sqrt_mul (pow_nonneg hβ2_0.le _), hsqrt_pow, Real.sqrt_sq_eq_abs] at h
      have hmul := mul_le_mul_of_nonneg_left hsqrt_single
        (show 0 ≤ (Real.sqrt (β1 ^ 2 / β2)) ^ (t - k) * |g k| by positivity)
      have hprod_id :
          (Real.sqrt (β1 ^ 2 / β2)) ^ (t - k) * |g k| * ((Real.sqrt β2) ^ (t - k) * |g k|) =
            β1 ^ (t - k) * (g k) ^ 2 := by
        have hr : Real.sqrt (β1 ^ 2 / β2) * Real.sqrt β2 = β1 := by
          rw [← Real.sqrt_mul (div_nonneg (sq_nonneg β1) hβ2_0.le),
            div_mul_cancel₀ _ hβ2_0.ne', Real.sqrt_sq hβ1_0]
        calc (Real.sqrt (β1 ^ 2 / β2)) ^ (t - k) * |g k| * ((Real.sqrt β2) ^ (t - k) * |g k|)
            = (Real.sqrt (β1 ^ 2 / β2) * Real.sqrt β2) ^ (t - k) * (|g k| ^ 2) := by
              rw [mul_pow]; ring
          _ = β1 ^ (t - k) * (g k) ^ 2 := by rw [hr, sq_abs]
      rwa [hprod_id] at hmul
    have hdenom_pos : 0 < Real.sqrt (1 - β2) * Real.sqrt S2 :=
      mul_pos (Real.sqrt_pos.mpr h1β2_pos) (Real.sqrt_pos.mpr hS2_pos)
    calc (emaFirstMomentHat β1 g n) ^ 2 / Real.sqrt (emaSecondMomentHat β2 g n)
        ≤ (emaFirstMomentHat β1 g n) ^ 2 / (Real.sqrt (1 - β2) * Real.sqrt S2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hsqrt_v_ge
      _ ≤ (∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2) /
            (Real.sqrt (1 - β2) * Real.sqrt S2) :=
          div_le_div_of_nonneg_right hm_sq_le hdenom_pos.le
      _ = (1 / Real.sqrt (1 - β2)) *
            ((∑ k ∈ Finset.range n, β1 ^ (t - k) * (g k) ^ 2) / Real.sqrt S2) := by ring
      _ ≤ (1 / Real.sqrt (1 - β2)) *
            ∑ k ∈ Finset.range n, (Real.sqrt (β1 ^ 2 / β2)) ^ (t - k) * |g k| :=
          mul_le_mul_of_nonneg_left hsum_div (by positivity)

private lemma sum_lower_tri_geom_eq (r : ℝ) (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * a k =
      ∑ k ∈ Finset.range T, (∑ s ∈ Finset.range (T - k), r ^ s) * a k := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k ↦ r ^ (n - k) * a k) n,
      ← add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k ↦ (∑ s ∈ Finset.range (n + 1 - k), r ^ s) * a k) n]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
      ring
    · simp

/-- Master linear-gradient bound on the cumulative normalized first-moment sum: for `0 ≤ β1 < 1`,
`0 < β2 < 1`, and `β1 ^ 2 / β2 < 1`,
`∑ t ∈ Finset.range T, m̂_{t+1}^2 / √((t + 1) * v̂_{t+1}) ≤
1 / ((1 - √(β1 ^ 2 / β2)) * √(1 - β2)) * ∑ k ∈ Finset.range T, |g k| / √(k + 1)`. -/
theorem sum_emaFirstMomentHat_sq_div_sqrt_le_sum_abs {β1 β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (hγ : β1 ^ 2 / β2 < 1) (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (emaFirstMomentHat β1 g (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
      1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
        ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1) := by
  set r : ℝ := Real.sqrt (β1 ^ 2 / β2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    rwa [Real.sqrt_lt' one_pos, one_pow]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hstep_sum :
      ∑ t ∈ Finset.range T,
          (emaFirstMomentHat β1 g (t + 1)) ^ 2 /
            Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
        (1 / Real.sqrt (1 - β2)) *
          ∑ t ∈ Finset.range T,
            ∑ k ∈ Finset.range (t + 1), r ^ (t - k) * (|g k| / Real.sqrt ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have ht1_nn : 0 ≤ (t : ℝ) + 1 := by positivity
    rw [Real.sqrt_mul ht1_nn, mul_comm (Real.sqrt ((t : ℝ) + 1)), ← div_div,
      div_eq_mul_inv _ (Real.sqrt ((t : ℝ) + 1)), mul_comm _ (Real.sqrt ((t : ℝ) + 1))⁻¹]
    have hstep := emaFirstMomentHat_sq_div_sqrt_step_le hβ1_0 hβ1_1 hβ2_0 hβ2_1 g t
    have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (Real.sqrt_nonneg ((t : ℝ) + 1)))
    refine hmul.trans ?_
    rw [← mul_assoc, mul_comm (Real.sqrt ((t : ℝ) + 1))⁻¹, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_cast : (k : ℝ) + 1 ≤ (t : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk_le 1
    have hinv_le : (Real.sqrt ((t : ℝ) + 1))⁻¹ ≤ (Real.sqrt ((k : ℝ) + 1))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hk_cast)
    calc (Real.sqrt ((t : ℝ) + 1))⁻¹ * (r ^ (t - k) * |g k|)
        = r ^ (t - k) * (|g k| * (Real.sqrt ((t : ℝ) + 1))⁻¹) := by ring
      _ ≤ r ^ (t - k) * (|g k| * (Real.sqrt ((k : ℝ) + 1))⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
          exact mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
      _ = r ^ (t - k) * (|g k| / Real.sqrt ((k : ℝ) + 1)) := by rw [div_eq_mul_inv]
  refine hstep_sum.trans ?_
  rw [sum_lower_tri_geom_eq]
  have hgeom :
      ∑ k ∈ Finset.range T,
          (∑ s ∈ Finset.range (T - k), r ^ s) * (|g k| / Real.sqrt ((k : ℝ) + 1)) ≤
        (1 / (1 - r)) * ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hr0 hr1 (T - k)) (by positivity)
  have hsβ2_pos : 0 < Real.sqrt (1 - β2) := Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1)
  calc (1 / Real.sqrt (1 - β2)) *
          ∑ k ∈ Finset.range T,
            (∑ s ∈ Finset.range (T - k), r ^ s) * (|g k| / Real.sqrt ((k : ℝ) + 1))
      ≤ (1 / Real.sqrt (1 - β2)) *
          ((1 / (1 - r)) * ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 1 / ((1 - r) * Real.sqrt (1 - β2)) *
          ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1) := by
        field_simp [h1r.ne', hsβ2_pos.ne']

/-- Data-dependent logarithmic-norm bound on cumulative normalized first moments (`1 ≤ T`):
`∑ t ∈ Finset.range T, m̂_{t+1}^2 / √((t + 1) * v̂_{t+1}) ≤
√(1 + Real.log T) / ((1 - √(β1 ^ 2 / β2)) * √(1 - β2)) * √(∑ t ∈ Finset.range T, (g t) ^ 2)`. -/
theorem sum_emaFirstMomentHat_sq_div_sqrt_le_norm {β1 β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (hγ : β1 ^ 2 / β2 < 1) {T : ℕ} (hT : 1 ≤ T) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range T,
        (emaFirstMomentHat β1 g (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
      Real.sqrt (1 + Real.log T) / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
        Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2) := by
  have hr1 : Real.sqrt (β1 ^ 2 / β2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hc_nn : 0 ≤ 1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by
    have : 0 < 1 - Real.sqrt (β1 ^ 2 / β2) := sub_pos.mpr hr1
    have : 0 < Real.sqrt (1 - β2) := Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1)
    positivity
  refine (sum_emaFirstMomentHat_sq_div_sqrt_le_sum_abs hβ1_0 hβ1_1 hβ2_0 hβ2_1 hγ g T).trans ?_
  calc 1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1)
      ≤ 1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          (Real.sqrt (1 + Real.log T) * Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_abs_div_sqrt_le_sqrt_one_add_log_mul_norm hT g) hc_nn
    _ = Real.sqrt (1 + Real.log T) / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2) := by ring

/-- Coordinate-history form of `sum_emaFirstMomentHat_sq_div_sqrt_le_norm` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem sum_emaFirstMomentHat_sq_div_sqrt_le_coordGradHistory {d : ℕ} {β1 β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (hγ : β1 ^ 2 / β2 < 1) {T : ℕ} (hT : 1 ≤ T) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    ∑ t ∈ Finset.range T,
        (emaFirstMomentHat β1 (fun k ↦ g k i) (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 (fun k ↦ g k i) (t + 1)) ≤
      Real.sqrt (1 + Real.log T) / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
        ‖coordGradHistory T g i‖ := by
  rw [norm_coordGradHistory]
  exact sum_emaFirstMomentHat_sq_div_sqrt_le_norm hβ1_0 hβ1_1 hβ2_0 hβ2_1 hγ hT (fun k ↦ g k i)

/-- Worst-case `O(√T)` bound on cumulative normalized first moments under `|g t| ≤ GInf`:
`∑ t ∈ Finset.range T, m̂_{t+1}^2 / √((t + 1) * v̂_{t+1}) ≤
2 * GInf * √T / ((1 - √(β1 ^ 2 / β2)) * √(1 - β2))`. -/
theorem sum_emaFirstMomentHat_sq_div_sqrt_le_sqrt_horizon {β1 β2 GInf : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1)
    (hγ : β1 ^ 2 / β2 < 1) (hG : 0 ≤ GInf) (T : ℕ) (g : ℕ → ℝ)
    (hbdd : ∀ t < T, |g t| ≤ GInf) :
    ∑ t ∈ Finset.range T,
        (emaFirstMomentHat β1 g (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
      2 * GInf * Real.sqrt T / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by
  have hr1 : Real.sqrt (β1 ^ 2 / β2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hc_nn : 0 ≤ 1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by
    have : 0 < 1 - Real.sqrt (β1 ^ 2 / β2) := sub_pos.mpr hr1
    have : 0 < Real.sqrt (1 - β2) := Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1)
    positivity
  refine (sum_emaFirstMomentHat_sq_div_sqrt_le_sum_abs hβ1_0 hβ1_1 hβ2_0 hβ2_1 hγ g T).trans ?_
  calc 1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1)
      ≤ 1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          (2 * Real.sqrt T * GInf) :=
        mul_le_mul_of_nonneg_left (sum_abs_div_sqrt_le_two_mul_sqrt_mul T hG g hbdd) hc_nn
    _ = 2 * GInf * Real.sqrt T / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by ring

private lemma emaDecayingFirstMomentHat_sq_le_emaFirstMomentHat_abs {β1 lam : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1)
    (g : ℕ → ℝ) (t : ℕ) :
    (emaDecayingFirstMomentHat β1 lam g (t + 1)) ^ 2 ≤
      (emaFirstMomentHat β1 (fun k ↦ |g k|) (t + 1)) ^ 2 / (1 - β1) ^ 2 := by
  have h1β : 0 < 1 - β1 := sub_pos.mpr hβ1_1
  have hden1 : 0 < 1 - β1 ^ (t + 1) := sub_pos.mpr (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero t))
  have henv := abs_emaDecayingFirstMoment_le_sum hβ1_0 hβ1_1 hlam_0 hlam_1 g (t + 1)
  have hm_abs :
      emaFirstMoment β1 (fun k ↦ |g k|) (t + 1) =
        (1 - β1) * ∑ k ∈ Finset.range (t + 1), β1 ^ ((t + 1) - 1 - k) * |g k| :=
    emaFirstMoment_eq_sum β1 (fun k ↦ |g k|) (t + 1)
  have hm_nn : 0 ≤ emaFirstMomentHat β1 (fun k ↦ |g k|) (t + 1) / (1 - β1) := by
    rw [emaFirstMomentHat_def, hm_abs]
    refine div_nonneg (div_nonneg (mul_nonneg h1β.le ?_) hden1.le) h1β.le
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hβ1_0 _) (abs_nonneg _)
  have habs_le :
      |emaDecayingFirstMomentHat β1 lam g (t + 1)| ≤
        emaFirstMomentHat β1 (fun k ↦ |g k|) (t + 1) / (1 - β1) := by
    rw [emaDecayingFirstMomentHat_def, emaFirstMomentHat_def, hm_abs, abs_div, abs_of_pos hden1]
    have hsum_eq :
        (1 - β1) * (∑ k ∈ Finset.range (t + 1), β1 ^ ((t + 1) - 1 - k) * |g k|) /
            (1 - β1 ^ (t + 1)) / (1 - β1) =
          (∑ k ∈ Finset.range (t + 1), β1 ^ ((t + 1) - 1 - k) * |g k|) / (1 - β1 ^ (t + 1)) := by
      field_simp [h1β.ne', hden1.ne']
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right henv hden1.le
  have hsq := (sq_le_sq₀ (abs_nonneg _) hm_nn).mpr habs_le
  rwa [sq_abs, div_pow] at hsq

private lemma emaSecondMomentHat_abs_eq (β2 : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    emaSecondMomentHat β2 (fun k ↦ |g k|) n = emaSecondMomentHat β2 g n := by
  have hv : emaSecondMoment β2 (fun k ↦ |g k|) n = emaSecondMoment β2 g n := by
    induction n with
    | zero => rfl
    | succ m ih => simp [ih]
  simp [emaSecondMomentHat, hv]

/-- Master linear-gradient bound on cumulative normalized decaying first moments (`lam ∈ [0, 1]`):
`∑ t ∈ Finset.range T, (emaDecayingFirstMomentHat β1 lam g (t + 1)) ^ 2 / √((t + 1) * v̂_{t+1}) ≤
1 / ((1 - β1) ^ 2 * (1 - √(β1 ^ 2 / β2)) * √(1 - β2)) *
∑ k ∈ Finset.range T, |g k| / √(k + 1)`. -/
theorem sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sum_abs {β1 lam β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1)
    (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1) (hγ : β1 ^ 2 / β2 < 1) (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (emaDecayingFirstMomentHat β1 lam g (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
      1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
        ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1) := by
  have hdom :
      ∑ t ∈ Finset.range T,
          (emaDecayingFirstMomentHat β1 lam g (t + 1)) ^ 2 /
            Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
        (1 / (1 - β1) ^ 2) *
          ∑ t ∈ Finset.range T,
            (emaFirstMomentHat β1 (fun k ↦ |g k|) (t + 1)) ^ 2 /
              Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 (fun k ↦ |g k|) (t + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [emaSecondMomentHat_abs_eq]
    have hstep := emaDecayingFirstMomentHat_sq_le_emaFirstMomentHat_abs
      hβ1_0 hβ1_1 hlam_0 hlam_1 g t
    have hdiv := div_le_div_of_nonneg_right hstep
      (Real.sqrt_nonneg (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)))
    refine hdiv.trans_eq ?_
    ring
  refine hdom.trans ?_
  have hbase := sum_emaFirstMomentHat_sq_div_sqrt_le_sum_abs hβ1_0 hβ1_1 hβ2_0 hβ2_1 hγ
    (fun k ↦ |g k|) T
  simp only [abs_abs] at hbase
  have h1β_pos : 0 < 1 - β1 := sub_pos.mpr hβ1_1
  have hr1 : Real.sqrt (β1 ^ 2 / β2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have h1r_pos : 0 < 1 - Real.sqrt (β1 ^ 2 / β2) := sub_pos.mpr hr1
  have hsβ2_pos : 0 < Real.sqrt (1 - β2) := Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1)
  calc (1 / (1 - β1) ^ 2) *
          ∑ t ∈ Finset.range T,
            (emaFirstMomentHat β1 (fun k ↦ |g k|) (t + 1)) ^ 2 /
              Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 (fun k ↦ |g k|) (t + 1))
      ≤ (1 / (1 - β1) ^ 2) *
          (1 / ((1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
            ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = 1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1) := by
        field_simp [h1β_pos.ne', h1r_pos.ne', hsβ2_pos.ne']

/-- Data-dependent logarithmic-norm bound on cumulative normalized decaying first moments
(`1 ≤ T`): bounded by
`√(1 + Real.log T) / ((1 - β1) ^ 2 * (1 - √(β1 ^ 2 / β2)) * √(1 - β2)) *
√(∑ t ∈ Finset.range T, (g t) ^ 2)`. -/
theorem sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_norm {β1 lam β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1)
    (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1) (hγ : β1 ^ 2 / β2 < 1) {T : ℕ} (hT : 1 ≤ T)
    (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range T,
        (emaDecayingFirstMomentHat β1 lam g (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
      Real.sqrt (1 + Real.log T) /
          ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
        Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2) := by
  have hr1 : Real.sqrt (β1 ^ 2 / β2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hc_nn :
      0 ≤ 1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by
    have : 0 < 1 - Real.sqrt (β1 ^ 2 / β2) := sub_pos.mpr hr1
    have : 0 < Real.sqrt (1 - β2) := Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1)
    positivity
  refine (sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sum_abs
    hβ1_0 hβ1_1 hlam_0 hlam_1 hβ2_0 hβ2_1 hγ g T).trans ?_
  calc 1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1)
      ≤ 1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          (Real.sqrt (1 + Real.log T) * Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_abs_div_sqrt_le_sqrt_one_add_log_mul_norm hT g) hc_nn
    _ = Real.sqrt (1 + Real.log T) /
            ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          Real.sqrt (∑ t ∈ Finset.range T, (g t) ^ 2) := by ring

/-- Coordinate-history form of `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_norm` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_coordGradHistory {d : ℕ} {β1 lam β2 : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1)
    (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1) (hγ : β1 ^ 2 / β2 < 1) {T : ℕ} (hT : 1 ≤ T)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∑ t ∈ Finset.range T,
        (emaDecayingFirstMomentHat β1 lam (fun k ↦ g k i) (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 (fun k ↦ g k i) (t + 1)) ≤
      Real.sqrt (1 + Real.log T) /
          ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
        ‖coordGradHistory T g i‖ := by
  rw [norm_coordGradHistory]
  exact sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_norm
    hβ1_0 hβ1_1 hlam_0 hlam_1 hβ2_0 hβ2_1 hγ hT (fun k ↦ g k i)

/-- Worst-case `O(√T)` bound on cumulative normalized decaying first moments under
`|g t| ≤ GInf`: bounded by
`2 * GInf * √T / ((1 - β1) ^ 2 * (1 - √(β1 ^ 2 / β2)) * √(1 - β2))`. -/
theorem sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sqrt_horizon {β1 lam β2 GInf : ℝ}
    (hβ1_0 : 0 ≤ β1) (hβ1_1 : β1 < 1) (hlam_0 : 0 ≤ lam) (hlam_1 : lam ≤ 1)
    (hβ2_0 : 0 < β2) (hβ2_1 : β2 < 1) (hγ : β1 ^ 2 / β2 < 1) (hG : 0 ≤ GInf)
    (T : ℕ) (g : ℕ → ℝ) (hbdd : ∀ t < T, |g t| ≤ GInf) :
    ∑ t ∈ Finset.range T,
        (emaDecayingFirstMomentHat β1 lam g (t + 1)) ^ 2 /
          Real.sqrt (((t : ℝ) + 1) * emaSecondMomentHat β2 g (t + 1)) ≤
      2 * GInf * Real.sqrt T /
        ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by
  have hr1 : Real.sqrt (β1 ^ 2 / β2) < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hc_nn :
      0 ≤ 1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by
    have : 0 < 1 - Real.sqrt (β1 ^ 2 / β2) := sub_pos.mpr hr1
    have : 0 < Real.sqrt (1 - β2) := Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1)
    positivity
  refine (sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sum_abs
    hβ1_0 hβ1_1 hlam_0 hlam_1 hβ2_0 hβ2_1 hγ g T).trans ?_
  calc 1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          ∑ k ∈ Finset.range T, |g k| / Real.sqrt ((k : ℝ) + 1)
      ≤ 1 / ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) *
          (2 * Real.sqrt T * GInf) :=
        mul_le_mul_of_nonneg_left (sum_abs_div_sqrt_le_two_mul_sqrt_mul T hG g hbdd) hc_nn
    _ = 2 * GInf * Real.sqrt T /
          ((1 - β1) ^ 2 * (1 - Real.sqrt (β1 ^ 2 / β2)) * Real.sqrt (1 - β2)) := by ring

/-- Arithmetico-geometric series bound: for `0 ≤ lam < 1` and any horizon `T : ℕ`,
`∑ k ∈ Finset.range T, ((k : ℝ) + 1) * lam ^ k ≤ 1 / (1 - lam) ^ 2`. -/
theorem sum_mul_pow_le_inv_sq (T : ℕ) {lam : ℝ} (hlam_0 : 0 ≤ lam) (hlam_1 : lam < 1) :
    ∑ k ∈ Finset.range T, ((k : ℝ) + 1) * lam ^ k ≤ 1 / (1 - lam) ^ 2 := by
  have hid :
      ∀ n : ℕ,
        (1 - lam) ^ 2 * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * lam ^ k =
          1 - ((n : ℝ) + 1) * lam ^ n + (n : ℝ) * lam ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam_1
  rw [le_div_iff₀' (sq_pos_of_pos h1lam), hid T]
  have hrem_eq :
      1 - ((T : ℝ) + 1) * lam ^ T + (T : ℝ) * lam ^ (T + 1) =
        1 - lam ^ T * ((T : ℝ) * (1 - lam) + 1) := by
    rw [pow_succ]
    ring
  have hrem_nn : 0 ≤ lam ^ T * ((T : ℝ) * (1 - lam) + 1) :=
    mul_nonneg (pow_nonneg hlam_0 T) (by positivity)
  linarith

end Papers.arxiv_2506_22479
