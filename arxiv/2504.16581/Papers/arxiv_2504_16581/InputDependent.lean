module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Cédric Langbort,
   "Revisiting Regret Benchmarks in Online Non-Stochastic Control", arXiv:2504.16581,
   https://arxiv.org/abs/2504.16581. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16581.DisturbedControl
public import Papers.arxiv_2504_16581.UndisturbedControl

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extension to Input-Dependent Convex Stage Costs

This module formalizes Appendix A of Hebbar and Langbort
(`arXiv:2504.16581`), extending online linear control (Algorithm 1) to stage cost functions
`f_t : ℝ^N × ℝ^M → ℝ` that depend jointly on state and control input:

1. **Hilbert-space embedding of the augmented steady-state manifold**:
   `augmentedSteadyStateSetL2` embeds `augmentedSteadyStateSet A B U` into
   `WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))`, preserving closedness and
   convexity (`augmentedSteadyStateSetL2_isClosed`, `augmentedSteadyStateSetL2_convex`).
2. **Joint state-input partial gradients and augmented OLC algorithm**:
   `augGradState`, `augGradInput`, `augGradient`, and the joint projected-OGD rollout
   `(olcAugPair, olcAugTarget, olcAugInput, olcAugState)` on `augmentedSteadyStateSetL2`.
3. **Input-dependent regret bounds and disturbance reduction**:
   - `appendixA_undisturbed_inputDependentRegret_bound`: establishes the
     `O(κ (L_u + L_x) D^2 √T / γ)` steady-state regret bound for
     disturbance-free LTI systems under joint `(L_x, L_u)` gradient bounds;
   - `nominalInputCost` and `appendixA_disturbed_inputDependent_equivalence`: reduce disturbed LTI
     systems with input-dependent costs to the disturbance-free formulation via superposition.

## Main declarations

- `Papers.arxiv_2504_16581.augmentedSteadyStateSetL2`,
  `Papers.arxiv_2504_16581.augmentedSteadyStateSetL2_def`,
  `Papers.arxiv_2504_16581.mem_augmentedSteadyStateSetL2_iff`,
  `Papers.arxiv_2504_16581.augmentedSteadyStateSetL2_isClosed`,
  `Papers.arxiv_2504_16581.augmentedSteadyStateSetL2_convex`.
- `Papers.arxiv_2504_16581.augGradState`, `Papers.arxiv_2504_16581.augGradInput`,
  `Papers.arxiv_2504_16581.augGradient`, `Papers.arxiv_2504_16581.norm_augGradient_le`.
- `Papers.arxiv_2504_16581.olcAugRollout`, `Papers.arxiv_2504_16581.olcAugPair`,
  `Papers.arxiv_2504_16581.olcAugTarget`, `Papers.arxiv_2504_16581.olcAugInput`,
  `Papers.arxiv_2504_16581.olcAugState`, `Papers.arxiv_2504_16581.olcAugPair_mem`,
  `Papers.arxiv_2504_16581.olcAugState_eq_disturbedTraj`,
  `Papers.arxiv_2504_16581.olcAugTarget_diff_le`.
- `Papers.arxiv_2504_16581.appendixA_undisturbed_inputDependentRegret_bound`,
  `Papers.arxiv_2504_16581.nominalInputCost`,
  `Papers.arxiv_2504_16581.appendixA_disturbed_inputDependent_equivalence`.

## Source correspondence

Corresponds to `root.tex`:
- `\label{eq:regret_xu}`: `inputDependentRegret`,
  `appendixA_undisturbed_inputDependentRegret_bound`,
  `appendixA_disturbed_inputDependent_equivalence`.

## Formalization Notes

- In Appendix A of `root.tex`, the initialization writes
  `(z_1, x_1) \in \cX_u` (for target pair `(z_1, u_1) \in \cX_u`) and the displayed feedback
  gradient prints `\nabla_x f_t(x_t, u_t)` in both slots instead of
  `(\nabla_x f_t(x_t, u_t), \nabla_u f_t(x_t, u_t))`; formalized cleanly via
  `p₀.ofLp ∈ augmentedSteadyStateSet A B U` and `(augGradState, augGradInput)`.
-/

@[expose] public section

open Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2504_16581

/-! ### Hilbert-Space Augmented Steady-State Manifold and Gradients -/

section AugmentedHilbert

variable {N M : ℕ}

/-- Embedding of `augmentedSteadyStateSet A B U` into the `ℓ²` product Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))`. -/
def augmentedSteadyStateSetL2 (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))) :=
  {p | p.ofLp ∈ augmentedSteadyStateSet A B U}

/-- Definitional unfolding of `augmentedSteadyStateSetL2`. -/
theorem augmentedSteadyStateSetL2_def (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M))) :
    augmentedSteadyStateSetL2 A B U = {p | p.ofLp ∈ augmentedSteadyStateSet A B U} := rfl

/-- Membership characterization for `augmentedSteadyStateSetL2`. -/
@[simp, grind =]
theorem mem_augmentedSteadyStateSetL2_iff (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))) :
    p ∈ augmentedSteadyStateSetL2 A B U ↔ p.ofLp ∈ augmentedSteadyStateSet A B U := Iff.rfl

/-- Closedness of `augmentedSteadyStateSetL2 A B U` whenever `U` is closed. -/
theorem augmentedSteadyStateSetL2_isClosed (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hU_closed : IsClosed U) :
    IsClosed (augmentedSteadyStateSetL2 A B U) :=
  (augmentedSteadyStateSet_isClosed A B hU_closed).preimage (WithLp.prod_continuous_ofLp 2 _ _)

/-- Convexity of `augmentedSteadyStateSetL2 A B U` whenever `U` is convex. -/
theorem augmentedSteadyStateSetL2_convex (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) {U : Set (EuclideanSpace ℝ (Fin M))} (hU : Convex ℝ U) :
    Convex ℝ (augmentedSteadyStateSetL2 A B U) := by
  intro p hp q hq a b ha hb hab
  exact augmentedSteadyStateSet_convex A B hU hp hq ha hb hab

/-- Partial gradient `∇_x f(x, u)` of a joint state-input cost `f`. -/
noncomputable def augGradState (f : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  gradient (fun y ↦ f (y, u)) x

/-- Partial gradient `∇_u f(x, u)` of a joint state-input cost `f`. -/
noncomputable def augGradInput (f : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  gradient (fun v ↦ f (x, v)) u

/-- Joint gradient vector `(∇_x f(x, u), ∇_u f(x, u))` in the `ℓ²` product space. -/
noncomputable def augGradient (f : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin M)) :
    WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
  WithLp.toLp 2 (augGradState f x u, augGradInput f x u)

/-- If `‖∇_x f(x, u)‖ ≤ L_x * D` and `‖∇_u f(x, u)‖ ≤ L_u * D` with `0 ≤ L_x, L_u, D`, then the
joint `ℓ²` gradient norm is bounded by `(L_u + L_x) * D`. -/
theorem norm_augGradient_le
    {f : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin M)} {L_x L_u D : ℝ}
    (hLx : 0 ≤ L_x) (hLu : 0 ≤ L_u) (hD : 0 ≤ D)
    (hx : ‖augGradState f x u‖ ≤ L_x * D) (hu : ‖augGradInput f x u‖ ≤ L_u * D) :
    ‖augGradient f x u‖ ≤ (L_u + L_x) * D := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, augGradient, WithLp.toLp_fst, WithLp.toLp_snd]
  have hx2 : ‖augGradState f x u‖ ^ 2 ≤ (L_x * D) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hu2 : ‖augGradInput f x u‖ ^ 2 ≤ (L_u * D) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hcross : 0 ≤ 2 * (L_u * D) * (L_x * D) := by positivity
  nlinarith

private lemma convex_sub_inner_augGradient_le
    {f : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (x y : EuclideanSpace ℝ (Fin N)) (u v : EuclideanSpace ℝ (Fin M)) :
    f (x, u) - f (y, v) ≤
      ⟪augGradState f x u, x - y⟫_ℝ + ⟪augGradInput f x u, u - v⟫_ℝ := by
  let H := WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))
  let fL2 : H → ℝ := fun q ↦ f q.ofLp
  have hfL2_conv : ConvexOn ℝ Set.univ fL2 := by
    refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    exact hf_conv.2 trivial trivial ha hb hab
  have hofLp_bd : IsBoundedLinearMap ℝ (fun q : H ↦ q.ofLp) := by
    refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨1, zero_lt_one, fun q ↦ ?_⟩⟩
    rw [one_mul, Prod.norm_def, max_le_iff]
    constructor
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hfL2_diff : Differentiable ℝ fL2 :=
    hf_diff.comp hofLp_bd.differentiable
  let p : H := WithLp.toLp 2 (x, u)
  let q : H := WithLp.toLp 2 (y, v)
  have hsub := hfL2_conv.inner_gradient_sub_le (hfL2_diff p) q
  have htoLp_bd : IsBoundedLinearMap ℝ
      (fun pair : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        (WithLp.toLp 2 pair : H)) := by
    refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ⟨2, zero_lt_two, fun pair ↦ ?_⟩⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    have h1 : ‖pair.1‖ ≤ ‖pair‖ := le_max_left _ _
    have h2 : ‖pair.2‖ ≤ ‖pair‖ := le_max_right _ _
    nlinarith [norm_nonneg pair.1, norm_nonneg pair.2, norm_nonneg pair]
  have hfL2_deriv : ∀ w : H, fderiv ℝ fL2 p w = ⟪gradient fL2 p, w⟫_ℝ := fun w ↦ by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  have hgrad_x : (gradient fL2 p).ofLp.1 = augGradState f x u := by
    have hcomp : HasGradientAt (fun z ↦ f (z, u)) (gradient fL2 p).ofLp.1 x := by
      have hpair : HasFDerivAt (fun z ↦ (z, u))
          (ContinuousLinearMap.inl ℝ
            (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
      have h1 := (hfL2_diff p).hasFDerivAt.comp x (htoLp_bd.hasFDerivAt.comp x hpair)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine h1.congr_fderiv ?_
      ext dx
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, hfL2_deriv, InnerProductSpace.toDual_apply_apply,
        WithLp.prod_inner_apply]
      change ⟪(gradient fL2 p).ofLp.1, dx⟫_ℝ + ⟪(gradient fL2 p).ofLp.2, 0⟫_ℝ =
        ⟪(gradient fL2 p).ofLp.1, dx⟫_ℝ
      rw [inner_zero_right, add_zero]
    exact hcomp.gradient.symm
  have hgrad_u : (gradient fL2 p).ofLp.2 = augGradInput f x u := by
    have hcomp : HasGradientAt (fun w ↦ f (x, w)) (gradient fL2 p).ofLp.2 u := by
      have hpair : HasFDerivAt (fun w ↦ (x, w))
          (ContinuousLinearMap.inr ℝ
            (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))) u :=
        (hasFDerivAt_const x u).prodMk (hasFDerivAt_id u)
      have h1 := (hfL2_diff p).hasFDerivAt.comp u (htoLp_bd.hasFDerivAt.comp u hpair)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine h1.congr_fderiv ?_
      ext du
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, hfL2_deriv, InnerProductSpace.toDual_apply_apply,
        WithLp.prod_inner_apply]
      change ⟪(gradient fL2 p).ofLp.1, 0⟫_ℝ + ⟪(gradient fL2 p).ofLp.2, du⟫_ℝ =
        ⟪(gradient fL2 p).ofLp.2, du⟫_ℝ
      rw [inner_zero_right, zero_add]
    exact hcomp.gradient.symm
  change ⟪gradient fL2 p, q - p⟫_ℝ ≤ fL2 q - fL2 p at hsub
  rw [WithLp.prod_inner_apply, hgrad_x, hgrad_u] at hsub
  have hyx : (q - p).ofLp.1 = -(x - y) := by change y - x = -(x - y); abel
  have hvu : (q - p).ofLp.2 = -(u - v) := by change v - u = -(u - v); abel
  rw [hyx, hvu, inner_neg_right, inner_neg_right] at hsub
  dsimp only [fL2, p, q] at hsub
  linarith

private lemma aug_sum_one_sub_pow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - γ) ^ t ≤ 1 / γ := by
  have hgeom : Summable (fun t : ℕ ↦ (1 - γ) ^ t) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0)
  have hle : ∑ t ∈ Finset.range T, (1 - γ) ^ t ≤ ∑' t : ℕ, (1 - γ) ^ t :=
    hgeom.sum_le_tsum (Finset.range T) fun t _ ↦ pow_nonneg (sub_nonneg.mpr hγ1) t
  have htsum : ∑' t : ℕ, (1 - γ) ^ t = 1 / γ := by
    rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hγ1) (sub_lt_self 1 hγ0), sub_sub_cancel, one_div]
  exact hle.trans_eq htsum

private lemma aug_sum_add_one_mul_one_sub_pow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (T : ℕ) :
    ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * (1 - γ) ^ τ ≤ 1 / γ ^ 2 := by
  set r : ℝ := 1 - γ
  have hr0 : 0 ≤ r := sub_nonneg.mpr hγ1
  have hshift : ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ (τ + 1) =
      (∑ τ ∈ Finset.range T, (τ : ℝ) * r ^ τ) + (T : ℝ) * r ^ T := by
    have h1 : ∑ τ ∈ Finset.range (T + 1), (τ : ℝ) * r ^ τ =
        ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ (τ + 1) := by
      rw [Finset.sum_range_succ']; simp
    have h2 : ∑ τ ∈ Finset.range (T + 1), (τ : ℝ) * r ^ τ =
        (∑ τ ∈ Finset.range T, (τ : ℝ) * r ^ τ) + (T : ℝ) * r ^ T := by
      rw [Finset.sum_range_succ]
    exact h1.symm.trans h2
  have hid : γ * ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ =
      (∑ τ ∈ Finset.range T, r ^ τ) - (T : ℝ) * r ^ T := by
    have hγr : γ = 1 - r := by dsimp only [r]; ring
    rw [hγr, Finset.mul_sum]
    have hsplit : ∑ τ ∈ Finset.range T, (1 - r) * (((τ : ℝ) + 1) * r ^ τ) =
        ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ -
          ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ (τ + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hsplit, hshift]
    have hdiff : ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ -
        ∑ τ ∈ Finset.range T, (τ : ℝ) * r ^ τ = ∑ τ ∈ Finset.range T, r ^ τ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun τ _ ↦ by ring
    linarith
  have hle1 : γ * ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ ≤ 1 / γ := by
    have htail : 0 ≤ (T : ℝ) * r ^ T := by positivity
    have hsum_le : ∑ τ ∈ Finset.range T, r ^ τ ≤ 1 / γ := aug_sum_one_sub_pow_le hγ0 hγ1 T
    linarith
  calc ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * (1 - γ) ^ τ
      = (γ * ∑ τ ∈ Finset.range T, ((τ : ℝ) + 1) * r ^ τ) / γ := by
          dsimp only [r]; field_simp [hγ0.ne']
    _ ≤ (1 / γ) / γ := div_le_div_of_nonneg_right hle1 hγ0.le
    _ = 1 / γ ^ 2 := by ring

end AugmentedHilbert

/-! ### Augmented OLC Rollout and Regret Bounds -/

section AugmentedOLC

variable {N M : ℕ}

/-- Coupled state and augmented steady-state iterate rollout `(x_t, (z_t, u_t))` for input-dependent
online linear control with step size `η`, initial state `x₁`, initial pair `p₀`, and disturbance
sequence `w`. -/
noncomputable def olcAugRollout (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) (p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))) :
    ℕ → EuclideanSpace ℝ (Fin N) ×
      WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))
  | 0 => (x₁, p₀)
  | t + 1 =>
      let prev := olcAugRollout A B U x₁ w f η p₀ t
      let xt := prev.1
      let pt := prev.2
      let ut := pt.ofLp.2
      (mulEuclidean A xt + mulEuclidean B ut + w t,
        Optimization.metricProj (augmentedSteadyStateSetL2 A B U)
          (pt - η • augGradient (f t) xt ut))

/-- Target-input pair `(z_t, u_t)` produced by `olcAugRollout`. -/
noncomputable def olcAugPair (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) (p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)))
    (t : ℕ) : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
  (olcAugRollout A B U x₁ w f η p₀ t).2

/-- Target state `z_t` produced by `olcAugRollout`. -/
noncomputable def olcAugTarget (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) (p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)))
    (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (olcAugPair A B U x₁ w f η p₀ t).ofLp.1

/-- Control input `u_t` produced by `olcAugRollout`. -/
noncomputable def olcAugInput (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) (p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)))
    (t : ℕ) : EuclideanSpace ℝ (Fin M) :=
  (olcAugPair A B U x₁ w f η p₀ t).ofLp.2

/-- System state `x_t` produced by `olcAugRollout`. -/
noncomputable def olcAugState (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) (p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)))
    (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (olcAugRollout A B U x₁ w f η p₀ t).1

/-- Identification of `olcAugPair` with `Optimization.ogdTraj` on `augmentedSteadyStateSetL2`. -/
theorem olcAugPair_eq_ogdTraj (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin M))) (x₁ : EuclideanSpace ℝ (Fin N))
    (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) (p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))) (t : ℕ) :
    olcAugPair A B U x₁ w f η p₀ t =
      Optimization.ogdTraj (augmentedSteadyStateSetL2 A B U) η p₀
        (fun s ↦ augGradient (f s) (olcAugState A B U x₁ w f η p₀ s)
          (olcAugInput A B U x₁ w f η p₀ s)) t := by
  induction t with
  | zero => rfl
  | succ s ih =>
      have hstep : olcAugPair A B U x₁ w f η p₀ (s + 1) =
          Optimization.metricProj (augmentedSteadyStateSetL2 A B U)
            (olcAugPair A B U x₁ w f η p₀ s -
              η • augGradient (f s) (olcAugState A B U x₁ w f η p₀ s)
                (olcAugInput A B U x₁ w f η p₀ s)) := rfl
      rw [hstep, ih, Optimization.ogdTraj_succ]

/-- Feasibility invariance: every iterate `(z_t, u_t)` lies in `augmentedSteadyStateSet A B U`. -/
theorem olcAugPair_mem {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin M))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) {p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))}
    (hp₀ : p₀.ofLp ∈ augmentedSteadyStateSet A B U) (t : ℕ) :
    (olcAugPair A B U x₁ w f η p₀ t).ofLp ∈ augmentedSteadyStateSet A B U := by
  rw [olcAugPair_eq_ogdTraj]
  exact Optimization.ogdTraj_mem (augmentedSteadyStateSetL2_isClosed A B hU_closed)
    (augmentedSteadyStateSetL2_convex A B hU_conv) η hp₀ _ t

/-- `olcAugState` coincides with `disturbedTraj` driven by `olcAugInput`. -/
theorem olcAugState_eq_disturbedTraj (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (U : Set (EuclideanSpace ℝ (Fin M)))
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (η : ℝ) (p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))) (t : ℕ) :
    olcAugState A B U x₁ w f η p₀ t =
      disturbedTraj A B x₁ (olcAugInput A B U x₁ w f η p₀) w t := by
  induction t with
  | zero => rfl
  | succ s ih =>
      have hstep : olcAugState A B U x₁ w f η p₀ (s + 1) =
          mulEuclidean A (olcAugState A B U x₁ w f η p₀ s) +
            mulEuclidean B (olcAugInput A B U x₁ w f η p₀ s) + w s := rfl
      rw [hstep, ih, disturbedTraj_succ]

/-- Multi-step drift bound `‖z_{t + τ} - z_t‖ ≤ τ * |η| * (L_u + L_x) * D` for the target
component of `olcAugRollout`. -/
theorem olcAugTarget_diff_le {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin M))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (x₁ : EuclideanSpace ℝ (Fin N)) (w : ℕ → EuclideanSpace ℝ (Fin N))
    {f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    (η : ℝ) {p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))}
    (hp₀ : p₀.ofLp ∈ augmentedSteadyStateSet A B U) {L_x L_u D : ℝ}
    (hLx : 0 ≤ L_x) (hLu : 0 ≤ L_u) (hD : 0 ≤ D)
    (hgrad : ∀ s,
      ‖augGradState (f s) (olcAugState A B U x₁ w f η p₀ s)
          (olcAugInput A B U x₁ w f η p₀ s)‖ ≤ L_x * D ∧
      ‖augGradInput (f s) (olcAugState A B U x₁ w f η p₀ s)
          (olcAugInput A B U x₁ w f η p₀ s)‖ ≤ L_u * D)
    (t τ : ℕ) :
    ‖olcAugTarget A B U x₁ w f η p₀ (t + τ) - olcAugTarget A B U x₁ w f η p₀ t‖ ≤
      (τ : ℝ) * |η| * ((L_u + L_x) * D) := by
  have hcomp_le : ‖olcAugTarget A B U x₁ w f η p₀ (t + τ) - olcAugTarget A B U x₁ w f η p₀ t‖ ≤
      ‖olcAugPair A B U x₁ w f η p₀ (t + τ) - olcAugPair A B U x₁ w f η p₀ t‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (olcAugPair A B U x₁ w f η p₀ (t + τ) - olcAugPair A B U x₁ w f η p₀ t).fst =
        olcAugTarget A B U x₁ w f η p₀ (t + τ) - olcAugTarget A B U x₁ w f η p₀ t := rfl
    rw [hfst]
    nlinarith [sq_nonneg
      ‖(olcAugPair A B U x₁ w f η p₀ (t + τ) - olcAugPair A B U x₁ w f η p₀ t).snd‖]
  refine hcomp_le.trans ?_
  rw [olcAugPair_eq_ogdTraj, olcAugPair_eq_ogdTraj]
  exact Optimization.norm_ogdTraj_add_sub_le
    (augmentedSteadyStateSetL2_isClosed A B hU_closed)
    (augmentedSteadyStateSetL2_convex A B hU_conv) η hp₀ t τ
    (fun s _ ↦ norm_augGradient_le hLx hLu hD (hgrad s).1 (hgrad s).2)

private lemma tracking_error_expansion {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} (x₁ : EuclideanSpace ℝ (Fin N))
    {u : ℕ → EuclideanSpace ℝ (Fin M)} {x z : ℕ → EuclideanSpace ℝ (Fin N)}
    (hx0 : x 0 = x₁) (huz : ∀ s, mulEuclidean (1 - A) (z s) = mulEuclidean B (u s))
    (hxsucc : ∀ s, x (s + 1) = mulEuclidean A (x s) + mulEuclidean B (u s)) (t : ℕ) :
    x t - z t =
      mulEuclidean (A ^ t) (x₁ - z t) +
        ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) := by
  have hstep : ∀ s, x (s + 1) - z (s + 1) = mulEuclidean A (x s - z s) + (z s - z (s + 1)) :=
    fun s ↦ by
      rw [hxsucc s, ← huz s, mulEuclidean_sub_matrix, sub_apply, mulEuclidean_one,
        ContinuousLinearMap.id_apply, map_sub]
      abel
  have h1 : ∀ k, x k - z k = mulEuclidean (A ^ k) (x₁ - z 0) +
      ∑ τ ∈ Finset.range k, mulEuclidean (A ^ τ) (z (k - 1 - τ) - z (k - τ)) := by
    intro k
    induction k with
    | zero => simp [hx0]
    | succ k ih =>
        rw [hstep k, ih, map_add, map_sum, mulEuclidean_pow_succ,
          ContinuousLinearMap.comp_apply, Finset.sum_range_succ']
        have hshift :
            ∑ τ ∈ Finset.range k,
              mulEuclidean A (mulEuclidean (A ^ τ) (z (k - 1 - τ) - z (k - τ))) =
              ∑ τ ∈ Finset.range k,
                mulEuclidean (A ^ (τ + 1)) (z (k + 1 - 1 - (τ + 1)) - z (k + 1 - (τ + 1))) := by
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          have hlt : τ < k := Finset.mem_range.mp hτ
          have hidx1 : k + 1 - 1 - (τ + 1) = k - 1 - τ := by omega
          have hidx2 : k + 1 - (τ + 1) = k - τ := by omega
          rw [hidx1, hidx2, mulEuclidean_pow_succ, ContinuousLinearMap.comp_apply]
        have hzero : z k - z (k + 1) =
            mulEuclidean (A ^ 0) (z (k + 1 - 1 - 0) - z (k + 1 - 0)) := by simp
        rw [hshift, hzero]
        abel
  rw [h1 t]
  let g : ℕ → EuclideanSpace ℝ (Fin N) := fun τ ↦ mulEuclidean (A ^ τ) (z (t - τ) - z t)
  have htel :
      ∑ τ ∈ Finset.range t,
          (mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ)) -
            mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t)) =
        mulEuclidean (A ^ t) (z 0 - z t) := by
    have hterm : ∀ τ ∈ Finset.range t,
        mulEuclidean (A ^ τ) (z (t - 1 - τ) - z (t - τ)) -
          mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) =
        g (τ + 1) - g τ := fun τ hτ ↦ by
      have hlt : τ < t := Finset.mem_range.mp hτ
      have hidx : t - (τ + 1) = t - 1 - τ := by omega
      have hpow_comm : A ^ τ * A = A ^ (τ + 1) := by rw [← pow_succ]
      dsimp only [g]
      rw [hidx, mul_sub, mul_one, hpow_comm, mulEuclidean_sub_matrix, sub_apply,
        map_sub, map_sub, map_sub, map_sub]
      abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub g t]
    simp [g]
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at htel
  rw [htel]
  have hinit : mulEuclidean (A ^ t) (x₁ - z 0) + mulEuclidean (A ^ t) (z 0 - z t) =
      mulEuclidean (A ^ t) (x₁ - z t) := by
    rw [← map_add]; congr 1; abel
  calc mulEuclidean (A ^ t) (x₁ - z 0) +
        (mulEuclidean (A ^ t) (z 0 - z t) +
          ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t))
      = (mulEuclidean (A ^ t) (x₁ - z 0) + mulEuclidean (A ^ t) (z 0 - z t)) +
          ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) := by abel
    _ = mulEuclidean (A ^ t) (x₁ - z t) +
          ∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A)) (z (t - 1 - τ) - z t) := by
        rw [hinit]

/-- **Input-Dependent Undisturbed Regret Bound**: running the
augmented projected-OGD rollout on `augmentedSteadyStateSet A B U` with step size
`η = 2 * γ / ((L_u + L_x) * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))` achieves steady-state
state-input regret at most
`(2 * (L_u + L_x) * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ)`. -/
theorem appendixA_undisturbed_inputDependentRegret_bound
    {A : Matrix (Fin N) (Fin N) ℝ} (B : Matrix (Fin N) (Fin M) ℝ)
    {U : Set (EuclideanSpace ℝ (Fin M))} {κ γ D L_x L_u : ℝ}
    (hA : Matrix.IsStrongStable A κ γ) (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (x₁ : EuclideanSpace ℝ (Fin N))
    {p₀ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))}
    (hp₀ : p₀.ofLp ∈ augmentedSteadyStateSet A B U)
    (hD_traj : ∀ u' : ℕ → EuclideanSpace ℝ (Fin M), (∀ t, u' t ∈ U) →
      ∀ t, ‖undisturbedTraj A B x₁ u' t‖ ≤ D)
    (hD_pair : ∀ q ∈ augmentedSteadyStateSetL2 A B U, ‖p₀ - q‖ ≤ 2 * D)
    {f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_diff : ∀ t, Differentiable ℝ (f t))
    (hLx : 0 ≤ L_x) (hLu : 0 ≤ L_u)
    (hf_grad_x : ∀ t x u, ‖x‖ ≤ D → u ∈ U → ‖augGradState (f t) x u‖ ≤ L_x * D)
    (hf_grad_u : ∀ t x u, ‖x‖ ≤ D → u ∈ U → ‖augGradInput (f t) x u‖ ≤ L_u * D)
    (T : ℕ) :
    let η := 2 * γ / ((L_u + L_x) * Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)))
    inputDependentRegret A B U f
      (olcAugState A B U x₁ 0 f η p₀) (olcAugInput A B U x₁ 0 f η p₀) T ≤
      (2 * (L_u + L_x) * D ^ 2 / γ) * (Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2)) + κ) := by
  intro η
  have hκ : 0 < κ := hA.pos_kappa
  have hγ : 0 < γ := hA.pos_gamma
  have hx₁ : ‖x₁‖ ≤ D := by
    have := hD_traj (olcAugInput A B U x₁ 0 f η p₀)
      (fun s ↦ (olcAugPair_mem hU_closed hU_conv x₁ 0 f η hp₀ s).1) 0
    simpa using this
  have hD0 : 0 ≤ D := (norm_nonneg x₁).trans hx₁
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · have himg : (fun p ↦ ∑ t ∈ Finset.range 0, f t p) '' augmentedSteadyStateSet A B U = {0} := by
      ext y
      simp only [Finset.range_zero, Finset.sum_empty, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨p₀.ofLp, hp₀, hy.symm⟩⟩
    rw [inputDependentRegret_def, himg, csInf_singleton]
    simp only [Finset.range_zero, Finset.sum_empty, sub_self]
    positivity
  have hgrad_step : ∀ s,
      ‖augGradState (f s) (olcAugState A B U x₁ 0 f η p₀ s)
          (olcAugInput A B U x₁ 0 f η p₀ s)‖ ≤ L_x * D ∧
      ‖augGradInput (f s) (olcAugState A B U x₁ 0 f η p₀ s)
          (olcAugInput A B U x₁ 0 f η p₀ s)‖ ≤ L_u * D := fun s ↦ by
    have hu_mem : olcAugInput A B U x₁ 0 f η p₀ s ∈ U :=
      (olcAugPair_mem hU_closed hU_conv x₁ 0 f η hp₀ s).1
    have hx_norm : ‖olcAugState A B U x₁ 0 f η p₀ s‖ ≤ D := by
      rw [olcAugState_eq_disturbedTraj, ← undisturbedTraj_def]
      exact hD_traj _ (fun t ↦ (olcAugPair_mem hU_closed hU_conv x₁ 0 f η hp₀ t).1) s
    exact ⟨hf_grad_x s _ _ hx_norm hu_mem, hf_grad_u s _ _ hx_norm hu_mem⟩
  rcases eq_or_lt_of_le (add_nonneg hLu hLx) with hLsum_zero | hLsum_pos
  · refine inputDependentRegret_le_of_forall B hA.isUnit_one_sub hU_ne hU_closed hU_bdd
      (fun t ↦ (hf_diff t).continuous) _ _ T fun ⟨xStar, uStar⟩ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_nonpos fun t _ ↦ ?_).trans (by positivity)
    have hx0 : augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
        (olcAugInput A B U x₁ 0 f η p₀ t) = 0 :=
      norm_le_zero_iff.mp ((hgrad_step t).1.trans (by nlinarith))
    have hu0 : augGradInput (f t) (olcAugState A B U x₁ 0 f η p₀ t)
        (olcAugInput A B U x₁ 0 f η p₀ t) = 0 :=
      norm_le_zero_iff.mp ((hgrad_step t).2.trans (by nlinarith))
    have hsub := convex_sub_inner_augGradient_le (hf_conv t) (hf_diff t)
      (olcAugState A B U x₁ 0 f η p₀ t) xStar (olcAugInput A B U x₁ 0 f η p₀ t) uStar
    rw [hx0, hu0, inner_zero_left, inner_zero_left] at hsub
    linarith
  · set Lsum : ℝ := L_u + L_x
    set S : ℝ := Real.sqrt ((T : ℝ) * (1 + 4 * κ ^ 2))
    have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    have hquad_pos : 0 < (T : ℝ) * (1 + 4 * κ ^ 2) := by positivity
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hquad_pos
    have hη_pos : 0 < η := by dsimp [η]; positivity
    refine inputDependentRegret_le_of_forall B hA.isUnit_one_sub hU_ne hU_closed hU_bdd
      (fun t ↦ (hf_diff t).continuous) _ _ T fun ⟨xStar, uStar⟩ hpStar ↦ ?_
    let qStar : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
      WithLp.toLp 2 (xStar, uStar)
    have hqStar : qStar ∈ augmentedSteadyStateSetL2 A B U := hpStar
    let g : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
      fun t ↦ augGradient (f t) (olcAugState A B U x₁ 0 f η p₀ t)
        (olcAugInput A B U x₁ 0 f η p₀ t)
    have hg_norm : ∀ t < T, ‖g t‖ ≤ Lsum * D := fun t _ ↦
      norm_augGradient_le hLx hLu hD0 (hgrad_step t).1 (hgrad_step t).2
    have hogd :
        ∑ t ∈ Finset.range T,
          (⟪augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
              (olcAugInput A B U x₁ 0 f η p₀ t),
            olcAugTarget A B U x₁ 0 f η p₀ t - xStar⟫_ℝ +
           ⟪augGradInput (f t) (olcAugState A B U x₁ 0 f η p₀ t)
              (olcAugInput A B U x₁ 0 f η p₀ t),
            olcAugInput A B U x₁ 0 f η p₀ t - uStar⟫_ℝ) ≤
          (2 * D) ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * (Lsum * D) ^ 2 := by
      have hinner_eq : ∀ t,
          ⟪augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
              (olcAugInput A B U x₁ 0 f η p₀ t),
            olcAugTarget A B U x₁ 0 f η p₀ t - xStar⟫_ℝ +
          ⟪augGradInput (f t) (olcAugState A B U x₁ 0 f η p₀ t)
              (olcAugInput A B U x₁ 0 f η p₀ t),
            olcAugInput A B U x₁ 0 f η p₀ t - uStar⟫_ℝ =
          ⟪g t, Optimization.ogdTraj (augmentedSteadyStateSetL2 A B U) η p₀ g t - qStar⟫_ℝ := by
        intro t
        rw [← olcAugPair_eq_ogdTraj, WithLp.prod_inner_apply]
        rfl
      simp_rw [hinner_eq]
      exact Optimization.ogd_linear_regret_const_bound_le
        (augmentedSteadyStateSetL2_isClosed A B hU_closed)
        (augmentedSteadyStateSetL2_convex A B hU_conv) hη_pos hqStar (hD_pair qStar hqStar) hg_norm
    have hxt_norm : ∀ t,
        ‖olcAugState A B U x₁ 0 f η p₀ t - olcAugTarget A B U x₁ 0 f η p₀ t‖ ≤
          2 * D * κ * (1 - γ) ^ t + 2 * η * κ ^ 2 * (Lsum * D) / γ ^ 2 := fun t ↦ by
      have hexp := tracking_error_expansion x₁
        (x := olcAugState A B U x₁ 0 f η p₀) (z := olcAugTarget A B U x₁ 0 f η p₀) rfl
        (fun s ↦ (mem_augmentedSteadyStateSet_iff_mulEuclidean_one_sub A B U _).mp
          (olcAugPair_mem hU_closed hU_conv x₁ 0 f η hp₀ s) |>.2)
        (fun s ↦ by
          change mulEuclidean A (olcAugState A B U x₁ 0 f η p₀ s) +
              mulEuclidean B (olcAugInput A B U x₁ 0 f η p₀ s) + 0 =
            mulEuclidean A (olcAugState A B U x₁ 0 f η p₀ s) +
              mulEuclidean B (olcAugInput A B U x₁ 0 f η p₀ s)
          rw [add_zero]) t
      rw [hexp]
      have hzt_mem : olcAugTarget A B U x₁ 0 f η p₀ t ∈ steadyStateSet A B U := by
        have hm := olcAugPair_mem hU_closed hU_conv x₁ 0 f η hp₀ t
        exact (mem_steadyStateSet_iff A B U _).mpr ⟨olcAugInput A B U x₁ 0 f η p₀ t, hm.1, hm.2⟩
      have hzt_norm : ‖olcAugTarget A B U x₁ 0 f η p₀ t‖ ≤ D :=
        norm_le_of_mem_steadyStateSet hA hD_traj _ hzt_mem
      have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hA.gamma_le_one
      have hinit : ‖mulEuclidean (A ^ t) (x₁ - olcAugTarget A B U x₁ 0 f η p₀ t)‖ ≤
          2 * D * κ * (1 - γ) ^ t := by
        calc ‖mulEuclidean (A ^ t) (x₁ - olcAugTarget A B U x₁ 0 f η p₀ t)‖
            ≤ ‖A ^ t‖ * ‖x₁ - olcAugTarget A B U x₁ 0 f η p₀ t‖ := norm_mulEuclidean_le _ _
          _ ≤ (κ * (1 - γ) ^ t) * (‖x₁‖ + ‖olcAugTarget A B U x₁ 0 f η p₀ t‖) :=
              mul_le_mul (hA.l2_opNorm_pow_le t) (norm_sub_le _ _) (norm_nonneg _)
                (mul_nonneg hκ.le (pow_nonneg h1γ t))
          _ ≤ (κ * (1 - γ) ^ t) * (D + D) :=
              mul_le_mul_of_nonneg_left (add_le_add hx₁ hzt_norm)
                (mul_nonneg hκ.le (pow_nonneg h1γ t))
          _ = 2 * D * κ * (1 - γ) ^ t := by ring
      have hterm : ∀ τ ∈ Finset.range t,
          ‖mulEuclidean (A ^ τ * (1 - A))
            (olcAugTarget A B U x₁ 0 f η p₀ (t - 1 - τ) -
              olcAugTarget A B U x₁ 0 f η p₀ t)‖ ≤
            (2 * η * κ ^ 2 * (Lsum * D)) * (((τ : ℝ) + 1) * (1 - γ) ^ τ) := fun τ hτ ↦ by
        have hlt : τ < t := Finset.mem_range.mp hτ
        have hstep_idx : (t - 1 - τ) + (τ + 1) = t := by omega
        have hdrift := olcAugTarget_diff_le hU_closed hU_conv x₁ 0 η hp₀ hLx hLu hD0 hgrad_step
          (t - 1 - τ) (τ + 1)
        rw [hstep_idx, norm_sub_rev, abs_of_nonneg hη_pos.le, Nat.cast_add, Nat.cast_one] at hdrift
        have hmat : ‖A ^ τ * (1 - A)‖ ≤ 2 * κ ^ 2 * (1 - γ) ^ τ :=
          (Matrix.l2_opNorm_mul _ _).trans
            ((mul_le_mul (hA.l2_opNorm_pow_le τ) hA.l2_opNorm_one_sub_le (norm_nonneg _)
              (mul_nonneg hκ.le (pow_nonneg h1γ τ))).trans_eq (by ring))
        calc ‖mulEuclidean (A ^ τ * (1 - A)) _‖
            ≤ ‖A ^ τ * (1 - A)‖ * ‖_‖ := norm_mulEuclidean_le _ _
          _ ≤ (2 * κ ^ 2 * (1 - γ) ^ τ) * (((τ : ℝ) + 1) * η * (Lsum * D)) :=
              mul_le_mul hmat hdrift (norm_nonneg _) (by positivity)
          _ = (2 * η * κ ^ 2 * (Lsum * D)) * (((τ : ℝ) + 1) * (1 - γ) ^ τ) := by ring
      have hsum :
          ‖∑ τ ∈ Finset.range t, mulEuclidean (A ^ τ * (1 - A))
            (olcAugTarget A B U x₁ 0 f η p₀ (t - 1 - τ) -
              olcAugTarget A B U x₁ 0 f η p₀ t)‖ ≤
            2 * η * κ ^ 2 * (Lsum * D) / γ ^ 2 := by
        calc ‖∑ τ ∈ Finset.range t, _‖
            ≤ ∑ τ ∈ Finset.range t,
                (2 * η * κ ^ 2 * (Lsum * D)) * (((τ : ℝ) + 1) * (1 - γ) ^ τ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ = (2 * η * κ ^ 2 * (Lsum * D)) *
                ∑ τ ∈ Finset.range t, ((τ : ℝ) + 1) * (1 - γ) ^ τ := by rw [← Finset.mul_sum]
          _ ≤ (2 * η * κ ^ 2 * (Lsum * D)) * (1 / γ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (aug_sum_add_one_mul_one_sub_pow_le hA.pos_gamma hA.gamma_le_one t) (by positivity)
          _ = 2 * η * κ ^ 2 * (Lsum * D) / γ ^ 2 := mul_one_div _ _
      exact (norm_add_le _ _).trans (add_le_add hinit hsum)
    have htrack_term : ∀ t ∈ Finset.range T,
        ⟪augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
            (olcAugInput A B U x₁ 0 f η p₀ t),
          olcAugState A B U x₁ 0 f η p₀ t - olcAugTarget A B U x₁ 0 f η p₀ t⟫_ℝ ≤
          (2 * Lsum * D ^ 2 * κ) * (1 - γ) ^ t +
            2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 / γ ^ 2 := fun t _ ↦ by
      have hgx : ‖augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
          (olcAugInput A B U x₁ 0 f η p₀ t)‖ ≤ Lsum * D :=
        (hgrad_step t).1.trans (mul_le_mul_of_nonneg_right (by linarith) hD0)
      calc ⟪_, _⟫_ℝ
          ≤ ‖augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
              (olcAugInput A B U x₁ 0 f η p₀ t)‖ *
            ‖olcAugState A B U x₁ 0 f η p₀ t - olcAugTarget A B U x₁ 0 f η p₀ t‖ :=
            real_inner_le_norm _ _
        _ ≤ (Lsum * D) *
              (2 * D * κ * (1 - γ) ^ t + 2 * η * κ ^ 2 * (Lsum * D) / γ ^ 2) :=
            mul_le_mul hgx (hxt_norm t) (norm_nonneg _) (by positivity)
        _ = (2 * Lsum * D ^ 2 * κ) * (1 - γ) ^ t +
              2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 / γ ^ 2 := by ring
    have htrack :
        ∑ t ∈ Finset.range T,
          ⟪augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
              (olcAugInput A B U x₁ 0 f η p₀ t),
            olcAugState A B U x₁ 0 f η p₀ t - olcAugTarget A B U x₁ 0 f η p₀ t⟫_ℝ ≤
          2 * Lsum * D ^ 2 * κ / γ + 2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2 := by
      calc ∑ t ∈ Finset.range T, _
          ≤ ∑ t ∈ Finset.range T,
              ((2 * Lsum * D ^ 2 * κ) * (1 - γ) ^ t +
                2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 / γ ^ 2) := Finset.sum_le_sum htrack_term
        _ = (2 * Lsum * D ^ 2 * κ) * (∑ t ∈ Finset.range T, (1 - γ) ^ t) +
              (T : ℝ) * (2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 / γ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
        _ ≤ (2 * Lsum * D ^ 2 * κ) * (1 / γ) +
              (T : ℝ) * (2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 / γ ^ 2) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (aug_sum_one_sub_pow_le hA.pos_gamma hA.gamma_le_one T)
                (by positivity))
              le_rfl
        _ = 2 * Lsum * D ^ 2 * κ / γ + 2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2 := by
            ring
    have htotal :
        ∑ t ∈ Finset.range T,
            f t (olcAugState A B U x₁ 0 f η p₀ t, olcAugInput A B U x₁ 0 f η p₀ t) -
          ∑ t ∈ Finset.range T, f t (xStar, uStar) ≤
          ((2 * D) ^ 2 / (2 * η) + (η / 2) * (T : ℝ) * (Lsum * D) ^ 2) +
            (2 * Lsum * D ^ 2 * κ / γ +
              2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      have hstep_conv : ∀ t ∈ Finset.range T,
          f t (olcAugState A B U x₁ 0 f η p₀ t, olcAugInput A B U x₁ 0 f η p₀ t) -
            f t (xStar, uStar) ≤
            (⟪augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
                (olcAugInput A B U x₁ 0 f η p₀ t),
              olcAugTarget A B U x₁ 0 f η p₀ t - xStar⟫_ℝ +
             ⟪augGradInput (f t) (olcAugState A B U x₁ 0 f η p₀ t)
                (olcAugInput A B U x₁ 0 f η p₀ t),
              olcAugInput A B U x₁ 0 f η p₀ t - uStar⟫_ℝ) +
            ⟪augGradState (f t) (olcAugState A B U x₁ 0 f η p₀ t)
                (olcAugInput A B U x₁ 0 f η p₀ t),
              olcAugState A B U x₁ 0 f η p₀ t - olcAugTarget A B U x₁ 0 f η p₀ t⟫_ℝ :=
        fun t _ ↦ by
          have hsub := convex_sub_inner_augGradient_le (hf_conv t) (hf_diff t)
            (olcAugState A B U x₁ 0 f η p₀ t) xStar (olcAugInput A B U x₁ 0 f η p₀ t) uStar
          have hsplit : olcAugState A B U x₁ 0 f η p₀ t - xStar =
              (olcAugTarget A B U x₁ 0 f η p₀ t - xStar) +
                (olcAugState A B U x₁ 0 f η p₀ t - olcAugTarget A B U x₁ 0 f η p₀ t) := by abel
          rw [hsplit, inner_add_right] at hsub
          linarith
      exact (Finset.sum_le_sum hstep_conv).trans
        (by rw [Finset.sum_add_distrib]; exact add_le_add hogd htrack)
    have hγ_sq : γ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hA.pos_gamma.le hA.gamma_le_one 2
    have hη_term :
        (η / 2) * (T : ℝ) * (Lsum * D) ^ 2 +
            2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2 ≤
          η * Lsum ^ 2 * D ^ 2 * (T : ℝ) * (1 + 4 * κ ^ 2) / (2 * γ ^ 2) := by
      have hdiff :
          η * Lsum ^ 2 * D ^ 2 * (T : ℝ) * (1 + 4 * κ ^ 2) / (2 * γ ^ 2) -
            ((η / 2) * (T : ℝ) * (Lsum * D) ^ 2 +
              2 * η * κ ^ 2 * Lsum ^ 2 * D ^ 2 * (T : ℝ) / γ ^ 2) =
            η * Lsum ^ 2 * D ^ 2 * (T : ℝ) * (1 - γ ^ 2) / (2 * γ ^ 2) := by
        field_simp [hγ.ne']
        ring
      have h1γ2 : 0 ≤ 1 - γ ^ 2 := sub_nonneg.mpr hγ_sq
      have hnonneg : 0 ≤ η * Lsum ^ 2 * D ^ 2 * (T : ℝ) * (1 - γ ^ 2) / (2 * γ ^ 2) := by
        positivity
      linarith
    have hS_sq : S ^ 2 = (T : ℝ) * (1 + 4 * κ ^ 2) := Real.sq_sqrt hquad_pos.le
    have halg :
        2 * D ^ 2 / η + η * Lsum ^ 2 * D ^ 2 * (T : ℝ) * (1 + 4 * κ ^ 2) / (2 * γ ^ 2) +
            2 * Lsum * D ^ 2 * κ / γ =
          (2 * Lsum * D ^ 2 / γ) * (S + κ) := by
      have hprod : (T : ℝ) * (1 + 4 * κ ^ 2) = S ^ 2 := hS_sq.symm
      rw [mul_assoc (η * Lsum ^ 2 * D ^ 2) (T : ℝ) (1 + 4 * κ ^ 2), hprod]
      dsimp only [η, S, Lsum]
      field_simp [hγ.ne', hLsum_pos.ne', hS_pos.ne']
      ring
    have hinit_term : (2 * D) ^ 2 / (2 * η) = 2 * D ^ 2 / η := by ring
    dsimp only [Lsum] at htotal hη_term halg
    linarith

/-- Disturbance-shifted nominal input-dependent cost `g_t(x̄, u) = f_t(x̄ + x_t^d, u)`. -/
def nominalInputCost
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (xd : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) : ℝ :=
  f t (p.1 + xd t, p.2)

/-- Superposition equivalence for input-dependent costs: the cumulative cost along any disturbed
trajectory `x` equals the cumulative nominal cost along `xBar` where `x_t = xBar_t + x_t^d`. -/
theorem appendixA_disturbed_inputDependent_equivalence
    (f : ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) → ℝ)
    (xd : ℕ → EuclideanSpace ℝ (Fin N))
    {x xBar : ℕ → EuclideanSpace ℝ (Fin N)} (u : ℕ → EuclideanSpace ℝ (Fin M))
    (hx : ∀ t, x t = xBar t + xd t) (T : ℕ) :
    ∑ t ∈ Finset.range T, f t (x t, u t) =
      ∑ t ∈ Finset.range T, nominalInputCost f xd t (xBar t, u t) :=
  Finset.sum_congr rfl fun t _ ↦ by simp [nominalInputCost, hx t]

end AugmentedOLC

end Papers.arxiv_2504_16581
