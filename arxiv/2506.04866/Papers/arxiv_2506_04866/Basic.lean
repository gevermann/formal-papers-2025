module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Pletnev, "On the construction of a
   gradient method of quadratic optimization, optimal from the point of view of minimizing the
   distance to the exact solution", arXiv:2506.04866 (v1), https://arxiv.org/abs/2506.04866.
   Original paper copyright (c) 2025 N. V. Pletnev (© 2025 г. Н.В. Плетнев), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LandweberRegularization
public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap

/-!
# Continuous Affine Quadratic Optimization, Polyak Minorants, Composite Misfit, and Krylov Setup

This module formalizes the foundational operator-equation, quadratic-misfit, Polyak-minorant,
composite-objective, Krylov-subspace, and constant-step gradient-descent constructions of
N. V. Pletnev, *On the construction of a gradient method of quadratic optimization, optimal from
the point of view of minimizing the distance to the exact solution* (`arXiv:2506.04866v1`,
Sections 1, 2, 3.4, and the operator/Krylov setup of Section 4), under standard Lean axioms.

## Main declarations

* **Section 1 — Continuous affine equations, quadratic misfit, gradient, and Lipschitz bound**:
  `apply_sub_apply`, `forall_apply_eq_iff_eq_iff_injective`, `ker_gramOp_contLinear_eq_bot_iff`,
  `ker_gramOp_contLinear_eq_bot_of_injective`, `quadMisfit`, `quadMisfit_eq_affineMisfit`,
  `convexOn_quadMisfit`, `quadMisfit_eq_quadratic_expansion`,
  `quadMisfit_ne_unhalved_quadratic_expansion`, `quadMisfit_eq_half_norm_contLinear_sub_sq`,
  `quadMisfit_eq_half_inner_gramOp_sub`, `hasGradientAt_quadMisfit`, `gradient_quadMisfit`,
  `gradient_quadMisfit_sub`, `gradient_quadMisfit_eq_add`, `gradient_quadMisfit_eq_gramOp_sub`,
  `inner_sub_gradient_quadMisfit`, `gradient_quadMisfit_eq_zero_iff_of_eq`, `quadLipConst`,
  `quadLipConst_eq_opNorm_gramOp`, `quadLipConst_pos_of_injective`,
  `norm_gradient_quadMisfit_sub_le`, `lipschitzWith_gradient_quadMisfit`,
  `norm_gradient_quadMisfit_sq_le`, `div_two_mul_quadLipConst_le_quadMisfit`.
* **Section 2 — Polyak minorant method**:
  `quadLinearMinorant`, `quadMisfit_sub_quadLinearMinorant`, `quadLinearMinorant_le_quadMisfit`,
  `quadPolyakStep`, `quadPolyakStep_eq_polyakStep`, `quadLinearMinorant_quadPolyakStep`,
  `norm_quadPolyakStep_sub_sq`.
* **Section 3.4 — Composite quadratic objective and isometric `PiLp 2` reduction**:
  `compositeQuadMisfit`, `piLpAffine`, `piLpTarget`, `quadMisfit_piLpAffine`,
  `piLpAffine_eq_piLpTarget_iff`, `injective_contLinear_piLpAffine_iff`,
  `adjoint_contLinear_piLpAffine_apply`, `gramOp_contLinear_piLpAffine_apply`,
  `hasGradientAt_compositeQuadMisfit`, `gradient_compositeQuadMisfit`,
  `inner_sub_gradient_compositeQuadMisfit`, `isCompactOperator_contLinear_piLpAffine`.
* **Section 4 setup — Problem Krylov subspaces and constant-step gradient descent**:
  `quadKrylovSubspace`, `gradDescentStep`, `gradDescentIter`,
  `gradDescentIter_sub_mem_quadKrylovSubspace`, `gradDescentIter_sub_eq_pow_sub`.

## Source correspondence

Read against `arXiv:2506.04866v1` (`main.tex`):

* Section 1, and Lipschitz bound (`main.tex`
  lines 58–83): `apply_sub_apply`, `forall_apply_eq_iff_eq_iff_injective`, `quadMisfit`,
  `hasGradientAt_quadMisfit`, `gradient_quadMisfit`, `quadLipConst`,
  `norm_gradient_quadMisfit_sub_le`.
* Section 2, `\label{polyak_method}` (`main.tex` lines 91–98): `quadLinearMinorant`,
  `quadPolyakStep`, `quadPolyakStep_eq_polyakStep`, `quadLinearMinorant_quadPolyakStep`,
  `norm_quadPolyakStep_sub_sq`.
* Section 3.2, `\label{sqal_q_qs_nabla}` and Section 3.3, `\label{sqal_q_qs_nabla_multi}`:
  `inner_sub_gradient_quadMisfit`.
* Section 3.4, `\label{Jq_complex}` (`main.tex` lines 359–376): `compositeQuadMisfit`,
  `piLpAffine`, `piLpTarget`, `quadMisfit_piLpAffine`, `gradient_compositeQuadMisfit`,
  `inner_sub_gradient_compositeQuadMisfit`, `isCompactOperator_contLinear_piLpAffine`.
* Section 4, Krylov subspace definition and quadratic expansion around `q₀` (`main.tex` lines
  387–392, 418, 469): `gradient_quadMisfit_eq_add`, `quadMisfit_eq_quadratic_expansion`,
  `norm_gradient_quadMisfit_sq_le`, `div_two_mul_quadLipConst_le_quadMisfit`,
  `quadKrylovSubspace`, `gradDescentStep`, `gradDescentIter`,
  `gradDescentIter_sub_mem_quadKrylovSubspace`.

## Formalization Notes

* **Constant term in the quadratic expansion around `q₀` (`arXiv:2506.04866v1`, Section 4,
  `main.tex` line 389)**: the displayed expansion writes `+ ‖A q₀ - f‖ ^ 2` rather than
  `+ (1 / 2) * ‖A q₀ - f‖ ^ 2`; evaluating at `q = q₀` when `A q₀ ≠ f` differs by a factor of `2`
  (`quadMisfit_ne_unhalved_quadratic_expansion`). `quadMisfit_eq_quadratic_expansion` restores the
  `(1 / 2)` factor.
-/

public section

namespace Papers.arxiv_2506_04866

open Filter Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Continuous Affine Operator Equation, Quadratic Misfit, Gradient, and Lipschitz Bound -/

section AffineEquationAndMisfit

variable {H F : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a continuous affine operator `A : H →ᴬ[ℝ] F` between real normed spaces, the difference of
values `A q - A q'` equals the bounded linear part `A.contLinear` applied to `q - q'`. -/
theorem apply_sub_apply (A : H →ᴬ[ℝ] F) (q q' : H) :
    A q - A q' = A.contLinear (q - q') :=
  (A.contLinear_apply_vsub q q').symm

/-- Given an exact solution `A q_star = f`, `q_star` is the unique solution to `A q = f` if and
only if the bounded linear part `A.contLinear` is injective. -/
theorem forall_apply_eq_iff_eq_iff_injective {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) :
    (∀ q, A q = f ↔ q = q_star) ↔ Function.Injective A.contLinear := by
  constructor
  · intro huniq v₁ v₂ hv
    have hq : A (q_star + (v₁ - v₂)) = f := by
      have hdiff := apply_sub_apply A (q_star + (v₁ - v₂)) q_star
      rw [add_sub_cancel_left, map_sub, hv, sub_self, hq_star, sub_eq_zero] at hdiff
      exact hdiff
    have heq := (huniq (q_star + (v₁ - v₂))).mp hq
    exact sub_eq_zero.mp (add_eq_left.mp heq)
  · intro hinj q
    refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hq_star⟩
    have h0 : A.contLinear (q - q_star) = A.contLinear 0 := by
      rw [← apply_sub_apply, hq, hq_star, sub_self, map_zero]
    exact sub_eq_zero.mp (hinj h0)

/-- The quadratic misfit functional `(1 / 2) * ‖A q - f‖ ^ 2` associated with the affine operator
equation `A q = f`. -/
noncomputable def quadMisfit (A : H →ᴬ[ℝ] F) (f : F) (q : H) : ℝ :=
  (1 / 2 : ℝ) * ‖A q - f‖ ^ 2

theorem quadMisfit_def (A : H →ᴬ[ℝ] F) (f : F) :
    quadMisfit A f = fun q ↦ (1 / 2 : ℝ) * ‖A q - f‖ ^ 2 := by rfl

@[simp, grind =]
theorem quadMisfit_apply (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    quadMisfit A f q = (1 / 2 : ℝ) * ‖A q - f‖ ^ 2 := by rfl

/-- The quadratic misfit `quadMisfit A f q` is nonnegative everywhere. -/
theorem quadMisfit_nonneg (A : H →ᴬ[ℝ] F) (f : F) (q : H) : 0 ≤ quadMisfit A f q := by
  rw [quadMisfit_apply]; positivity

/-- Bridge from `quadMisfit` to `ContinuousLinearMap.affineMisfit` using the base-point
decomposition `A q = A 0 + A.contLinear q`. -/
theorem quadMisfit_eq_affineMisfit (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    quadMisfit A f q = A.contLinear.affineMisfit (A 0) f q := by
  rw [quadMisfit_apply, ContinuousLinearMap.affineMisfit_apply]
  have hdecomp : A 0 + A.contLinear q = A q := by
    simpa only [sub_zero, add_sub_cancel] using (congrArg (A 0 + ·) (apply_sub_apply A q 0)).symm
  rw [hdecomp, norm_sub_rev]

/-- When `A q_star = f`, the quadratic misfit equals `(1 / 2) * ‖A.contLinear (q - q_star)‖ ^ 2`. -/
theorem quadMisfit_eq_half_norm_contLinear_sub_sq {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    quadMisfit A f q = (1 / 2 : ℝ) * ‖A.contLinear (q - q_star)‖ ^ 2 := by
  rw [quadMisfit_apply, ← hq_star, apply_sub_apply]

/-- The quadratic misfit `quadMisfit A f` is convex on the whole space `H`. -/
theorem convexOn_quadMisfit (A : H →ᴬ[ℝ] F) (f : F) : ConvexOn ℝ Set.univ (quadMisfit A f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : A (a • x + b • y) - f = a • (A x - f) + b • (A y - f) := by
    have hxy : a • x + b • y = b • (y - x) +ᵥ x := by
      rw [vadd_eq_add, show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
      abel
    rw [hxy, A.map_vadd, vadd_eq_add, map_smul, ← apply_sub_apply A,
      show a = 1 - b by linarith, sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  have htri : ‖A (a • x + b • y) - f‖ ≤ a * ‖A x - f‖ + b * ‖A y - f‖ := by
    rw [haff]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖A (a • x + b • y) - f‖ ^ 2 ≤ a * ‖A x - f‖ ^ 2 + b * ‖A y - f‖ ^ 2 := by
    have h1 : ‖A (a • x + b • y) - f‖ ^ 2 ≤ (a * ‖A x - f‖ + b * ‖A y - f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : a * ‖A x - f‖ ^ 2 + b * ‖A y - f‖ ^ 2 - (a * ‖A x - f‖ + b * ‖A y - f‖) ^ 2 =
        a * b * (‖A x - f‖ - ‖A y - f‖) ^ 2 := by
      calc a * ‖A x - f‖ ^ 2 + b * ‖A y - f‖ ^ 2 - (a * ‖A x - f‖ + b * ‖A y - f‖) ^ 2
          = (a + b) * (a * ‖A x - f‖ ^ 2 + b * ‖A y - f‖ ^ 2) -
              (a * ‖A x - f‖ + b * ‖A y - f‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖A x - f‖ - ‖A y - f‖) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖A x - f‖ - ‖A y - f‖))]
  simp only [quadMisfit_apply, smul_eq_mul]
  linarith

/-- The gradient Lipschitz constant `‖A.contLinear‖ ^ 2` of `quadMisfit A f`. -/
noncomputable def quadLipConst (A : H →ᴬ[ℝ] F) : ℝ := ‖A.contLinear‖ ^ 2

theorem quadLipConst_def (A : H →ᴬ[ℝ] F) : quadLipConst A = ‖A.contLinear‖ ^ 2 := by rfl

/-- Nonnegativity of `quadLipConst A`. -/
theorem quadLipConst_nonneg (A : H →ᴬ[ℝ] F) : 0 ≤ quadLipConst A := sq_nonneg _

@[simp, grind =]
theorem quadLipConst_const (c : F) : quadLipConst (ContinuousAffineMap.const ℝ H c) = 0 := by
  simp [quadLipConst_def]

@[simp, grind =]
theorem quadLipConst_toContinuousAffineMap (L : H →L[ℝ] F) :
    quadLipConst L.toContinuousAffineMap = ‖L‖ ^ 2 := by rfl

end AffineEquationAndMisfit

section NormedCodomain

variable {H F : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a normed target space `F`, `quadMisfit A f q = 0` if and only if `A q = f`. -/
theorem quadMisfit_eq_zero_iff (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    quadMisfit A f q = 0 ↔ A q = f := by
  rw [quadMisfit_apply, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- On a normed target space `F`, `0 < quadMisfit A f q` if and only if `A q ≠ f`. -/
theorem quadMisfit_pos_iff (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    0 < quadMisfit A f q ↔ A q ≠ f := by
  rw [ne_eq, ← quadMisfit_eq_zero_iff]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (quadMisfit_nonneg A f q) (Ne.symm hne)⟩

end NormedCodomain

section NormedDomainAndCodomain

variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a nontrivial normed space `H`, injectivity of `A.contLinear` implies strict positivity
`0 < quadLipConst A`. -/
theorem quadLipConst_pos_of_injective [Nontrivial H] {A : H →ᴬ[ℝ] F}
    (hinj : Function.Injective A.contLinear) : 0 < quadLipConst A := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hAv : A.contLinear v ≠ 0 := fun h0 ↦ hv (hinj (by rw [h0, map_zero]))
  have hpos : 0 < ‖A.contLinear‖ := by
    have hle := (norm_pos_iff.mpr hAv).trans_le (A.contLinear.le_opNorm v)
    exact pos_of_mul_pos_left hle (norm_nonneg v)
  rw [quadLipConst_def]
  exact sq_pos_of_pos hpos

end NormedDomainAndCodomain

section HilbertGradientAndLip

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The kernel of the Gram operator `A.contLinear.gramOp` is trivial if and only if
`A.contLinear` is injective. -/
theorem ker_gramOp_contLinear_eq_bot_iff (A : H →ᴬ[ℝ] F) :
    LinearMap.ker (A.contLinear.gramOp : H →ₗ[ℝ] H) = ⊥ ↔ Function.Injective A.contLinear := by
  rw [A.contLinear.ker_gramOp, LinearMap.ker_eq_bot]
  rfl

/-- If `A.contLinear` is injective, the kernel of its Gram operator `A.contLinear.gramOp` is `⊥`. -/
theorem ker_gramOp_contLinear_eq_bot_of_injective {A : H →ᴬ[ℝ] F}
    (hinj : Function.Injective A.contLinear) :
    LinearMap.ker (A.contLinear.gramOp : H →ₗ[ℝ] H) = ⊥ :=
  (ker_gramOp_contLinear_eq_bot_iff A).mpr hinj

/-- Second-order expansion of `quadMisfit A f` around an arbitrary reference point `q₀ : H`. -/
theorem quadMisfit_eq_quadratic_expansion (A : H →ᴬ[ℝ] F) (f : F) (q₀ q : H) :
    quadMisfit A f q =
      (1 / 2 : ℝ) * ⟪q - q₀, A.contLinear.gramOp (q - q₀)⟫_ℝ -
        ⟪A.contLinear.adjoint (f - A q₀), q - q₀⟫_ℝ +
        (1 / 2 : ℝ) * ‖A q₀ - f‖ ^ 2 := by
  have hsplit : A q - f = A.contLinear (q - q₀) - (f - A q₀) := by
    rw [← apply_sub_apply]; abel
  rw [quadMisfit_apply, hsplit, norm_sub_sq_real, ContinuousLinearMap.gramOp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (f - A q₀), norm_sub_rev]
  ring

/-- Counterexample witness confirming that the `(1 / 2)` factor on `‖A q₀ - f‖ ^ 2` in
`quadMisfit_eq_quadratic_expansion` cannot be omitted when `A q₀ ≠ f` (evaluating at `q = q₀`). -/
theorem quadMisfit_ne_unhalved_quadratic_expansion {A : H →ᴬ[ℝ] F} {f : F} {q₀ : H}
    (hne : A q₀ ≠ f) :
    quadMisfit A f q₀ ≠
      (1 / 2 : ℝ) * ⟪q₀ - q₀, A.contLinear.gramOp (q₀ - q₀)⟫_ℝ -
        ⟪A.contLinear.adjoint (f - A q₀), q₀ - q₀⟫_ℝ + ‖A q₀ - f‖ ^ 2 := by
  have hpos : 0 < ‖A q₀ - f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [quadMisfit_apply, sub_self, map_zero, inner_zero_left, inner_zero_right]
  linarith

/-- When `A q_star = f`, the quadratic misfit satisfies
`quadMisfit A f q = (1 / 2) * ⟪q - q_star, A.contLinear.gramOp (q - q_star)⟫`. -/
theorem quadMisfit_eq_half_inner_gramOp_sub {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    quadMisfit A f q = (1 / 2 : ℝ) * ⟪q - q_star, A.contLinear.gramOp (q - q_star)⟫_ℝ := by
  rw [quadMisfit_eq_half_norm_contLinear_sub_sq hq_star, ContinuousLinearMap.gramOp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- The quadratic misfit `quadMisfit A f` has Fréchet gradient `A.contLinear.adjoint (A q - f)` at
every `q : H`. -/
theorem hasGradientAt_quadMisfit (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    HasGradientAt (quadMisfit A f) (A.contLinear.adjoint (A q - f)) q := by
  have hfun : quadMisfit A f = A.contLinear.affineMisfit (A 0) f :=
    funext (quadMisfit_eq_affineMisfit A f)
  have hdecomp : A 0 + A.contLinear q = A q := by
    simpa only [sub_zero, add_sub_cancel] using (congrArg (A 0 + ·) (apply_sub_apply A q 0)).symm
  have hgrad : -(A.contLinear.adjoint (f - (A 0 + A.contLinear q))) =
      A.contLinear.adjoint (A q - f) := by
    rw [hdecomp, ← map_neg, neg_sub]
  rw [hfun, ← hgrad]
  exact A.contLinear.hasGradientAt_affineMisfit (A 0) f q

/-- Explicit formula for the gradient
`gradient (quadMisfit A f) q = A.contLinear.adjoint (A q - f)`. -/
theorem gradient_quadMisfit (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    gradient (quadMisfit A f) q = A.contLinear.adjoint (A q - f) :=
  (hasGradientAt_quadMisfit A f q).gradient

/-- Difference of gradients of `quadMisfit A f` via the Gram operator `A.contLinear.gramOp`. -/
theorem gradient_quadMisfit_sub (A : H →ᴬ[ℝ] F) (f : F) (q q' : H) :
    gradient (quadMisfit A f) q - gradient (quadMisfit A f) q' =
      A.contLinear.gramOp (q - q') := by
  rw [gradient_quadMisfit, gradient_quadMisfit, ← map_sub, sub_sub_sub_cancel_right,
    apply_sub_apply, ContinuousLinearMap.gramOp_apply]

/-- Affine representation of `gradient (quadMisfit A f) q` around a reference point `q₀`. -/
theorem gradient_quadMisfit_eq_add (A : H →ᴬ[ℝ] F) (f : F) (q₀ q : H) :
    gradient (quadMisfit A f) q =
      A.contLinear.gramOp (q - q₀) + gradient (quadMisfit A f) q₀ := by
  rw [← gradient_quadMisfit_sub A f q q₀, sub_add_cancel]

/-- When `A q_star = f`, `gradient (quadMisfit A f) q = A.contLinear.gramOp (q - q_star)`. -/
theorem gradient_quadMisfit_eq_gramOp_sub {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    gradient (quadMisfit A f) q = A.contLinear.gramOp (q - q_star) := by
  rw [gradient_quadMisfit, ← hq_star, apply_sub_apply, ContinuousLinearMap.gramOp_apply]

/-- Fundamental inner-product identity when `A q_star = f`:
`⟪q - q_star, gradient (quadMisfit A f) q⟫_ℝ = 2 * quadMisfit A f q`. -/
theorem inner_sub_gradient_quadMisfit {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    ⟪q - q_star, gradient (quadMisfit A f) q⟫_ℝ = 2 * quadMisfit A f q := by
  rw [quadMisfit_eq_half_inner_gramOp_sub hq_star, gradient_quadMisfit_eq_gramOp_sub hq_star]
  ring

/-- When an exact solution `A q_star = f` exists, `gradient (quadMisfit A f) q = 0` if and only if
`A q = f`. -/
theorem gradient_quadMisfit_eq_zero_iff_of_eq {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    gradient (quadMisfit A f) q = 0 ↔ A q = f := by
  refine ⟨fun hg ↦ ?_, fun hq ↦ by rw [gradient_quadMisfit, hq, sub_self, map_zero]⟩
  have hinner := inner_sub_gradient_quadMisfit hq_star q
  rw [hg, inner_zero_right] at hinner
  exact (quadMisfit_eq_zero_iff A f q).mp (by linarith)

/-- Equality between `quadLipConst A` and the operator norm `‖A.contLinear.gramOp‖`. -/
theorem quadLipConst_eq_opNorm_gramOp (A : H →ᴬ[ℝ] F) :
    quadLipConst A = ‖A.contLinear.gramOp‖ := by
  rw [quadLipConst_def, A.contLinear.opNorm_gramOp]

/-- The gradient of `quadMisfit A f` is Lipschitz continuous with constant `quadLipConst A`. -/
theorem norm_gradient_quadMisfit_sub_le (A : H →ᴬ[ℝ] F) (f : F) (q q' : H) :
    ‖gradient (quadMisfit A f) q - gradient (quadMisfit A f) q'‖ ≤
      quadLipConst A * ‖q - q'‖ := by
  rw [gradient_quadMisfit_sub, quadLipConst_eq_opNorm_gramOp]
  exact A.contLinear.gramOp.le_opNorm (q - q')

/-- Bundled `LipschitzWith` statement for `gradient (quadMisfit A f)` with constant
`⟨quadLipConst A, quadLipConst_nonneg A⟩`. -/
theorem lipschitzWith_gradient_quadMisfit (A : H →ᴬ[ℝ] F) (f : F) :
    LipschitzWith ⟨quadLipConst A, quadLipConst_nonneg A⟩ (gradient (quadMisfit A f)) :=
  LipschitzWith.of_dist_le_mul fun q q' ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_gradient_quadMisfit_sub_le A f q q'

/-- Unconditional gradient self-bounding inequality
`‖gradient (quadMisfit A f) q‖ ^ 2 ≤ 2 * quadLipConst A * quadMisfit A f q`. -/
theorem norm_gradient_quadMisfit_sq_le (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    ‖gradient (quadMisfit A f) q‖ ^ 2 ≤ 2 * quadLipConst A * quadMisfit A f q := by
  rw [gradient_quadMisfit, quadLipConst_def, quadMisfit_apply]
  have hadj : ‖A.contLinear.adjoint (A q - f)‖ ≤ ‖A.contLinear‖ * ‖A q - f‖ :=
    (A.contLinear.adjoint.le_opNorm (A q - f)).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])
  have hsq : ‖A.contLinear.adjoint (A q - f)‖ ^ 2 ≤ (‖A.contLinear‖ * ‖A q - f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hadj 2
  linarith [show (‖A.contLinear‖ * ‖A q - f‖) ^ 2 =
    2 * ‖A.contLinear‖ ^ 2 * ((1 / 2 : ℝ) * ‖A q - f‖ ^ 2) by ring]

/-- When `0 < quadLipConst A`, the misfit is bounded below by
`‖gradient (quadMisfit A f) q‖ ^ 2 / (2 * quadLipConst A)`. -/
theorem div_two_mul_quadLipConst_le_quadMisfit {A : H →ᴬ[ℝ] F} (hL : 0 < quadLipConst A)
    (f : F) (q : H) :
    ‖gradient (quadMisfit A f) q‖ ^ 2 / (2 * quadLipConst A) ≤ quadMisfit A f q :=
  (div_le_iff₀ (mul_pos two_pos hL)).mpr
    (by linarith [norm_gradient_quadMisfit_sq_le A f q])

end HilbertGradientAndLip

/-! ### 2. Polyak Minorant Method -/

section PolyakMinorantDefs

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order Taylor minorant `J(q_k) + ⟪∇J(q_k), q - q_k⟫` of `quadMisfit A f` at `q_k`. -/
noncomputable def quadLinearMinorant (A : H →ᴬ[ℝ] F) (f : F) (q_k q : H) : ℝ :=
  quadMisfit A f q_k + ⟪gradient (quadMisfit A f) q_k, q - q_k⟫_ℝ

theorem quadLinearMinorant_def (A : H →ᴬ[ℝ] F) (f : F) (q_k : H) :
    quadLinearMinorant A f q_k =
      fun q ↦ quadMisfit A f q_k + ⟪gradient (quadMisfit A f) q_k, q - q_k⟫_ℝ := by rfl

@[simp, grind =]
theorem quadLinearMinorant_apply (A : H →ᴬ[ℝ] F) (f : F) (q_k q : H) :
    quadLinearMinorant A f q_k q =
      quadMisfit A f q_k + ⟪gradient (quadMisfit A f) q_k, q - q_k⟫_ℝ := by rfl

/-- At the expansion point `q_k`, `quadLinearMinorant A f q_k q_k` equals `quadMisfit A f q_k`. -/
theorem quadLinearMinorant_self (A : H →ᴬ[ℝ] F) (f : F) (q_k : H) :
    quadLinearMinorant A f q_k q_k = quadMisfit A f q_k := by
  rw [quadLinearMinorant_apply, sub_self, inner_zero_right, add_zero]

/-- Single step of the Polyak minorant method for `quadMisfit A f`:
`q ↦ q - (J(q) / ‖∇J(q)‖ ^ 2) • ∇J(q)`. -/
noncomputable def quadPolyakStep (A : H →ᴬ[ℝ] F) (f : F) (q : H) : H :=
  q - (quadMisfit A f q / ‖gradient (quadMisfit A f) q‖ ^ 2) • gradient (quadMisfit A f) q

theorem quadPolyakStep_def (A : H →ᴬ[ℝ] F) (f : F) :
    quadPolyakStep A f = fun q ↦
      q - (quadMisfit A f q / ‖gradient (quadMisfit A f) q‖ ^ 2) •
        gradient (quadMisfit A f) q := by rfl

@[simp, grind =]
theorem quadPolyakStep_apply (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    quadPolyakStep A f q =
      q - (quadMisfit A f q / ‖gradient (quadMisfit A f) q‖ ^ 2) •
        gradient (quadMisfit A f) q := by rfl

/-- Bridge identifying `quadPolyakStep A f q` with `TauCeti.polyakStep` at unit relaxation `γ = 1`
and target value `f_star = 0`. -/
theorem quadPolyakStep_eq_polyakStep (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    quadPolyakStep A f q =
      TauCeti.polyakStep 1 0 (quadMisfit A f) (gradient (quadMisfit A f) q) q := by
  rw [quadPolyakStep_apply, TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, one_mul, sub_zero]

/-- Whenever `gradient (quadMisfit A f) q_k ≠ 0`, `quadPolyakStep A f q_k` annihilates the linear
minorant `quadLinearMinorant A f q_k`. -/
theorem quadLinearMinorant_quadPolyakStep {A : H →ᴬ[ℝ] F} {f : F} {q_k : H}
    (hg : gradient (quadMisfit A f) q_k ≠ 0) :
    quadLinearMinorant A f q_k (quadPolyakStep A f q_k) = 0 := by
  set g := gradient (quadMisfit A f) q_k
  have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [quadLinearMinorant_apply, quadPolyakStep_apply, sub_sub_cancel_left, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgn, add_neg_cancel]

end PolyakMinorantDefs

section PolyakMinorantHilbert

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Exact Bregman gap between `quadMisfit A f` and its linear minorant `quadLinearMinorant A f q_k`:
`quadMisfit A f q - quadLinearMinorant A f q_k q = (1 / 2) * ‖A.contLinear (q - q_k)‖ ^ 2`. -/
theorem quadMisfit_sub_quadLinearMinorant (A : H →ᴬ[ℝ] F) (f : F) (q_k q : H) :
    quadMisfit A f q - quadLinearMinorant A f q_k q =
      (1 / 2 : ℝ) * ‖A.contLinear (q - q_k)‖ ^ 2 := by
  rw [quadMisfit_eq_quadratic_expansion A f q_k q, quadLinearMinorant_apply, gradient_quadMisfit,
    quadMisfit_apply, ContinuousLinearMap.gramOp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, show f - A q_k = -(A q_k - f) by abel, map_neg, inner_neg_left]
  ring

/-- The linear approximation `quadLinearMinorant A f q_k` minorizes `quadMisfit A f` globally. -/
theorem quadLinearMinorant_le_quadMisfit (A : H →ᴬ[ℝ] F) (f : F) (q_k q : H) :
    quadLinearMinorant A f q_k q ≤ quadMisfit A f q := by
  have hgap := quadMisfit_sub_quadLinearMinorant A f q_k q
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A.contLinear (q - q_k)‖ ^ 2 := by positivity
  linarith

/-- For a constant affine forward map, `quadPolyakStep` is the identity map. -/
theorem quadPolyakStep_const (c f : F) (q : H) :
    quadPolyakStep (ContinuousAffineMap.const ℝ H c) f q = q := by
  rw [quadPolyakStep_apply, gradient_quadMisfit, ContinuousAffineMap.const_contLinear, map_zero,
    zero_apply, smul_zero, sub_zero]

/-- Exact squared-error identity after one Polyak minorant step when `A q_star = f`:
`‖quadPolyakStep A f q - q_star‖ ^ 2 = ‖q - q_star‖ ^ 2 - 3 * J(q) ^ 2 / ‖∇J(q)‖ ^ 2`. -/
theorem norm_quadPolyakStep_sub_sq {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    ‖quadPolyakStep A f q - q_star‖ ^ 2 =
      ‖q - q_star‖ ^ 2 - 3 * (quadMisfit A f q) ^ 2 / ‖gradient (quadMisfit A f) q‖ ^ 2 := by
  rcases eq_or_ne (gradient (quadMisfit A f) q) 0 with hg | hg
  · simp [quadPolyakStep_apply, hg]
  · rw [quadPolyakStep_eq_polyakStep,
      TauCeti.norm_polyakStep_sub_sq_eq 1 0 (quadMisfit A f) q q_star hg,
      real_inner_comm, inner_sub_gradient_quadMisfit hq_star q]
    ring

end PolyakMinorantHilbert

/-! ### 3.4. Composite Quadratic Objective and Isometric `PiLp 2` Reduction -/

section PiLpTarget

variable {ι : Type*} {F : ι → Type*}

/-- Bundled target observation vector in `PiLp 2 F` assembled from `f : ∀ l, F l`. -/
def piLpTarget (f : ∀ l, F l) : PiLp 2 F := WithLp.toLp 2 f

theorem piLpTarget_def (f : ∀ l, F l) : piLpTarget f = WithLp.toLp 2 f := by rfl

@[simp, grind =]
theorem ofLp_piLpTarget (f : ∀ l, F l) (l : ι) : (piLpTarget f).ofLp l = f l := by rfl

end PiLpTarget

section CompositeMisfitAndPiLp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ l, NormedAddCommGroup (F l)] [∀ l, InnerProductSpace ℝ (F l)]

/-- Composite quadratic misfit `(1 / 2) * ∑ l, ‖A l q - f l‖ ^ 2` for a finite family of continuous
affine forward operators `A : ∀ l, H →ᴬ[ℝ] F l` and observations `f : ∀ l, F l`. -/
noncomputable def compositeQuadMisfit (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q : H) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, ‖A l q - f l‖ ^ 2

theorem compositeQuadMisfit_def (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) :
    compositeQuadMisfit A f = fun q ↦ (1 / 2 : ℝ) * ∑ l, ‖A l q - f l‖ ^ 2 := by rfl

@[simp, grind =]
theorem compositeQuadMisfit_apply (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q : H) :
    compositeQuadMisfit A f q = (1 / 2 : ℝ) * ∑ l, ‖A l q - f l‖ ^ 2 := by rfl

/-- Nonnegativity of `compositeQuadMisfit A f q`. -/
theorem compositeQuadMisfit_nonneg (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q : H) :
    0 ≤ compositeQuadMisfit A f q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `compositeQuadMisfit A f q = 0` if and only if `A l q = f l` for every index `l`. -/
theorem compositeQuadMisfit_eq_zero_iff (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q : H) :
    compositeQuadMisfit A f q = 0 ↔ ∀ l, A l q = f l := by
  rw [compositeQuadMisfit_apply, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Bundled continuous affine operator `H →ᴬ[ℝ] PiLp 2 F` assembling a family `A : ∀ l, H →ᴬ[ℝ] F l`
into a single operator into the Hilbert direct sum `PiLp 2 F`. -/
noncomputable def piLpAffine (A : ∀ l, H →ᴬ[ℝ] F l) : H →ᴬ[ℝ] PiLp 2 F where
  toFun q := WithLp.toLp 2 fun l ↦ A l q
  linear := (WithLp.linearEquiv 2 ℝ (∀ l, F l)).symm.toLinearMap.comp
    (LinearMap.pi fun l ↦ (A l).contLinear.toLinearMap)
  map_vadd' q v := by
    ext l
    exact (A l).map_vadd q v
  cont := (PiLp.continuousLinearEquiv 2 ℝ F).symm.continuous.comp
    (continuous_pi fun l ↦ (A l).continuous)

theorem piLpAffine_def (A : ∀ l, H →ᴬ[ℝ] F l) (q : H) :
    piLpAffine A q = WithLp.toLp 2 (fun l ↦ A l q) := by rfl

@[simp, grind =]
theorem ofLp_piLpAffine (A : ∀ l, H →ᴬ[ℝ] F l) (q : H) (l : ι) :
    (piLpAffine A q).ofLp l = A l q := by rfl

@[simp, grind =]
theorem ofLp_linear_piLpAffine (A : ∀ l, H →ᴬ[ℝ] F l) (v : H) (l : ι) :
    ((piLpAffine A : H →ᵃ[ℝ] PiLp 2 F).linear v).ofLp l = (A l).contLinear v := by rfl

@[grind =]
theorem ofLp_contLinear_piLpAffine (A : ∀ l, H →ᴬ[ℝ] F l) (v : H) (l : ι) :
    ((piLpAffine A).contLinear v).ofLp l = (A l).contLinear v := by rfl

/-- Isometric reduction of `compositeQuadMisfit A f` to the single-operator quadratic misfit
`quadMisfit (piLpAffine A) (piLpTarget f)`. -/
theorem quadMisfit_piLpAffine (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q : H) :
    quadMisfit (piLpAffine A) (piLpTarget f) q = compositeQuadMisfit A f q := by
  rw [quadMisfit_apply, compositeQuadMisfit_apply, PiLp.norm_sq_eq_of_L2]
  rfl

/-- Exact-solution equivalence `piLpAffine A q_star = piLpTarget f ↔ ∀ l, A l q_star = f l`. -/
theorem piLpAffine_eq_piLpTarget_iff (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q_star : H) :
    piLpAffine A q_star = piLpTarget f ↔ ∀ l, A l q_star = f l := by
  rw [PiLp.ext_iff]
  rfl

/-- Injectivity of `(piLpAffine A).contLinear` is equivalent to triviality of the joint kernel
`⋂ l, ker (A l).contLinear`. -/
theorem injective_contLinear_piLpAffine_iff (A : ∀ l, H →ᴬ[ℝ] F l) :
    Function.Injective (piLpAffine A).contLinear ↔
      ∀ v, (∀ l, (A l).contLinear v = 0) → v = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun v ↦ imp_congr_left ?_
  rw [PiLp.ext_iff]
  rfl

/-- If every component linear part `(A l).contLinear` is a compact operator, then the assembled
linear part `(piLpAffine A).contLinear : H →L[ℝ] PiLp 2 F` is a compact operator. -/
theorem isCompactOperator_contLinear_piLpAffine {A : ∀ l, H →ᴬ[ℝ] F l}
    (hA : ∀ l, IsCompactOperator (A l).contLinear) :
    IsCompactOperator (piLpAffine A).contLinear := by
  choose K hK hpre using hA
  have hpi : IsCompactOperator (fun v : H ↦ fun l : ι ↦ (A l).contLinear v) :=
    ⟨Set.univ.pi K, isCompact_univ_pi hK,
      Filter.mem_of_superset (Filter.iInter_mem.mpr hpre) fun v hv l _ ↦ Set.mem_iInter.mp hv l⟩
  exact hpi.continuous_comp (PiLp.continuousLinearEquiv 2 ℝ F).symm.continuous

end CompositeMisfitAndPiLp

section CompositeGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ l, NormedAddCommGroup (F l)] [∀ l, InnerProductSpace ℝ (F l)] [∀ l, CompleteSpace (F l)]

/-- Explicit componentwise sum formula for the adjoint `(piLpAffine A).contLinear.adjoint`. -/
theorem adjoint_contLinear_piLpAffine_apply (A : ∀ l, H →ᴬ[ℝ] F l) (y : PiLp 2 F) :
    (piLpAffine A).contLinear.adjoint y = ∑ l, (A l).contLinear.adjoint (y.ofLp l) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  exact Finset.sum_congr rfl fun l _ ↦ ((A l).contLinear.adjoint_inner_left v (y.ofLp l)).symm

/-- Explicit componentwise sum formula for the Gram operator `(piLpAffine A).contLinear.gramOp`. -/
theorem gramOp_contLinear_piLpAffine_apply (A : ∀ l, H →ᴬ[ℝ] F l) (v : H) :
    (piLpAffine A).contLinear.gramOp v = ∑ l, (A l).contLinear.gramOp v := by
  rw [ContinuousLinearMap.gramOp_apply, adjoint_contLinear_piLpAffine_apply]
  rfl

/-- Fréchet gradient of the composite quadratic misfit `compositeQuadMisfit A f` at `q`. -/
theorem hasGradientAt_compositeQuadMisfit (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q : H) :
    HasGradientAt (compositeQuadMisfit A f)
      (∑ l, (A l).contLinear.adjoint (A l q - f l)) q := by
  have hfun : compositeQuadMisfit A f = quadMisfit (piLpAffine A) (piLpTarget f) :=
    funext fun z ↦ (quadMisfit_piLpAffine A f z).symm
  have hgrad : (piLpAffine A).contLinear.adjoint (piLpAffine A q - piLpTarget f) =
      ∑ l, (A l).contLinear.adjoint (A l q - f l) := by
    rw [adjoint_contLinear_piLpAffine_apply]
    rfl
  rw [hfun, ← hgrad]
  exact hasGradientAt_quadMisfit (piLpAffine A) (piLpTarget f) q

/-- Explicit sum formula for `gradient (compositeQuadMisfit A f) q`. -/
theorem gradient_compositeQuadMisfit (A : ∀ l, H →ᴬ[ℝ] F l) (f : ∀ l, F l) (q : H) :
    gradient (compositeQuadMisfit A f) q = ∑ l, (A l).contLinear.adjoint (A l q - f l) :=
  (hasGradientAt_compositeQuadMisfit A f q).gradient

/-- Inner-product identity `⟪q - q_star, gradient (compositeQuadMisfit A f) q⟫ = 2 * J(q)` when
`q_star` is a common exact solution (`∀ l, A l q_star = f l`). -/
theorem inner_sub_gradient_compositeQuadMisfit {A : ∀ l, H →ᴬ[ℝ] F l} {f : ∀ l, F l}
    {q_star : H} (hq_star : ∀ l, A l q_star = f l) (q : H) :
    ⟪q - q_star, gradient (compositeQuadMisfit A f) q⟫_ℝ = 2 * compositeQuadMisfit A f q := by
  have hfun : compositeQuadMisfit A f = quadMisfit (piLpAffine A) (piLpTarget f) :=
    funext fun z ↦ (quadMisfit_piLpAffine A f z).symm
  rw [hfun]
  exact inner_sub_gradient_quadMisfit ((piLpAffine_eq_piLpTarget_iff A f q_star).mpr hq_star) q

end CompositeGradient

/-! ### 4. Problem Krylov Subspaces and Constant-Step Gradient Descent -/

section GradDescentDefs

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Single step `q - α • gradient (quadMisfit A f) q` of constant-step gradient descent. -/
noncomputable def gradDescentStep (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) (q : H) : H :=
  q - α • gradient (quadMisfit A f) q

theorem gradDescentStep_def (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) :
    gradDescentStep A f α = fun q ↦ q - α • gradient (quadMisfit A f) q := by rfl

@[simp, grind =]
theorem gradDescentStep_apply (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) (q : H) :
    gradDescentStep A f α q = q - α • gradient (quadMisfit A f) q := by rfl

/-- Constant-step gradient descent iterate sequence `q_{k+1} = q_k - α • ∇J(q_k)` starting at
`q₀`. -/
noncomputable def gradDescentIter (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) (q₀ : H) (k : ℕ) : H :=
  (gradDescentStep A f α)^[k] q₀

theorem gradDescentIter_def (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) (q₀ : H) (k : ℕ) :
    gradDescentIter A f α q₀ k = (gradDescentStep A f α)^[k] q₀ := by rfl

@[simp, grind =]
theorem gradDescentIter_zero (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) (q₀ : H) :
    gradDescentIter A f α q₀ 0 = q₀ := by rfl

@[simp, grind =]
theorem gradDescentIter_succ (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) (q₀ : H) (k : ℕ) :
    gradDescentIter A f α q₀ (k + 1) =
      gradDescentStep A f α (gradDescentIter A f α q₀ k) :=
  Function.iterate_succ_apply' (gradDescentStep A f α) k q₀

end GradDescentDefs

section KrylovAndGradDescent

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The `n`-th Krylov subspace `span {g₀, B g₀, ..., B ^ (n - 1) g₀}` associated with minimizing
`quadMisfit A f` from initial point `q₀`, where `B = A.contLinear.gramOp` and
`g₀ = gradient (quadMisfit A f) q₀`. -/
noncomputable def quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (n : ℕ) :
    Submodule ℝ H :=
  Module.End.krylovSubspace (A.contLinear.gramOp : Module.End ℝ H)
    (gradient (quadMisfit A f) q₀) n

theorem quadKrylovSubspace_def (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (n : ℕ) :
    quadKrylovSubspace A f q₀ n =
      Module.End.krylovSubspace (A.contLinear.gramOp : Module.End ℝ H)
        (gradient (quadMisfit A f) q₀) n := by rfl

@[simp, grind =]
theorem quadKrylovSubspace_zero (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) :
    quadKrylovSubspace A f q₀ 0 = ⊥ :=
  Module.End.krylovSubspace_zero _ _

theorem quadKrylovSubspace_one (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) :
    quadKrylovSubspace A f q₀ 1 = ℝ ∙ gradient (quadMisfit A f) q₀ :=
  Module.End.krylovSubspace_one _ _

/-- Monotonicity of `quadKrylovSubspace A f q₀ n` in the step index `n`. -/
theorem quadKrylovSubspace_mono (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) {k m : ℕ} (hkm : k ≤ m) :
    quadKrylovSubspace A f q₀ k ≤ quadKrylovSubspace A f q₀ m :=
  Module.End.krylovSubspace_mono _ _ hkm

/-- Membership of `B ^ j (∇J(q₀))` in `quadKrylovSubspace A f q₀ n` for `j < n`. -/
theorem pow_gramOp_gradient_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H)
    {j n : ℕ} (hj : j < n) :
    (((A.contLinear.gramOp : Module.End ℝ H) ^ j) (gradient (quadMisfit A f) q₀)) ∈
      quadKrylovSubspace A f q₀ n :=
  Module.End.pow_apply_mem_krylovSubspace _ _ hj

/-- Action of `A.contLinear.gramOp` maps `quadKrylovSubspace A f q₀ n` into
`quadKrylovSubspace A f q₀ (n + 1)`. -/
theorem gramOp_mem_quadKrylovSubspace_succ {A : H →ᴬ[ℝ] F} {f : F} {q₀ v : H} {n : ℕ}
    (hv : v ∈ quadKrylovSubspace A f q₀ n) :
    A.contLinear.gramOp v ∈ quadKrylovSubspace A f q₀ (n + 1) := by
  rw [quadKrylovSubspace_def, Module.End.krylovSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
  rintro _ ⟨j, hj, rfl⟩
  have hpow : A.contLinear.gramOp
      (((A.contLinear.gramOp : Module.End ℝ H) ^ j) (gradient (quadMisfit A f) q₀)) =
      (((A.contLinear.gramOp : Module.End ℝ H) ^ (j + 1)) (gradient (quadMisfit A f) q₀)) := by
    rw [pow_succ', mul_apply_eq_comp]
    rfl
  rw [hpow]
  exact pow_gramOp_gradient_mem_quadKrylovSubspace A f q₀ (Nat.succ_lt_succ hj)

/-- Every constant-step gradient descent iterate `gradDescentIter A f α q₀ k` belongs to the affine
Krylov subspace `q₀ +ᵥ quadKrylovSubspace A f q₀ k` (`gradDescentIter A f α q₀ k - q₀ ∈ K_k`). -/
theorem gradDescentIter_sub_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (α : ℝ) (q₀ : H)
    (k : ℕ) :
    gradDescentIter A f α q₀ k - q₀ ∈ quadKrylovSubspace A f q₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gradDescentIter_succ, gradDescentStep_apply, gradient_quadMisfit_eq_add A f q₀]
    have h1 : gradDescentIter A f α q₀ k - q₀ ∈ quadKrylovSubspace A f q₀ (k + 1) :=
      quadKrylovSubspace_mono A f q₀ (Nat.le_succ k) ih
    have h2 : A.contLinear.gramOp (gradDescentIter A f α q₀ k - q₀) ∈
        quadKrylovSubspace A f q₀ (k + 1) :=
      gramOp_mem_quadKrylovSubspace_succ ih
    have h3 : gradient (quadMisfit A f) q₀ ∈ quadKrylovSubspace A f q₀ (k + 1) := by
      simpa using pow_gramOp_gradient_mem_quadKrylovSubspace A f q₀ (Nat.zero_lt_succ k)
    have hrew : gradDescentIter A f α q₀ k -
        α • (A.contLinear.gramOp (gradDescentIter A f α q₀ k - q₀) +
          gradient (quadMisfit A f) q₀) - q₀ =
        (gradDescentIter A f α q₀ k - q₀) -
          α • (A.contLinear.gramOp (gradDescentIter A f α q₀ k - q₀) +
            gradient (quadMisfit A f) q₀) := by abel
    rw [hrew]
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ α (Submodule.add_mem _ h2 h3))

/-- Exact operator-power representation of the gradient-descent error when `A q_star = f`:
`gradDescentIter A f α q₀ k - q_star = ((1 - α • A.contLinear.gramOp) ^ k) (q₀ - q_star)`. -/
theorem gradDescentIter_sub_eq_pow_sub {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (α : ℝ) (q₀ : H) (k : ℕ) :
    gradDescentIter A f α q₀ k - q_star =
      (((ContinuousLinearMap.id ℝ H - α • A.contLinear.gramOp) ^ k) (q₀ - q_star)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (((ContinuousLinearMap.id ℝ H - α • A.contLinear.gramOp) ^ (k + 1)) (q₀ - q_star)) =
        (ContinuousLinearMap.id ℝ H - α • A.contLinear.gramOp)
          (((ContinuousLinearMap.id ℝ H - α • A.contLinear.gramOp) ^ k) (q₀ - q_star)) := by
      rw [pow_succ']
      rfl
    rw [gradDescentIter_succ, gradDescentStep_apply, gradient_quadMisfit_eq_gramOp_sub hq_star,
      hpow, ← ih, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    abel

end KrylovAndGradDescent

end Papers.arxiv_2506_04866
