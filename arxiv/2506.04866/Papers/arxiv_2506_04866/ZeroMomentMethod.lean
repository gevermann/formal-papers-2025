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

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Papers.arxiv_2506_04866.OneDimStep

/-!
# The 0-Moment Steepest Minimal-Error Method and Its Functional and Argument Rates

This module formalizes the antigradient minimal-error method (`m = 0`) of Section 3.1 (eq.
`\label{alpha(rho)grad}`), its unconditional step-norm monotonicity and `o(1 / √k)` step decay, its
unconditional superlinear functional rate `J(q_k) = o(1 / k)` (Section 4, Theorem 4 for `m = 0`),
and its geometric argument convergence rate under strong convexity (Section 4, Theorem 5 for
`m = 0`) in N. V. Pletnev, *On the construction of a gradient method of quadratic optimization,
optimal from the point of view of minimizing the distance to the exact solution*
(`arXiv:2506.04866v1`), under standard Lean axioms.

## Main declarations

* `minErrorStepSize_neg_gradient_quadMisfit`, `minErrorDirStep_neg_gradient_quadMisfit`.
* `zeroMomentStep`, `zeroMomentIter`, `zeroMomentStep_eq_minErrorDirStep`,
  `zeroMomentStep_eq_polyakStep`, `norm_zeroMomentStep_sub_sq`.
* `inner_zeroMomentStep_residual`, `norm_zeroMomentStep_sub_le`,
  `antitone_norm_succ_sub_zeroMomentIter`, `tendsto_sqrt_mul_norm_succ_sub_zeroMomentIter`.
* `quadMisfit_eq_half_norm_gradient_mul_norm_zeroMomentStep_sub`,
  `quadMisfit_le_half_quadLipConst_mul_norm_zeroMomentStep_sub_sq`,
  `tendsto_mul_quadMisfit_zeroMomentIter_zero`.
* `half_mul_norm_sub_sq_le_quadMisfit_of_strongConvexOn`,
  `norm_zeroMomentStep_sub_sq_le_of_strongConvexOn`,
  `norm_zeroMomentIter_succ_sub_sq_le_of_strongConvexOn`,
  `norm_zeroMomentIter_sub_sq_le_pow_of_strongConvexOn`.

## Source correspondence

Read against `arXiv:2506.04866v1` (`main.tex`):

* Section 3.1, `\label{alpha(rho)grad}` (`main.tex` lines 144–147):
  `minErrorStepSize_neg_gradient_quadMisfit`, `minErrorDirStep_neg_gradient_quadMisfit`,
  `zeroMomentStep`, `zeroMomentIter`, `antitone_norm_succ_sub_zeroMomentIter`,
  `tendsto_sqrt_mul_norm_succ_sub_zeroMomentIter`.
* Section 4, Theorem 4 for `m = 0` (`main.tex` lines 465–471):
  `quadMisfit_eq_half_norm_gradient_mul_norm_zeroMomentStep_sub`,
  `quadMisfit_le_half_quadLipConst_mul_norm_zeroMomentStep_sub_sq`,
  `tendsto_mul_quadMisfit_zeroMomentIter_zero`.
* Section 4, Theorem 5 for `m = 0` (`main.tex` lines 485, 489–495):
  `half_mul_norm_sub_sq_le_quadMisfit_of_strongConvexOn`,
  `norm_zeroMomentStep_sub_sq_le_of_strongConvexOn`,
  `norm_zeroMomentIter_succ_sub_sq_le_of_strongConvexOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_04866

open Filter Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal

section ZeroMomentDefs

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Single step `q - (2 * J(q) / ‖∇J(q)‖ ^ 2) • ∇J(q)` of the 0-moment steepest minimal-error
method (computable directly from `quadMisfit A f` and its gradient without `q_star`). -/
noncomputable def zeroMomentStep (A : H →ᴬ[ℝ] F) (f : F) (q : H) : H :=
  q - (2 * quadMisfit A f q / ‖gradient (quadMisfit A f) q‖ ^ 2) • gradient (quadMisfit A f) q

theorem zeroMomentStep_def (A : H →ᴬ[ℝ] F) (f : F) :
    zeroMomentStep A f = fun q ↦
      q - (2 * quadMisfit A f q / ‖gradient (quadMisfit A f) q‖ ^ 2) •
        gradient (quadMisfit A f) q := by rfl

@[simp, grind =]
theorem zeroMomentStep_apply (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    zeroMomentStep A f q =
      q - (2 * quadMisfit A f q / ‖gradient (quadMisfit A f) q‖ ^ 2) •
        gradient (quadMisfit A f) q := by rfl

/-- Bridge identifying `zeroMomentStep A f q` with `TauCeti.polyakStep 2 0`. -/
theorem zeroMomentStep_eq_polyakStep (A : H →ᴬ[ℝ] F) (f : F) (q : H) :
    zeroMomentStep A f q =
      TauCeti.polyakStep 2 0 (quadMisfit A f) (gradient (quadMisfit A f) q) q := by
  rw [zeroMomentStep_apply, TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, sub_zero]

/-- Iterate sequence `q_{k+1} = zeroMomentStep A f q_k` of the 0-moment steepest minimal-error
method starting at `q₀`. -/
noncomputable def zeroMomentIter (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) : H :=
  (zeroMomentStep A f)^[k] q₀

theorem zeroMomentIter_def (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    zeroMomentIter A f q₀ k = (zeroMomentStep A f)^[k] q₀ := by rfl

@[simp, grind =]
theorem zeroMomentIter_zero (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) :
    zeroMomentIter A f q₀ 0 = q₀ := by rfl

@[simp, grind =]
theorem zeroMomentIter_succ (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    zeroMomentIter A f q₀ (k + 1) = zeroMomentStep A f (zeroMomentIter A f q₀ k) :=
  Function.iterate_succ_apply' (zeroMomentStep A f) k q₀

end ZeroMomentDefs

section AntigradientMinError

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- When `A q_star = f`, the 1D minimal-error step size in the antigradient direction
`-gradient (quadMisfit A f) q` equals `2 * J(q) / ‖∇J(q)‖ ^ 2`. -/
theorem minErrorStepSize_neg_gradient_quadMisfit {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    minErrorStepSize q_star q (-gradient (quadMisfit A f) q) =
      2 * quadMisfit A f q / ‖gradient (quadMisfit A f) q‖ ^ 2 := by
  rw [minErrorStepSize_def, inner_neg_right, neg_neg, norm_neg,
    inner_sub_gradient_quadMisfit hq_star q]

/-- When `A q_star = f`, the 1D minimal-error step along `-gradient (quadMisfit A f) q` coincides
with `TauCeti.polyakStep` at relaxation parameter `γ = 2` and target value `f_star = 0`. -/
theorem minErrorDirStep_neg_gradient_quadMisfit {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    minErrorDirStep q_star q (-gradient (quadMisfit A f) q) =
      TauCeti.polyakStep 2 0 (quadMisfit A f) (gradient (quadMisfit A f) q) q := by
  rw [minErrorDirStep_def, minErrorStepSize_neg_gradient_quadMisfit hq_star q, smul_neg,
    ← sub_eq_add_neg, TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, sub_zero]

/-- Bridge identifying `zeroMomentStep A f q` with `minErrorDirStep q_star q (-∇J(q))` whenever
`A q_star = f`. -/
theorem zeroMomentStep_eq_minErrorDirStep {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    zeroMomentStep A f q = minErrorDirStep q_star q (-gradient (quadMisfit A f) q) := by
  rw [zeroMomentStep_apply, minErrorDirStep_def,
    minErrorStepSize_neg_gradient_quadMisfit hq_star q, smul_neg, sub_eq_add_neg]

/-- Exact Pythagorean error decrease for one `zeroMomentStep` when `A q_star = f`. -/
theorem norm_zeroMomentStep_sub_sq {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    ‖zeroMomentStep A f q - q_star‖ ^ 2 =
      ‖q - q_star‖ ^ 2 - ‖zeroMomentStep A f q - q‖ ^ 2 := by
  rw [zeroMomentStep_eq_minErrorDirStep hq_star, norm_minErrorDirStep_sub_sq]

/-- Consecutive residuals `A (zeroMomentStep A f q) - f` and `A q - f` are orthogonal whenever an
exact solution `A q_star = f` exists. -/
theorem inner_zeroMomentStep_residual {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    ⟪A (zeroMomentStep A f q) - f, A q - f⟫_ℝ = 0 := by
  set g := gradient (quadMisfit A f) q
  rcases eq_or_ne g 0 with hg0 | hg0
  · have hAq : A q = f := (gradient_quadMisfit_eq_zero_iff_of_eq hq_star q).mp hg0
    simp [zeroMomentStep_apply, sub_eq_zero.mpr hAq]
  · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0)
    have hstep : zeroMomentStep A f q - q = -((2 * quadMisfit A f q / ‖g‖ ^ 2) • g) := by
      rw [zeroMomentStep_apply, sub_sub_cancel_left]
    have hres : A (zeroMomentStep A f q) - f =
        (A q - f) - (2 * quadMisfit A f q / ‖g‖ ^ 2) • A.contLinear g := by
      have hdiff := apply_sub_apply A (zeroMomentStep A f q) q
      rw [hstep, map_neg, map_smul] at hdiff
      calc A (zeroMomentStep A f q) - f
          = (A (zeroMomentStep A f q) - A q) + (A q - f) := by abel
        _ = (A q - f) - (2 * quadMisfit A f q / ‖g‖ ^ 2) • A.contLinear g := by
          rw [hdiff]; abel
    have hadj : ⟪A.contLinear g, A q - f⟫_ℝ = ‖g‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← gradient_quadMisfit A f q,
        real_inner_self_eq_norm_sq]
    rw [hres, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hadj,
      div_mul_cancel₀ _ hgn, quadMisfit_apply]
    ring

/-- Step-norm monotonicity for `zeroMomentStep`: whenever `A q_star = f`, the displacement norm of
the next steepest minimal-error step never exceeds the current displacement norm. -/
theorem norm_zeroMomentStep_sub_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q : H) :
    ‖zeroMomentStep A f (zeroMomentStep A f q) - zeroMomentStep A f q‖ ≤
      ‖zeroMomentStep A f q - q‖ := by
  set g₀ := gradient (quadMisfit A f) q
  rcases eq_or_ne g₀ 0 with hg₀ | hg₀
  · have hq₁ : zeroMomentStep A f q = q := by
      rw [zeroMomentStep_apply, show gradient (quadMisfit A f) q = g₀ from rfl, hg₀]
      simp
    rw [hq₁, hq₁]
  · set q₁ := zeroMomentStep A f q
    set g₁ := gradient (quadMisfit A f) q₁
    rcases eq_or_ne g₁ 0 with hg₁ | hg₁
    · rw [zeroMomentStep_apply, show gradient (quadMisfit A f) q₁ = g₁ from rfl, hg₁]
      simp
    · have hg₁_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁
      have horth : ⟪A q₁ - f, A q - f⟫_ℝ = 0 := inner_zeroMomentStep_residual hq_star q
      have hinner : ⟪g₁, q₁ - q⟫_ℝ = ‖A q₁ - f‖ ^ 2 := by
        rw [show g₁ = A.contLinear.adjoint (A q₁ - f) from gradient_quadMisfit A f q₁,
          ContinuousLinearMap.adjoint_inner_left, ← apply_sub_apply A q₁ q,
          show A q₁ - A q = (A q₁ - f) - (A q - f) by abel,
          inner_sub_right, real_inner_self_eq_norm_sq, horth, sub_zero]
      have hcs : ‖A q₁ - f‖ ^ 2 ≤ ‖g₁‖ * ‖q₁ - q‖ :=
        calc ‖A q₁ - f‖ ^ 2 = ⟪g₁, q₁ - q⟫_ℝ := hinner.symm
          _ ≤ |⟪g₁, q₁ - q⟫_ℝ| := le_abs_self _
          _ ≤ ‖g₁‖ * ‖q₁ - q‖ := abs_real_inner_le_norm g₁ (q₁ - q)
      have hnorm₁ : ‖zeroMomentStep A f q₁ - q₁‖ = ‖A q₁ - f‖ ^ 2 / ‖g₁‖ := by
        rw [zeroMomentStep_apply, sub_sub_cancel_left,
          show gradient (quadMisfit A f) q₁ = g₁ from rfl, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (quadMisfit_nonneg A f q₁))
            (sq_nonneg _)), quadMisfit_apply]
        have hg₁_ne : ‖g₁‖ ≠ 0 := hg₁_pos.ne'
        field_simp
      rw [hnorm₁]
      exact (div_le_iff₀ hg₁_pos).mpr (by linarith)

/-- Consecutive step displacements `‖zeroMomentIter A f q₀ (k + 1) - zeroMomentIter A f q₀ k‖` are
unconditionally antitone whenever `A q_star = f`. -/
theorem antitone_norm_succ_sub_zeroMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) :
    Antitone (fun k ↦ ‖zeroMomentIter A f q₀ (k + 1) - zeroMomentIter A f q₀ k‖) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [zeroMomentIter_succ, zeroMomentIter_succ]
    exact norm_zeroMomentStep_sub_le hq_star (zeroMomentIter A f q₀ k)

/-- Unconditional pointwise `o(1 / √k)` step-norm decay for the 0-moment steepest minimal-error
method whenever `A q_star = f`. -/
theorem tendsto_sqrt_mul_norm_succ_sub_zeroMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) *
      ‖zeroMomentIter A f q₀ (k + 1) - zeroMomentIter A f q₀ k‖) atTop (nhds 0) := by
  have hstep : ∀ k, zeroMomentIter A f q₀ (k + 1) =
      minErrorDirStep q_star (zeroMomentIter A f q₀ k)
        (-gradient (quadMisfit A f) (zeroMomentIter A f q₀ k)) := fun k ↦ by
    rw [zeroMomentIter_succ, zeroMomentStep_eq_minErrorDirStep hq_star]
  exact tendsto_sqrt_mul_norm_succ_sub_zero_of_minErrorDirStep_of_antitone hstep
    (antitone_norm_succ_sub_zeroMomentIter hq_star q₀)

/-- Exact step-length / misfit relation `J(q) = (1 / 2) * ‖∇J(q)‖ * ‖zeroMomentStep A f q - q‖`
when `A q_star = f`. -/
theorem quadMisfit_eq_half_norm_gradient_mul_norm_zeroMomentStep_sub {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (q : H) :
    quadMisfit A f q =
      (1 / 2 : ℝ) * ‖gradient (quadMisfit A f) q‖ * ‖zeroMomentStep A f q - q‖ := by
  set g := gradient (quadMisfit A f) q
  rcases eq_or_ne g 0 with hg0 | hg0
  · have hAq : A q = f := (gradient_quadMisfit_eq_zero_iff_of_eq hq_star q).mp hg0
    rw [zeroMomentStep_apply, show gradient (quadMisfit A f) q = g from rfl, hg0,
      quadMisfit_apply, sub_eq_zero.mpr hAq]
    simp
  · have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
    rw [zeroMomentStep_apply, sub_sub_cancel_left,
      show gradient (quadMisfit A f) q = g from rfl, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (quadMisfit_nonneg A f q)) (sq_nonneg _))]
    field_simp

/-- Quadratic misfit upper bound `J(q) ≤ (L / 2) * ‖zeroMomentStep A f q - q‖ ^ 2` when
`A q_star = f`. -/
theorem quadMisfit_le_half_quadLipConst_mul_norm_zeroMomentStep_sub_sq {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (q : H) :
    quadMisfit A f q ≤ (quadLipConst A / 2) * ‖zeroMomentStep A f q - q‖ ^ 2 := by
  rcases eq_or_lt_of_le (quadMisfit_nonneg A f q) with hJ0 | hJpos
  · rw [← hJ0]
    exact mul_nonneg (div_nonneg (quadLipConst_nonneg A) zero_le_two) (sq_nonneg _)
  · have hrel := quadMisfit_eq_half_norm_gradient_mul_norm_zeroMomentStep_sub hq_star q
    have hsq : (quadMisfit A f q) ^ 2 ≤
        quadMisfit A f q * ((quadLipConst A / 2) * ‖zeroMomentStep A f q - q‖ ^ 2) := by
      calc (quadMisfit A f q) ^ 2
          = (1 / 4 : ℝ) * ‖gradient (quadMisfit A f) q‖ ^ 2 *
              ‖zeroMomentStep A f q - q‖ ^ 2 := by
            rw [hrel]; ring
        _ ≤ (1 / 4 : ℝ) * (2 * quadLipConst A * quadMisfit A f q) *
              ‖zeroMomentStep A f q - q‖ ^ 2 := by
            gcongr
            exact norm_gradient_quadMisfit_sq_le A f q
        _ = quadMisfit A f q * ((quadLipConst A / 2) * ‖zeroMomentStep A f q - q‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left (by rwa [sq] at hsq) hJpos

/-- Unconditional superlinear functional rate `k * J(q_k) → 0` (`J(q_k) = o(1 / k)`) for the
0-moment steepest minimal-error method whenever `A q_star = f`. -/
theorem tendsto_mul_quadMisfit_zeroMomentIter_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (zeroMomentIter A f q₀ k)) atTop (nhds 0) := by
  have hrate := tendsto_sqrt_mul_norm_succ_sub_zeroMomentIter hq_star q₀
  have hsq : Tendsto (fun k : ℕ ↦ (quadLipConst A / 2) *
      (Real.sqrt (k : ℝ) *
        ‖zeroMomentIter A f q₀ (k + 1) - zeroMomentIter A f q₀ k‖) ^ 2) atTop (nhds 0) := by
    simpa using (hrate.pow 2).const_mul (quadLipConst A / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (quadMisfit_nonneg A f _)) fun k ↦ ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), zeroMomentIter_succ]
  calc (k : ℝ) * quadMisfit A f (zeroMomentIter A f q₀ k)
      ≤ (k : ℝ) * ((quadLipConst A / 2) *
          ‖zeroMomentStep A f (zeroMomentIter A f q₀ k) - zeroMomentIter A f q₀ k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (quadMisfit_le_half_quadLipConst_mul_norm_zeroMomentStep_sub_sq hq_star _)
          (Nat.cast_nonneg k)
    _ = (quadLipConst A / 2) * ((k : ℝ) *
          ‖zeroMomentStep A f (zeroMomentIter A f q₀ k) - zeroMomentIter A f q₀ k‖ ^ 2) := by ring

/-- Quadratic growth bound `(μ / 2) * ‖q - q_star‖ ^ 2 ≤ J(q)` for a `μ`-strongly convex quadratic
misfit with `A q_star = f`. -/
theorem half_mul_norm_sub_sq_le_quadMisfit_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) {μ : ℝ}
    (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f)) (q : H) :
    (μ / 2) * ‖q - q_star‖ ^ 2 ≤ quadMisfit A f q := by
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_quadMisfit A f x)).mp hstrong q_star (Set.mem_univ _) q
    (Set.mem_univ _)
  simp [sub_eq_zero.mpr hq_star] at htan
  rw [quadMisfit_apply]
  linarith

/-- One-step geometric contraction
`‖zeroMomentStep A f q - q_star‖ ^ 2 ≤ (1 - μ / L) * ‖q - q_star‖ ^ 2` for a `μ`-strongly convex
quadratic misfit. -/
theorem norm_zeroMomentStep_sub_sq_le_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f)) (q : H) :
    ‖zeroMomentStep A f q - q_star‖ ^ 2 ≤
      (1 - μ / quadLipConst A) * ‖q - q_star‖ ^ 2 := by
  rcases eq_or_ne q q_star with rfl | hne
  · simp [zeroMomentStep_apply, sub_eq_zero.mpr hq_star]
  · have hq_pos : 0 < ‖q - q_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hlow := half_mul_norm_sub_sq_le_quadMisfit_of_strongConvexOn hq_star hstrong q
    have hJ_pos : 0 < quadMisfit A f q := lt_of_lt_of_le (by positivity) hlow
    have hup := quadMisfit_le_half_quadLipConst_mul_norm_zeroMomentStep_sub_sq hq_star q
    have hL_pos : 0 < quadLipConst A := by
      by_contra hL_le
      push Not at hL_le
      have hL0 : quadLipConst A = 0 := le_antisymm hL_le (quadLipConst_nonneg A)
      rw [hL0, zero_div, zero_mul] at hup
      linarith
    have hstep_ge : (μ / quadLipConst A) * ‖q - q_star‖ ^ 2 ≤
        ‖zeroMomentStep A f q - q‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
      linarith
    rw [norm_zeroMomentStep_sub_sq hq_star q]
    linarith

/-- Per-iteration geometric contraction
`‖q_{k+1} - q_star‖ ^ 2 ≤ (1 - μ / L) * ‖q_k - q_star‖ ^ 2` for `zeroMomentIter` under `μ`-strong
convexity. -/
theorem norm_zeroMomentIter_succ_sub_sq_le_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f)) (q₀ : H) (k : ℕ) :
    ‖zeroMomentIter A f q₀ (k + 1) - q_star‖ ^ 2 ≤
      (1 - μ / quadLipConst A) * ‖zeroMomentIter A f q₀ k - q_star‖ ^ 2 := by
  rw [zeroMomentIter_succ]
  exact norm_zeroMomentStep_sub_sq_le_of_strongConvexOn hq_star hμ hstrong _

/-- Global `k`-step geometric contraction
`‖q_k - q_star‖ ^ 2 ≤ (1 - μ / L) ^ k * ‖q₀ - q_star‖ ^ 2` for `zeroMomentIter` under `μ`-strong
convexity. -/
theorem norm_zeroMomentIter_sub_sq_le_pow_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f)) (q₀ : H) (k : ℕ) :
    ‖zeroMomentIter A f q₀ k - q_star‖ ^ 2 ≤
      (1 - μ / quadLipConst A) ^ k * ‖q₀ - q_star‖ ^ 2 := by
  rcases eq_or_ne q₀ q_star with rfl | hne
  · have hfix : ∀ n, zeroMomentIter A f q₀ n = q₀ := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => simp [zeroMomentIter_succ, ihn, zeroMomentStep_apply, sub_eq_zero.mpr hq_star]
    simp [hfix k]
  · have hq_pos : 0 < ‖q₀ - q_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hnonneg : 0 ≤ 1 - μ / quadLipConst A :=
      nonneg_of_mul_nonneg_left
        ((sq_nonneg _).trans
          (norm_zeroMomentStep_sub_sq_le_of_strongConvexOn hq_star hμ hstrong q₀))
        hq_pos
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖zeroMomentIter A f q₀ (k + 1) - q_star‖ ^ 2
          ≤ (1 - μ / quadLipConst A) * ‖zeroMomentIter A f q₀ k - q_star‖ ^ 2 :=
            norm_zeroMomentIter_succ_sub_sq_le_of_strongConvexOn hq_star hμ hstrong q₀ k
        _ ≤ (1 - μ / quadLipConst A) *
              ((1 - μ / quadLipConst A) ^ k * ‖q₀ - q_star‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih hnonneg
        _ = (1 - μ / quadLipConst A) ^ (k + 1) * ‖q₀ - q_star‖ ^ 2 := by rw [pow_succ']; ring

end AntigradientMinError

end Papers.arxiv_2506_04866
