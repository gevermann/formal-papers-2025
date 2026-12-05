module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Reaction–Diffusion Linearization on `MeasureTheory.Lp ℂ 2 μ`

This module formalizes Subsection 5.2 of M. H. M. Rashid, *Certain Upper Bounds on the
$A$-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications*
(`arXiv:2507.05398v1`, `MOHD-2.tex`, lines 872–897), together with its unbounded
operator (`LinearPMap`, `ℝ≥0∞`-valued) generalization:

* **Exponential weight operator**: `expNegWeightSymbol` and `expNegWeightCLM` ($A = M_{e^{-V}}$)
  on `Lp ℂ 2 μ` for measurable potentials `V : X → ℝ` bounded from below, proved self-adjoint
  and positive semidefinite (`0 ≤ A`).
* **Linearized reaction multiplication operator**: `reactionDerivSymbol` and `reactionDerivCLM`
  ($M_{f'(\bar{u})}$) on `Lp ℂ 2 μ`, proved self-adjoint, $A$-adjointable, and $A$-self-adjoint,
  with $w_A(M_{f'(\bar{u})}) \le \sup_{x \in X} |f'(\bar{u}(x))|$ and exact equality on
  $\sigma$-finite open-positive Borel spaces when $f' \circ \bar{u}$ is continuous.
* **Bounded and unbounded reaction–diffusion stability bounds**:
  `semiNumericalRadius_linearizedReactionDiffusion_le` for $A^{1/2}$-bounded diffusion operators
  and `enormSemiNumericalRadius_linearizedReactionDiffusion_le` via `enormSemiNumericalRadius`
  for general partially defined linear operators `lap : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ`.
* **Concrete witness on `Set.Ioo (0 : ℝ) 1`**:
  `semiNumericalRadius_reactionDerivCLM_cubic_Ioo` and
  `exists_witness_linearizedReactionDiffusion_cubic_Ioo` for `V(x) = x`, `f(s) = s³`, and
  `ū(x) = x`.
-/

public section

namespace Papers.arxiv_2507_05398

open ContinuousLinearMap MeasureTheory MeasureTheory.Lp
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace

/-- Pointwise boundedness of `|deriv f (uBar x)|` implies `BddAbove` of its range. -/
theorem bddAbove_range_abs_deriv_comp {X : Type*} {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    BddAbove (Set.range fun x : X ↦ |deriv f (uBar x)|) :=
  ⟨hg_bdd.choose, by rintro _ ⟨x, rfl⟩; exact hg_bdd.choose_spec x⟩

section GeneralMeasureSpace

variable {X : Type*} [MeasurableSpace X]

/-- If `V : X → ℝ` is measurable and bounded from below, `x ↦ (Real.exp (-V x) : ℂ)` lies in
`MemLp _ ∞ μ`. -/
theorem memLp_expNegWeight (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) :
    MemLp (fun x : X ↦ ((Real.exp (-V x) : ℝ) : ℂ)) ∞ μ := by
  obtain ⟨c, hc⟩ := hV_bdd
  refine memLp_top_of_bound
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp hV_meas.neg)).aestronglyMeasurable
    (Real.exp (-c)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos (-V x)).le]
  exact Real.exp_le_exp.mpr (neg_le_neg (hc x))

/-- Essentially bounded symbol `x ↦ (Real.exp (-V x) : ℂ)` in `Lp ℂ ∞ μ` associated with a
measurable potential `V : X → ℝ` bounded from below. -/
@[expose] noncomputable def expNegWeightSymbol (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) : Lp ℂ ∞ μ :=
  (memLp_expNegWeight μ V hV_meas hV_bdd).toLp (fun x ↦ ((Real.exp (-V x) : ℝ) : ℂ))

theorem expNegWeightSymbol_def (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) : expNegWeightSymbol μ V hV_meas hV_bdd =
      (memLp_expNegWeight μ V hV_meas hV_bdd).toLp (fun x ↦ ((Real.exp (-V x) : ℝ) : ℂ)) := rfl

/-- Almost-everywhere evaluation of `expNegWeightSymbol`. -/
theorem coeFn_expNegWeightSymbol (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) : ⇑(expNegWeightSymbol μ V hV_meas hV_bdd) =ᵐ[μ]
      fun x : X ↦ ((Real.exp (-V x) : ℝ) : ℂ) :=
  expNegWeightSymbol_def μ V hV_meas hV_bdd ▸ (memLp_expNegWeight μ V hV_meas hV_bdd).coeFn_toLp

@[simp, grind =] theorem star_expNegWeightSymbol (μ : Measure X) (V : X → ℝ)
    (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) :
    star (expNegWeightSymbol μ V hV_meas hV_bdd) = expNegWeightSymbol μ V hV_meas hV_bdd := by
  apply Lp.ext; filter_upwards [Lp.coeFn_star (expNegWeightSymbol μ V hV_meas hV_bdd),
    coeFn_expNegWeightSymbol μ V hV_meas hV_bdd] with x hstar hx
  rw [hstar, Pi.star_apply, hx, RCLike.star_def, Complex.conj_ofReal]

/-- Exponential weight multiplication operator `u ↦ e^{-V} u` on `Lp ℂ 2 μ`. -/
@[expose] noncomputable def expNegWeightCLM (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  multiplicationOperator (expNegWeightSymbol μ V hV_meas hV_bdd)

theorem expNegWeightCLM_def (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) : expNegWeightCLM μ V hV_meas hV_bdd =
      multiplicationOperator (expNegWeightSymbol μ V hV_meas hV_bdd) := rfl

/-- Almost-everywhere pointwise action of `expNegWeightCLM`. -/
theorem expNegWeightCLM_ae (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) (u : Lp ℂ 2 μ) : expNegWeightCLM μ V hV_meas hV_bdd u =ᵐ[μ]
      fun x : X ↦ ((Real.exp (-V x) : ℝ) : ℂ) * u x := by
  filter_upwards [multiplicationOperator_ae (expNegWeightSymbol μ V hV_meas hV_bdd) u,
    coeFn_expNegWeightSymbol μ V hV_meas hV_bdd] with x hmul hsym
  rw [expNegWeightCLM_def, hmul, hsym, smul_eq_mul]

/-- The exponential weight operator `expNegWeightCLM` is self-adjoint on `Lp ℂ 2 μ`. -/
theorem isSelfAdjoint_expNegWeightCLM (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) : IsSelfAdjoint (expNegWeightCLM μ V hV_meas hV_bdd) := by
  rw [isSelfAdjoint_iff', expNegWeightCLM_def, adjoint_multiplicationOperator,
    star_expNegWeightSymbol]

private theorem inner_expNegWeightCLM_self_eq_integral (μ : Measure X) (V : X → ℝ)
    (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) (u : Lp ℂ 2 μ) :
    ⟪u, expNegWeightCLM μ V hV_meas hV_bdd u⟫_ℂ =
      ((∫ x : X, Real.exp (-V x) * ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]; refine integral_congr_ae ?_
  filter_upwards [expNegWeightCLM_ae μ V hV_meas hV_bdd u] with x hx
  rw [hx, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_mul, Complex.ofReal_pow]

private theorem integrable_expNeg_mul_norm_sq (μ : Measure X) (V : X → ℝ) (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) (u : Lp ℂ 2 μ) :
    Integrable (fun x : X ↦ Real.exp (-V x) * ‖u x‖ ^ 2) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) u (expNegWeightCLM μ V hV_meas hV_bdd u)).norm.congr ?_
  filter_upwards [expNegWeightCLM_ae μ V hV_meas hV_bdd u] with x hx
  rw [hx, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_pow,
    Complex.norm_real, RCLike.norm_ofReal, Real.norm_of_nonneg (Real.exp_pos (-V x)).le, abs_norm]

/-- The exponential weight multiplication operator `expNegWeightCLM` is positive semidefinite
(`0 ≤ expNegWeightCLM μ V hV_meas hV_bdd`). -/
theorem nonneg_expNegWeightCLM (μ : Measure X) {V : X → ℝ} (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) : 0 ≤ expNegWeightCLM μ V hV_meas hV_bdd := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_expNegWeightCLM μ V hV_meas hV_bdd, fun u ↦ ?_⟩
  rw [reApplyInnerSelf, inner_re_symm, inner_expNegWeightCLM_self_eq_integral]
  exact integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos (-V x)).le (sq_nonneg _)

private theorem sq_deformedNorm_expNegWeightCLM (μ : Measure X) {V : X → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) (u : Lp ℂ 2 μ) :
    (expNegWeightCLM μ V hV_meas hV_bdd).deformedNorm u ^ 2 =
      ∫ x : X, Real.exp (-V x) * ‖u x‖ ^ 2 ∂μ := by
  rw [sq_deformedNorm (nonneg_expNegWeightCLM μ hV_meas hV_bdd) u,
    inner_expNegWeightCLM_self_eq_integral]; rfl

/-- If `x ↦ deriv f (uBar x)` is measurable and bounded, its complex cast lies in
`MemLp _ ∞ μ`. -/
theorem memLp_reactionDeriv (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    MemLp (fun x : X ↦ ((deriv f (uBar x) : ℝ) : ℂ)) ∞ μ := by
  obtain ⟨M, hM⟩ := hg_bdd
  refine memLp_top_of_bound (Complex.measurable_ofReal.comp hg_meas).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]; exact hM x

/-- Essentially bounded symbol `x ↦ (deriv f (uBar x) : ℂ)` in `Lp ℂ ∞ μ` representing the
linearized reaction coefficient `f' ∘ ū`. -/
@[expose] noncomputable def reactionDerivSymbol (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) : Lp ℂ ∞ μ :=
  (memLp_reactionDeriv μ f uBar hg_meas hg_bdd).toLp (fun x ↦ ((deriv f (uBar x) : ℝ) : ℂ))

theorem reactionDerivSymbol_def (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    reactionDerivSymbol μ f uBar hg_meas hg_bdd = (memLp_reactionDeriv μ f uBar hg_meas
      hg_bdd).toLp (fun x ↦ ((deriv f (uBar x) : ℝ) : ℂ)) := rfl

/-- Almost-everywhere evaluation of `reactionDerivSymbol`. -/
theorem coeFn_reactionDerivSymbol (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    ⇑(reactionDerivSymbol μ f uBar hg_meas hg_bdd) =ᵐ[μ]
      fun x : X ↦ ((deriv f (uBar x) : ℝ) : ℂ) :=
  reactionDerivSymbol_def μ f uBar hg_meas hg_bdd ▸
    (memLp_reactionDeriv μ f uBar hg_meas hg_bdd).coeFn_toLp

@[simp, grind =] theorem star_reactionDerivSymbol (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    star (reactionDerivSymbol μ f uBar hg_meas hg_bdd) =
      reactionDerivSymbol μ f uBar hg_meas hg_bdd := by
  apply Lp.ext; filter_upwards [Lp.coeFn_star (reactionDerivSymbol μ f uBar hg_meas hg_bdd),
    coeFn_reactionDerivSymbol μ f uBar hg_meas hg_bdd] with x hstar hx
  rw [hstar, Pi.star_apply, hx, RCLike.star_def, Complex.conj_ofReal]

/-- Bounded multiplication operator `u ↦ (f' ∘ ū) u` on `Lp ℂ 2 μ`. -/
@[expose] noncomputable def reactionDerivCLM (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  multiplicationOperator (reactionDerivSymbol μ f uBar hg_meas hg_bdd)

theorem reactionDerivCLM_def (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    reactionDerivCLM μ f uBar hg_meas hg_bdd =
      multiplicationOperator (reactionDerivSymbol μ f uBar hg_meas hg_bdd) := rfl

/-- Almost-everywhere pointwise action of `reactionDerivCLM`. -/
theorem reactionDerivCLM_ae (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) (u : Lp ℂ 2 μ) :
    reactionDerivCLM μ f uBar hg_meas hg_bdd u =ᵐ[μ]
      fun x : X ↦ ((deriv f (uBar x) : ℝ) : ℂ) * u x := by
  filter_upwards [multiplicationOperator_ae (reactionDerivSymbol μ f uBar hg_meas hg_bdd) u,
    coeFn_reactionDerivSymbol μ f uBar hg_meas hg_bdd] with x hmul hsym
  rw [reactionDerivCLM_def, hmul, hsym, smul_eq_mul]

/-- The reaction-derivative multiplication operator `reactionDerivCLM` is self-adjoint on
`Lp ℂ 2 μ`. -/
theorem isSelfAdjoint_reactionDerivCLM (μ : Measure X) (f : ℝ → ℝ) (uBar : X → ℝ)
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    IsSelfAdjoint (reactionDerivCLM μ f uBar hg_meas hg_bdd) := by
  rw [isSelfAdjoint_iff', reactionDerivCLM_def, adjoint_multiplicationOperator,
    star_reactionDerivSymbol]

/-- Multiplication by the real symbol `deriv f ∘ uBar` commutes with `expNegWeightCLM` and is
therefore `(expNegWeightCLM μ V hV_meas hV_bdd)`-adjointable. -/
theorem hasSemiAdjoint_reactionDerivCLM (μ : Measure X) {V : X → ℝ} (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    (expNegWeightCLM μ V hV_meas hV_bdd).HasSemiAdjoint
      (reactionDerivCLM μ f uBar hg_meas hg_bdd) := by
  have hA := nonneg_expNegWeightCLM μ hV_meas hV_bdd
  rw [hasSemiAdjoint_iff_exists_isDeformedAdjoint hA]
  refine ⟨reactionDerivCLM μ f uBar hg_meas hg_bdd, (isDeformedAdjoint_iff hA).mpr ?_⟩
  rw [(isSelfAdjoint_reactionDerivCLM μ f uBar hg_meas hg_bdd).adjoint_eq, expNegWeightCLM_def,
    reactionDerivCLM_def]
  exact commute_multiplicationOperator _ _

/-- The reaction-derivative multiplication operator `reactionDerivCLM` is `A`-self-adjoint with
respect to `A = expNegWeightCLM μ V hV_meas hV_bdd`. -/
theorem isSemiSelfAdjoint_reactionDerivCLM (μ : Measure X) {V : X → ℝ} (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    (expNegWeightCLM μ V hV_meas hV_bdd).IsSemiSelfAdjoint
      (reactionDerivCLM μ f uBar hg_meas hg_bdd) := by
  rw [isSemiSelfAdjoint_def, isSelfAdjoint_iff', adjoint_comp,
    (isSelfAdjoint_reactionDerivCLM μ f uBar hg_meas hg_bdd).adjoint_eq,
    (isSelfAdjoint_expNegWeightCLM μ V hV_meas hV_bdd).adjoint_eq, expNegWeightCLM_def,
    reactionDerivCLM_def]
  exact (commute_multiplicationOperator _ _).symm

private theorem ae_inner_expNeg_reactionDeriv (μ : Measure X) {V : X → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) (u : Lp ℂ 2 μ) :
    (fun x : X ↦
      ⟪u x, expNegWeightCLM μ V hV_meas hV_bdd (reactionDerivCLM μ f uBar hg_meas hg_bdd u) x⟫_ℂ)
      =ᵐ[μ] fun x : X ↦ ((deriv f (uBar x) * (Real.exp (-V x) * ‖u x‖ ^ 2) : ℝ) : ℂ) := by
  filter_upwards [expNegWeightCLM_ae μ V hV_meas hV_bdd
      (reactionDerivCLM μ f uBar hg_meas hg_bdd u),
    reactionDerivCLM_ae μ f uBar hg_meas hg_bdd u] with x hA hg
  rw [hA, hg, ← mul_assoc, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    show ((Real.exp (-V x) : ℝ) : ℂ) * ((deriv f (uBar x) : ℝ) : ℂ) =
      ((deriv f (uBar x) * Real.exp (-V x) : ℝ) : ℂ) by push_cast; ring]
  simp [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

private theorem inner_expNeg_reactionDeriv_eq_integral (μ : Measure X) {V : X → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) (u : Lp ℂ 2 μ) :
    ⟪u, expNegWeightCLM μ V hV_meas hV_bdd (reactionDerivCLM μ f uBar hg_meas hg_bdd u)⟫_ℂ =
      ((∫ x : X, deriv f (uBar x) * (Real.exp (-V x) * ‖u x‖ ^ 2) ∂μ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_inner_expNeg_reactionDeriv μ hV_meas hV_bdd hg_meas hg_bdd u)

private theorem integrable_deriv_mul_expNeg_norm_sq (μ : Measure X) {V : X → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) (u : Lp ℂ 2 μ) :
    Integrable (fun x : X ↦ deriv f (uBar x) * (Real.exp (-V x) * ‖u x‖ ^ 2)) μ := by
  refine (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) u
    (expNegWeightCLM μ V hV_meas hV_bdd (reactionDerivCLM μ f uBar hg_meas hg_bdd u)))).congr ?_
  filter_upwards [ae_inner_expNeg_reactionDeriv μ hV_meas hV_bdd hg_meas hg_bdd u] with x hx
  change (⟪u x, expNegWeightCLM μ V hV_meas hV_bdd
    (reactionDerivCLM μ f uBar hg_meas hg_bdd u) x⟫_ℂ).re = _
  rw [hx, Complex.ofReal_re]

/-- Upper bound `w_A(M_{f'(ū)}) ≤ sup_x |f'(ū(x))|` on any nonempty measurable space `(X, μ)`. -/
theorem semiNumericalRadius_reactionDerivCLM_le_sSup [Nonempty X] (μ : Measure X) {V : X → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius
        (reactionDerivCLM μ f uBar hg_meas hg_bdd) ≤
      sSup (Set.range fun x : X ↦ |deriv f (uBar x)|) := by
  set A := expNegWeightCLM μ V hV_meas hV_bdd
  set M_g := reactionDerivCLM μ f uBar hg_meas hg_bdd
  set S := sSup (Set.range fun x : X ↦ |deriv f (uBar x)|)
  have hA := nonneg_expNegWeightCLM μ hV_meas hV_bdd
  have hMg_bdd := (hasSemiAdjoint_reactionDerivCLM μ hV_meas hV_bdd hg_meas hg_bdd).isSemiBounded hA
  have hrange_bdd := bddAbove_range_abs_deriv_comp hg_bdd
  rw [semiNumericalRadius_le_iff hA hMg_bdd
    ((abs_nonneg _).trans (le_csSup hrange_bdd ⟨Classical.arbitrary X, rfl⟩))]
  intro u hu
  have hW1 : ∫ x : X, Real.exp (-V x) * ‖u x‖ ^ 2 ∂μ = 1 := by
    rw [← sq_deformedNorm_expNegWeightCLM μ hV_meas hV_bdd u, hu, one_pow]
  rw [inner_expNeg_reactionDeriv_eq_integral, Complex.norm_real]
  calc ‖∫ x : X, deriv f (uBar x) * (Real.exp (-V x) * ‖u x‖ ^ 2) ∂μ‖
      ≤ ∫ x : X, ‖deriv f (uBar x) * (Real.exp (-V x) * ‖u x‖ ^ 2)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : X, S * (Real.exp (-V x) * ‖u x‖ ^ 2) ∂μ := by
        refine integral_mono (integrable_deriv_mul_expNeg_norm_sq μ hV_meas hV_bdd hg_meas
          hg_bdd u).norm ((integrable_expNeg_mul_norm_sq μ V hV_meas hV_bdd u).const_mul S)
          fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (Real.exp_pos (-V x)).le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (le_csSup hrange_bdd ⟨x, rfl⟩)
          (mul_nonneg (Real.exp_pos (-V x)).le (sq_nonneg _))
    _ = S := by rw [integral_const_mul, hW1, mul_one]

/-- **Weighted reaction–diffusion stability inequality**: for a `C¹` reaction nonlinearity `f`,
measurable state `uBar : X → ℝ` with bounded `|deriv f (uBar x)|`, and any `A^{1/2}`-bounded
diffusion operator `lap` on `Lp ℂ 2 μ`,
`w_A(lap + M_{f'(ū)}) ≤ sup_x |f'(ū(x))| + w_A(lap)`. -/
theorem semiNumericalRadius_linearizedReactionDiffusion_le [Nonempty X] (μ : Measure X)
    {V : X → ℝ} (hV_meas : Measurable V) (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {uBar : X → ℝ} (huBar : Measurable uBar)
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) {lap : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hlap : (expNegWeightCLM μ V hV_meas hV_bdd).IsSemiBounded lap) :
    (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius (lap + reactionDerivCLM μ f uBar
        (hf.continuous_deriv_one.measurable.comp huBar) hg_bdd) ≤
      sSup (Set.range fun x : X ↦ |deriv f (uBar x)|) +
        (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius lap := by
  set A := expNegWeightCLM μ V hV_meas hV_bdd
  have hg_meas := hf.continuous_deriv_one.measurable.comp huBar
  have hA := nonneg_expNegWeightCLM μ hV_meas hV_bdd
  have hMg_bdd := (hasSemiAdjoint_reactionDerivCLM μ hV_meas hV_bdd hg_meas hg_bdd).isSemiBounded hA
  calc A.semiNumericalRadius (lap + reactionDerivCLM μ f uBar hg_meas hg_bdd)
      ≤ A.semiNumericalRadius lap +
          A.semiNumericalRadius (reactionDerivCLM μ f uBar hg_meas hg_bdd) :=
        semiNumericalRadius_add_le hA hlap hMg_bdd
    _ ≤ A.semiNumericalRadius lap + sSup (Set.range fun x : X ↦ |deriv f (uBar x)|) :=
        add_le_add_right
          (semiNumericalRadius_reactionDerivCLM_le_sSup μ hV_meas hV_bdd hg_meas hg_bdd) _
    _ = sSup (Set.range fun x : X ↦ |deriv f (uBar x)|) + A.semiNumericalRadius lap := add_comm _ _

end GeneralMeasureSpace

section UnboundedOperators

/-- Extended-real `A`-numerical radius `w_A^∞(L)` of a partially defined linear operator
`L : H →ₗ.[ℂ] H` with respect to a bounded operator `A : H →L[ℂ] H`. -/
@[expose] noncomputable def enormSemiNumericalRadius {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (L : H →ₗ.[ℂ] H) : ℝ≥0∞ :=
  ⨆ (u : L.domain) (_ : A.deformedNorm (u : H) = 1), ENNReal.ofReal ‖⟪(u : H), A (L u)⟫_ℂ‖

theorem enormSemiNumericalRadius_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (L : H →ₗ.[ℂ] H) : enormSemiNumericalRadius A L =
      ⨆ (u : L.domain) (_ : A.deformedNorm (u : H) = 1),
        ENNReal.ofReal ‖⟪(u : H), A (L u)⟫_ℂ‖ := rfl

/-- Subadditivity of `enormSemiNumericalRadius` when perturbing a partially defined linear
operator `L₁ : H →ₗ.[ℂ] H` by an `A^{1/2}`-bounded operator `L₂ : H →L[ℂ] H` for `0 ≤ A`. -/
theorem enormSemiNumericalRadius_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} (hA : 0 ≤ A) (L₁ : H →ₗ.[ℂ] H) {L₂ : H →L[ℂ] H} (hL₂ : A.IsSemiBounded L₂) :
    enormSemiNumericalRadius A (L₁ + L₂.toLinearMap.toPMap ⊤) ≤
      enormSemiNumericalRadius A L₁ + ENNReal.ofReal (A.semiNumericalRadius L₂) := by
  rw [enormSemiNumericalRadius_def, enormSemiNumericalRadius_def]; refine iSup₂_le fun u hu ↦ ?_
  set u₁ : L₁.domain := ⟨(u : H), u.2.1⟩
  have hnorm : ‖⟪(u : H), A ((L₁ + L₂.toLinearMap.toPMap ⊤) u)⟫_ℂ‖ ≤
      ‖⟪(u₁ : H), A (L₁ u₁)⟫_ℂ‖ + ‖⟪(u : H), A (L₂ (u : H))⟫_ℂ‖ := by
    rw [show (L₁ + L₂.toLinearMap.toPMap ⊤) u = L₁ u₁ + L₂ (u : H) from rfl, map_add,
      inner_add_right]
    exact norm_add_le _ _
  calc ENNReal.ofReal ‖⟪(u : H), A ((L₁ + L₂.toLinearMap.toPMap ⊤) u)⟫_ℂ‖
      ≤ ENNReal.ofReal (‖⟪(u₁ : H), A (L₁ u₁)⟫_ℂ‖ + ‖⟪(u : H), A (L₂ (u : H))⟫_ℂ‖) :=
        ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal ‖⟪(u₁ : H), A (L₁ u₁)⟫_ℂ‖ + ENNReal.ofReal ‖⟪(u : H), A (L₂ (u : H))⟫_ℂ‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ (⨆ (v : L₁.domain) (_ : A.deformedNorm (v : H) = 1),
            ENNReal.ofReal ‖⟪(v : H), A (L₁ v)⟫_ℂ‖) + ENNReal.ofReal (A.semiNumericalRadius L₂) :=
        add_le_add (le_iSup₂ (f := fun (v : L₁.domain) (_ : A.deformedNorm (v : H) = 1) ↦
          ENNReal.ofReal ‖⟪(v : H), A (L₁ v)⟫_ℂ‖) u₁ hu)
          (ENNReal.ofReal_le_ofReal (norm_deformedInner_self_le_semiNumericalRadius hA hL₂ hu))

/-- **Unbounded weighted reaction–diffusion stability inequality**: for a `C¹` reaction
nonlinearity `f`, measurable state `uBar : X → ℝ` with bounded `|deriv f (uBar x)|`, and any
partially defined linear operator `lap : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ`,
`w_A^∞(lap + M_{f'(ū)}) ≤ ENNReal.ofReal (sup_x |f'(ū(x))|) + w_A^∞(lap)`. -/
theorem enormSemiNumericalRadius_linearizedReactionDiffusion_le {X : Type*} [MeasurableSpace X]
    [Nonempty X] (μ : Measure X) {V : X → ℝ} (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {uBar : X → ℝ} (huBar : Measurable uBar) (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M)
    (lap : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) :
    enormSemiNumericalRadius (expNegWeightCLM μ V hV_meas hV_bdd) (lap + (reactionDerivCLM μ f uBar
        (hf.continuous_deriv_one.measurable.comp huBar) hg_bdd).toLinearMap.toPMap ⊤) ≤
      ENNReal.ofReal (sSup (Set.range fun x : X ↦ |deriv f (uBar x)|)) +
        enormSemiNumericalRadius (expNegWeightCLM μ V hV_meas hV_bdd) lap := by
  set A := expNegWeightCLM μ V hV_meas hV_bdd
  have hg_meas := hf.continuous_deriv_one.measurable.comp huBar
  set M_g := reactionDerivCLM μ f uBar hg_meas hg_bdd
  have hA := nonneg_expNegWeightCLM μ hV_meas hV_bdd
  have hMg_bdd := (hasSemiAdjoint_reactionDerivCLM μ hV_meas hV_bdd hg_meas hg_bdd).isSemiBounded hA
  calc enormSemiNumericalRadius A (lap + M_g.toLinearMap.toPMap ⊤)
      ≤ enormSemiNumericalRadius A lap + ENNReal.ofReal (A.semiNumericalRadius M_g) :=
        enormSemiNumericalRadius_add_le hA lap hMg_bdd
    _ ≤ enormSemiNumericalRadius A lap +
          ENNReal.ofReal (sSup (Set.range fun x : X ↦ |deriv f (uBar x)|)) := by
        gcongr; exact semiNumericalRadius_reactionDerivCLM_le_sSup μ hV_meas hV_bdd hg_meas hg_bdd
    _ = ENNReal.ofReal (sSup (Set.range fun x : X ↦ |deriv f (uBar x)|)) +
          enormSemiNumericalRadius A lap := add_comm _ _

end UnboundedOperators

section OpenPosMeasureSpace

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Exact `A`-numerical radius of `reactionDerivCLM`** on a sigma-finite open-positive Borel
space: when `x ↦ deriv f (uBar x)` is continuous and bounded,
`w_A(M_{f'(ū)}) = sup_x |f'(ū(x))|`. -/
theorem semiNumericalRadius_reactionDerivCLM_eq_sSup [Nonempty X] (μ : Measure X)
    [SigmaFinite μ] [μ.IsOpenPosMeasure] {V : X → ℝ} (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} {uBar : X → ℝ}
    (hg_meas : Measurable fun x : X ↦ deriv f (uBar x))
    (hg_cont : Continuous fun x : X ↦ deriv f (uBar x))
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius
        (reactionDerivCLM μ f uBar hg_meas hg_bdd) =
      sSup (Set.range fun x : X ↦ |deriv f (uBar x)|) := by
  set A := expNegWeightCLM μ V hV_meas hV_bdd
  set M_g := reactionDerivCLM μ f uBar hg_meas hg_bdd
  set g : X → ℝ := fun x ↦ deriv f (uBar x)
  have hA := nonneg_expNegWeightCLM μ hV_meas hV_bdd
  have hMg_bdd := (hasSemiAdjoint_reactionDerivCLM μ hV_meas hV_bdd hg_meas hg_bdd).isSemiBounded hA
  refine le_antisymm (semiNumericalRadius_reactionDerivCLM_le_sSup μ hV_meas hV_bdd hg_meas hg_bdd)
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨x₀, rfl⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set U : Set X := g ⁻¹' Metric.ball (g x₀) ε
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage hg_cont
  have hμU_ne : μ U ≠ 0 := (hU_open.measure_pos μ ⟨x₀, Metric.mem_ball_self hε⟩).ne'
  have hU_union : U = ⋃ k : ℕ, U ∩ {x : X | V x ≤ (k : ℝ)} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ let ⟨k, hk⟩ := exists_nat_ge (V x); ⟨k, hx, hk⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  obtain ⟨k, hk_ne⟩ : ∃ k : ℕ, μ (U ∩ {x : X | V x ≤ (k : ℝ)}) ≠ 0 := by
    by_contra h; push Not at h; exact hμU_ne (hU_union ▸ measure_iUnion_null h)
  obtain ⟨E, hE, hES, hμE_pos, hμE_lt_top⟩ := Measure.exists_subset_measure_lt_top
    (hU_open.measurableSet.inter (measurableSet_le hV_meas measurable_const))
    (pos_iff_ne_zero.mpr hk_ne)
  have hμE_ne_top : μ E ≠ ∞ := hμE_lt_top.ne
  set u : Lp ℂ 2 μ := indicatorConstLp 2 hE hμE_ne_top (1 : ℂ)
  set φ : X → ℝ := fun x ↦ Real.exp (-V x) * ‖u x‖ ^ 2
  have hu_coe := indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hμE_ne_top) (c := (1 : ℂ))
  have hφ_int := integrable_expNeg_mul_norm_sq μ V hV_meas hV_bdd u
  have hgφ_int := integrable_deriv_mul_expNeg_norm_sq μ hV_meas hV_bdd hg_meas hg_bdd u
  have hW_eq := (sq_deformedNorm_expNegWeightCLM μ hV_meas hV_bdd u).symm
  have hu_norm_pos : 0 < ‖u‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    exact mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos hμE_pos.ne' hμE_ne_top) _)
  have hnorm_sq_int : Integrable (fun x : X ↦ ‖u x‖ ^ 2) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) u u).norm.congr ?_
    filter_upwards with x
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  have hW_pos : 0 < ∫ x : X, φ x ∂μ := by
    have hlow_eq : Real.exp (-(k : ℝ)) * ‖u‖ ^ 2 =
        ∫ x : X, Real.exp (-(k : ℝ)) * ‖u x‖ ^ 2 ∂μ := by
      rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq u]
    refine (mul_pos (Real.exp_pos _) (sq_pos_of_pos hu_norm_pos)).trans_le
      (hlow_eq.le.trans (integral_mono_ae (hnorm_sq_int.const_mul _) hφ_int ?_))
    filter_upwards [hu_coe] with x hu_ae
    dsimp [φ]
    by_cases hxE : x ∈ E
    · exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (hES hxE).2)) (sq_nonneg _)
    · rw [hu_ae, Set.indicator_of_notMem hxE]; simp
  have hdiff_le : |∫ x : X, g x * φ x ∂μ - g x₀ * ∫ x : X, φ x ∂μ| ≤ ε * ∫ x : X, φ x ∂μ := by
    have hsub_int : Integrable (fun x : X ↦ (g x - g x₀) * φ x) μ := by
      simp_rw [sub_mul]; exact hgφ_int.sub (hφ_int.const_mul (g x₀))
    have hsub_eq : ∫ x : X, g x * φ x ∂μ - g x₀ * ∫ x : X, φ x ∂μ =
        ∫ x : X, (g x - g x₀) * φ x ∂μ := by
      simp_rw [sub_mul]; rw [integral_sub hgφ_int (hφ_int.const_mul (g x₀)), integral_const_mul]
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc ‖∫ x : X, (g x - g x₀) * φ x ∂μ‖
        ≤ ∫ x : X, ‖(g x - g x₀) * φ x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : X, ε * φ x ∂μ := by
          refine integral_mono_ae hsub_int.norm (hφ_int.const_mul ε) ?_
          filter_upwards [hu_coe] with x hu_ae
          have hφ_nonneg : 0 ≤ φ x := mul_nonneg (Real.exp_pos (-V x)).le (sq_nonneg _)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nonneg]
          by_cases hxE : x ∈ E
          · exact mul_le_mul_of_nonneg_right (Metric.mem_ball.mp (hES hxE).1).le hφ_nonneg
          · dsimp [φ]; rw [hu_ae, Set.indicator_of_notMem hxE]; simp
      _ = ε * ∫ x : X, φ x ∂μ := integral_const_mul ε φ
  have hq := norm_deformedInner_self_le_semiNumericalRadius_mul_sq hA hMg_bdd u
  rw [inner_expNeg_reactionDeriv_eq_integral, Complex.norm_real,
    Real.norm_eq_abs, ← hW_eq] at hq
  have habs := abs_sub (∫ x : X, g x * φ x ∂μ) (∫ x : X, g x * φ x ∂μ - g x₀ * ∫ x : X, φ x ∂μ)
  rw [sub_sub_cancel, abs_mul, abs_of_nonneg hW_pos.le] at habs
  exact le_of_mul_le_mul_right (by linarith) hW_pos

/-- Specialization of `semiNumericalRadius_reactionDerivCLM_eq_sSup` to a `C¹` reaction function
`f : ℝ → ℝ` and continuous state `uBar : X → ℝ`. -/
theorem semiNumericalRadius_reactionDerivCLM_eq_sSup_of_contDiff [Nonempty X] (μ : Measure X)
    [SigmaFinite μ] [μ.IsOpenPosMeasure] {V : X → ℝ} (hV_meas : Measurable V)
    (hV_bdd : ∃ c : ℝ, ∀ x : X, c ≤ V x) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {uBar : X → ℝ} (huBar : Continuous uBar)
    (hg_bdd : ∃ M : ℝ, ∀ x : X, |deriv f (uBar x)| ≤ M) :
    (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius (reactionDerivCLM μ f uBar
        (hf.continuous_deriv_one.measurable.comp huBar.measurable) hg_bdd) =
      sSup (Set.range fun x : X ↦ |deriv f (uBar x)|) :=
  semiNumericalRadius_reactionDerivCLM_eq_sSup μ hV_meas hV_bdd
    (hf.continuous_deriv_one.measurable.comp huBar.measurable)
    (hf.continuous_deriv_one.comp huBar) hg_bdd

end OpenPosMeasureSpace

/-! ### Concrete Intended-Domain Witness on `Set.Ioo (0 : ℝ) 1` -/

section CubicIntervalWitness

attribute [local instance] Measure.Subtype.measureSpace

private theorem deriv_cubic_eq (s : ℝ) : deriv (fun t : ℝ ↦ t ^ 3) s = 3 * s ^ 2 := by simp

/-- Uniform bound `|deriv (fun s ↦ s ^ 3) x| ≤ 3` on the open unit interval
`Set.Ioo (0 : ℝ) 1`. -/
theorem bdd_deriv_cubic_Ioo :
    ∃ M : ℝ, ∀ x : Set.Ioo (0 : ℝ) 1, |deriv (fun s : ℝ ↦ s ^ 3) (x : ℝ)| ≤ M :=
  ⟨3, fun x ↦ by rw [deriv_cubic_eq, abs_of_nonneg (by positivity)]; nlinarith [x.2.1.le, x.2.2.le]⟩

/-- On `Ω = Set.Ioo (0 : ℝ) 1`, the supremum of `|deriv (fun s ↦ s ^ 3) x| = 3 x²` equals `3`. -/
theorem sSup_range_abs_deriv_cubic_Ioo :
    sSup (Set.range fun x : Set.Ioo (0 : ℝ) 1 ↦ |deriv (fun s : ℝ ↦ s ^ 3) (x : ℝ)|) = 3 := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  have hrange_bdd := bddAbove_range_abs_deriv_comp (uBar := Subtype.val) bdd_deriv_cubic_Ioo
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only
    rw [deriv_cubic_eq, abs_of_nonneg (by positivity)]; nlinarith [x.2.1.le, x.2.2.le]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min (1 / 2) (ε / 6); have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    let xδ : Set.Ioo (0 : ℝ) 1 := ⟨1 - δ, ⟨by linarith [min_le_left (1 / 2) (ε / 6)], by linarith⟩⟩
    have hxδ_le := le_csSup hrange_bdd ⟨xδ, rfl⟩
    have hxδ_val : 3 - ε ≤ |deriv (fun s : ℝ ↦ s ^ 3) (xδ : ℝ)| := by
      rw [deriv_cubic_eq, abs_of_nonneg (by positivity)]
      change 3 - ε ≤ 3 * (1 - δ) ^ 2; nlinarith [sq_nonneg δ, min_le_right (1 / 2) (ε / 6)]
    linarith

/-- Concrete non-degenerate witness on `Ω = Set.Ioo (0 : ℝ) 1` equipped with Lebesgue `volume`,
non-constant potential `V(x) = x`, smooth cubic nonlinearity `f(s) = s³`, and profile `ū(x) = x`:
the weighted `A`-numerical radius of `reactionDerivCLM` equals `3`, and every `A^{1/2}`-bounded
operator `lap` satisfies `w_A(lap + M_{f'(ū)}) ≤ 3 + w_A(lap)`. -/
theorem semiNumericalRadius_reactionDerivCLM_cubic_Ioo :
    let Ω := Set.Ioo (0 : ℝ) 1
    let μ : Measure Ω := volume
    let V : Ω → ℝ := Subtype.val
    let hV_meas : Measurable V := measurable_subtype_coe
    let hV_bdd : ∃ c : ℝ, ∀ x : Ω, c ≤ V x := ⟨0, fun x ↦ x.2.1.le⟩
    let f : ℝ → ℝ := fun s ↦ s ^ 3
    let uBar : Ω → ℝ := Subtype.val
    ∃ (hf : ContDiff ℝ 1 f),
      let hg_meas : Measurable fun x : Ω ↦ deriv f (uBar x) :=
        hf.continuous_deriv_one.measurable.comp measurable_subtype_coe
      (∃ x₁ x₂ : Ω, V x₁ ≠ V x₂) ∧
        (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius
            (reactionDerivCLM μ f uBar hg_meas bdd_deriv_cubic_Ioo) = 3 ∧
        ∀ (lap : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
          (expNegWeightCLM μ V hV_meas hV_bdd).IsSemiBounded lap →
          (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius
              (lap + reactionDerivCLM μ f uBar hg_meas bdd_deriv_cubic_Ioo) ≤
            3 + (expNegWeightCLM μ V hV_meas hV_bdd).semiNumericalRadius lap := by
  intro Ω μ V hV_meas hV_bdd f uBar
  have hf : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  refine ⟨hf, ?_⟩; intro hg_meas
  have : Nonempty Ω := ⟨⟨1 / 2, by dsimp [Ω]; norm_num⟩⟩
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ, Ω]; rw [Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet,
      Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : μ.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure ℝ) isOpen_Ioo.isOpenEmbedding_subtypeVal
  refine ⟨⟨⟨1 / 4, by dsimp [Ω]; norm_num⟩, ⟨3 / 4, by dsimp [Ω]; norm_num⟩,
      by dsimp [V]; norm_num⟩,
    by rw [semiNumericalRadius_reactionDerivCLM_eq_sSup_of_contDiff μ hV_meas hV_bdd hf
        continuous_subtype_val bdd_deriv_cubic_Ioo, sSup_range_abs_deriv_cubic_Ioo],
    fun lap hlap ↦ by
      rw [← sSup_range_abs_deriv_cubic_Ioo]
      exact semiNumericalRadius_linearizedReactionDiffusion_le μ hV_meas hV_bdd hf
        measurable_subtype_coe bdd_deriv_cubic_Ioo hlap⟩

private theorem deformedNorm_indicator_univ_Ioo_pos
    (hV_meas : Measurable (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ))
    (hV_bdd : ∃ c : ℝ, ∀ x : Set.Ioo (0 : ℝ) 1, c ≤ (x : ℝ))
    (hμ_univ : (volume : Measure (Set.Ioo (0 : ℝ) 1)) Set.univ = 1) :
    0 < (expNegWeightCLM (volume : Measure (Set.Ioo (0 : ℝ) 1))
        Subtype.val hV_meas hV_bdd).deformedNorm
      (indicatorConstLp 2 MeasurableSet.univ
        (by rw [hμ_univ]; exact ENNReal.one_ne_top) (1 : ℂ)) := by
  set μ : Measure (Set.Ioo (0 : ℝ) 1) := volume
  set u₀ := indicatorConstLp 2 MeasurableSet.univ (by rw [hμ_univ]; exact ENNReal.one_ne_top)
    (1 : ℂ)
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have hμ_real : μ.real Set.univ = 1 := by simp [Measure.real, hμ_univ]
  refine lt_of_le_of_ne (deformedNorm_nonneg _ u₀) (sq_pos_iff.mp ?_).symm
  rw [sq_deformedNorm_expNegWeightCLM μ hV_meas hV_bdd u₀]
  refine (by rw [integral_const, smul_eq_mul, hμ_real, one_mul]; exact Real.exp_pos (-1) :
    0 < ∫ _ : Set.Ioo (0 : ℝ) 1, Real.exp (-1) ∂μ).trans_le
    (integral_mono_ae (integrable_const _)
      (integrable_expNeg_mul_norm_sq μ Subtype.val hV_meas hV_bdd u₀) ?_)
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
    (hμs := by rw [hμ_univ]; exact ENNReal.one_ne_top) (c := (1 : ℂ))] with x hx
  rw [hx, Set.indicator_univ, norm_one, one_pow, mul_one]
  exact Real.exp_le_exp.mpr (neg_le_neg x.2.2.le)

/-- Joint concrete witness on `Ω = Set.Ioo (0 : ℝ) 1` exhibiting a nontrivial bounded operator
`lap` and a partially defined linear operator `lapP` with non-zero domain satisfying the
hypotheses and conclusions of both `semiNumericalRadius_linearizedReactionDiffusion_le` and
`enormSemiNumericalRadius_linearizedReactionDiffusion_le`. -/
theorem exists_witness_linearizedReactionDiffusion_cubic_Ioo :
    let Ω := Set.Ioo (0 : ℝ) 1
    let μ : Measure Ω := volume
    let V : Ω → ℝ := Subtype.val
    let hV_meas : Measurable V := measurable_subtype_coe
    let hV_bdd : ∃ c : ℝ, ∀ x : Ω, c ≤ V x := ⟨0, fun x ↦ x.2.1.le⟩
    let f : ℝ → ℝ := fun s ↦ s ^ 3
    let uBar : Ω → ℝ := Subtype.val
    ∃ (hf : ContDiff ℝ 1 f) (lap : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
      (lapP : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ),
      let hg_meas : Measurable fun x : Ω ↦ deriv f (uBar x) :=
        hf.continuous_deriv_one.measurable.comp measurable_subtype_coe
      let A := expNegWeightCLM μ V hV_meas hV_bdd
      let M_g := reactionDerivCLM μ f uBar hg_meas bdd_deriv_cubic_Ioo
      lap ≠ 0 ∧ A.IsSemiBounded lap ∧
        A.semiNumericalRadius (lap + M_g) ≤ 3 + A.semiNumericalRadius lap ∧
        lapP.domain ≠ ⊥ ∧ enormSemiNumericalRadius A lapP = 2 ∧
        enormSemiNumericalRadius A (lapP + M_g.toLinearMap.toPMap ⊤) ≤
          ENNReal.ofReal 3 + enormSemiNumericalRadius A lapP := by
  intro Ω μ V hV_meas hV_bdd f uBar
  have hf : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  have : Nonempty Ω := ⟨⟨1 / 2, by dsimp [Ω]; norm_num⟩⟩
  have hμ_univ : μ Set.univ = 1 := by
    dsimp [μ, Ω]; rw [Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  set u₀ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ
    (by rw [hμ_univ]; exact ENNReal.one_ne_top) (1 : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hμ_real : μ.real Set.univ = 1 := by simp [Measure.real, hμ_univ]
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, hμ_real]; simp
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  set lap : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := -(2 : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  set lapP : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ := lap.toLinearMap.toPMap (Submodule.span ℂ {u₀})
  refine ⟨hf, lap, lapP, ?_⟩; intro hg_meas A M_g
  have hA := nonneg_expNegWeightCLM μ hV_meas hV_bdd
  have hlap_sb : A.IsSemiBounded lap := (IsSemiBounded.one A).smul (-(2 : ℂ))
  have hscale (x : Lp ℂ 2 μ) : ‖⟪x, A (-(2 : ℂ) • x)⟫_ℂ‖ = 2 * ‖⟪x, A x⟫_ℂ‖ := by
    rw [map_smul, inner_smul_right, norm_mul, _root_.norm_neg, Complex.norm_two]
  have hlapP_rad : enormSemiNumericalRadius A lapP = 2 := by
    rw [enormSemiNumericalRadius_def]; refine le_antisymm (iSup₂_le fun v hv ↦ ?_) ?_
    · have hcs := norm_deformedInner_le hA (v : Lp ℂ 2 μ) (v : Lp ℂ 2 μ); rw [hv, mul_one] at hcs
      exact (ENNReal.ofReal_le_ofReal (by
        change ‖⟪(v : Lp ℂ 2 μ), A (-(2 : ℂ) • (v : Lp ℂ 2 μ))⟫_ℂ‖ ≤ 2
        rw [hscale]; linarith)).trans_eq (by norm_num)
    · have hdn_pos := deformedNorm_indicator_univ_Ioo_pos hV_meas hV_bdd hμ_univ
      set w : Lp ℂ 2 μ := ((A.deformedNorm u₀ : ℂ)⁻¹) • u₀
      have hw_dom : w ∈ lapP.domain := by
        rw [LinearMap.toPMap_domain]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u₀))
      have hw_norm : A.deformedNorm w = 1 := by
        rw [deformedNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hdn_pos.le,
          inv_mul_cancel₀ hdn_pos.ne']
      have hre : RCLike.re ⟪w, A w⟫_ℂ = 1 := by rw [← sq_deformedNorm hA w, hw_norm, one_pow]
      refine (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2).trans_le
        ((ENNReal.ofReal_le_ofReal ?_).trans (le_iSup₂ (f := fun (v : lapP.domain)
          (_ : A.deformedNorm (v : Lp ℂ 2 μ) = 1) ↦
          ENNReal.ofReal ‖⟪(v : Lp ℂ 2 μ), A (lapP v)⟫_ℂ‖) ⟨w, hw_dom⟩ hw_norm))
      change 2 ≤ ‖⟪w, A (-(2 : ℂ) • w)⟫_ℂ‖; rw [hscale]; linarith [hre ▸ RCLike.re_le_norm ⟪w,
        A w⟫_ℂ]
  refine ⟨fun h ↦ by
      have h0 := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ ‖T u₀‖) h
      simp [lap, norm_smul, hu₀_norm] at h0,
    hlap_sb, ?_,
    by rw [LinearMap.toPMap_domain, ne_eq, Submodule.span_singleton_eq_bot]; exact hu₀_ne,
    hlapP_rad, ?_⟩
  · rw [← sSup_range_abs_deriv_cubic_Ioo]; exact semiNumericalRadius_linearizedReactionDiffusion_le
      μ hV_meas hV_bdd hf measurable_subtype_coe bdd_deriv_cubic_Ioo hlap_sb
  · rw [← sSup_range_abs_deriv_cubic_Ioo]
    exact enormSemiNumericalRadius_linearizedReactionDiffusion_le
      μ hV_meas hV_bdd hf measurable_subtype_coe bdd_deriv_cubic_Ioo lapP

end CubicIntervalWitness

end Papers.arxiv_2507_05398
