module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François-Xavier Briol, Alexandra Gessner,
   Toni Karvonen, Maren Mahsereci, "A Dictionary of Closed-Form Kernel Mean Embeddings",
   arXiv:2504.18830 (v1), https://arxiv.org/abs/2504.18830v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18830.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Section 4.2: Langevin Stein Reproducing Kernels

Formalization of Section 4.2 (`main.tex:624-650`, Equations `(61)`–`(62)`) of Briol, Gessner,
Karvonen, and Mahsereci (2025), establishing:

1. The Langevin Stein reproducing kernel $\tilde{K}(x, y)$ constructed from a base kernel $K$
   and score function $s(x) = \nabla_x \log p(x)$ on $\mathbb{R}^\iota$ (Equation `(61)`).
2. Zero mean embedding $\tilde{K}_P(x) = 0$ and zero double integral $\tilde{K}_{PP} = 0$
   under integration by parts against $P(\mathrm{d}y) = p(y) \, \mathrm{d}y$ (Equation `(62)`).
3. Shifted Stein kernels $\tilde{K}^C(x, y) = \tilde{K}(x, y) + C$ satisfying
   $\tilde{K}^C_P(x) = C$ and $\tilde{K}^C_{PP} = C$ for probability measures $P$.
4. Invariance of the score function $\nabla \log (\tilde{p}(x) / Z) = \nabla \log \tilde{p}(x)$
   under unnormalized densities ($Z > 0$).
5. A concrete non-vacuous instantiation on the 1D standard Gaussian with the Gaussian RBF kernel.

## Main declarations

* `Papers.arxiv_2504_18830.partialCoord`, `Papers.arxiv_2504_18830.gradCoord`: coordinate
  partial derivatives and gradient on `ι → ℝ`.
* `Papers.arxiv_2504_18830.langevinSteinKernel`: Langevin Stein kernel $\tilde{K}(x, y)$
  (Equation `(61)`).
* `Papers.arxiv_2504_18830.langevinSteinKernel_mean_eq_zero`,
  `Papers.arxiv_2504_18830.langevinSteinKernel_double_eq_zero`: vanishing of $\tilde{K}_P(x)$
  and $\tilde{K}_{PP}$ (Equation `(62)`).
* `Papers.arxiv_2504_18830.shiftedLangevinSteinKernel`,
  `Papers.arxiv_2504_18830.shiftedLangevinSteinKernel_mean_eq`,
  `Papers.arxiv_2504_18830.shiftedLangevinSteinKernel_double_eq`: constant-embedding shifted
  Stein kernels $\tilde{K}^C(x, y) = \tilde{K}(x, y) + C$.
* `Papers.arxiv_2504_18830.score_unnormalized_eq`: invariance of $\nabla \log p$ under
  unknown normalizing constant $Z > 0$.
* `Papers.arxiv_2504_18830.langevinSteinKernel_gaussian1D_witness`: non-vacuous instantiation
  for the standard Gaussian distribution and Gaussian RBF base kernel.

## Source correspondence

* Equation `(61)` (`main.tex:631-638`): `partialCoord`, `gradCoord`, `langevinSteinKernel`.
* Equation `(62)` (`eq:stein_embeddings`, `main.tex:641-644`): `langevinSteinKernel_mean_eq_zero`,
  `langevinSteinKernel_double_eq_zero`, `shiftedLangevinSteinKernel`,
  `shiftedLangevinSteinKernel_mean_eq`, `shiftedLangevinSteinKernel_double_eq`.
* Unnormalized score invariance (`main.tex:646-647`): `score_unnormalized_eq`.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real BigOperators

namespace Papers.arxiv_2504_18830

public section

section SteinDefinitions

/-- Coordinate partial derivative $\partial_{x_i} f(x)$ on `ι → ℝ`. -/
@[expose] noncomputable def partialCoord {ι : Type*} [DecidableEq ι] (i : ι)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)

theorem partialCoord_def {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → ℝ) → ℝ)
    (x : ι → ℝ) :
    partialCoord i f x = deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) := rfl

/-- Coordinate gradient $\nabla f(x) = (\partial_{x_i} f(x))_{i \in \iota}$ on `ι → ℝ`. -/
@[expose] noncomputable def gradCoord {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ partialCoord i f x

theorem gradCoord_def {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    gradCoord f x = fun i ↦ partialCoord i f x := rfl

/-- The Langevin Stein reproducing kernel
$$\tilde{K}(x, y) = K(x, y) \langle s(x), s(y) \rangle + \langle \nabla_x K(x, y), s(y) \rangle
+ \langle \nabla_y K(x, y), s(x) \rangle + \mathrm{Tr}(\nabla_x \nabla_y K(x, y))$$
on `ι → ℝ` with base kernel $K$ and score function $s(x) = \nabla_x \log p(x)$. -/
@[expose] noncomputable def langevinSteinKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ)) (x y : ι → ℝ) : ℝ :=
  K x y * dotProduct (s x) (s y) +
    dotProduct (gradCoord (fun u ↦ K u y) x) (s y) +
    dotProduct (gradCoord (fun v ↦ K x v) y) (s x) +
    ∑ i, partialCoord i (fun u ↦ partialCoord i (fun v ↦ K u v) y) x

theorem langevinSteinKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ)) (x y : ι → ℝ) :
    langevinSteinKernel K s x y =
      K x y * dotProduct (s x) (s y) +
        dotProduct (gradCoord (fun u ↦ K u y) x) (s y) +
        dotProduct (gradCoord (fun v ↦ K x v) y) (s x) +
        ∑ i, partialCoord i (fun u ↦ partialCoord i (fun v ↦ K u v) y) x := rfl

/-- Shifted Langevin Stein kernel $\tilde{K}^C(x, y) = \tilde{K}(x, y) + C$. -/
@[expose] noncomputable def shiftedLangevinSteinKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ)) (C : ℝ) (x y : ι → ℝ) : ℝ :=
  langevinSteinKernel K s x y + C

theorem shiftedLangevinSteinKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ)) (C : ℝ) (x y : ι → ℝ) :
    shiftedLangevinSteinKernel K s C x y = langevinSteinKernel K s x y + C := rfl

/-- Invariance of the score function under an unknown positive normalizing constant $Z > 0$:
$\nabla \log (\tilde{p}(x) / Z) = \nabla \log \tilde{p}(x)$. -/
theorem score_unnormalized_eq {ι : Type*} [DecidableEq ι]
    {pTilde : (ι → ℝ) → ℝ} {Z : ℝ} (hZ : 0 < Z) {x : ι → ℝ} (hp : 0 < pTilde x)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun t : ℝ ↦ pTilde (Function.update x i t)) (x i)) :
    gradCoord (fun y ↦ Real.log (pTilde y / Z)) x = gradCoord (fun y ↦ Real.log (pTilde y)) x := by
  ext i
  simp only [gradCoord_def, partialCoord_def]
  have hp0 : pTilde (Function.update x i (x i)) ≠ 0 := by
    simpa [Function.update_eq_self] using hp.ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (pTilde (Function.update x i t) / Z))
      ((deriv (fun t : ℝ ↦ pTilde (Function.update x i t)) (x i) / Z) /
        (pTilde (Function.update x i (x i)) / Z)) (x i) :=
    ((hdiff i).hasDerivAt.div_const Z).log (div_ne_zero hp0 hZ.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (pTilde (Function.update x i t)))
      (deriv (fun t : ℝ ↦ pTilde (Function.update x i t)) (x i) /
        pTilde (Function.update x i (x i))) (x i) :=
    (hdiff i).hasDerivAt.log hp0
  rw [hd1.deriv, hd2.deriv, div_div_div_cancel_right₀ hZ.ne']

end SteinDefinitions

section SteinMeanIdentities

private lemma integral_deriv_eq_zero_of_tendsto {F F' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t) (hint : Integrable F')
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 0)) :
    ∫ t : ℝ, F' t = 0 := by
  have h1 : ∫ t in Iic (0 : ℝ), F' t = F 0 := by
    simpa using MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hderiv t) hint.integrableOn hbot
  have h2 : ∫ t in Ioi (0 : ℝ), F' t = -F 0 := by
    simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hderiv t) hint.integrableOn htop
  rw [← integral_add_compl measurableSet_Iic hint, Set.compl_Iic, h1, h2]
  ring

private lemma integral_pi_partial_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (F F' : (ι → ℝ) → ℝ)
    (hderiv : ∀ y : ι → ℝ,
      HasDerivAt (fun t : ℝ ↦ F (Function.update y i t)) (F' y) (y i))
    (hint : Integrable F')
    (hbot : ∀ y : ι → ℝ, Tendsto (fun t : ℝ ↦ F (Function.update y i t)) atBot (𝓝 0))
    (htop : ∀ y : ι → ℝ, Tendsto (fun t : ℝ ↦ F (Function.update y i t)) atTop (𝓝 0)) :
    ∫ y : ι → ℝ, F' y = 0 := by
  let e₀ := Equiv.piSplitAt i (fun _ : ι ↦ ℝ)
  let e : (ι → ℝ) ≃ᵐ ℝ × ∀ j : {j // j ≠ i}, ℝ :=
    { toEquiv := e₀
      measurable_toFun :=
        (measurable_pi_apply i).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          have heq : (fun p : ℝ × ∀ k : {k // k ≠ j}, ℝ ↦ e₀.symm p j) = fun p ↦ p.1 := by
            ext p; simp [e₀]
          rw [heq]
          exact measurable_fst
        · have heq : (fun p : ℝ × ∀ k : {k // k ≠ i}, ℝ ↦ e₀.symm p j) =
              fun p ↦ p.2 ⟨j, hji⟩ := by
            ext p; simp [e₀, hji]
          rw [heq]
          exact (measurable_pi_apply _).comp measurable_snd }
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ (volume : Measure ℝ)) i
  have hint_prod : Integrable (fun q : ℝ × ∀ j : {j // j ≠ i}, ℝ ↦ F' (e.symm q))
      (volume.prod volume) :=
    ((MeasurePreserving.symm e hmp).integrable_comp hint.aestronglyMeasurable).mpr hint
  rw [← (MeasurePreserving.symm e hmp).integral_comp' F', MeasureTheory.integral_prod _ hint_prod,
    MeasureTheory.integral_integral_swap hint_prod]
  have hae : ∀ᵐ z : (∀ j : {j // j ≠ i}, ℝ) ∂volume,
      ∫ t : ℝ, F' (e.symm (t, z)) = 0 := by
    filter_upwards [hint_prod.prod_left_ae] with z hint1
    set y₀ : ι → ℝ := e₀.symm (0, z)
    have hupd : ∀ t : ℝ, e.symm (t, z) = Function.update y₀ i t := by
      intro t
      change e₀.symm (t, z) = Function.update y₀ i t
      ext j
      by_cases hji : j = i
      · subst hji
        simp [e₀, y₀]
      · simp [e₀, y₀, hji]
    have hd1 : ∀ t : ℝ,
        HasDerivAt (fun u : ℝ ↦ F (Function.update y₀ i u)) (F' (e.symm (t, z))) t := by
      intro t
      have ht := hderiv (Function.update y₀ i t)
      simp only [Function.update_self, Function.update_idem] at ht
      simpa [hupd t] using ht
    exact integral_deriv_eq_zero_of_tendsto hd1 hint1 (hbot y₀) (htop y₀)
  rw [integral_congr_ae hae, MeasureTheory.integral_zero]

/-- Vanishing of the kernel mean embedding $\tilde{K}_P(x) = 0$ for the Langevin
Stein kernel when $P(\mathrm{d}y) = p(y)\,\mathrm{d}y$ has score $s(y) = \nabla \log p(y)$ and
the boundary terms $p(y)\bigl(K(x, y) s_i(x) + \partial_{x_i} K(x, y)\bigr)$ vanish as
$|y_i| \to \infty$. -/
theorem langevinSteinKernel_mean_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (p : (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ))
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_meas : Measurable p)
    (hscore : ∀ y i, HasDerivAt (fun t : ℝ ↦ p (Function.update y i t))
      (p y * s y i) (y i))
    (x : ι → ℝ)
    (hg_deriv : ∀ y i,
      HasDerivAt (fun t : ℝ ↦ K x (Function.update y i t) * s x i +
          partialCoord i (fun u ↦ K u (Function.update y i t)) x)
        (partialCoord i (fun v ↦ K x v) y * s x i +
          partialCoord i (fun u ↦ partialCoord i (fun v ↦ K u v) y) x) (y i))
    (hint : ∀ i, Integrable (fun y : ι → ℝ ↦
      p y * (s x i * (K x y * s y i + partialCoord i (fun v ↦ K x v) y) +
        (partialCoord i (fun u ↦ K u y) x * s y i +
          partialCoord i (fun u ↦ partialCoord i (fun v ↦ K u v) y) x))))
    (hbot : ∀ y i, Tendsto (fun t : ℝ ↦
      p (Function.update y i t) * (K x (Function.update y i t) * s x i +
        partialCoord i (fun u ↦ K u (Function.update y i t)) x)) atBot (𝓝 0))
    (htop : ∀ y i, Tendsto (fun t : ℝ ↦
      p (Function.update y i t) * (K x (Function.update y i t) * s x i +
        partialCoord i (fun u ↦ K u (Function.update y i t)) x)) atTop (𝓝 0)) :
    kernelMeanEmbedding (langevinSteinKernel K s)
      (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) x = 0 := by
  rw [kernelMeanEmbedding_def,
    integral_withDensity_eq_integral_toReal_smul (hp_meas.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp_nonneg _), smul_eq_mul]
  have hdecomp : ∀ y : ι → ℝ,
      p y * langevinSteinKernel K s x y =
        ∑ i, p y * (s x i * (K x y * s y i + partialCoord i (fun v ↦ K x v) y) +
          (partialCoord i (fun u ↦ K u y) x * s y i +
            partialCoord i (fun u ↦ partialCoord i (fun v ↦ K u v) y) x)) := by
    intro y
    simp only [langevinSteinKernel_def, gradCoord_def, dotProduct, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hdecomp]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  refine integral_pi_partial_eq_zero i
    (fun y ↦ p y * (K x y * s x i + partialCoord i (fun u ↦ K u y) x))
    (fun y ↦ p y * (s x i * (K x y * s y i + partialCoord i (fun v ↦ K x v) y) +
      (partialCoord i (fun u ↦ K u y) x * s y i +
        partialCoord i (fun u ↦ partialCoord i (fun v ↦ K u v) y) x)))
    (fun y ↦ ?_) (hint i) (fun y ↦ hbot y i) (fun y ↦ htop y i)
  have hprod := (hscore y i).mul (hg_deriv y i)
  rw [Function.update_eq_self] at hprod
  refine hprod.congr_deriv ?_
  ring

/-- Vanishing of the double Stein kernel integral $\tilde{K}_{PP} = 0$ when
$\tilde{K}_P(x) = 0$ for all $x$. -/
theorem langevinSteinKernel_double_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ)) (P : Measure (ι → ℝ))
    (hmean : ∀ x, kernelMeanEmbedding (langevinSteinKernel K s) P x = 0) :
    kernelDoubleIntegral (langevinSteinKernel K s) P P = 0 := by
  rw [kernelDoubleIntegral_def]
  simp_rw [hmean, MeasureTheory.integral_zero]

/-- Constant mean embedding $\tilde{K}^C_P(x) = C$ for the shifted Stein kernel
$\tilde{K}^C(x, y) = \tilde{K}(x, y) + C$ against a probability measure $P$. -/
theorem shiftedLangevinSteinKernel_mean_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ)) (C : ℝ)
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (x : ι → ℝ)
    (hInt : Integrable (langevinSteinKernel K s x) P)
    (hmean : kernelMeanEmbedding (langevinSteinKernel K s) P x = 0) :
    kernelMeanEmbedding (shiftedLangevinSteinKernel K s C) P x = C := by
  rw [kernelMeanEmbedding_def]
  simp_rw [shiftedLangevinSteinKernel_def]
  rw [integral_add hInt (integrable_const C), ← kernelMeanEmbedding_def, hmean,
    integral_const, probReal_univ, one_smul, zero_add]

/-- Constant double integral $\tilde{K}^C_{PP} = C$ for the shifted Stein kernel
$\tilde{K}^C(x, y) = \tilde{K}(x, y) + C$ against a probability measure $P$. -/
theorem shiftedLangevinSteinKernel_double_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → (ι → ℝ) → ℝ) (s : (ι → ℝ) → (ι → ℝ)) (C : ℝ)
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hInt : ∀ x, Integrable (langevinSteinKernel K s x) P)
    (hmean : ∀ x, kernelMeanEmbedding (langevinSteinKernel K s) P x = 0) :
    kernelDoubleIntegral (shiftedLangevinSteinKernel K s C) P P = C := by
  rw [kernelDoubleIntegral_def]
  simp_rw [shiftedLangevinSteinKernel_mean_eq K s C P _ (hInt _) (hmean _)]
  rw [integral_const, probReal_univ, one_smul]

end SteinMeanIdentities

section NonVacuousWitness

private lemma hasDerivAt_gaussianRBF1D_first (x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - y) ^ 2 / 2))
      (-(x - y) * Real.exp (-(x - y) ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(u - y) ^ 2 / 2) (-(x - y)) x := by
    have hp : HasDerivAt (fun u : ℝ ↦ -((u - y) ^ 2)) (-(2 * (x - y) ^ 1 * 1)) x :=
      (((hasDerivAt_id x).sub_const y).pow 2).neg
    refine (hp.div_const 2).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_exp (-(x - y) ^ 2 / 2)).comp x h1).congr_deriv ?_
  ring

private lemma hasDerivAt_gaussianRBF1D_second (x y : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.exp (-(x - v) ^ 2 / 2))
      ((x - y) * Real.exp (-(x - y) ^ 2 / 2)) y := by
  have h1 : HasDerivAt (fun v : ℝ ↦ -(x - v) ^ 2 / 2) (x - y) y := by
    have hp : HasDerivAt (fun v : ℝ ↦ -((x - v) ^ 2)) (-(2 * (x - y) ^ 1 * (-1))) y := by
      have hsub : HasDerivAt (fun v : ℝ ↦ x - v) (0 - 1) y :=
        (hasDerivAt_const y x).sub (hasDerivAt_id y)
      convert (hsub.pow 2).neg using 1
      ring
    refine (hp.div_const 2).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_exp (-(x - y) ^ 2 / 2)).comp y h1).congr_deriv ?_
  ring

/-- Concrete non-vacuous witness instantiating `langevinSteinKernel_mean_eq_zero` and
`langevinSteinKernel_double_eq_zero` on $\mathbb{R}^1$ (`ι = Fin 1`) with the standard Gaussian
density $p(y) = \phi(y)$, score $s(y)_0 = -y$, and Gaussian RBF kernel
$K(x, y) = \exp(-(x_0 - y_0)^2 / 2)$. -/
theorem langevinSteinKernel_gaussian1D_witness :
    let K : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x y ↦ Real.exp (-(x 0 - y 0) ^ 2 / 2)
    let p : (Fin 1 → ℝ) → ℝ := fun y ↦ ProbabilityTheory.gaussianPDFReal 0 1 (y 0)
    let s : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ -(y 0)
    let P : Measure (Fin 1 → ℝ) := volume.withDensity fun y ↦ ENNReal.ofReal (p y)
    (∀ x, kernelMeanEmbedding (langevinSteinKernel K s) P x = 0) ∧
      kernelDoubleIntegral (langevinSteinKernel K s) P P = 0 := by
  intro K p s P
  have hscore : ∀ (y : Fin 1 → ℝ) (i : Fin 1),
      HasDerivAt (fun t : ℝ ↦ p (Function.update y i t)) (p y * s y i) (y i) := by
    intro y i
    rw [Subsingleton.elim i 0]
    have hupd : (fun t : ℝ ↦ p (Function.update y 0 t)) =
        ProbabilityTheory.gaussianPDFReal 0 1 := by
      ext t; simp [p]
    rw [hupd]
    refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (y 0)).congr_deriv ?_
    simp [p, s]
    ring
  have hpartial_x : ∀ x y : Fin 1 → ℝ,
      partialCoord 0 (fun u ↦ K u y) x = -(x 0 - y 0) * K x y := by
    intro x y
    have hupd : (fun t : ℝ ↦ K (Function.update x 0 t) y) =
        fun t ↦ Real.exp (-(t - y 0) ^ 2 / 2) := by
      ext t; simp [K]
    rw [partialCoord_def, hupd]
    exact (hasDerivAt_gaussianRBF1D_first (x 0) (y 0)).deriv
  have hpartial_y : ∀ x y : Fin 1 → ℝ,
      partialCoord 0 (fun v ↦ K x v) y = (x 0 - y 0) * K x y := by
    intro x y
    have hupd : (fun t : ℝ ↦ K x (Function.update y 0 t)) =
        fun t ↦ Real.exp (-(x 0 - t) ^ 2 / 2) := by
      ext t; simp [K]
    rw [partialCoord_def, hupd]
    exact (hasDerivAt_gaussianRBF1D_second (x 0) (y 0)).deriv
  have hmixed : ∀ x y : Fin 1 → ℝ,
      partialCoord 0 (fun u ↦ partialCoord 0 (fun v ↦ K u v) y) x =
        (1 - (x 0 - y 0) ^ 2) * K x y := by
    intro x y
    have hfn : (fun u : Fin 1 → ℝ ↦ partialCoord 0 (fun v ↦ K u v) y) =
        fun u ↦ (u 0 - y 0) * K u y := by
      ext u; exact hpartial_y u y
    rw [hfn, partialCoord_def]
    have hupd : (fun t : ℝ ↦ ((Function.update x 0 t) 0 - y 0) * K (Function.update x 0 t) y) =
        fun t ↦ (t - y 0) * Real.exp (-(t - y 0) ^ 2 / 2) := by
      ext t; simp [K]
    rw [hupd]
    have hd := ((hasDerivAt_id (x 0)).sub_const (y 0)).mul
      (hasDerivAt_gaussianRBF1D_first (x 0) (y 0))
    refine hd.deriv.trans ?_
    dsimp only [K, id_eq]
    ring
  have hg_deriv : ∀ (x y : Fin 1 → ℝ) (i : Fin 1),
      HasDerivAt (fun t : ℝ ↦ K x (Function.update y i t) * s x i +
          partialCoord i (fun u ↦ K u (Function.update y i t)) x)
        (partialCoord i (fun v ↦ K x v) y * s x i +
          partialCoord i (fun u ↦ partialCoord i (fun v ↦ K u v) y) x) (y i) := by
    intro x y i
    rw [Subsingleton.elim i 0]
    have hfn : (fun t : ℝ ↦ K x (Function.update y 0 t) * s x 0 +
          partialCoord 0 (fun u ↦ K u (Function.update y 0 t)) x) =
        fun t ↦ (-x 0 - (x 0 - t)) * Real.exp (-(x 0 - t) ^ 2 / 2) := by
      ext t
      rw [hpartial_x x (Function.update y 0 t)]
      simp [K, s]
      ring
    rw [hfn, hpartial_y x y, hmixed x y]
    have hd1 : HasDerivAt (fun t : ℝ ↦ -x 0 - (x 0 - t)) 1 (y 0) := by
      convert ((hasDerivAt_const (y 0) (-x 0)).sub
        ((hasDerivAt_const (y 0) (x 0)).sub (hasDerivAt_id (y 0)))) using 1
      · ext t; simp
      · ring
    refine (hd1.mul (hasDerivAt_gaussianRBF1D_second (x 0) (y 0))).congr_deriv ?_
    dsimp only [K, s]
    ring
  have hmean : ∀ x, kernelMeanEmbedding (langevinSteinKernel K s) P x = 0 := by
    intro x
    refine langevinSteinKernel_mean_eq_zero K p s
      (fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (y 0))
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply 0))
      hscore x (hg_deriv x) (fun i ↦ ?_) (fun y i ↦ ?_) (fun y i ↦ ?_)
    · rw [Subsingleton.elim i 0]
      let e := Equiv.piSplitAt (0 : Fin 1) (fun _ : Fin 1 ↦ ℝ)
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        TauCeti.measurePreserving_piSplitAt (fun _ : Fin 1 ↦ (volume : Measure ℝ)) 0
      have hpoly : ∀ t : ℝ,
          p (e.symm (t, fun _ ↦ 0)) *
            (s x 0 * (K x (e.symm (t, fun _ ↦ 0)) * s (e.symm (t, fun _ ↦ 0)) 0 +
              partialCoord 0 (fun v ↦ K x v) (e.symm (t, fun _ ↦ 0))) +
              (partialCoord 0 (fun u ↦ K u (e.symm (t, fun _ ↦ 0))) x *
                s (e.symm (t, fun _ ↦ 0)) 0 +
                partialCoord 0 (fun u ↦ partialCoord 0 (fun v ↦ K u v)
                  (e.symm (t, fun _ ↦ 0))) x)) =
          ((1 - 2 * x 0 ^ 2) * (1 : ℝ) + (5 * x 0) * t + (-2 : ℝ) * t ^ 2) *
            Real.exp (-(x 0 - t) ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 t := by
        intro t
        set y₀ : Fin 1 → ℝ := e.symm (t, fun _ ↦ 0)
        have hy0 : y₀ 0 = t := by simp [e, y₀]
        rw [hpartial_x x y₀, hpartial_y x y₀, hmixed x y₀]
        dsimp only [p, s, K]
        rw [hy0]
        ring
      have hbnd : ∀ t : ℝ, ‖Real.exp (-(x 0 - t) ^ 2 / 2)‖ ≤ 1 := by
        intro t
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0 - t)])
      have h0 : Integrable (fun t : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 t) :=
        ProbabilityTheory.integrable_gaussianPDFReal 0 1
      have h1 : Integrable (fun t : ℝ ↦ t * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
        have hb : 0 < (2 : ℝ)⁻¹ := by norm_num
        have hs : (-1 : ℝ) < (1 : ℝ) := by norm_num
        have hi := integrable_rpow_mul_exp_neg_mul_sq hb hs
        have heq : (fun t : ℝ ↦ t * ProbabilityTheory.gaussianPDFReal 0 1 t) =
            fun t ↦ (√(2 * π))⁻¹ * (t ^ (1 : ℝ) * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)) := by
          ext t
          rw [ProbabilityTheory.gaussianPDFReal_def]
          simp only [NNReal.coe_one, mul_one, Real.rpow_one]
          ring_nf
        rw [heq]
        exact hi.const_mul _
      have h2 : Integrable (fun t : ℝ ↦ t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
        have hb : 0 < (2 : ℝ)⁻¹ := by norm_num
        have hs : (-1 : ℝ) < (2 : ℝ) := by norm_num
        have hi := integrable_rpow_mul_exp_neg_mul_sq hb hs
        have heq : (fun t : ℝ ↦ t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 t) =
            fun t ↦ (√(2 * π))⁻¹ * (t ^ (2 : ℝ) * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)) := by
          ext t
          rw [ProbabilityTheory.gaussianPDFReal_def]
          simp only [NNReal.coe_one, mul_one, Real.rpow_two]
          ring_nf
        rw [heq]
        exact hi.const_mul _
      have h1d : Integrable (fun t : ℝ ↦
          ((1 - 2 * x 0 ^ 2) * (1 : ℝ) + (5 * x 0) * t + (-2 : ℝ) * t ^ 2) *
            Real.exp (-(x 0 - t) ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 t) := by
        have hsum : Integrable (fun t : ℝ ↦
            ((1 - 2 * x 0 ^ 2) * (1 : ℝ) + (5 * x 0) * t + (-2 : ℝ) * t ^ 2) *
              ProbabilityTheory.gaussianPDFReal 0 1 t) := by
          have hlin : Integrable (fun t : ℝ ↦
              ((1 - 2 * x 0 ^ 2) * (1 : ℝ)) * ProbabilityTheory.gaussianPDFReal 0 1 t +
              (5 * x 0) * (t * ProbabilityTheory.gaussianPDFReal 0 1 t) +
              (-2 : ℝ) * (t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 t)) :=
            ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
          refine hlin.congr (Filter.Eventually.of_forall fun t ↦ ?_)
          ring
        have hmul := hsum.bdd_mul
          (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(x 0 - t) ^ 2 / 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall hbnd)
        refine hmul.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        ring
      have h2d : Integrable (fun q : ℝ × ∀ j : {j // j ≠ (0 : Fin 1)}, ℝ ↦
          p (e.symm q) *
            (s x 0 * (K x (e.symm q) * s (e.symm q) 0 +
              partialCoord 0 (fun v ↦ K x v) (e.symm q)) +
              (partialCoord 0 (fun u ↦ K u (e.symm q)) x * s (e.symm q) 0 +
                partialCoord 0 (fun u ↦ partialCoord 0 (fun v ↦ K u v) (e.symm q)) x))) := by
        have heq_q : (fun q : ℝ × ∀ j : {j // j ≠ (0 : Fin 1)}, ℝ ↦
            p (e.symm q) *
              (s x 0 * (K x (e.symm q) * s (e.symm q) 0 +
                partialCoord 0 (fun v ↦ K x v) (e.symm q)) +
                (partialCoord 0 (fun u ↦ K u (e.symm q)) x * s (e.symm q) 0 +
                  partialCoord 0 (fun u ↦ partialCoord 0 (fun v ↦ K u v) (e.symm q)) x))) =
            fun q ↦ ((1 - 2 * x 0 ^ 2) * (1 : ℝ) + (5 * x 0) * q.1 + (-2 : ℝ) * q.1 ^ 2) *
              Real.exp (-(x 0 - q.1) ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 q.1 := by
          ext ⟨t, z⟩
          have hz : z = fun _ ↦ 0 := by ext ⟨j, hj⟩; fin_cases j; exact False.elim (hj rfl)
          subst hz
          exact hpoly t
        rw [heq_q]
        have : IsEmpty {j // j ≠ (0 : Fin 1)} := ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact hj rfl⟩
        exact h1d.comp_fst (ν := volume)
      refine ((hmp.integrable_comp h2d.aestronglyMeasurable).mpr h2d).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [e.symm_apply_apply]
    · rw [Subsingleton.elim i 0]
      have hfn : (fun t : ℝ ↦
          p (Function.update y 0 t) * (K x (Function.update y 0 t) * s x 0 +
            partialCoord 0 (fun u ↦ K u (Function.update y 0 t)) x)) =
          fun t ↦ (t * ProbabilityTheory.gaussianPDFReal 0 1 t) *
            Real.exp (-(x 0 - t) ^ 2 / 2) +
            (-2 * x 0) *
              (ProbabilityTheory.gaussianPDFReal 0 1 t * Real.exp (-(x 0 - t) ^ 2 / 2)) := by
        ext t
        rw [hpartial_x x (Function.update y 0 t)]
        simp [p, K, s]
        ring
      rw [hfn]
      have ht1 : Tendsto (fun t : ℝ ↦ t * ProbabilityTheory.gaussianPDFReal 0 1 t) atBot (𝓝 0) :=
        TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp atBot_le_cocompact
      have ht2 : Tendsto (ProbabilityTheory.gaussianPDFReal 0 1) atBot (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atBot atBot := by
          have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atBot atTop := by
            have hc := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (tendsto_neg_atBot_atTop : Tendsto (Neg.neg : ℝ → ℝ) atBot atTop)
            simpa [Function.comp_def, neg_sq] using hc
          have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 * (-(2 : ℝ)⁻¹)) atBot atBot :=
            Tendsto.atTop_mul_const_of_neg (by norm_num) hpow
          simpa [div_eq_mul_inv, neg_div] using h1
        rw [ProbabilityTheory.gaussianPDFReal_def]
        simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (√(2 * π * (1 : ℝ≥0)))⁻¹
      have hbnd : IsBoundedUnder (· ≤ ·) atBot
          (fun t : ℝ ↦ ‖Real.exp (-(x 0 - t) ^ 2 / 2)‖) :=
        ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0 - t)]))⟩
      simpa using (ht1.zero_mul_isBoundedUnder_le hbnd).add
        ((ht2.zero_mul_isBoundedUnder_le hbnd).const_mul (-2 * x 0))
    · rw [Subsingleton.elim i 0]
      have hfn : (fun t : ℝ ↦
          p (Function.update y 0 t) * (K x (Function.update y 0 t) * s x 0 +
            partialCoord 0 (fun u ↦ K u (Function.update y 0 t)) x)) =
          fun t ↦ (t * ProbabilityTheory.gaussianPDFReal 0 1 t) *
            Real.exp (-(x 0 - t) ^ 2 / 2) +
            (-2 * x 0) *
              (ProbabilityTheory.gaussianPDFReal 0 1 t * Real.exp (-(x 0 - t) ^ 2 / 2)) := by
        ext t
        rw [hpartial_x x (Function.update y 0 t)]
        simp [p, K, s]
        ring
      rw [hfn]
      have ht1 : Tendsto (fun t : ℝ ↦ t * ProbabilityTheory.gaussianPDFReal 0 1 t) atTop (𝓝 0) :=
        TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp atTop_le_cocompact
      have ht2 : Tendsto (ProbabilityTheory.gaussianPDFReal 0 1) atTop (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 * (-(2 : ℝ)⁻¹)) atTop atBot :=
            Tendsto.atTop_mul_const_of_neg (by norm_num) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa [div_eq_mul_inv, neg_div] using h1
        rw [ProbabilityTheory.gaussianPDFReal_def]
        simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (√(2 * π * (1 : ℝ≥0)))⁻¹
      have hbnd : IsBoundedUnder (· ≤ ·) atTop
          (fun t : ℝ ↦ ‖Real.exp (-(x 0 - t) ^ 2 / 2)‖) :=
        ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0 - t)]))⟩
      simpa using (ht1.zero_mul_isBoundedUnder_le hbnd).add
        ((ht2.zero_mul_isBoundedUnder_le hbnd).const_mul (-2 * x 0))
  exact ⟨hmean, langevinSteinKernel_double_eq_zero K s P hmean⟩

end NonVacuousWitness

end

end Papers.arxiv_2504_18830
