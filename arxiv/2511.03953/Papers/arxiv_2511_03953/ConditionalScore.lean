module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Taposh Banerjee, Vahid Tarokh,
   "Conditional Score Learning for Quickest Change Detection in Markov Transition Kernels",
   arXiv:2511.03953 (v1), https://arxiv.org/abs/2511.03953. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Conditional Score Definition and Drift Properties (`arXiv:2511.03953v1`, Section 2)

Formalizes the conditional score function $\nabla_y \log p(y \mid x)$, the conditional
Hyvärinen score $S_H(y, x; p)$, the conditional Hyvärinen score difference $s(y, x; p, q)$,
the conditional Fisher divergence $D_F(p \| q \mid x)$, multivariate integration by parts on
`EuclideanSpace ℝ (Fin d)`, and the pre- and post-change stationary drift characterizations.

## Main declarations

1. **Coordinate partial derivatives and conditional score** (`sec:conditional_score_def`, Eq. (1)):
   `partialDeriv`, `gradient_apply_eq_partialDeriv`, `condScore`, `condScore_apply`,
   `condScore_of_cond_indep`, `condScore_of_indep`.
2. **Conditional Hyvärinen score and score difference** (Eqs. (2)–(3)):
   `condHyvarinenScore`, `condHyvarinenScore_of_indep`, `hyvarinenDiff`, `hyvarinenDiff_swap`.
3. **Conditional Fisher divergence** (Eq. (4)):
   `condFisherDiv`, `condFisherDiv_nonneg`, `condFisherDiv_eq_zero_iff_ae`,
   `condFisherDiv_eq_zero_iff_ae_withDensity`.
4. **Multivariate integration by parts and Laplacian identities**:
   `integral_partialDeriv_eq_zero_of_tendsto`, `integral_mul_divergence_eq_neg_integral_inner`,
   `integral_laplacian_log_other_eq_neg_inner`, `integral_laplacian_log_self_eq_neg_fisher`.
5. **Conditional and stationary drift characterizations** (`sec:drifts`, Eqs. (5)–(8)):
   `integral_hyvarinen_identity`, `integral_hyvarinenDiff_given_x`, `stationary_negative_drift`,
   `stationary_negative_drift_strict`, `stationary_positive_drift`,
   `stationary_positive_drift_strict`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.03953v1`), Section 2:
* `\label{sec:conditional_score_def}` (Eq. (1)): `condScore`, `condScore_apply`,
  `condScore_of_indep`.
* `\label{eq:conditional_Hyvarinen}` (Eq. (2)): `condHyvarinenScore`,
  `condHyvarinenScore_of_indep`.
* `\label{eq:hyvarinen_difference_general}` (Eq. (3)): `hyvarinenDiff`, `hyvarinenDiff_swap`.
* `\label{eq:conditional_fisher_divergence}` (Eq. (4)): `condFisherDiv`, `condFisherDiv_nonneg`,
  `condFisherDiv_eq_zero_iff_ae`.
* `\label{eq:key_identity_general}` (Eq. (5)): `integral_hyvarinen_identity`.
* `\label{eq:drift_given_x}` (Eq. (6)): `integral_hyvarinenDiff_given_x`.
* `\label{eq:negative_drift_general}` (Eq. (7)): `stationary_negative_drift`,
  `stationary_negative_drift_strict`.
* `\label{eq:positive_drift_general}` (Eq. (8)): `stationary_positive_drift`,
  `stationary_positive_drift_strict`.

## Formalization notes

* **Factor of $1/2$ in Eqs. (5)–(8)** (`main.tex`,
  `\label{eq:key_identity_general}`–`\label{eq:positive_drift_general}`): The source defines
  $D_F(p \| q \mid x) \triangleq \mathbb{E}_{y \sim p(\cdot \mid x)}[\|\nabla_y \log p(y \mid x) -
  \nabla_y \log q(y \mid x)\|^2]$ without a $1/2$ factor in Eq. (4), while $S_H(y, x; q)$ in
  Eq. (2) carries a $1/2$ factor on $\|\nabla_y \log q(y \mid x)\|^2$. Expanding
  $\frac{1}{2}\|s_p - s_q\|^2 = \frac{1}{2}\|s_p\|^2 - \langle s_p, s_q \rangle
  + \frac{1}{2}\|s_q\|^2$ therefore yields $\frac{1}{2} D_F(p \| q \mid x)$ in Eq. (5) and
  $\mp \frac{1}{2}$ in Eqs. (6)–(8), rather than $1$ and $\mp 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03953

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Coordinate Partial Derivatives and Conditional Score (Section 2, Eq. (1)) -/

section PartialDeriv

variable {d : ℕ}

/-- Coordinate partial derivative $\partial_{y_i} f(y)$ of a scalar function
`f : EuclideanSpace ℝ (Fin d) → ℝ` along the `i`-th standard basis vector
`EuclideanSpace.single i 1`. -/
@[expose] def partialDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t : ℝ ↦ f (y + t • EuclideanSpace.single i 1)) 0

theorem partialDeriv_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f y = deriv (fun t : ℝ ↦ f (y + t • EuclideanSpace.single i 1)) 0 :=
  rfl

private lemma hasDerivAt_line {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y v : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • v)) (fderiv ℝ f y v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hf0 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ y + t • v) (fderiv ℝ f y v) 0 := by
    simpa using hf0.comp_hasDerivAt 0 hline
  exact hcomp

/-- For a differentiable function `f` at `y`, `partialDeriv i f y` equals the Fréchet derivative
applied to `EuclideanSpace.single i 1`. -/
theorem partialDeriv_eq_fderiv (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f y) :
    partialDeriv i f y = fderiv ℝ f y (EuclideanSpace.single i 1) :=
  (hasDerivAt_line hf).deriv

/-- For a differentiable function `f` at `y`, the `i`-th coordinate of `gradient f y` equals
`partialDeriv i f y`. -/
theorem gradient_apply_eq_partialDeriv (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f y) :
    gradient f y i = partialDeriv i f y := by
  rw [partialDeriv_eq_fderiv i hf, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- Product rule for coordinate partial derivatives on `EuclideanSpace ℝ (Fin d)`. -/
theorem partialDeriv_mul (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    partialDeriv i (fun z ↦ f z * g z) y =
      partialDeriv i f y * g y + f y * partialDeriv i g y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (y + t • EuclideanSpace.single i 1))
      (partialDeriv i f y) 0 := by
    rw [partialDeriv_eq_fderiv i hf]
    exact hasDerivAt_line hf
  have h2 : HasDerivAt (fun t : ℝ ↦ g (y + t • EuclideanSpace.single i 1))
      (partialDeriv i g y) 0 := by
    rw [partialDeriv_eq_fderiv i hg]
    exact hasDerivAt_line hg
  have hmul : deriv ((fun t : ℝ ↦ f (y + t • EuclideanSpace.single i 1)) *
      (fun t : ℝ ↦ g (y + t • EuclideanSpace.single i 1))) 0 =
      partialDeriv i f y * g y + f y * partialDeriv i g y := by
    simpa using (h1.mul h2).deriv
  exact hmul

/-- Logarithmic derivative identity $p(y) \partial_{y_i} \log p(y) = \partial_{y_i} p(y)$ valid
everywhere for any globally nonnegative differentiable density `p`, including at points where
`p y = 0` (where nonnegativity forces a local minimum and hence vanishing derivative). -/
theorem mul_gradient_log_apply_eq_partialDeriv (i : Fin d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ z, 0 ≤ p z)
    {y : EuclideanSpace ℝ (Fin d)} (hp_diff : DifferentiableAt ℝ p y) :
    p y * gradient (fun z ↦ Real.log (p z)) y i = partialDeriv i p y := by
  by_cases hpy : p y = 0
  · have hmin : IsMinOn p Set.univ y := fun z _ ↦ hpy ▸ hp_nonneg z
    have hfderiv : fderiv ℝ p y = 0 := (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    rw [hpy, zero_mul, partialDeriv_eq_fderiv i hp_diff, hfderiv]
    simp
  · have hlog_diff : DifferentiableAt ℝ (fun z ↦ Real.log (p z)) y :=
      hp_diff.log hpy
    rw [gradient_apply_eq_partialDeriv i hlog_diff, partialDeriv_eq_fderiv i hlog_diff,
      partialDeriv_eq_fderiv i hp_diff, fderiv.log hp_diff hpy]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hpy]

end PartialDeriv

section ConditionalScoreDefs

variable {α : Type*} {d : ℕ}

/-- **Conditional score function** (`Eq. (1)`):
$$\nabla_y \log p(y \mid x)$$
for a conditional density `p : α → EuclideanSpace ℝ (Fin d) → ℝ` evaluated at `(x, y)`. -/
@[expose] def condScore (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun z ↦ Real.log (p x z)) y

theorem condScore_def (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) :
    condScore p x y = gradient (fun z ↦ Real.log (p x z)) y :=
  rfl

/-- Coordinate characterization of `condScore`: when `z ↦ Real.log (p x z)` is differentiable at
`y`, the `i`-th entry of `condScore p x y` is `partialDeriv i (fun z ↦ Real.log (p x z)) y`. -/
theorem condScore_apply {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    {y : EuclideanSpace ℝ (Fin d)} (hlog : DifferentiableAt ℝ (fun z ↦ Real.log (p x z)) y)
    (i : Fin d) :
    condScore p x y i = partialDeriv i (fun z ↦ Real.log (p x z)) y :=
  gradient_apply_eq_partialDeriv i hlog

/-- Product identity $p(y \mid x) (\nabla_y \log p(y \mid x))_i = \partial_{y_i} p(y \mid x)$
for any globally nonnegative differentiable conditional density `p x`. -/
theorem mul_condScore_apply {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    (hp_nonneg : ∀ z, 0 ≤ p x z) {y : EuclideanSpace ℝ (Fin d)}
    (hp_diff : DifferentiableAt ℝ (p x) y) (i : Fin d) :
    p x y * condScore p x y i = partialDeriv i (p x) y :=
  mul_gradient_log_apply_eq_partialDeriv i hp_nonneg hp_diff

/-- When the conditional density `p x y = pY y` does not depend on `x`, the conditional score
reduces to the marginal score $\nabla_y \log p_Y(y)$. -/
theorem condScore_of_cond_indep (pY : EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) :
    condScore (fun _ z ↦ pY z) x y = gradient (fun z ↦ Real.log (pY z)) y :=
  rfl

/-- When $(X, Y)$ are independent with joint density $p(x, y) = p_X(x) p_Y(y)$ where $p_X(x) \ne 0$
and $p_Y$ is continuous and nonzero at $y$, the conditional score equals the marginal score
$\nabla_y \log p_Y(y)$. -/
theorem condScore_of_indep {pX : α → ℝ} {pY : EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    {y : EuclideanSpace ℝ (Fin d)} (hpX : pX x ≠ 0) (hpY_cont : ContinuousAt pY y)
    (hpY : pY y ≠ 0) :
    condScore (fun a z ↦ pX a * pY z) x y = gradient (fun z ↦ Real.log (pY z)) y := by
  have hev : (fun z ↦ Real.log (pX x * pY z)) =ᶠ[𝓝 y]
      fun z ↦ Real.log (pX x) + Real.log (pY z) := by
    filter_upwards [hpY_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hpY)] with z hz
    exact Real.log_mul hpX hz
  rw [condScore, hev.gradient_eq]
  by_cases hdiff : DifferentiableAt ℝ (fun z ↦ Real.log (pY z)) y
  · have hgrad : HasGradientAt (fun z ↦ Real.log (pX x) + Real.log (pY z))
        (0 + gradient (fun z ↦ Real.log (pY z)) y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_zero]
      exact (hasFDerivAt_const (Real.log (pX x)) y).add hdiff.hasGradientAt.hasFDerivAt
    simpa using hgrad.gradient
  · have hnot : ¬DifferentiableAt ℝ (fun z ↦ Real.log (pX x) + Real.log (pY z)) y := by
      intro hd
      have : DifferentiableAt ℝ (fun z ↦ (Real.log (pX x) + Real.log (pY z)) -
          Real.log (pX x)) y := hd.sub (differentiableAt_const _)
      exact hdiff (by simpa using this)
    rw [gradient_eq_zero_of_not_differentiableAt hnot,
      gradient_eq_zero_of_not_differentiableAt hdiff]

/-! ### 2. Conditional Hyvärinen Score and Score Difference (Eqs. (2)–(3)) -/

/-- **Conditional Hyvärinen score** (`Eq. (2)`):
$$S_H(y, x; p) \triangleq \frac{1}{2} \|\nabla_y \log p(y \mid x)\|^2
+ \Delta_y \log p(y \mid x),$$
where $\Delta_y \log p(y \mid x) = \sum_{i : \mathrm{Fin}\, d} \partial_{y_i}
(\nabla_y \log p(y \mid x))_i$. -/
@[expose] def condHyvarinenScore (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2 +
    ∑ i : Fin d, partialDeriv i (fun z ↦ condScore p x z i) y

theorem condHyvarinenScore_def (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) :
    condHyvarinenScore p x y = (1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2 +
      ∑ i : Fin d, partialDeriv i (fun z ↦ condScore p x z i) y :=
  rfl

/-- When $(X, Y)$ are independent with joint density $p_X(x) p_Y(y)$ ($p_X(x) \ne 0$, $p_Y$
continuous and nonzero at $y$), the conditional Hyvärinen score reduces to the classical
marginal Hyvärinen score of $p_Y$. -/
theorem condHyvarinenScore_of_indep {pX : α → ℝ} {pY : EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    {y : EuclideanSpace ℝ (Fin d)} (hpX : pX x ≠ 0) (hpY_cont : ContinuousAt pY y)
    (hpY : pY y ≠ 0) :
    condHyvarinenScore (fun a z ↦ pX a * pY z) x y =
      (1 / 2 : ℝ) * ‖gradient (fun z ↦ Real.log (pY z)) y‖ ^ 2 +
        ∑ i : Fin d, partialDeriv i (fun z ↦ gradient (fun w ↦ Real.log (pY w)) z i) y := by
  have hscore_eq : condScore (fun a z ↦ pX a * pY z) x y =
      gradient (fun z ↦ Real.log (pY z)) y := condScore_of_indep hpX hpY_cont hpY
  have hev_nonzero : ∀ᶠ z in 𝓝 y, pY z ≠ 0 :=
    hpY_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hpY)
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := eventually_nhds_iff.mp hev_nonzero
  have hev_score : condScore (fun a z ↦ pX a * pY z) x =ᶠ[𝓝 y]
      fun z ↦ gradient (fun w ↦ Real.log (pY w)) z := by
    filter_upwards [hU_open.mem_nhds hyU] with z hzU
    have hev_z : (fun w ↦ Real.log (pX x * pY w)) =ᶠ[𝓝 z]
        fun w ↦ Real.log (pX x) + Real.log (pY w) := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      exact Real.log_mul hpX (hU_sub w hw)
    rw [condScore, hev_z.gradient_eq]
    by_cases hdiff : DifferentiableAt ℝ (fun w ↦ Real.log (pY w)) z
    · have hgrad : HasGradientAt (fun w ↦ Real.log (pX x) + Real.log (pY w))
          (0 + gradient (fun w ↦ Real.log (pY w)) z) z := by
        rw [hasGradientAt_iff_hasFDerivAt, map_add, map_zero]
        exact (hasFDerivAt_const (Real.log (pX x)) z).add hdiff.hasGradientAt.hasFDerivAt
      simpa using hgrad.gradient
    · have hnot : ¬DifferentiableAt ℝ (fun w ↦ Real.log (pX x) + Real.log (pY w)) z := by
        intro hd
        have : DifferentiableAt ℝ (fun w ↦ (Real.log (pX x) + Real.log (pY w)) -
            Real.log (pX x)) z := hd.sub (differentiableAt_const _)
        exact hdiff (by simpa using this)
      rw [gradient_eq_zero_of_not_differentiableAt hnot,
        gradient_eq_zero_of_not_differentiableAt hdiff]
  rw [condHyvarinenScore, hscore_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev_line : (fun t : ℝ ↦ condScore (fun a z ↦ pX a * pY z) x
      (y + t • EuclideanSpace.single i 1) i) =ᶠ[𝓝 0]
      fun t : ℝ ↦ gradient (fun w ↦ Real.log (pY w))
        (y + t • EuclideanSpace.single i 1) i := by
    have hcont0 : ContinuousAt (fun t : ℝ ↦ y + t • EuclideanSpace.single i 1) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : y + (0 : ℝ) • EuclideanSpace.single i 1 = y := by simp
    filter_upwards [hcont0.preimage_mem_nhds (h0 ▸ hev_score)] with t ht
    have hteq : condScore (fun a z ↦ pX a * pY z) x (y + t • EuclideanSpace.single i 1) =
        gradient (fun w ↦ Real.log (pY w)) (y + t • EuclideanSpace.single i 1) := ht
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hteq
  exact hev_line.deriv_eq

/-- **Conditional Hyvärinen score difference** (`Eq. (3)`):
$$s(y, x; p, q) \triangleq S_H(y, x; p) - S_H(y, x; q).$$ -/
@[expose] def hyvarinenDiff (p q : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  condHyvarinenScore p x y - condHyvarinenScore q x y

theorem hyvarinenDiff_def (p q : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) :
    hyvarinenDiff p q x y = condHyvarinenScore p x y - condHyvarinenScore q x y :=
  rfl

/-- Antisymmetry of the conditional Hyvärinen score difference:
$s(y, x; p, q) = -s(y, x; q, p)$. -/
theorem hyvarinenDiff_swap (p q : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) :
    hyvarinenDiff p q x y = -hyvarinenDiff q p x y := by
  simp [hyvarinenDiff]

/-- The Hyvärinen score difference of a density with itself vanishes identically. -/
@[simp]
theorem hyvarinenDiff_self (p : α → EuclideanSpace ℝ (Fin d) → ℝ) (x : α)
    (y : EuclideanSpace ℝ (Fin d)) :
    hyvarinenDiff p p x y = 0 :=
  sub_self _

/-! ### 3. Conditional Fisher Divergence (Eq. (4)) -/

/-- **Conditional Fisher divergence** (`Eq. (4)`):
$$D_F(p \| q \mid x) \triangleq \int p(x, y)
\|\nabla_y \log p(y \mid x) - \nabla_y \log q(y \mid x)\|^2 \, d\mu(y).$$ -/
@[expose] def condFisherDiv (p q : α → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : α) : ℝ :=
  ∫ y, p x y * ‖condScore p x y - condScore q x y‖ ^ 2 ∂μ

theorem condFisherDiv_def (p q : α → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : α) :
    condFisherDiv p q μ x = ∫ y, p x y * ‖condScore p x y - condScore q x y‖ ^ 2 ∂μ :=
  rfl

/-- Conditional Fisher divergence of a density with itself is zero. -/
@[simp]
theorem condFisherDiv_self (p : α → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : α) :
    condFisherDiv p p μ x = 0 := by
  simp [condFisherDiv]

/-- Nonnegativity of conditional Fisher divergence whenever $p(x, y) \ge 0$ $\mu$-a.e. -/
theorem condFisherDiv_nonneg {p q : α → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : α} (hp : ∀ᵐ y ∂μ, 0 ≤ p x y) :
    0 ≤ condFisherDiv p q μ x := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hp] with y hy
  exact mul_nonneg hy (sq_nonneg _)

/-- Conditional Fisher divergence vanishes if and only if the conditional scores of `p` and `q`
agree $\mu$-almost everywhere on the support $\{y \mid p(x, y) \ne 0\}$. -/
theorem condFisherDiv_eq_zero_iff_ae {p q : α → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : α} (hp : ∀ᵐ y ∂μ, 0 ≤ p x y)
    (hint : Integrable (fun y ↦ p x y * ‖condScore p x y - condScore q x y‖ ^ 2) μ) :
    condFisherDiv p q μ x = 0 ↔
      ∀ᵐ y ∂μ, p x y ≠ 0 → condScore p x y = condScore q x y := by
  have hnonneg : 0 ≤ᵐ[μ] fun y ↦ p x y * ‖condScore p x y - condScore q x y‖ ^ 2 := by
    filter_upwards [hp] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  rw [condFisherDiv, integral_eq_zero_iff_of_nonneg_ae hnonneg hint]
  refine Filter.eventually_congr (.of_forall fun y ↦ ?_)
  simp [mul_eq_zero, sub_eq_zero, imp_iff_not_or]

/-- Equivalent characterization of `condFisherDiv p q μ x = 0` in terms of the weighted measure
`μ.withDensity (fun y ↦ ENNReal.ofReal (p x y))` when `p x` is measurable and nonnegative. -/
theorem condFisherDiv_eq_zero_iff_ae_withDensity {p q : α → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : α} (hp_meas : Measurable (p x))
    (hp : ∀ y, 0 ≤ p x y)
    (hint : Integrable (fun y ↦ p x y * ‖condScore p x y - condScore q x y‖ ^ 2) μ) :
    condFisherDiv p q μ x = 0 ↔
      ∀ᵐ y ∂(μ.withDensity (fun z ↦ ENNReal.ofReal (p x z))),
        condScore p x y = condScore q x y := by
  have hmeas_dens : Measurable (fun z ↦ ENNReal.ofReal (p x z)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  rw [condFisherDiv_eq_zero_iff_ae (ae_of_all μ hp) hint, ae_withDensity_iff hmeas_dens]
  refine Filter.eventually_congr (.of_forall fun y ↦ ?_)
  simp [ENNReal.ofReal_eq_zero, not_le, (hp y).lt_iff_ne']

end ConditionalScoreDefs

/-! ### 4. Multivariate Integration by Parts and Laplacian Identities -/

section IntegrationByParts

/-- **Multivariate integration by parts** on `EuclideanSpace ℝ (Fin d)`: if $g$ is everywhere
differentiable, its $i$-th partial derivative $\partial_{y_i} g$ is Lebesgue integrable, and
$g(y + t e_i) \to 0$ as $t \to \pm\infty$ for every $y$, then $\int \partial_{y_i} g(y)\,dy = 0$. -/
theorem integral_partialDeriv_eq_zero_of_tendsto {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_diff : Differentiable ℝ g)
    (hg'_int : Integrable (partialDeriv i g) volume)
    (hbot : ∀ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t : ℝ ↦ g (y + t • EuclideanSpace.single i 1)) atBot (𝓝 0))
    (htop : ∀ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t : ℝ ↦ g (y + t • EuclideanSpace.single i 1)) atTop (𝓝 0)) :
    ∫ y : EuclideanSpace ℝ (Fin d), partialDeriv i g y = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have htoLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin (n + 1))
    rw [← htoLp.integral_comp']
    have hint_pi : Integrable
        (fun u : Fin (n + 1) → ℝ ↦ partialDeriv i g (WithLp.toLp 2 u)) volume :=
      (htoLp.integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding).mpr hg'_int
    set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hem : MeasurePreserving e volume volume := by
      have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
      rw [Measure.volume_eq_prod]
      exact h1
    rw [← hem.integral_comp']
    simp only [MeasurableEquiv.coe_toLp]
    have hint_prod : Integrable
        (fun p : ℝ × (Fin n → ℝ) ↦ partialDeriv i g (WithLp.toLp 2 (e p))) volume :=
      (hem.integrable_comp_emb e.measurableEmbedding).mpr hint_pi
    rw [Measure.volume_eq_prod] at hint_prod ⊢
    rw [integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hint_prod.prod_left_ae] with u' hu'
    let y₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (i.insertNth 0 u')
    have hslice : ∀ t : ℝ,
        WithLp.toLp 2 (e (t, u')) = y₀ + t • EuclideanSpace.single i 1 := by
      intro t
      ext j
      refine i.succAboveCases ?_ (fun k ↦ ?_) j
      · simp [e, y₀, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          EuclideanSpace.single]
      · simp [e, y₀, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          EuclideanSpace.single]
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ g (y₀ + s • EuclideanSpace.single i 1))
          (partialDeriv i g (WithLp.toLp 2 (e (t, u')))) t := by
      intro t
      rw [hslice t]
      have hshift : (fun s : ℝ ↦ g (y₀ + s • EuclideanSpace.single i 1)) =
          fun s : ℝ ↦ g ((y₀ + t • EuclideanSpace.single i 1) +
            (s - t) • EuclideanSpace.single i 1) := by
        ext s
        congr 1
        rw [sub_smul]
        abel
      rw [hshift, partialDeriv_eq_fderiv i (hg_diff _)]
      have hline : HasDerivAt (fun s : ℝ ↦ (y₀ + t • EuclideanSpace.single i 1) +
          (s - t) • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) t := by
        simpa using (((hasDerivAt_id t).sub_const t).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add (y₀ + t • EuclideanSpace.single i 1)
      have hf0 : HasFDerivAt g (fderiv ℝ g (y₀ + t • EuclideanSpace.single i 1))
          ((y₀ + t • EuclideanSpace.single i 1) +
            (t - t) • EuclideanSpace.single i 1) := by
        simpa using (hg_diff _).hasFDerivAt
      have hcomp : HasDerivAt (g ∘ fun s : ℝ ↦ (y₀ + t • EuclideanSpace.single i 1) +
          (s - t) • EuclideanSpace.single i 1)
          (fderiv ℝ g (y₀ + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) t := by
        simpa using hf0.comp_hasDerivAt t hline
      exact hcomp
    have hint_t : Integrable
        (fun t : ℝ ↦ partialDeriv i g (WithLp.toLp 2 (e (t, u')))) volume := hu'
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint_t (hbot y₀) (htop y₀)

/-- **Multivariate Stein / divergence integration-by-parts identity**:
$$\int_{\mathbb{R}^d} p(y) \sum_{i=1}^d \partial_{y_i} v_i(y)\,dy
= -\int_{\mathbb{R}^d} p(y) \langle \nabla \log p(y), v(y) \rangle\,dy$$
for a globally nonnegative $C^1$ density $p$ and a $C^1$ vector field $v$ with integrable
terms and vanishing boundary limits along every coordinate axis. -/
theorem integral_mul_divergence_eq_neg_integral_inner {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp_nonneg : ∀ z, 0 ≤ p z) (hp_diff : Differentiable ℝ p)
    (hv_diff : ∀ i : Fin d, Differentiable ℝ (fun z ↦ v z i))
    (hint_score : ∀ i : Fin d,
      Integrable (fun y ↦ p y * (gradient (fun z ↦ Real.log (p z)) y i * v y i)) volume)
    (hint_div : ∀ i : Fin d,
      Integrable (fun y ↦ p y * partialDeriv i (fun z ↦ v z i) y) volume)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p (y + t • EuclideanSpace.single i 1) *
        v (y + t • EuclideanSpace.single i 1) i) atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p (y + t • EuclideanSpace.single i 1) *
        v (y + t • EuclideanSpace.single i 1) i) atTop (𝓝 0)) :
    (∫ y, p y * ∑ i : Fin d, partialDeriv i (fun z ↦ v z i) y) =
      -∫ y, p y * inner ℝ (gradient (fun z ↦ Real.log (p z)) y) (v y) := by
  have hcoord : ∀ i : Fin d,
      (∫ y, p y * (gradient (fun z ↦ Real.log (p z)) y i * v y i)) +
        (∫ y, p y * partialDeriv i (fun z ↦ v z i) y) = 0 := by
    intro i
    have hprod_eq : partialDeriv i (fun y ↦ p y * v y i) =
        fun y ↦ p y * (gradient (fun z ↦ Real.log (p z)) y i * v y i) +
          p y * partialDeriv i (fun z ↦ v z i) y := by
      ext y
      rw [partialDeriv_mul i (hp_diff y) ((hv_diff i) y),
        ← mul_gradient_log_apply_eq_partialDeriv i hp_nonneg (hp_diff y), mul_assoc]
    have hint_prod : Integrable (partialDeriv i (fun y ↦ p y * v y i)) volume := by
      rw [hprod_eq]
      exact (hint_score i).add (hint_div i)
    have hzero := integral_partialDeriv_eq_zero_of_tendsto i
      (hp_diff.mul (hv_diff i)) hint_prod (hbot i) (htop i)
    change ∫ y, partialDeriv i (fun z ↦ p z * v z i) y = 0 at hzero
    rw [hprod_eq, integral_add (hint_score i) (hint_div i)] at hzero
    exact hzero
  have hsum_zero :
      (∫ y, p y * inner ℝ (gradient (fun z ↦ Real.log (p z)) y) (v y)) +
        (∫ y, p y * ∑ i : Fin d, partialDeriv i (fun z ↦ v z i) y) = 0 := by
    have hinner : (fun y ↦ p y * inner ℝ (gradient (fun z ↦ Real.log (p z)) y) (v y)) =
        fun y ↦ ∑ i : Fin d, p y * (gradient (fun z ↦ Real.log (p z)) y i * v y i) := by
      ext y
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    have hdiv_sum : (fun y ↦ p y * ∑ i : Fin d, partialDeriv i (fun z ↦ v z i) y) =
        fun y ↦ ∑ i : Fin d, p y * partialDeriv i (fun z ↦ v z i) y := by
      ext y
      rw [Finset.mul_sum]
    rw [hinner, hdiv_sum, integral_finsetSum _ (fun i _ ↦ hint_score i),
      integral_finsetSum _ (fun i _ ↦ hint_div i), ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hcoord i
  linarith

/-- Cross-Laplacian integration-by-parts identity:
$$\int p(x, y) \Delta_y \log q(y \mid x)\,dy
= -\int p(x, y) \langle \nabla_y \log p(y \mid x), \nabla_y \log q(y \mid x) \rangle\,dy.$$ -/
theorem integral_laplacian_log_other_eq_neg_inner {α : Type*} {d : ℕ}
    {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    (hp_nonneg : ∀ z, 0 ≤ p x z) (hp_diff : Differentiable ℝ (p x))
    (hq_score_diff : ∀ i : Fin d, Differentiable ℝ (fun z ↦ condScore q x z i))
    (hint_score : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * (condScore p x y i * condScore q x y i)) volume)
    (hint_lap : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * partialDeriv i (fun z ↦ condScore q x z i) y) volume)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore q x (y + t • EuclideanSpace.single i 1) i) atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore q x (y + t • EuclideanSpace.single i 1) i) atTop (𝓝 0)) :
    (∫ y, p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y) =
      -∫ y, p x y * inner ℝ (condScore p x y) (condScore q x y) :=
  integral_mul_divergence_eq_neg_integral_inner hp_nonneg hp_diff hq_score_diff
    hint_score hint_lap hbot htop

/-- Self-Laplacian integration-by-parts identity:
$$\int p(x, y) \Delta_y \log p(y \mid x)\,dy
= -\int p(x, y) \|\nabla_y \log p(y \mid x)\|^2\,dy.$$ -/
theorem integral_laplacian_log_self_eq_neg_fisher {α : Type*} {d : ℕ}
    {p : α → EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    (hp_nonneg : ∀ z, 0 ≤ p x z) (hp_diff : Differentiable ℝ (p x))
    (hp_score_diff : ∀ i : Fin d, Differentiable ℝ (fun z ↦ condScore p x z i))
    (hint_score : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * (condScore p x y i * condScore p x y i)) volume)
    (hint_lap : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * partialDeriv i (fun z ↦ condScore p x z i) y) volume)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore p x (y + t • EuclideanSpace.single i 1) i) atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore p x (y + t • EuclideanSpace.single i 1) i) atTop (𝓝 0)) :
    (∫ y, p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore p x z i) y) =
      -∫ y, p x y * ‖condScore p x y‖ ^ 2 := by
  have h := integral_laplacian_log_other_eq_neg_inner hp_nonneg hp_diff hp_score_diff
    hint_score hint_lap hbot htop
  simpa only [real_inner_self_eq_norm_sq] using h

end IntegrationByParts

/-! ### 5. Conditional and Stationary Drift Characterizations (Section 2.2, Eqs. (5)–(8)) -/

section DriftProperties

variable {α : Type*} {d : ℕ}

/-- **Key Hyvärinen–Fisher divergence identity** (`Eq. (5)`, with the corrected $1/2$ factor):
$$\int p(x, y) \left(\frac{1}{2}\|\nabla_y \log p(y \mid x)\|^2 + S_H(y, x; q)\right) dy
= \frac{1}{2} D_F(p \| q \mid x).$$ -/
theorem integral_hyvarinen_identity {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    (hp_nonneg : ∀ z, 0 ≤ p x z) (hp_diff : Differentiable ℝ (p x))
    (hq_score_diff : ∀ i : Fin d, Differentiable ℝ (fun z ↦ condScore q x z i))
    (hint_p_sq : Integrable (fun y ↦ p x y * ‖condScore p x y‖ ^ 2) volume)
    (hint_q_sq : Integrable (fun y ↦ p x y * ‖condScore q x y‖ ^ 2) volume)
    (hint_inner : Integrable (fun y ↦ p x y * inner ℝ (condScore p x y) (condScore q x y)) volume)
    (hint_cross_coord : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * (condScore p x y i * condScore q x y i)) volume)
    (hint_q_lap_coord : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * partialDeriv i (fun z ↦ condScore q x z i) y) volume)
    (hbot_q : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore q x (y + t • EuclideanSpace.single i 1) i) atBot (𝓝 0))
    (htop_q : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore q x (y + t • EuclideanSpace.single i 1) i) atTop (𝓝 0)) :
    (∫ y, p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2 + condHyvarinenScore q x y)) =
      (1 / 2 : ℝ) * condFisherDiv p q volume x := by
  have hint_q_lap : Integrable
      (fun y ↦ p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y) volume := by
    have heq : (fun y ↦ p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y) =
        fun y ↦ ∑ i : Fin d, p x y * partialDeriv i (fun z ↦ condScore q x z i) y := by
      ext y; rw [Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ hint_q_lap_coord i
  have hlap_q := integral_laplacian_log_other_eq_neg_inner hp_nonneg hp_diff hq_score_diff
    hint_cross_coord hint_q_lap_coord hbot_q htop_q
  have hlhs_decomp :
      (fun y ↦ p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2 + condHyvarinenScore q x y)) =
      fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore p x y‖ ^ 2) +
        (1 / 2 : ℝ) * (p x y * ‖condScore q x y‖ ^ 2) +
        p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y := by
    ext y
    simp only [condHyvarinenScore]
    ring
  have hrhs_decomp :
      (fun y ↦ p x y * ‖condScore p x y - condScore q x y‖ ^ 2) =
      fun y ↦ (p x y * ‖condScore p x y‖ ^ 2 -
        2 * (p x y * inner ℝ (condScore p x y) (condScore q x y))) +
        p x y * ‖condScore q x y‖ ^ 2 := by
    ext y
    rw [norm_sub_sq_real]
    ring
  rw [hlhs_decomp,
    integral_add
      (f := fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore p x y‖ ^ 2) +
        (1 / 2 : ℝ) * (p x y * ‖condScore q x y‖ ^ 2))
      (g := fun y ↦ p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y)
      ((hint_p_sq.const_mul (1 / 2 : ℝ)).add (hint_q_sq.const_mul (1 / 2 : ℝ))) hint_q_lap,
    integral_add
      (f := fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore p x y‖ ^ 2))
      (g := fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore q x y‖ ^ 2))
      (hint_p_sq.const_mul (1 / 2 : ℝ)) (hint_q_sq.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul, hlap_q,
    condFisherDiv, hrhs_decomp,
    integral_add
      (f := fun y ↦ p x y * ‖condScore p x y‖ ^ 2 -
        2 * (p x y * inner ℝ (condScore p x y) (condScore q x y)))
      (g := fun y ↦ p x y * ‖condScore q x y‖ ^ 2)
      (hint_p_sq.sub (hint_inner.const_mul 2)) hint_q_sq,
    integral_sub hint_p_sq (hint_inner.const_mul 2), integral_const_mul]
  ring

/-- **Conditional drift given $x$** (`Eq. (6)`, with the corrected $-1/2$ factor):
$$\int p(x, y) s(y, x; p, q)\,dy = -\frac{1}{2} D_F(p \| q \mid x).$$ -/
theorem integral_hyvarinenDiff_given_x {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    (hp_nonneg : ∀ z, 0 ≤ p x z) (hp_diff : Differentiable ℝ (p x))
    (hp_score_diff : ∀ i : Fin d, Differentiable ℝ (fun z ↦ condScore p x z i))
    (hq_score_diff : ∀ i : Fin d, Differentiable ℝ (fun z ↦ condScore q x z i))
    (hint_p_sq : Integrable (fun y ↦ p x y * ‖condScore p x y‖ ^ 2) volume)
    (hint_q_sq : Integrable (fun y ↦ p x y * ‖condScore q x y‖ ^ 2) volume)
    (hint_inner : Integrable (fun y ↦ p x y * inner ℝ (condScore p x y) (condScore q x y)) volume)
    (hint_self_coord : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * (condScore p x y i * condScore p x y i)) volume)
    (hint_cross_coord : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * (condScore p x y i * condScore q x y i)) volume)
    (hint_p_lap_coord : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * partialDeriv i (fun z ↦ condScore p x z i) y) volume)
    (hint_q_lap_coord : ∀ i : Fin d,
      Integrable (fun y ↦ p x y * partialDeriv i (fun z ↦ condScore q x z i) y) volume)
    (hbot_p : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore p x (y + t • EuclideanSpace.single i 1) i) atBot (𝓝 0))
    (htop_p : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore p x (y + t • EuclideanSpace.single i 1) i) atTop (𝓝 0))
    (hbot_q : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore q x (y + t • EuclideanSpace.single i 1) i) atBot (𝓝 0))
    (htop_q : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦ p x (y + t • EuclideanSpace.single i 1) *
        condScore q x (y + t • EuclideanSpace.single i 1) i) atTop (𝓝 0)) :
    (∫ y, p x y * hyvarinenDiff p q x y) = -(1 / 2 : ℝ) * condFisherDiv p q volume x := by
  have hint_p_lap : Integrable
      (fun y ↦ p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore p x z i) y) volume := by
    have heq : (fun y ↦ p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore p x z i) y) =
        fun y ↦ ∑ i : Fin d, p x y * partialDeriv i (fun z ↦ condScore p x z i) y := by
      ext y; rw [Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ hint_p_lap_coord i
  have hint_q_lap : Integrable
      (fun y ↦ p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y) volume := by
    have heq : (fun y ↦ p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y) =
        fun y ↦ ∑ i : Fin d, p x y * partialDeriv i (fun z ↦ condScore q x z i) y := by
      ext y; rw [Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ hint_q_lap_coord i
  have hint_SH_p : Integrable (fun y ↦ p x y * condHyvarinenScore p x y) volume := by
    have heq : (fun y ↦ p x y * condHyvarinenScore p x y) =
        fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore p x y‖ ^ 2) +
          p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore p x z i) y := by
      ext y; simp only [condHyvarinenScore]; ring
    rw [heq]
    exact (hint_p_sq.const_mul (1 / 2 : ℝ)).add hint_p_lap
  have hint_SH_q : Integrable (fun y ↦ p x y * condHyvarinenScore q x y) volume := by
    have heq : (fun y ↦ p x y * condHyvarinenScore q x y) =
        fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore q x y‖ ^ 2) +
          p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore q x z i) y := by
      ext y; simp only [condHyvarinenScore]; ring
    rw [heq]
    exact (hint_q_sq.const_mul (1 / 2 : ℝ)).add hint_q_lap
  have hlap_p := integral_laplacian_log_self_eq_neg_fisher hp_nonneg hp_diff hp_score_diff
    hint_self_coord hint_p_lap_coord hbot_p htop_p
  have hSH_p : (∫ y, p x y * condHyvarinenScore p x y) =
      -(1 / 2 : ℝ) * ∫ y, p x y * ‖condScore p x y‖ ^ 2 := by
    have heq : (fun y ↦ p x y * condHyvarinenScore p x y) =
        fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore p x y‖ ^ 2) +
          p x y * ∑ i : Fin d, partialDeriv i (fun z ↦ condScore p x z i) y := by
      ext y; simp only [condHyvarinenScore]; ring
    rw [heq, integral_add (hint_p_sq.const_mul (1 / 2 : ℝ)) hint_p_lap,
      integral_const_mul, hlap_p]
    ring
  have hid := integral_hyvarinen_identity hp_nonneg hp_diff hq_score_diff hint_p_sq hint_q_sq
    hint_inner hint_cross_coord hint_q_lap_coord hbot_q htop_q
  have hid_split :
      (∫ y, p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2 + condHyvarinenScore q x y)) =
      (1 / 2 : ℝ) * (∫ y, p x y * ‖condScore p x y‖ ^ 2) +
        (∫ y, p x y * condHyvarinenScore q x y) := by
    have heq :
        (fun y ↦ p x y * ((1 / 2 : ℝ) * ‖condScore p x y‖ ^ 2 + condHyvarinenScore q x y)) =
        fun y ↦ (1 / 2 : ℝ) * (p x y * ‖condScore p x y‖ ^ 2) +
          p x y * condHyvarinenScore q x y := by
      ext y; ring
    rw [heq, integral_add (hint_p_sq.const_mul (1 / 2 : ℝ)) hint_SH_q, integral_const_mul]
  have hdiff_split : (∫ y, p x y * hyvarinenDiff p q x y) =
      (∫ y, p x y * condHyvarinenScore p x y) - (∫ y, p x y * condHyvarinenScore q x y) := by
    have heq : (fun y ↦ p x y * hyvarinenDiff p q x y) =
        fun y ↦ p x y * condHyvarinenScore p x y - p x y * condHyvarinenScore q x y := by
      ext y; simp only [hyvarinenDiff]; ring
    rw [heq, integral_sub hint_SH_p hint_SH_q]
  linarith

/-- Nonpositivity of the conditional expected Hyvärinen score difference given $x$ when
$p(x, y) \ge 0$. -/
theorem integral_hyvarinenDiff_given_x_nonpos {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {x : α}
    (hp_nonneg : ∀ z, 0 ≤ p x z)
    (heq : (∫ y, p x y * hyvarinenDiff p q x y) = -(1 / 2 : ℝ) * condFisherDiv p q volume x) :
    (∫ y, p x y * hyvarinenDiff p q x y) ≤ 0 := by
  rw [heq]
  have hDF := condFisherDiv_nonneg (q := q) (ae_of_all volume hp_nonneg)
  linarith

/-- **Stationary pre-change drift** (`Eq. (7)`): when $(X, Y) \sim \pi_p(x) p(y \mid x)$ and
the conditional drift identity holds for $\mu_X$-almost every $x$,
$$\mathbb{E}_{(x, y) \sim p}[s(y, x; p, q)]
= -\frac{1}{2} \mathbb{E}_{x \sim \pi_p}[D_F(p \| q \mid x)].$$ -/
theorem stationary_negative_drift [MeasurableSpace α]
    {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {π_p : α → ℝ} {μX : Measure α}
    (hgiven : ∀ᵐ x ∂μX,
      (∫ y, p x y * hyvarinenDiff p q x y) = -(1 / 2 : ℝ) * condFisherDiv p q volume x) :
    (∫ x, (∫ y, π_p x * p x y * hyvarinenDiff p q x y) ∂μX) =
      -(1 / 2 : ℝ) * ∫ x, π_p x * condFisherDiv p q volume x ∂μX := by
  have hcongr : (fun x ↦ ∫ y, π_p x * p x y * hyvarinenDiff p q x y) =ᵐ[μX]
      fun x ↦ -(1 / 2 : ℝ) * (π_p x * condFisherDiv p q volume x) := by
    filter_upwards [hgiven] with x hx
    have hmul : (fun y ↦ π_p x * p x y * hyvarinenDiff p q x y) =
        fun y ↦ π_p x * (p x y * hyvarinenDiff p q x y) := by
      ext y; ring
    rw [hmul, integral_const_mul, hx]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

/-- Nonpositivity of the stationary pre-change drift (`Eq. (7)`). -/
theorem stationary_negative_drift_nonpos [MeasurableSpace α]
    {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {π_p : α → ℝ} {μX : Measure α}
    (hπ : ∀ᵐ x ∂μX, 0 ≤ π_p x) (hp : ∀ x, ∀ᵐ y ∂volume, 0 ≤ p x y)
    (hgiven : ∀ᵐ x ∂μX,
      (∫ y, p x y * hyvarinenDiff p q x y) = -(1 / 2 : ℝ) * condFisherDiv p q volume x) :
    (∫ x, (∫ y, π_p x * p x y * hyvarinenDiff p q x y) ∂μX) ≤ 0 := by
  rw [stationary_negative_drift hgiven]
  have hnonneg : 0 ≤ ∫ x, π_p x * condFisherDiv p q volume x ∂μX := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hπ] with x hx
    exact mul_nonneg hx (condFisherDiv_nonneg (hp x))
  linarith

/-- **Strict negativity of the stationary pre-change drift** (`Eq. (7)`): when $\pi_p \ge 0$,
$p \ge 0$, the joint Fisher integrand is integrable on `μX.prod volume`, and the conditional
scores of `p` and `q` disagree on a set of positive joint measure,
$$\mathbb{E}_{(x, y) \sim p}[s(y, x; p, q)] < 0.$$ -/
theorem stationary_negative_drift_strict [MeasurableSpace α]
    {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {π_p : α → ℝ} {μX : Measure α} [SFinite μX]
    (hπ : ∀ x, 0 ≤ π_p x) (hp : ∀ x y, 0 ≤ p x y)
    (hjoint_int : Integrable (fun pair : α × EuclideanSpace ℝ (Fin d) ↦
      π_p pair.1 * (p pair.1 pair.2 *
        ‖condScore p pair.1 pair.2 - condScore q pair.1 pair.2‖ ^ 2))
      (μX.prod volume))
    (hgiven : ∀ᵐ x ∂μX,
      (∫ y, p x y * hyvarinenDiff p q x y) = -(1 / 2 : ℝ) * condFisherDiv p q volume x)
    (hne : ¬ ∀ᵐ pair : α × EuclideanSpace ℝ (Fin d) ∂(μX.prod volume),
      π_p pair.1 * p pair.1 pair.2 ≠ 0 →
        condScore p pair.1 pair.2 = condScore q pair.1 pair.2) :
    (∫ x, (∫ y, π_p x * p x y * hyvarinenDiff p q x y) ∂μX) < 0 := by
  rw [stationary_negative_drift hgiven]
  have hnonneg_x : 0 ≤ᵐ[μX] fun x ↦ π_p x * condFisherDiv p q volume x :=
    ae_of_all μX fun x ↦ mul_nonneg (hπ x) (condFisherDiv_nonneg (ae_of_all volume (hp x)))
  have hint_x : Integrable (fun x ↦ π_p x * condFisherDiv p q volume x) μX := by
    have heq : (fun x ↦ π_p x * condFisherDiv p q volume x) =
        fun x ↦ ∫ y, π_p x * (p x y * ‖condScore p x y - condScore q x y‖ ^ 2) := by
      ext x
      rw [condFisherDiv, integral_const_mul]
    rw [heq]
    exact hjoint_int.integral_prod_left
  have hpos : 0 < ∫ x, π_p x * condFisherDiv p q volume x ∂μX := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg_x) fun hzero ↦ hne ?_
    have hdouble_zero :
        (∫ pair : α × EuclideanSpace ℝ (Fin d),
          π_p pair.1 * (p pair.1 pair.2 *
            ‖condScore p pair.1 pair.2 - condScore q pair.1 pair.2‖ ^ 2)
          ∂(μX.prod volume)) = 0 := by
      rw [integral_prod _ hjoint_int]
      simpa only [condFisherDiv, integral_const_mul] using hzero.symm
    have hnonneg_pair : 0 ≤ᵐ[μX.prod volume] fun pair : α × EuclideanSpace ℝ (Fin d) ↦
        π_p pair.1 * (p pair.1 pair.2 *
          ‖condScore p pair.1 pair.2 - condScore q pair.1 pair.2‖ ^ 2) :=
      ae_of_all _ fun pair ↦ mul_nonneg (hπ pair.1) (mul_nonneg (hp pair.1 pair.2) (sq_nonneg _))
    rw [integral_eq_zero_iff_of_nonneg_ae hnonneg_pair hjoint_int] at hdouble_zero
    filter_upwards [hdouble_zero] with pair hpair
    intro hne_dens
    have hzero_term : π_p pair.1 = 0 ∨ p pair.1 pair.2 = 0 ∨
        condScore p pair.1 pair.2 = condScore q pair.1 pair.2 := by
      rcases mul_eq_zero.mp hpair with h0 | h12
      · exact Or.inl h0
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))))
    rcases hzero_term with h0 | h1 | h2
    · exact False.elim (hne_dens (by simp [h0]))
    · exact False.elim (hne_dens (by simp [h1]))
    · exact h2
  linarith

/-- **Stationary post-change drift** (`Eq. (8)`): when $(X, Y) \sim \pi_q(x) q(y \mid x)$ and
the conditional drift identity for $(q, p)$ holds for $\mu_X$-almost every $x$,
$$\mathbb{E}_{(x, y) \sim q}[s(y, x; p, q)]
= +\frac{1}{2} \mathbb{E}_{x \sim \pi_q}[D_F(q \| p \mid x)].$$ -/
theorem stationary_positive_drift [MeasurableSpace α]
    {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {π_q : α → ℝ} {μX : Measure α}
    (hgiven : ∀ᵐ x ∂μX,
      (∫ y, q x y * hyvarinenDiff q p x y) = -(1 / 2 : ℝ) * condFisherDiv q p volume x) :
    (∫ x, (∫ y, π_q x * q x y * hyvarinenDiff p q x y) ∂μX) =
      (1 / 2 : ℝ) * ∫ x, π_q x * condFisherDiv q p volume x ∂μX := by
  have hswap : (fun x ↦ ∫ y, π_q x * q x y * hyvarinenDiff p q x y) =
      fun x ↦ -(∫ y, π_q x * q x y * hyvarinenDiff q p x y) := by
    ext x
    have hfun : (fun y ↦ π_q x * q x y * hyvarinenDiff p q x y) =
        fun y ↦ -(π_q x * q x y * hyvarinenDiff q p x y) := by
      ext y
      rw [hyvarinenDiff_swap]
      ring
    rw [hfun, integral_neg]
  rw [hswap, integral_neg, stationary_negative_drift hgiven]
  ring

/-- Nonnegativity of the stationary post-change drift (`Eq. (8)`). -/
theorem stationary_positive_drift_nonneg [MeasurableSpace α]
    {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {π_q : α → ℝ} {μX : Measure α}
    (hπ : ∀ᵐ x ∂μX, 0 ≤ π_q x) (hq : ∀ x, ∀ᵐ y ∂volume, 0 ≤ q x y)
    (hgiven : ∀ᵐ x ∂μX,
      (∫ y, q x y * hyvarinenDiff q p x y) = -(1 / 2 : ℝ) * condFisherDiv q p volume x) :
    0 ≤ ∫ x, (∫ y, π_q x * q x y * hyvarinenDiff p q x y) ∂μX := by
  rw [stationary_positive_drift hgiven]
  have hnonneg : 0 ≤ ∫ x, π_q x * condFisherDiv q p volume x ∂μX := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hπ] with x hx
    exact mul_nonneg hx (condFisherDiv_nonneg (hq x))
  linarith

/-- **Strict positivity of the stationary post-change drift** (`Eq. (8)`): when $\pi_q \ge 0$,
$q \ge 0$, the joint Fisher integrand is integrable on `μX.prod volume`, and the conditional
scores of `q` and `p` disagree on a set of positive joint measure,
$$\mathbb{E}_{(x, y) \sim q}[s(y, x; p, q)] > 0.$$ -/
theorem stationary_positive_drift_strict [MeasurableSpace α]
    {p q : α → EuclideanSpace ℝ (Fin d) → ℝ} {π_q : α → ℝ} {μX : Measure α} [SFinite μX]
    (hπ : ∀ x, 0 ≤ π_q x) (hq : ∀ x y, 0 ≤ q x y)
    (hjoint_int : Integrable (fun pair : α × EuclideanSpace ℝ (Fin d) ↦
      π_q pair.1 * (q pair.1 pair.2 *
        ‖condScore q pair.1 pair.2 - condScore p pair.1 pair.2‖ ^ 2))
      (μX.prod volume))
    (hgiven : ∀ᵐ x ∂μX,
      (∫ y, q x y * hyvarinenDiff q p x y) = -(1 / 2 : ℝ) * condFisherDiv q p volume x)
    (hne : ¬ ∀ᵐ pair : α × EuclideanSpace ℝ (Fin d) ∂(μX.prod volume),
      π_q pair.1 * q pair.1 pair.2 ≠ 0 →
        condScore q pair.1 pair.2 = condScore p pair.1 pair.2) :
    0 < ∫ x, (∫ y, π_q x * q x y * hyvarinenDiff p q x y) ∂μX := by
  have hneg := stationary_negative_drift_strict hπ hq hjoint_int hgiven hne
  have hswap : (∫ x, (∫ y, π_q x * q x y * hyvarinenDiff p q x y) ∂μX) =
      -(∫ x, (∫ y, π_q x * q x y * hyvarinenDiff q p x y) ∂μX) := by
    have hfun : (fun x ↦ ∫ y, π_q x * q x y * hyvarinenDiff p q x y) =
        fun x ↦ -(∫ y, π_q x * q x y * hyvarinenDiff q p x y) := by
      ext x
      have hinner : (fun y ↦ π_q x * q x y * hyvarinenDiff p q x y) =
          fun y ↦ -(π_q x * q x y * hyvarinenDiff q p x y) := by
        ext y
        rw [hyvarinenDiff_swap]
        ring
      rw [hinner, integral_neg]
    rw [hfun, integral_neg]
  linarith

end DriftProperties

end Papers.arxiv_2511_03953
