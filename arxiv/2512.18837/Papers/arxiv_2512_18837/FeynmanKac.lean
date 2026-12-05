module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Fengyi Li, Masahiro Fujisawa,
   Xiaoyuan Cheng, Youssef Marzouk, Isao Ishikawa, "Generative Modeling through Koopman Spectral
   Analysis: An Operator-Theoretic Perspective", arXiv:2512.18837 (v1),
   https://arxiv.org/abs/2512.18837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Feynman–Kac Interpretation of KSWGD

This module formalizes the Feynman–Kac operator-theoretic interpretation of Koopman Spectral
Wasserstein Gradient Descent (KSWGD) and its connection to unconditional versus conditional
sampling:
1. **Feynman–Kac path-integral and Koopman expectation**: `feynmanKacEval` defining
   $v(x, t) = \mathbb{E}_x[f(Z_t) \exp(-\int_0^t U(Z_s)\,ds)]$ with killing rate $U$, and
   `koopmanPathExpectation` defining $(\mathcal{T}^t f)(x) = \mathbb{E}_x[f(Z_t)]$.
2. **Feynman–Kac PDE and Kolmogorov backward equation**: `IsFeynmanKacPDESolution` for
   $\partial_t v = \mathcal{A} v - U v$ and `IsKolmogorovBackwardPDESolution` for
   $\partial_t v = \mathcal{A} v$, together with exact equivalence when $U \equiv 0$.
3. **Zero-killing reduction, survival damping, and observable linearity**:
   `feynmanKacEval_zero_killing`, `feynmanKacEval_le_zero_killing_of_nonneg` (showing that
   nonnegative killing rates $U \ge 0$ down-weight paths relative to $U \equiv 0$), and
   `feynmanKacEval_add` / `feynmanKacEval_smul` (linearity of observable evolution even for
   nonlinear state dynamics).
4. **Importance-weighted conditional initial distribution**: `feynmanKacConditionalWeight`
   $w_{U,B,T}(x) = \mathbb{E}_x[\mathbf{1}_B(Z_T)\exp(-\int_0^T U(Z_s)\,ds)]$, its reduction to
   the hitting probability $\mathbb{P}_x(Z_T \in B)$ at $U \equiv 0$, and its reduction to $1$
   when $U \equiv 0$ and $B = \mathrm{univ}$ (unconditional sampling).

## Main declarations

* `Papers.arxiv_2512_18837.koopmanPathExpectation`,
  `Papers.arxiv_2512_18837.feynmanKacEval`,
  `Papers.arxiv_2512_18837.feynmanKacEval_zero_killing`.
* `Papers.arxiv_2512_18837.IsFeynmanKacPDESolution`,
  `Papers.arxiv_2512_18837.IsKolmogorovBackwardPDESolution`,
  `Papers.arxiv_2512_18837.isFeynmanKacPDESolution_zero_killing_iff`.
* `Papers.arxiv_2512_18837.feynmanKacEval_le_zero_killing_of_nonneg`,
  `Papers.arxiv_2512_18837.feynmanKacEval_add`,
  `Papers.arxiv_2512_18837.feynmanKacEval_smul`.
* `Papers.arxiv_2512_18837.feynmanKacConditionalWeight`,
  `Papers.arxiv_2512_18837.feynmanKacConditionalWeight_zero_killing`,
  `Papers.arxiv_2512_18837.feynmanKacConditionalWeight_univ_zero_killing`.

## Source correspondence

* `main.tex`: Section 5 (`Feynman-Kac Interpretation of KSWGD`,
  Remark 5.1).
* `supplementary.tex`: Appendix `\label{app:feynman-kac}`
  (`Probabilistic Interpretation of the Killing Rate`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2512_18837

/-! ### 1. Feynman–Kac Path-Integral Functional and Zero-Killing Reduction -/

section PathIntegral

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- Koopman semigroup path expectation $(\mathcal{T}^t f)(x) := \mathbb{E}_x[f(Z_t)]$ given a
family of path laws `P : X → Measure Ω` indexed by initial state `x`. -/
noncomputable def koopmanPathExpectation (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (f : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ ω, f (Z ω t) ∂(P x)

/-- Definitional unfolding of `koopmanPathExpectation`. -/
theorem koopmanPathExpectation_def (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (f : X → ℝ) (t : ℝ) (x : X) :
    koopmanPathExpectation P Z f t x = ∫ ω, f (Z ω t) ∂(P x) := rfl

/-- Feynman–Kac path-integral evaluation with killing rate $U : X \to \mathbb{R}$:
$v(x, t) := \mathbb{E}_x\left[f(Z_t) \exp\left(-\int_0^t U(Z_s)\,ds\right)\right]$. -/
noncomputable def feynmanKacEval (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (U f : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ ω, f (Z ω t) * Real.exp (-∫ s in (0 : ℝ)..t, U (Z ω s)) ∂(P x)

/-- Definitional unfolding of `feynmanKacEval`. -/
theorem feynmanKacEval_def (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (U f : X → ℝ) (t : ℝ) (x : X) :
    feynmanKacEval P Z U f t x =
      ∫ ω, f (Z ω t) * Real.exp (-∫ s in (0 : ℝ)..t, U (Z ω s)) ∂(P x) := rfl

/-- **Zero-killing reduction**: when $U \equiv 0$, the survival weight
$\exp(-\int_0^t 0\,ds)$ equals $1$, so the Feynman–Kac path integral reduces identically to the
Koopman semigroup expectation $(\mathcal{T}^t f)(x) = \mathbb{E}_x[f(Z_t)]$. -/
@[simp]
theorem feynmanKacEval_zero_killing (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (f : X → ℝ) (t : ℝ) (x : X) :
    feynmanKacEval P Z 0 f t x = koopmanPathExpectation P Z f t x := by
  simp [feynmanKacEval_def, koopmanPathExpectation_def]

/-- **Survival-probability damping under nonnegative killing**: for $t \ge 0$, any nonnegative
observable $f \ge 0$, and any nonnegative killing rate $U \ge 0$, every path survival factor
$\exp(-\int_0^t U(Z_s)\,ds)$ lies in $(0, 1]$, so the killed Feynman–Kac expectation is bounded
above by the unkilled Koopman expectation (`U = 0`). -/
theorem feynmanKacEval_le_zero_killing_of_nonneg (P : X → Measure Ω) (Z : Ω → ℝ → X)
    {U f : X → ℝ} {t : ℝ} {x : X} (ht : 0 ≤ t)
    (hf_nn : ∀ y, 0 ≤ f y) (hU_nn : ∀ y, 0 ≤ U y)
    (hf_int : Integrable (fun ω ↦ f (Z ω t)) (P x))
    (hfk_int : Integrable
      (fun ω ↦ f (Z ω t) * Real.exp (-∫ s in (0 : ℝ)..t, U (Z ω s))) (P x)) :
    feynmanKacEval P Z U f t x ≤ feynmanKacEval P Z 0 f t x := by
  rw [feynmanKacEval_zero_killing, feynmanKacEval_def, koopmanPathExpectation_def]
  refine integral_mono hfk_int hf_int fun ω ↦ ?_
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, U (Z ω s) :=
    intervalIntegral.integral_nonneg_of_forall ht (fun s ↦ hU_nn (Z ω s))
  have hexp_le : Real.exp (-∫ s in (0 : ℝ)..t, U (Z ω s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le (hf_nn (Z ω t))

/-- **Additivity in the observable**: even when the state process $Z$ evolves under a nonlinear
flow or SPDE, the Feynman–Kac / Koopman observable evolution $f \mapsto \mathrm{feynmanKacEval}\ P\
Z\ U\ f\ t\ x$ is additive in $f$. -/
theorem feynmanKacEval_add (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (U f g : X → ℝ) (t : ℝ) (x : X)
    (hf : Integrable (fun ω ↦ f (Z ω t) * Real.exp (-∫ s in (0 : ℝ)..t, U (Z ω s))) (P x))
    (hg : Integrable (fun ω ↦ g (Z ω t) * Real.exp (-∫ s in (0 : ℝ)..t, U (Z ω s))) (P x)) :
    feynmanKacEval P Z U (f + g) t x =
      feynmanKacEval P Z U f t x + feynmanKacEval P Z U g t x := by
  simp only [feynmanKacEval_def, Pi.add_apply, add_mul]
  exact integral_add hf hg

/-- **Homogeneity in the observable**: scalar multiplication commutes with the Feynman–Kac /
Koopman observable operator. -/
theorem feynmanKacEval_smul (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (U f : X → ℝ) (c t : ℝ) (x : X) :
    feynmanKacEval P Z U (c • f) t x = c * feynmanKacEval P Z U f t x := by
  simp only [feynmanKacEval_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

end PathIntegral

/-! ### 2. Feynman–Kac PDE and Kolmogorov Backward Equation -/

section FeynmanKacPDE

variable {X : Type*}

/-- Classical solution predicate for the linear Feynman–Kac parabolic PDE
$\partial_t v(x, t) = (\mathcal{A} v(\cdot, t))(x) - U(x) v(x, t)$ with initial condition
$v(x, 0) = f(x)$. -/
def IsFeynmanKacPDESolution (A : (X → ℝ) → (X → ℝ)) (U f : X → ℝ)
    (v : ℝ → X → ℝ) : Prop :=
  (∀ x, v 0 x = f x) ∧
    ∀ x, ∀ t ≥ 0, HasDerivAt (fun s ↦ v s x) (A (v t) x - U x * v t x) t

/-- Classical solution predicate for the Kolmogorov backward equation
$\partial_t v(x, t) = (\mathcal{A} v(\cdot, t))(x)$ with initial condition $v(x, 0) = f(x)$. -/
def IsKolmogorovBackwardPDESolution (A : (X → ℝ) → (X → ℝ)) (f : X → ℝ)
    (v : ℝ → X → ℝ) : Prop :=
  (∀ x, v 0 x = f x) ∧
    ∀ x, ∀ t ≥ 0, HasDerivAt (fun s ↦ v s x) (A (v t) x) t

/-- **PDE equivalence at zero killing**: setting $U \equiv 0$ in the Feynman–Kac PDE
$\partial_t v = \mathcal{A} v - U v$ recovers the Kolmogorov backward equation
$\partial_t v = \mathcal{A} v$. -/
@[simp]
theorem isFeynmanKacPDESolution_zero_killing_iff (A : (X → ℝ) → (X → ℝ)) (f : X → ℝ)
    (v : ℝ → X → ℝ) :
    IsFeynmanKacPDESolution A 0 f v ↔ IsKolmogorovBackwardPDESolution A f v := by
  simp [IsFeynmanKacPDESolution, IsKolmogorovBackwardPDESolution]

end FeynmanKacPDE

/-! ### 3. Conditional vs. Unconditional Initial Sampling Weights -/

section ConditionalWeights

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- Importance-sampling weight for conditional initial distribution tilting toward target event
$B \subseteq X$ at terminal time $T$:
$w_{U,B,T}(x) := \mathbb{E}_x\left[\mathbf{1}_B(Z_T) \exp\left(-\int_0^T U(Z_s)\,ds\right)\right]$.
-/
noncomputable def feynmanKacConditionalWeight (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (U : X → ℝ) (B : Set X) (T : ℝ) (x : X) : ℝ :=
  feynmanKacEval P Z U (B.indicator (fun _ ↦ (1 : ℝ))) T x

/-- Definitional unfolding of `feynmanKacConditionalWeight`. -/
theorem feynmanKacConditionalWeight_def (P : X → Measure Ω) (Z : Ω → ℝ → X)
    (U : X → ℝ) (B : Set X) (T : ℝ) (x : X) :
    feynmanKacConditionalWeight P Z U B T x =
      feynmanKacEval P Z U (B.indicator (fun _ ↦ (1 : ℝ))) T x := rfl

/-- At zero killing ($U \equiv 0$), the conditional weight for a measurable event $B$ reduces to
the transition probability $\mathbb{P}_x(Z_T \in B)$. -/
theorem feynmanKacConditionalWeight_zero_killing [MeasurableSpace X]
    (P : X → Measure Ω) (Z : Ω → ℝ → X)
    {B : Set X} {T : ℝ} (hB : MeasurableSet B) (hZ : Measurable (fun ω ↦ Z ω T)) (x : X) :
    feynmanKacConditionalWeight P Z 0 B T x = (P x).real {ω | Z ω T ∈ B} := by
  rw [feynmanKacConditionalWeight_def, feynmanKacEval_zero_killing, koopmanPathExpectation_def]
  have hind : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω T)) =
      ((fun ω ↦ Z ω T) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [hind, MeasureTheory.integral_indicator (hZ hB)]
  simp only [integral_const, MeasurableSet.univ, Measure.real, Measure.restrict_apply,
    Set.univ_inter, smul_eq_mul, mul_one]
  rfl

/-- When $U \equiv 0$ and $B = \mathrm{univ}$, the importance weight is identically $1$ for every
initial condition $x$, confirming that $\tilde{\pi}_0 \propto \pi_0 \cdot w_{0,\mathrm{univ},T}$
reduces to unconditional sampling from $\pi_0$. -/
@[simp]
theorem feynmanKacConditionalWeight_univ_zero_killing (P : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (P x)] (Z : Ω → ℝ → X) (T : ℝ) (x : X) :
    feynmanKacConditionalWeight P Z 0 Set.univ T x = 1 := by
  rw [feynmanKacConditionalWeight_def, feynmanKacEval_zero_killing, koopmanPathExpectation_def]
  simp [probReal_univ]

end ConditionalWeights

end Papers.arxiv_2512_18837
