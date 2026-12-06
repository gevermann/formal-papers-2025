module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timir Karmakar, Amrita Mandal, "Intelligent
   backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity
   in a composite porous channel filled with an anisotropic porous layer", arXiv:2510.08745
   (v1), https://arxiv.org/abs/2510.08745v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Large-Darcy-Number Regular Perturbation Analysis

Formalization of the regular perturbation expansion in powers of `\epsilon = Da^{-1/2}` for
steady unidirectional Couette-Poiseuille flow in a composite channel consisting of a lower
anisotropic Brinkman-Forchheimer-Darcy porous layer (`0 \le y \le \lambda`) and an upper
variable-viscosity Newtonian fluid layer (`\lambda \le y \le 1`), following Section 4.1 of
Karmakar and Mandal (`arXiv:2510.08745v1`).

## Main declarations
- `pertSeries`: Three-term regular perturbation ansatz `u₀(y) + \epsilon u₁(y) + \epsilon^2 u₂(y)`.
- `porousOp`, `porousOp0`, `porousOp1`, `porousOp2`, `porousOpRem`: Nonlinear porous differential
  operator and its `O(1)`, `O(\epsilon)`, `O(\epsilon^2)`, and `O(\epsilon^3)` hierarchy terms.
- `fluidOp`: Variable-viscosity fluid differential operator and its perturbation expansion.
- `largeDaFluid0`, `largeDaPorous0`, `largeDaFluid1`, `largeDaPorous1`, `largeDaFluid2`,
  `largeDaPorous2`: Closed-form general solutions at orders `O(1)`, `O(\epsilon)`, `O(\epsilon^2)`
  together with smoothness and exact ODE verification theorems.
- `existsUnique_order0_constants`, `existsUnique_order1_constants`,
  `existsUnique_order2_constants`, `existsUnique_largeDa_constants`: Unique determination of the
  twelve integration constants `C₁₀, C₂₀, D₁₀, D₂₀, C₁₁, C₂₁, D₁₁, D₂₁, C₁₂, C₂₂, D₁₂, D₂₂`
  from the expanded wall and Ochoa-Tapia interface conditions.
- `largeDa_pertSeries_boundary_conditions`, `porousOp_pertSeries_uniform_bound`,
  `fluidOp_pertSeries_uniform_zero`, `fig2b_nonvacuity_witness`: Boundary and interface
  residuals, uniform `O(\epsilon^3)` porous PDE residual bound on `[0, \lambda]` for
  `\epsilon \in [0, 1]`, exact fluid PDE satisfaction on `[\lambda, 1]`, and a concrete
  non-vacuity witness on the benchmark parameter set.

## Source correspondence
- Eq. (24): `pertSeries`, `pertSeries_def`, `pertSeries_apply`.
- Eqs. (25)–(27): `fluidOp`, `fluidOp_pertSeries`.
- Eqs. (28)–(30): `porousOp`, `porousOp0`, `porousOp1`, `porousOp2`,
  `porous_algebraic_expansion`, `porousOp_pertSeries`.
- Eqs. (31)–(37): `largeDaFluid0`, `largeDaPorous0`, `largeDaFluid1`,
  `largeDaPorous1`, `largeDaFluid2`, `largeDaPorous2` and their ODE verification theorems.
- Boundary/interface conditions Eqs. (21)–(23):
  `existsUnique_order0_constants`, `existsUnique_order1_constants`,
  `existsUnique_order2_constants`, `existsUnique_largeDa_constants`,
  `largeDa_pertSeries_boundary_conditions`.

## Formalization Notes
In the non-dimensional interface stress-jump condition, the source preprint
prints `\beta d / \sqrt{Da}` in place of `\beta b / \sqrt{Da}` from the dimensional Ochoa-Tapia
jump condition; the large-Darcy perturbation hierarchy uses the corrected
coefficient `b`.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2510_08745

/-! ### Perturbation Ansatz and Differential Operator Hierarchy -/

/-- Three-term regular perturbation ansatz `u₀(y) + ε u₁(y) + ε ^ 2 u₂(y)`. -/
@[expose]
def pertSeries (u₀ u₁ u₂ : ℝ → ℝ) (ε y : ℝ) : ℝ :=
  u₀ y + ε * u₁ y + ε ^ 2 * u₂ y

/-- Definitional unfolding lemma for `pertSeries`. -/
theorem pertSeries_def (u₀ u₁ u₂ : ℝ → ℝ) (ε y : ℝ) :
    pertSeries u₀ u₁ u₂ ε y = u₀ y + ε * u₁ y + ε ^ 2 * u₂ y :=
  rfl

@[simp, grind =]
theorem pertSeries_apply (u₀ u₁ u₂ : ℝ → ℝ) (ε y : ℝ) :
    pertSeries u₀ u₁ u₂ ε y = u₀ y + ε * u₁ y + ε ^ 2 * u₂ y :=
  rfl

/-- Nonlinear Brinkman-Forchheimer-Darcy differential operator
`1 + M u''(y) - ε ^ 2 a u(y) - F b ε u(y) ^ 2` in the anisotropic porous layer. -/
@[expose]
noncomputable def porousOp (M F a b ε : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  1 + M * deriv (deriv u) y - ε ^ 2 * a * u y - F * b * ε * u y ^ 2

/-- Leading-order (`O(1)`) porous differential operator `M u₀''(y) + 1`. -/
@[expose]
noncomputable def porousOp0 (M : ℝ) (u₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  M * deriv (deriv u₀) y + 1

/-- First-order (`O(ε)`) porous differential operator `M u₁''(y) - F b u₀(y) ^ 2`. -/
@[expose]
noncomputable def porousOp1 (M F b : ℝ) (u₀ u₁ : ℝ → ℝ) (y : ℝ) : ℝ :=
  M * deriv (deriv u₁) y - F * b * u₀ y ^ 2

/-- Second-order (`O(ε ^ 2)`) porous differential operator
`M u₂''(y) - a u₀(y) - 2 F b u₀(y) u₁(y)`. -/
@[expose]
noncomputable def porousOp2 (M F a b : ℝ) (u₀ u₁ u₂ : ℝ → ℝ) (y : ℝ) : ℝ :=
  M * deriv (deriv u₂) y - a * u₀ y - 2 * F * b * u₀ y * u₁ y

/-- Exact `O(ε ^ 3)` remainder coefficient in the nonlinear porous operator expansion. -/
@[expose]
def porousOpRem (F a b ε : ℝ) (u₀ u₁ u₂ : ℝ → ℝ) (y : ℝ) : ℝ :=
  -a * u₁ y - F * b * (u₁ y ^ 2 + 2 * u₀ y * u₂ y) -
    ε * (a * u₂ y + 2 * F * b * u₁ y * u₂ y) - ε ^ 2 * F * b * u₂ y ^ 2

/-- Variable-viscosity fluid differential operator `d/dy ((1 + f (y - λ)) du/dy)`. -/
@[expose]
noncomputable def fluidOp (f lam : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (fun t ↦ (1 + f * (t - lam)) * deriv u t) y

/-- Purely algebraic expansion of the nonlinear porous operator applied to a three-term series. -/
theorem porous_algebraic_expansion (M F a b ε u₀ u₁ u₂ d₀ d₁ d₂ : ℝ) :
    1 + M * (d₀ + ε * d₁ + ε ^ 2 * d₂) - ε ^ 2 * a * (u₀ + ε * u₁ + ε ^ 2 * u₂) -
      F * b * ε * (u₀ + ε * u₁ + ε ^ 2 * u₂) ^ 2 =
    (M * d₀ + 1) + ε * (M * d₁ - F * b * u₀ ^ 2) +
      ε ^ 2 * (M * d₂ - a * u₀ - 2 * F * b * u₀ * u₁) +
      ε ^ 3 * (-a * u₁ - F * b * (u₁ ^ 2 + 2 * u₀ * u₂) -
        ε * (a * u₂ + 2 * F * b * u₁ * u₂) - ε ^ 2 * F * b * u₂ ^ 2) := by
  ring

private lemma deriv_pertSeries_eq {u₀ u₁ u₂ : ℝ → ℝ} {ε y : ℝ}
    (h₀ : ContDiffAt ℝ 2 u₀ y) (h₁ : ContDiffAt ℝ 2 u₁ y) (h₂ : ContDiffAt ℝ 2 u₂ y) :
    deriv (pertSeries u₀ u₁ u₂ ε) y =
      deriv u₀ y + ε * deriv u₁ y + ε ^ 2 * deriv u₂ y := by
  have hd₀ : DifferentiableAt ℝ u₀ y := h₀.differentiableAt (by decide)
  have hd₁ : DifferentiableAt ℝ u₁ y := h₁.differentiableAt (by decide)
  have hd₂ : DifferentiableAt ℝ u₂ y := h₂.differentiableAt (by decide)
  have hcomb : HasDerivAt (fun t ↦ u₀ t + ε * u₁ t + ε ^ 2 * u₂ t)
      (deriv u₀ y + ε * deriv u₁ y + ε ^ 2 * deriv u₂ y) y :=
    (hd₀.hasDerivAt.add (hd₁.hasDerivAt.const_mul ε)).add (hd₂.hasDerivAt.const_mul (ε ^ 2))
  exact hcomb.deriv

private lemma deriv_deriv_pertSeries_eq {u₀ u₁ u₂ : ℝ → ℝ} {ε y : ℝ}
    (h₀ : ContDiffAt ℝ 2 u₀ y) (h₁ : ContDiffAt ℝ 2 u₁ y) (h₂ : ContDiffAt ℝ 2 u₂ y) :
    deriv (deriv (pertSeries u₀ u₁ u₂ ε)) y =
      deriv (deriv u₀) y + ε * deriv (deriv u₁) y + ε ^ 2 * deriv (deriv u₂) y := by
  have hev : (fun t ↦ deriv (pertSeries u₀ u₁ u₂ ε) t) =ᶠ[nhds y]
      (fun t ↦ deriv u₀ t + ε * deriv u₁ t + ε ^ 2 * deriv u₂ t) := by
    filter_upwards [h₀.eventually (by decide), h₁.eventually (by decide),
      h₂.eventually (by decide)] with t ht₀ ht₁ ht₂
    exact deriv_pertSeries_eq ht₀ ht₁ ht₂
  have hd₀ : DifferentiableAt ℝ (deriv u₀) y :=
    (h₀.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hd₁ : DifferentiableAt ℝ (deriv u₁) y :=
    (h₁.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hd₂ : DifferentiableAt ℝ (deriv u₂) y :=
    (h₂.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hcomb : HasDerivAt (fun t ↦ deriv u₀ t + ε * deriv u₁ t + ε ^ 2 * deriv u₂ t)
      (deriv (deriv u₀) y + ε * deriv (deriv u₁) y + ε ^ 2 * deriv (deriv u₂) y) y :=
    (hd₀.hasDerivAt.add (hd₁.hasDerivAt.const_mul ε)).add (hd₂.hasDerivAt.const_mul (ε ^ 2))
  exact (hcomb.congr_of_eventuallyEq hev).deriv

/-- Exact power-series expansion of the nonlinear porous operator `porousOp` on a three-term
twice-differentiable perturbation ansatz into `O(1)`, `O(ε)`, `O(ε ^ 2)`, and `O(ε ^ 3)` parts. -/
theorem porousOp_pertSeries (M F a b ε : ℝ) {u₀ u₁ u₂ : ℝ → ℝ} {y : ℝ}
    (h₀ : ContDiffAt ℝ 2 u₀ y) (h₁ : ContDiffAt ℝ 2 u₁ y) (h₂ : ContDiffAt ℝ 2 u₂ y) :
    porousOp M F a b ε (pertSeries u₀ u₁ u₂ ε) y =
      porousOp0 M u₀ y + ε * porousOp1 M F b u₀ u₁ y +
        ε ^ 2 * porousOp2 M F a b u₀ u₁ u₂ y +
        ε ^ 3 * porousOpRem F a b ε u₀ u₁ u₂ y := by
  unfold porousOp porousOp0 porousOp1 porousOp2 porousOpRem
  rw [deriv_deriv_pertSeries_eq h₀ h₁ h₂, pertSeries_apply]
  exact porous_algebraic_expansion M F a b ε (u₀ y) (u₁ y) (u₂ y)
    (deriv (deriv u₀) y) (deriv (deriv u₁) y) (deriv (deriv u₂) y)

/-- Exact linear expansion of the variable-viscosity fluid operator `fluidOp` plus `Q` on a
three-term twice-differentiable perturbation ansatz. -/
theorem fluidOp_pertSeries (Q f lam ε : ℝ) {u₀ u₁ u₂ : ℝ → ℝ} {y : ℝ}
    (h₀ : ContDiffAt ℝ 2 u₀ y) (h₁ : ContDiffAt ℝ 2 u₁ y) (h₂ : ContDiffAt ℝ 2 u₂ y) :
    fluidOp f lam (pertSeries u₀ u₁ u₂ ε) y + Q =
      (fluidOp f lam u₀ y + Q) + ε * fluidOp f lam u₁ y + ε ^ 2 * fluidOp f lam u₂ y := by
  have hev : (fun t ↦ (1 + f * (t - lam)) * deriv (pertSeries u₀ u₁ u₂ ε) t) =ᶠ[nhds y]
      (fun t ↦ (1 + f * (t - lam)) * deriv u₀ t +
        ε * ((1 + f * (t - lam)) * deriv u₁ t) +
        ε ^ 2 * ((1 + f * (t - lam)) * deriv u₂ t)) := by
    filter_upwards [h₀.eventually (by decide), h₁.eventually (by decide),
      h₂.eventually (by decide)] with t ht₀ ht₁ ht₂
    rw [deriv_pertSeries_eq ht₀ ht₁ ht₂]
    ring
  have hvisc : DifferentiableAt ℝ (fun t : ℝ ↦ 1 + f * (t - lam)) y := by fun_prop
  have hd₀ : DifferentiableAt ℝ (fun t ↦ (1 + f * (t - lam)) * deriv u₀ t) y :=
    hvisc.mul ((h₀.derivWithin (m := 1) (by decide)).differentiableAt (by decide))
  have hd₁ : DifferentiableAt ℝ (fun t ↦ (1 + f * (t - lam)) * deriv u₁ t) y :=
    hvisc.mul ((h₁.derivWithin (m := 1) (by decide)).differentiableAt (by decide))
  have hd₂ : DifferentiableAt ℝ (fun t ↦ (1 + f * (t - lam)) * deriv u₂ t) y :=
    hvisc.mul ((h₂.derivWithin (m := 1) (by decide)).differentiableAt (by decide))
  have hcomb : HasDerivAt
      (fun t ↦ (1 + f * (t - lam)) * deriv u₀ t +
        ε * ((1 + f * (t - lam)) * deriv u₁ t) +
        ε ^ 2 * ((1 + f * (t - lam)) * deriv u₂ t))
      (fluidOp f lam u₀ y + ε * fluidOp f lam u₁ y + ε ^ 2 * fluidOp f lam u₂ y) y :=
    (hd₀.hasDerivAt.add (hd₁.hasDerivAt.const_mul ε)).add (hd₂.hasDerivAt.const_mul (ε ^ 2))
  have hfl : fluidOp f lam (pertSeries u₀ u₁ u₂ ε) y =
      fluidOp f lam u₀ y + ε * fluidOp f lam u₁ y + ε ^ 2 * fluidOp f lam u₂ y :=
    (hcomb.congr_of_eventuallyEq hev).deriv
  rw [hfl]
  ring

/-! ### Closed-Form Solutions and ODE Verification (`O(1)`, `O(ε)`, `O(ε^2)`) -/

private def poly10 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ y : ℝ) : ℝ :=
  c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 + c₅ * y ^ 5 +
    c₆ * y ^ 6 + c₇ * y ^ 7 + c₈ * y ^ 8 + c₉ * y ^ 9 + c₁₀ * y ^ 10

private lemma hasDerivAt_poly10 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ y : ℝ) :
    HasDerivAt (poly10 c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀)
      (poly10 c₁ (2 * c₂) (3 * c₃) (4 * c₄) (5 * c₅)
        (6 * c₆) (7 * c₇) (8 * c₈) (9 * c₉) (10 * c₁₀) 0 y) y := by
  have hsum := ((((((((((hasDerivAt_const y c₀).add
    ((hasDerivAt_id' y).const_mul c₁)).add
    ((hasDerivAt_pow 2 y).const_mul c₂)).add
    ((hasDerivAt_pow 3 y).const_mul c₃)).add
    ((hasDerivAt_pow 4 y).const_mul c₄)).add
    ((hasDerivAt_pow 5 y).const_mul c₅)).add
    ((hasDerivAt_pow 6 y).const_mul c₆)).add
    ((hasDerivAt_pow 7 y).const_mul c₇)).add
    ((hasDerivAt_pow 8 y).const_mul c₈)).add
    ((hasDerivAt_pow 9 y).const_mul c₉)).add
    ((hasDerivAt_pow 10 y).const_mul c₁₀)
  refine hsum.congr_deriv ?_
  unfold poly10
  ring

private lemma deriv_poly10 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    deriv (poly10 c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀) =
      poly10 c₁ (2 * c₂) (3 * c₃) (4 * c₄) (5 * c₅)
        (6 * c₆) (7 * c₇) (8 * c₈) (9 * c₉) (10 * c₁₀) 0 := by
  ext y
  exact (hasDerivAt_poly10 c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ y).deriv

private lemma contDiff_poly10 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    ContDiff ℝ ∞ (poly10 c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀) := by
  unfold poly10
  fun_prop

/-- Leading-order (`O(1)`) fluid velocity solution
`-Q y / f + ln(1 + f (y - λ)) (-Q λ / f + D₁₀ / f + Q / f ^ 2) + D₂₀`. -/
@[expose]
noncomputable def largeDaFluid0 (Q f lam D₁₀ D₂₀ y : ℝ) : ℝ :=
  -Q * y / f + Real.log (1 + f * (y - lam)) * (-Q * lam / f + D₁₀ / f + Q / f ^ 2) + D₂₀

private lemma hasDerivAt_largeDaFluid0 {Q f lam D₁₀ D₂₀ y : ℝ}
    (hf : f ≠ 0) (hy : 1 + f * (y - lam) ≠ 0) :
    HasDerivAt (largeDaFluid0 Q f lam D₁₀ D₂₀) ((D₁₀ - Q * y) / (1 + f * (y - lam))) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Q * t / f) (-Q * 1 / f) y :=
    ((hasDerivAt_id' y).const_mul (-Q)).div_const f
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + f * (t - lam)) (f * 1) y :=
    ((hasDerivAt_id' y).sub_const lam).const_mul f |>.const_add 1
  have hmul : HasDerivAt
      (fun t : ℝ ↦ Real.log (1 + f * (t - lam)) * (-Q * lam / f + D₁₀ / f + Q / f ^ 2))
      ((f * 1 / (1 + f * (y - lam))) * (-Q * lam / f + D₁₀ / f + Q / f ^ 2)) y :=
    (hlin.log hy).mul_const (-Q * lam / f + D₁₀ / f + Q / f ^ 2)
  refine ((h1.add hmul).add_const D₂₀).congr_deriv ?_
  field_simp [hf, hy]
  ring

/-- First derivative of `largeDaFluid0` on the positive-viscosity locus `0 < 1 + f (y - λ)`. -/
theorem deriv_largeDaFluid0 {Q f lam D₁₀ D₂₀ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < 1 + f * (y - lam)) :
    deriv (largeDaFluid0 Q f lam D₁₀ D₂₀) y = (D₁₀ - Q * y) / (1 + f * (y - lam)) :=
  (hasDerivAt_largeDaFluid0 hf hy.ne').deriv

/-- Smoothness (`C ^ ∞` regularity) of `largeDaFluid0` where `0 < 1 + f (y - λ)`. -/
theorem contDiffAt_largeDaFluid0 {Q f lam D₁₀ D₂₀ y : ℝ}
    (hy : 0 < 1 + f * (y - lam)) :
    ContDiffAt ℝ ∞ (largeDaFluid0 Q f lam D₁₀ D₂₀) y := by
  unfold largeDaFluid0
  have hlin : ContDiffAt ℝ ∞ (fun t : ℝ ↦ 1 + f * (t - lam)) y := by fun_prop
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (1 + f * (t - lam))) y :=
    hlin.log hy.ne'
  fun_prop

/-- Exact ODE verification for `largeDaFluid0`:
`d/dy ((1 + f (y - λ)) du_{f0}/dy) + Q = 0` when `f ≠ 0` and `0 < 1 + f (y - λ)`. -/
theorem fluidOp_largeDaFluid0 {Q f lam D₁₀ D₂₀ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < 1 + f * (y - lam)) :
    deriv (fun t ↦ (1 + f * (t - lam)) * deriv (largeDaFluid0 Q f lam D₁₀ D₂₀) t) y + Q = 0 := by
  have hopen : IsOpen {t : ℝ | 0 < 1 + f * (t - lam)} :=
    isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t ↦ (1 + f * (t - lam)) * deriv (largeDaFluid0 Q f lam D₁₀ D₂₀) t) =ᶠ[nhds y]
      (fun t ↦ D₁₀ - Q * t) := by
    filter_upwards [hopen.mem_nhds hy] with t ht
    rw [deriv_largeDaFluid0 hf ht]
    have hne : 1 + f * (t - lam) ≠ 0 := ht.ne'
    field_simp [hne]
  have haff : HasDerivAt (fun t : ℝ ↦ D₁₀ - Q * t) (-(Q * 1)) y :=
    ((hasDerivAt_id' y).const_mul Q).const_sub D₁₀
  rw [(haff.congr_of_eventuallyEq hev).deriv]
  ring

/-- Leading-order (`O(1)`) porous velocity solution `-y ^ 2 / (2 M) + C₁₀ y + C₂₀`. -/
@[expose]
noncomputable def largeDaPorous0 (M C₁₀ C₂₀ y : ℝ) : ℝ :=
  -y ^ 2 / (2 * M) + C₁₀ * y + C₂₀

private lemma largeDaPorous0_eq_poly10 (M C₁₀ C₂₀ : ℝ) :
    largeDaPorous0 M C₁₀ C₂₀ = poly10 C₂₀ C₁₀ (-1 / (2 * M)) 0 0 0 0 0 0 0 0 := by
  ext y
  unfold largeDaPorous0 poly10
  ring

private lemma contDiffAt_largeDaPorous0 (M C₁₀ C₂₀ y : ℝ) :
    ContDiffAt ℝ 2 (largeDaPorous0 M C₁₀ C₂₀) y := by
  rw [largeDaPorous0_eq_poly10]
  exact ((contDiff_poly10 _ _ _ _ _ _ _ _ _ _ _).of_le (by decide)).contDiffAt

/-- First derivative of `largeDaPorous0`. -/
theorem deriv_largeDaPorous0 (M C₁₀ C₂₀ y : ℝ) :
    deriv (largeDaPorous0 M C₁₀ C₂₀) y = -y / M + C₁₀ := by
  rw [largeDaPorous0_eq_poly10, deriv_poly10]
  unfold poly10
  ring

/-- Second derivative of `largeDaPorous0`. -/
theorem deriv_deriv_largeDaPorous0 (M C₁₀ C₂₀ y : ℝ) :
    deriv (deriv (largeDaPorous0 M C₁₀ C₂₀)) y = -1 / M := by
  rw [largeDaPorous0_eq_poly10, deriv_poly10, deriv_poly10]
  unfold poly10
  ring

/-- Exact ODE verification for `largeDaPorous0`: `M u_{p0}''(y) + 1 = 0` when `M ≠ 0`. -/
theorem porousOp0_largeDaPorous0 {M C₁₀ C₂₀ y : ℝ} (hM : M ≠ 0) :
    M * deriv (deriv (largeDaPorous0 M C₁₀ C₂₀)) y + 1 = 0 := by
  rw [deriv_deriv_largeDaPorous0]
  field_simp [hM]
  ring

/-- First-order (`O(ε)`) fluid velocity solution
`D₁₁ ln(y - (f λ - 1) / f) + D₂₁`. -/
@[expose]
noncomputable def largeDaFluid1 (f lam D₁₁ D₂₁ y : ℝ) : ℝ :=
  D₁₁ * Real.log (y - (f * lam - 1) / f) + D₂₁

private lemma hasDerivAt_largeDaFluid1_of_ne {f lam D₁₁ D₂₁ y : ℝ}
    (hf : f ≠ 0) (hy : y - (f * lam - 1) / f ≠ 0) :
    HasDerivAt (largeDaFluid1 f lam D₁₁ D₂₁) (f * D₁₁ / (1 + f * (y - lam))) y := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t - (f * lam - 1) / f))
      (1 / (y - (f * lam - 1) / f)) y :=
    ((hasDerivAt_id' y).sub_const ((f * lam - 1) / f)).log hy
  have hvisc : 1 + f * (y - lam) ≠ 0 := by
    intro hzero
    apply hy
    field_simp [hf]
    linarith
  have harg : y - (f * lam - 1) / f = (1 + f * (y - lam)) / f := by
    field_simp [hf]
    ring
  refine ((hlog.const_mul D₁₁).add_const D₂₁).congr_deriv ?_
  rw [harg]
  field_simp [hf, hvisc]

private lemma deriv_largeDaFluid1_of_ne {f lam D₁₁ D₂₁ y : ℝ}
    (hf : f ≠ 0) (hy : y - (f * lam - 1) / f ≠ 0) :
    deriv (largeDaFluid1 f lam D₁₁ D₂₁) y = f * D₁₁ / (1 + f * (y - lam)) :=
  (hasDerivAt_largeDaFluid1_of_ne hf hy).deriv

private lemma fluidOp_largeDaFluid1_of_ne {f lam D₁₁ D₂₁ y : ℝ}
    (hf : f ≠ 0) (hy : y - (f * lam - 1) / f ≠ 0) :
    deriv (fun t ↦ (1 + f * (t - lam)) * deriv (largeDaFluid1 f lam D₁₁ D₂₁) t) y = 0 := by
  have hopen : IsOpen {t : ℝ | t - (f * lam - 1) / f ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have hev : (fun t ↦ (1 + f * (t - lam)) * deriv (largeDaFluid1 f lam D₁₁ D₂₁) t) =ᶠ[nhds y]
      (fun _ : ℝ ↦ f * D₁₁) := by
    filter_upwards [hopen.mem_nhds hy] with t ht
    rw [deriv_largeDaFluid1_of_ne hf ht]
    have hvisc : 1 + f * (t - lam) ≠ 0 := by
      intro hzero
      apply ht
      field_simp [hf]
      linarith
    field_simp [hvisc]
  exact ((hasDerivAt_const y (f * D₁₁)).congr_of_eventuallyEq hev).deriv

private lemma contDiffAt_largeDaFluid1_of_ne {f lam D₁₁ D₂₁ y : ℝ}
    (hy : y - (f * lam - 1) / f ≠ 0) :
    ContDiffAt ℝ ∞ (largeDaFluid1 f lam D₁₁ D₂₁) y := by
  unfold largeDaFluid1
  have hlin : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t - (f * lam - 1) / f) y := by fun_prop
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (t - (f * lam - 1) / f)) y :=
    hlin.log hy
  fun_prop

/-- First derivative of `largeDaFluid1` when `f ≠ 0` and `0 < y - (f λ - 1) / f`. -/
theorem deriv_largeDaFluid1 {f lam D₁₁ D₂₁ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < y - (f * lam - 1) / f) :
    deriv (largeDaFluid1 f lam D₁₁ D₂₁) y = f * D₁₁ / (1 + f * (y - lam)) :=
  deriv_largeDaFluid1_of_ne hf hy.ne'

/-- Smoothness (`C ^ ∞` regularity) of `largeDaFluid1` where `0 < y - (f λ - 1) / f`. -/
theorem contDiffAt_largeDaFluid1 {f lam D₁₁ D₂₁ y : ℝ}
    (hy : 0 < y - (f * lam - 1) / f) :
    ContDiffAt ℝ ∞ (largeDaFluid1 f lam D₁₁ D₂₁) y :=
  contDiffAt_largeDaFluid1_of_ne hy.ne'

/-- Exact ODE verification for `largeDaFluid1`:
`d/dy ((1 + f (y - λ)) du_{f1}/dy) = 0` when `f ≠ 0` and `0 < y - (f λ - 1) / f`. -/
theorem fluidOp_largeDaFluid1 {f lam D₁₁ D₂₁ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < y - (f * lam - 1) / f) :
    deriv (fun t ↦ (1 + f * (t - lam)) * deriv (largeDaFluid1 f lam D₁₁ D₂₁) t) y = 0 :=
  fluidOp_largeDaFluid1_of_ne hf hy.ne'

/-- First-order (`O(ε)`) porous velocity solution. -/
@[expose]
noncomputable def largeDaPorous1 (M F b C₁₀ C₂₀ C₁₁ C₂₁ y : ℝ) : ℝ :=
  1 / (4 * M ^ 3) * (F * b * (y ^ 6 / 30 - C₁₀ * M / 5 * y ^ 5 +
    (20 * C₁₀ ^ 2 * M ^ 2 - 20 * C₂₀ * M) / 60 * y ^ 4 +
    4 * C₁₀ * C₂₀ * M ^ 2 / 3 * y ^ 3 + 2 * C₂₀ ^ 2 * M ^ 2 * y ^ 2)) + C₁₁ * y + C₂₁

private lemma largeDaPorous1_eq_poly10 (M F b C₁₀ C₂₀ C₁₁ C₂₁ : ℝ) :
    largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ =
      poly10 C₂₁ C₁₁ (F * b * C₂₀ ^ 2 / (2 * M)) (F * b * C₁₀ * C₂₀ / (3 * M))
        (F * b * (C₁₀ ^ 2 * M - C₂₀) / (12 * M ^ 2)) (-F * b * C₁₀ / (20 * M ^ 2))
        (F * b / (120 * M ^ 3)) 0 0 0 0 := by
  ext y
  unfold largeDaPorous1 poly10
  by_cases hM : M = 0
  · subst hM
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      sub_self, zero_div, zero_mul, add_zero, zero_add]
    ring
  · field_simp [hM]
    ring

private lemma contDiffAt_largeDaPorous1 (M F b C₁₀ C₂₀ C₁₁ C₂₁ y : ℝ) :
    ContDiffAt ℝ 2 (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁) y := by
  rw [largeDaPorous1_eq_poly10]
  exact ((contDiff_poly10 _ _ _ _ _ _ _ _ _ _ _).of_le (by decide)).contDiffAt

/-- First derivative of `largeDaPorous1`. -/
theorem deriv_largeDaPorous1 (M F b C₁₀ C₂₀ C₁₁ C₂₁ y : ℝ) :
    deriv (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁) y =
      C₁₁ + F * b * C₂₀ ^ 2 / M * y + F * b * C₁₀ * C₂₀ / M * y ^ 2 +
        F * b * (C₁₀ ^ 2 * M - C₂₀) / (3 * M ^ 2) * y ^ 3 -
        F * b * C₁₀ / (4 * M ^ 2) * y ^ 4 + F * b / (20 * M ^ 3) * y ^ 5 := by
  rw [largeDaPorous1_eq_poly10, deriv_poly10]
  unfold poly10
  ring

/-- Second derivative of `largeDaPorous1`. -/
theorem deriv_deriv_largeDaPorous1 (M F b C₁₀ C₂₀ C₁₁ C₂₁ y : ℝ) :
    deriv (deriv (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)) y =
      F * b * C₂₀ ^ 2 / M + 2 * F * b * C₁₀ * C₂₀ / M * y +
        F * b * (C₁₀ ^ 2 * M - C₂₀) / M ^ 2 * y ^ 2 -
        F * b * C₁₀ / M ^ 2 * y ^ 3 + F * b / (4 * M ^ 3) * y ^ 4 := by
  rw [largeDaPorous1_eq_poly10, deriv_poly10, deriv_poly10]
  unfold poly10
  ring

/-- Exact ODE verification for `largeDaPorous1`:
`M u_{p1}''(y) - F b u_{p0}(y) ^ 2 = 0` when `M ≠ 0`. -/
theorem porousOp1_largeDaPorous1 {M F b C₁₀ C₂₀ C₁₁ C₂₁ y : ℝ} (hM : M ≠ 0) :
    M * deriv (deriv (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)) y -
      F * b * (largeDaPorous0 M C₁₀ C₂₀ y) ^ 2 = 0 := by
  rw [deriv_deriv_largeDaPorous1]
  unfold largeDaPorous0
  field_simp [hM]
  ring

/-- Second-order (`O(ε ^ 2)`) fluid velocity solution
`D₁₂ ln(y - (f λ - 1) / f) + D₂₂`. -/
@[expose]
noncomputable def largeDaFluid2 (f lam D₁₂ D₂₂ y : ℝ) : ℝ :=
  D₁₂ * Real.log (y - (f * lam - 1) / f) + D₂₂

private lemma fluidOp_largeDaFluid2_of_ne {f lam D₁₂ D₂₂ y : ℝ}
    (hf : f ≠ 0) (hy : y - (f * lam - 1) / f ≠ 0) :
    deriv (fun t ↦ (1 + f * (t - lam)) * deriv (largeDaFluid2 f lam D₁₂ D₂₂) t) y = 0 :=
  fluidOp_largeDaFluid1_of_ne hf hy

private lemma contDiffAt_largeDaFluid2_of_ne {f lam D₁₂ D₂₂ y : ℝ}
    (hy : y - (f * lam - 1) / f ≠ 0) :
    ContDiffAt ℝ ∞ (largeDaFluid2 f lam D₁₂ D₂₂) y :=
  contDiffAt_largeDaFluid1_of_ne hy

/-- First derivative of `largeDaFluid2` when `f ≠ 0` and `0 < y - (f λ - 1) / f`. -/
theorem deriv_largeDaFluid2 {f lam D₁₂ D₂₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < y - (f * lam - 1) / f) :
    deriv (largeDaFluid2 f lam D₁₂ D₂₂) y = f * D₁₂ / (1 + f * (y - lam)) :=
  deriv_largeDaFluid1 hf hy

/-- Smoothness (`C ^ ∞` regularity) of `largeDaFluid2` where `0 < y - (f λ - 1) / f`. -/
theorem contDiffAt_largeDaFluid2 {f lam D₁₂ D₂₂ y : ℝ}
    (hy : 0 < y - (f * lam - 1) / f) :
    ContDiffAt ℝ ∞ (largeDaFluid2 f lam D₁₂ D₂₂) y :=
  contDiffAt_largeDaFluid1 hy

/-- Exact ODE verification for `largeDaFluid2`:
`d/dy ((1 + f (y - λ)) du_{f2}/dy) = 0` when `f ≠ 0` and `0 < y - (f λ - 1) / f`. -/
theorem fluidOp_largeDaFluid2 {f lam D₁₂ D₂₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < y - (f * lam - 1) / f) :
    deriv (fun t ↦ (1 + f * (t - lam)) * deriv (largeDaFluid2 f lam D₁₂ D₂₂) t) y = 0 :=
  fluidOp_largeDaFluid1 hf hy

/-- Second-order (`O(ε ^ 2)`) porous velocity solution. -/
@[expose]
noncomputable def largeDaPorous2 (M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ y : ℝ) : ℝ :=
  -F ^ 2 * b ^ 2 * y ^ 10 / (10800 * M ^ 5) + C₁₀ * F ^ 2 * b ^ 2 * y ^ 9 / (1080 * M ^ 4) +
  C₂₀ * F ^ 2 * b ^ 2 * y ^ 8 / (560 * M ^ 4) -
  11 * C₁₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 8 / (3360 * M ^ 3) -
  C₁₀ * C₂₀ * F ^ 2 * b ^ 2 * y ^ 7 / (70 * M ^ 3) +
  C₁₀ ^ 3 * F ^ 2 * b ^ 2 * y ^ 7 / (252 * M ^ 2) +
  C₂₀ * C₁₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 6 / (36 * M ^ 2) -
  C₂₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 6 / (45 * M ^ 3) +
  C₁₀ * C₂₀ ^ 2 * F ^ 2 * b ^ 2 * y ^ 5 / (12 * M ^ 2) - C₁₁ * F * y ^ 5 * b / (20 * M ^ 2) +
  C₁₀ * C₁₁ * F * y ^ 4 * b / (6 * M) - C₂₁ * F * y ^ 4 * b / (12 * M ^ 2) +
  C₂₀ ^ 3 * F ^ 2 * b ^ 2 * y ^ 4 / (12 * M ^ 2) - y ^ 4 * a / (24 * M ^ 2) +
  C₁₀ * C₂₁ * F * y ^ 3 * b / (3 * M) + C₁₁ * C₂₀ * F * y ^ 3 * b / (3 * M) +
  C₁₀ * y ^ 3 * a / (6 * M) + C₂₀ * C₂₁ * F * y ^ 2 * b / M +
  C₂₀ * y ^ 2 * a / (2 * M) + C₁₂ * y + C₂₂

private lemma largeDaPorous2_eq_poly10 (M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ : ℝ) :
    largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ =
      poly10 C₂₂ C₁₂ (C₂₀ * C₂₁ * F * b / M + C₂₀ * a / (2 * M))
        (C₁₀ * C₂₁ * F * b / (3 * M) + C₁₁ * C₂₀ * F * b / (3 * M) + C₁₀ * a / (6 * M))
        (C₁₀ * C₁₁ * F * b / (6 * M) - C₂₁ * F * b / (12 * M ^ 2) +
          C₂₀ ^ 3 * F ^ 2 * b ^ 2 / (12 * M ^ 2) - a / (24 * M ^ 2))
        (C₁₀ * C₂₀ ^ 2 * F ^ 2 * b ^ 2 / (12 * M ^ 2) - C₁₁ * F * b / (20 * M ^ 2))
        (C₂₀ * C₁₀ ^ 2 * F ^ 2 * b ^ 2 / (36 * M ^ 2) - C₂₀ ^ 2 * F ^ 2 * b ^ 2 / (45 * M ^ 3))
        (C₁₀ ^ 3 * F ^ 2 * b ^ 2 / (252 * M ^ 2) - C₁₀ * C₂₀ * F ^ 2 * b ^ 2 / (70 * M ^ 3))
        (C₂₀ * F ^ 2 * b ^ 2 / (560 * M ^ 4) - 11 * C₁₀ ^ 2 * F ^ 2 * b ^ 2 / (3360 * M ^ 3))
        (C₁₀ * F ^ 2 * b ^ 2 / (1080 * M ^ 4)) (-F ^ 2 * b ^ 2 / (10800 * M ^ 5)) := by
  ext y; unfold largeDaPorous2 poly10; ring

private lemma contDiffAt_largeDaPorous2 (M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ y : ℝ) :
    ContDiffAt ℝ 2 (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) y := by
  rw [largeDaPorous2_eq_poly10]
  exact ((contDiff_poly10 _ _ _ _ _ _ _ _ _ _ _).of_le (by decide)).contDiffAt

/-- First derivative of `largeDaPorous2`. -/
theorem deriv_largeDaPorous2 (M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ y : ℝ) :
    deriv (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) y =
      C₁₂ + 2 * (C₂₀ * C₂₁ * F * b / M + C₂₀ * a / (2 * M)) * y +
      3 * (C₁₀ * C₂₁ * F * b / (3 * M) + C₁₁ * C₂₀ * F * b / (3 * M) + C₁₀ * a / (6 * M)) * y ^ 2 +
      4 * (C₁₀ * C₁₁ * F * b / (6 * M) - C₂₁ * F * b / (12 * M ^ 2) +
        C₂₀ ^ 3 * F ^ 2 * b ^ 2 / (12 * M ^ 2) - a / (24 * M ^ 2)) * y ^ 3 +
      5 * (C₁₀ * C₂₀ ^ 2 * F ^ 2 * b ^ 2 / (12 * M ^ 2) - C₁₁ * F * b / (20 * M ^ 2)) * y ^ 4 +
      6 * (C₂₀ * C₁₀ ^ 2 * F ^ 2 * b ^ 2 / (36 * M ^ 2) -
        C₂₀ ^ 2 * F ^ 2 * b ^ 2 / (45 * M ^ 3)) * y ^ 5 +
      7 * (C₁₀ ^ 3 * F ^ 2 * b ^ 2 / (252 * M ^ 2) -
        C₁₀ * C₂₀ * F ^ 2 * b ^ 2 / (70 * M ^ 3)) * y ^ 6 +
      8 * (C₂₀ * F ^ 2 * b ^ 2 / (560 * M ^ 4) -
        11 * C₁₀ ^ 2 * F ^ 2 * b ^ 2 / (3360 * M ^ 3)) * y ^ 7 +
      9 * (C₁₀ * F ^ 2 * b ^ 2 / (1080 * M ^ 4)) * y ^ 8 +
      10 * (-F ^ 2 * b ^ 2 / (10800 * M ^ 5)) * y ^ 9 := by
  rw [largeDaPorous2_eq_poly10, deriv_poly10]; unfold poly10; ring

/-- Second derivative of `largeDaPorous2`. -/
theorem deriv_deriv_largeDaPorous2 (M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ y : ℝ) :
    deriv (deriv (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂)) y =
      2 * (C₂₀ * C₂₁ * F * b / M + C₂₀ * a / (2 * M)) +
      6 * (C₁₀ * C₂₁ * F * b / (3 * M) + C₁₁ * C₂₀ * F * b / (3 * M) + C₁₀ * a / (6 * M)) * y +
      12 * (C₁₀ * C₁₁ * F * b / (6 * M) - C₂₁ * F * b / (12 * M ^ 2) +
        C₂₀ ^ 3 * F ^ 2 * b ^ 2 / (12 * M ^ 2) - a / (24 * M ^ 2)) * y ^ 2 +
      20 * (C₁₀ * C₂₀ ^ 2 * F ^ 2 * b ^ 2 / (12 * M ^ 2) - C₁₁ * F * b / (20 * M ^ 2)) * y ^ 3 +
      30 * (C₂₀ * C₁₀ ^ 2 * F ^ 2 * b ^ 2 / (36 * M ^ 2) -
        C₂₀ ^ 2 * F ^ 2 * b ^ 2 / (45 * M ^ 3)) * y ^ 4 +
      42 * (C₁₀ ^ 3 * F ^ 2 * b ^ 2 / (252 * M ^ 2) -
        C₁₀ * C₂₀ * F ^ 2 * b ^ 2 / (70 * M ^ 3)) * y ^ 5 +
      56 * (C₂₀ * F ^ 2 * b ^ 2 / (560 * M ^ 4) -
        11 * C₁₀ ^ 2 * F ^ 2 * b ^ 2 / (3360 * M ^ 3)) * y ^ 6 +
      72 * (C₁₀ * F ^ 2 * b ^ 2 / (1080 * M ^ 4)) * y ^ 7 +
      90 * (-F ^ 2 * b ^ 2 / (10800 * M ^ 5)) * y ^ 8 := by
  rw [largeDaPorous2_eq_poly10, deriv_poly10, deriv_poly10]; unfold poly10; ring

/-- Exact ODE verification for `largeDaPorous2`:
`M u_{p2}''(y) - a u_{p0}(y) - 2 F b u_{p0}(y) u_{p1}(y) = 0` when `M ≠ 0`. -/
theorem porousOp2_largeDaPorous2 {M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ y : ℝ} (hM : M ≠ 0) :
    M * deriv (deriv (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂)) y -
      a * largeDaPorous0 M C₁₀ C₂₀ y -
      2 * F * b * largeDaPorous0 M C₁₀ C₂₀ y * largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ y = 0 := by
  rw [deriv_deriv_largeDaPorous2]
  unfold largeDaPorous0 largeDaPorous1
  field_simp [hM]
  ring

/-! ### Unique Determination of the Twelve Integration Constants -/

/-- Closed-form leading-order constants `(C₁₀, C₂₀, D₁₀, D₂₀)` determined by the `O(1)`
boundary and interface conditions. -/
@[expose]
noncomputable def order0Constants (Q f lam M U : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let L := Real.log (1 + f * (1 - lam))
  let denom := lam + M * L / f
  let C₁₀ := (U + Q * (1 - lam) / f + lam ^ 2 / (2 * M) - L * (Q / f ^ 2 - lam / f)) / denom
  let C₂₀ := (0 : ℝ)
  let D₁₀ := M * C₁₀ + (Q - 1) * lam
  let D₂₀ := Q * lam / f - lam ^ 2 / (2 * M) + C₁₀ * lam
  (C₁₀, C₂₀, D₁₀, D₂₀)

/-- Closed-form higher-order constants `(C₁k, C₂k, D₁k, D₂k)` (`k = 1, 2`) determined by the
homogeneous wall/upper-plate conditions, interface value `P_λ`, derivative `P'_λ`, and stress-jump
source term `J`. -/
@[expose]
noncomputable def higherOrderConstants (f lam M P_lam P'_lam J : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let L := Real.log (1 + f * (1 - lam))
  let denom := lam + M * L / f
  let C₁ := (-P_lam - (M * P'_lam - J) * L / f) / denom
  let C₂ := (0 : ℝ)
  let D₁ := (M * C₁ + M * P'_lam - J) / f
  let D₂ := P_lam + C₁ * lam - D₁ * Real.log (1 / f)
  (C₁, C₂, D₁, D₂)

/-- Closed-form first-order constants `(C₁₁, C₂₁, D₁₁, D₂₁)` determined by the `O(ε)` boundary
and interface conditions. -/
@[expose]
noncomputable def order1Constants (f lam M β b F C₁₀ C₂₀ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let P₁ := largeDaPorous1 M F b C₁₀ C₂₀ 0 0 lam
  let P₁' := deriv (largeDaPorous1 M F b C₁₀ C₂₀ 0 0) lam
  let J₁ := β * b * largeDaPorous0 M C₁₀ C₂₀ lam
  higherOrderConstants f lam M P₁ P₁' J₁

/-- Closed-form second-order constants `(C₁₂, C₂₂, D₁₂, D₂₂)` determined by the `O(ε ^ 2)`
boundary and interface conditions. -/
@[expose]
noncomputable def order2Constants (f lam M β a b F C₁₀ C₂₀ C₁₁ C₂₁ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let P₂ := largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ 0 0 lam
  let P₂' := deriv (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ 0 0) lam
  let J₂ := β * b * largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ lam
  higherOrderConstants f lam M P₂ P₂' J₂

private lemma log_fluid1_diff {f lam : ℝ} (hf : f ≠ 0) (hvisc : 0 < 1 + f * (1 - lam)) :
    Real.log (1 - (f * lam - 1) / f) - Real.log (lam - (f * lam - 1) / f) =
      Real.log (1 + f * (1 - lam)) := by
  have h1 : 1 - (f * lam - 1) / f = (1 + f * (1 - lam)) * f⁻¹ := by field_simp [hf]; ring
  have h2 : lam - (f * lam - 1) / f = f⁻¹ := by field_simp [hf]; ring
  rw [h1, h2, Real.log_mul hvisc.ne' (inv_ne_zero hf)]
  ring

private lemma existsUnique_higherOrder_linear {f lam M P_lam P'_lam J : ℝ}
    (hf : f ≠ 0) (hvisc : 0 < 1 + f * (1 - lam))
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0) :
    ∃! c : ℝ × ℝ × ℝ × ℝ,
      let (C₁, C₂, D₁, D₂) := c
      C₂ = 0 ∧
      D₁ * Real.log (lam - (f * lam - 1) / f) + D₂ = P_lam + C₁ * lam + C₂ ∧
      M * (P'_lam + C₁) - f * D₁ = J ∧
      D₁ * Real.log (1 - (f * lam - 1) / f) + D₂ = 0 := by
  have hlam_arg : lam - (f * lam - 1) / f = 1 / f := by field_simp [hf]; ring
  have hlogdiff := log_fluid1_diff hf hvisc
  refine ⟨higherOrderConstants f lam M P_lam P'_lam J, ?_, ?_⟩
  · dsimp only [higherOrderConstants]
    set L := Real.log (1 + f * (1 - lam))
    set denom := lam + M * L / f
    set C₁ := (-P_lam - (M * P'_lam - J) * L / f) / denom
    set D₁ := (M * C₁ + M * P'_lam - J) / f
    set D₂ := P_lam + C₁ * lam - D₁ * Real.log (1 / f)
    refine ⟨rfl, by rw [hlam_arg]; ring, by dsimp only [D₁]; field_simp [hf]; ring, ?_⟩
    calc
      D₁ * Real.log (1 - (f * lam - 1) / f) + D₂
        = D₁ * (Real.log (1 - (f * lam - 1) / f) - Real.log (lam - (f * lam - 1) / f)) +
            P_lam + C₁ * lam := by rw [hlam_arg]; ring
      _ = C₁ * denom + P_lam + (M * P'_lam - J) * L / f := by
          rw [hlogdiff]; dsimp only [D₁, denom]; field_simp [hf]; ring
      _ = 0 := by dsimp only [C₁]; field_simp [hdet]; ring
  · rintro ⟨C₁, C₂, D₁, D₂⟩ ⟨hC₂, hcont, hstress, htop⟩
    subst hC₂
    have hD₁ : D₁ = (M * C₁ + M * P'_lam - J) / f := by field_simp [hf]; linarith
    have hD₂ : D₂ = P_lam + C₁ * lam - D₁ * Real.log (1 / f) := by
      rw [hlam_arg] at hcont; linarith
    have hC₁_eq : C₁ * (lam + M * Real.log (1 + f * (1 - lam)) / f) =
        -P_lam - (M * P'_lam - J) * Real.log (1 + f * (1 - lam)) / f := by
      have h1 : D₁ * (Real.log (1 - (f * lam - 1) / f) - Real.log (lam - (f * lam - 1) / f)) +
          P_lam + C₁ * lam = 0 := by rw [hlam_arg]; linarith
      rw [hlogdiff, hD₁] at h1
      field_simp [hf] at h1 ⊢
      linarith
    have hC₁ : C₁ = (-P_lam - (M * P'_lam - J) * Real.log (1 + f * (1 - lam)) / f) /
        (lam + M * Real.log (1 + f * (1 - lam)) / f) := eq_div_of_mul_eq hdet hC₁_eq
    dsimp only [higherOrderConstants]
    ext <;> simp only [hC₁, hD₁, hD₂]

private lemma order0Constants_sys {Q f lam M U : ℝ} (hf : f ≠ 0) (hM : M ≠ 0)
    (C₁₀ C₂₀ D₁₀ D₂₀ : ℝ) :
    (largeDaPorous0 M C₁₀ C₂₀ 0 = 0 ∧
     largeDaFluid0 Q f lam D₁₀ D₂₀ lam = largeDaPorous0 M C₁₀ C₂₀ lam ∧
     M * deriv (largeDaPorous0 M C₁₀ C₂₀) lam -
       deriv (largeDaFluid0 Q f lam D₁₀ D₂₀) lam = 0 ∧
     largeDaFluid0 Q f lam D₁₀ D₂₀ 1 = U) ↔
    (C₂₀ = 0 ∧
     -Q * lam / f + D₂₀ = -lam ^ 2 / (2 * M) + C₁₀ * lam + C₂₀ ∧
     (-lam + M * C₁₀) - (D₁₀ - Q * lam) = 0 ∧
     -Q * 1 / f + Real.log (1 + f * (1 - lam)) * (-Q * lam / f + D₁₀ / f + Q / f ^ 2) +
       D₂₀ = U) := by
  have hvisc_lam : 0 < 1 + f * (lam - lam) := by ring_nf; exact one_pos
  rw [deriv_largeDaPorous0, deriv_largeDaFluid0 hf hvisc_lam]
  unfold largeDaPorous0 largeDaFluid0
  have hlog1 : Real.log (1 + f * (lam - lam)) = 0 := by
    rw [show 1 + f * (lam - lam) = 1 by ring, Real.log_one]
  have hM_mul : M * (-lam / M + C₁₀) = -lam + M * C₁₀ := by field_simp [hM]
  have hdiv1 : (D₁₀ - Q * lam) / (1 + f * (lam - lam)) = D₁₀ - Q * lam := by
    rw [show 1 + f * (lam - lam) = 1 by ring, div_one]
  have h0 : -0 ^ 2 / (2 * M) + C₁₀ * 0 + C₂₀ = C₂₀ := by ring
  rw [hlog1, zero_mul, add_zero, hM_mul, hdiv1, h0]

private lemma order0Constants_spec {Q f lam M U : ℝ}
    (hf : f ≠ 0) (hM : M ≠ 0)
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0) :
    let (C₁₀, C₂₀, D₁₀, D₂₀) := order0Constants Q f lam M U
    largeDaPorous0 M C₁₀ C₂₀ 0 = 0 ∧
    largeDaFluid0 Q f lam D₁₀ D₂₀ lam = largeDaPorous0 M C₁₀ C₂₀ lam ∧
    M * deriv (largeDaPorous0 M C₁₀ C₂₀) lam -
      deriv (largeDaFluid0 Q f lam D₁₀ D₂₀) lam = 0 ∧
    largeDaFluid0 Q f lam D₁₀ D₂₀ 1 = U := by
  dsimp only
  rw [order0Constants_sys hf hM]
  dsimp only [order0Constants]
  set L := Real.log (1 + f * (1 - lam))
  set denom := lam + M * L / f
  set C₁₀ := (U + Q * (1 - lam) / f + lam ^ 2 / (2 * M) - L * (Q / f ^ 2 - lam / f)) / denom
  set D₁₀ := M * C₁₀ + (Q - 1) * lam
  set D₂₀ := Q * lam / f - lam ^ 2 / (2 * M) + C₁₀ * lam
  refine ⟨rfl, by ring, by ring, ?_⟩
  calc
    -Q * 1 / f + L * (-Q * lam / f + D₁₀ / f + Q / f ^ 2) + D₂₀
      = C₁₀ * denom - Q * (1 - lam) / f - lam ^ 2 / (2 * M) + L * (Q / f ^ 2 - lam / f) := by
        dsimp only [D₁₀, D₂₀, denom]; field_simp [hf, hM]; ring
    _ = U := by dsimp only [C₁₀]; field_simp [hdet]; ring

/-- Unique determination of the four leading-order (`O(1)`) constants `(C₁₀, C₂₀, D₁₀, D₂₀)`
from the expanded wall, interface continuity, interface stress-jump, and upper-plate
conditions. -/
theorem existsUnique_order0_constants {Q f lam M U : ℝ}
    (hf : f ≠ 0) (hM : M ≠ 0)
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0) :
    ∃! c : ℝ × ℝ × ℝ × ℝ,
      let (C₁₀, C₂₀, D₁₀, D₂₀) := c
      largeDaPorous0 M C₁₀ C₂₀ 0 = 0 ∧
      largeDaFluid0 Q f lam D₁₀ D₂₀ lam = largeDaPorous0 M C₁₀ C₂₀ lam ∧
      M * deriv (largeDaPorous0 M C₁₀ C₂₀) lam -
        deriv (largeDaFluid0 Q f lam D₁₀ D₂₀) lam = 0 ∧
      largeDaFluid0 Q f lam D₁₀ D₂₀ 1 = U := by
  refine ⟨order0Constants Q f lam M U, order0Constants_spec hf hM hdet, ?_⟩
  rintro ⟨C₁₀, C₂₀, D₁₀, D₂₀⟩ hc
  dsimp only at hc
  rw [order0Constants_sys hf hM] at hc
  rcases hc with ⟨hC₂₀, hcont, hstress, htop⟩
  rw [hC₂₀] at hcont
  have hD₁₀ : D₁₀ = M * C₁₀ + (Q - 1) * lam := by linarith
  have hD₂₀ : D₂₀ = Q * lam / f - lam ^ 2 / (2 * M) + C₁₀ * lam := by linear_combination hcont
  have hC₁₀_eq : C₁₀ * (lam + M * Real.log (1 + f * (1 - lam)) / f) =
      U + Q * (1 - lam) / f + lam ^ 2 / (2 * M) -
        Real.log (1 + f * (1 - lam)) * (Q / f ^ 2 - lam / f) := by
    rw [hD₁₀, hD₂₀] at htop; field_simp [hf, hM] at htop ⊢; linarith
  have hC₁₀ : C₁₀ = (U + Q * (1 - lam) / f + lam ^ 2 / (2 * M) -
      Real.log (1 + f * (1 - lam)) * (Q / f ^ 2 - lam / f)) /
      (lam + M * Real.log (1 + f * (1 - lam)) / f) := eq_div_of_mul_eq hdet hC₁₀_eq
  dsimp only [order0Constants]
  ext <;> simp only [hC₁₀, hC₂₀, hD₁₀, hD₂₀]

private lemma existsUnique_higherOrder_porous
    {P : ℝ → ℝ → ℝ → ℝ} {f lam M J : ℝ}
    (hf : f ≠ 0) (hvisc : 0 < 1 + f * (1 - lam))
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0)
    (h0 : P 0 0 0 = 0)
    (hsplit : ∀ C₁ C₂ y, P C₁ C₂ y = P 0 0 y + C₁ * y + C₂)
    (hderiv : ∀ C₁ C₂ y, deriv (P C₁ C₂) y = deriv (P 0 0) y + C₁) :
    ∃! c : ℝ × ℝ × ℝ × ℝ,
      let (C₁, C₂, D₁, D₂) := c
      P C₁ C₂ 0 = 0 ∧
      largeDaFluid1 f lam D₁ D₂ lam = P C₁ C₂ lam ∧
      M * deriv (P C₁ C₂) lam - deriv (largeDaFluid1 f lam D₁ D₂) lam = J ∧
      largeDaFluid1 f lam D₁ D₂ 1 = 0 := by
  have hlam_ne : lam - (f * lam - 1) / f ≠ 0 := by
    have : lam - (f * lam - 1) / f = 1 / f := by
      field_simp [hf]
      ring
    rw [this]
    exact one_div_ne_zero hf
  have hsys : ∀ C₁ C₂ D₁ D₂ : ℝ,
      (P C₁ C₂ 0 = 0 ∧
       largeDaFluid1 f lam D₁ D₂ lam = P C₁ C₂ lam ∧
       M * deriv (P C₁ C₂) lam - deriv (largeDaFluid1 f lam D₁ D₂) lam = J ∧
       largeDaFluid1 f lam D₁ D₂ 1 = 0) ↔
      (C₂ = 0 ∧
       D₁ * Real.log (lam - (f * lam - 1) / f) + D₂ = P 0 0 lam + C₁ * lam + C₂ ∧
       M * (deriv (P 0 0) lam + C₁) - f * D₁ = J ∧
       D₁ * Real.log (1 - (f * lam - 1) / f) + D₂ = 0) := by
    intro C₁ C₂ D₁ D₂
    rw [hsplit C₁ C₂ 0, hsplit C₁ C₂ lam, hderiv C₁ C₂ lam,
      deriv_largeDaFluid1_of_ne hf hlam_ne]
    unfold largeDaFluid1
    have hdiv1 : f * D₁ / (1 + f * (lam - lam)) = f * D₁ := by
      have : 1 + f * (lam - lam) = 1 := by ring
      rw [this, div_one]
    rw [h0, mul_zero, add_zero, zero_add, hdiv1]
  simp_rw [hsys]
  exact existsUnique_higherOrder_linear hf hvisc hdet

/-- Unique determination of the four first-order (`O(ε)`) constants `(C₁₁, C₂₁, D₁₁, D₂₁)`
from the expanded `O(ε)` wall and Ochoa-Tapia interface conditions. -/
theorem existsUnique_order1_constants {f lam M β b F C₁₀ C₂₀ : ℝ}
    (hf : f ≠ 0) (hvisc : 0 < 1 + f * (1 - lam))
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0) :
    ∃! c : ℝ × ℝ × ℝ × ℝ,
      let (C₁₁, C₂₁, D₁₁, D₂₁) := c
      largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ 0 = 0 ∧
      largeDaFluid1 f lam D₁₁ D₂₁ lam =
        largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ lam ∧
      M * deriv (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁) lam -
        deriv (largeDaFluid1 f lam D₁₁ D₂₁) lam =
        β * b * largeDaPorous0 M C₁₀ C₂₀ lam ∧
      largeDaFluid1 f lam D₁₁ D₂₁ 1 = 0 :=
  existsUnique_higherOrder_porous hf hvisc hdet
    (by unfold largeDaPorous1; ring)
    (fun C₁ C₂ y ↦ by unfold largeDaPorous1; ring)
    (fun C₁ C₂ y ↦ by rw [deriv_largeDaPorous1, deriv_largeDaPorous1]; ring)

/-- Unique determination of the four second-order (`O(ε ^ 2)`) constants
`(C₁₂, C₂₂, D₁₂, D₂₂)` from the expanded `O(ε ^ 2)` wall and Ochoa-Tapia interface
conditions. -/
theorem existsUnique_order2_constants {f lam M β a b F C₁₀ C₂₀ C₁₁ C₂₁ : ℝ}
    (hf : f ≠ 0) (hvisc : 0 < 1 + f * (1 - lam))
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0) :
    ∃! c : ℝ × ℝ × ℝ × ℝ,
      let (C₁₂, C₂₂, D₁₂, D₂₂) := c
      largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ 0 = 0 ∧
      largeDaFluid2 f lam D₁₂ D₂₂ lam =
        largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ lam ∧
      M * deriv (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) lam -
        deriv (largeDaFluid2 f lam D₁₂ D₂₂) lam =
        β * b * largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ lam ∧
      largeDaFluid2 f lam D₁₂ D₂₂ 1 = 0 :=
  existsUnique_higherOrder_porous hf hvisc hdet
    (by unfold largeDaPorous2; ring)
    (fun C₁ C₂ y ↦ by unfold largeDaPorous2; ring)
    (fun C₁ C₂ y ↦ by rw [deriv_largeDaPorous2, deriv_largeDaPorous2]; ring)

/-- Expanded leading-order (`O(1)`) wall and Ochoa-Tapia interface conditions for
`(C₁₀, C₂₀, D₁₀, D₂₀)`. -/
@[expose]
noncomputable def order0BoundaryConds (Q f lam M U C₁₀ C₂₀ D₁₀ D₂₀ : ℝ) : Prop :=
  largeDaPorous0 M C₁₀ C₂₀ 0 = 0 ∧
  largeDaFluid0 Q f lam D₁₀ D₂₀ lam = largeDaPorous0 M C₁₀ C₂₀ lam ∧
  M * deriv (largeDaPorous0 M C₁₀ C₂₀) lam -
    deriv (largeDaFluid0 Q f lam D₁₀ D₂₀) lam = 0 ∧
  largeDaFluid0 Q f lam D₁₀ D₂₀ 1 = U

/-- Expanded first-order (`O(ε)`) wall and Ochoa-Tapia interface conditions for
`(C₁₁, C₂₁, D₁₁, D₂₁)`. -/
@[expose]
noncomputable def order1BoundaryConds (f lam M β b F C₁₀ C₂₀ C₁₁ C₂₁ D₁₁ D₂₁ : ℝ) : Prop :=
  largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ 0 = 0 ∧
  largeDaFluid1 f lam D₁₁ D₂₁ lam =
    largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ lam ∧
  M * deriv (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁) lam -
    deriv (largeDaFluid1 f lam D₁₁ D₂₁) lam =
    β * b * largeDaPorous0 M C₁₀ C₂₀ lam ∧
  largeDaFluid1 f lam D₁₁ D₂₁ 1 = 0

/-- Expanded second-order (`O(ε ^ 2)`) wall and Ochoa-Tapia interface conditions for
`(C₁₂, C₂₂, D₁₂, D₂₂)`. -/
@[expose]
noncomputable def order2BoundaryConds
    (f lam M β a b F C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ D₁₂ D₂₂ : ℝ) : Prop :=
  largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ 0 = 0 ∧
  largeDaFluid2 f lam D₁₂ D₂₂ lam =
    largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ lam ∧
  M * deriv (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) lam -
    deriv (largeDaFluid2 f lam D₁₂ D₂₂) lam =
    β * b * largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ lam ∧
  largeDaFluid2 f lam D₁₂ D₂₂ 1 = 0

/-- Combined `ExistsUnique` determination of all twelve constants
`(C₁₀, C₂₀, D₁₀, D₂₀)`, `(C₁₁, C₂₁, D₁₁, D₂₁)`, and `(C₁₂, C₂₂, D₁₂, D₂₂)`
simultaneously across orders `O(1)`, `O(ε)`, and `O(ε ^ 2)`. -/
theorem existsUnique_largeDa_constants {Q f lam M β a b F U : ℝ}
    (hf : f ≠ 0) (hM : M ≠ 0) (hvisc : 0 < 1 + f * (1 - lam))
    (hdet : lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0) :
    ∃! c : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ),
      let ((C₁₀, C₂₀, D₁₀, D₂₀), (C₁₁, C₂₁, D₁₁, D₂₁), (C₁₂, C₂₂, D₁₂, D₂₂)) := c
      order0BoundaryConds Q f lam M U C₁₀ C₂₀ D₁₀ D₂₀ ∧
      order1BoundaryConds f lam M β b F C₁₀ C₂₀ C₁₁ C₂₁ D₁₁ D₂₁ ∧
      order2BoundaryConds f lam M β a b F C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ D₁₂ D₂₂ := by
  obtain ⟨c₀, hc₀, huniq₀⟩ := existsUnique_order0_constants (Q := Q) (U := U) hf hM hdet
  obtain ⟨c₁, hc₁, huniq₁⟩ :=
    existsUnique_order1_constants (β := β) (b := b) (F := F) (C₁₀ := c₀.1) (C₂₀ := c₀.2.1)
      hf hvisc hdet
  obtain ⟨c₂, hc₂, huniq₂⟩ :=
    existsUnique_order2_constants (β := β) (a := a) (b := b) (F := F)
      (C₁₀ := c₀.1) (C₂₀ := c₀.2.1) (C₁₁ := c₁.1) (C₂₁ := c₁.2.1) hf hvisc hdet
  refine ⟨(c₀, c₁, c₂), ⟨hc₀, hc₁, hc₂⟩, ?_⟩
  rintro ⟨x₀, x₁, x₂⟩ ⟨hx₀, hx₁, hx₂⟩
  have hx₀_eq : x₀ = c₀ := huniq₀ x₀ hx₀
  subst hx₀_eq
  have hx₁_eq : x₁ = c₁ := huniq₁ x₁ hx₁
  subst hx₁_eq
  have hx₂_eq : x₂ = c₂ := huniq₂ x₂ hx₂
  subst hx₂_eq
  rfl

/-- Exact boundary and interface residual identities for the three-term perturbation series
`(u_f, u_p)` when the twelve constants satisfy the expanded order-by-order conditions:
no-slip `u_p(0) = 0`, interface velocity continuity `u_f(λ) = u_p(λ)`, upper-plate velocity
`u_f(1) = U`, and `O(ε ^ 3)` Ochoa-Tapia stress-jump residual
`M u_p'(λ) - u_f'(λ) - ε β b u_p(λ) = -ε ^ 3 β b u_{p2}(λ)`. -/
theorem largeDa_pertSeries_boundary_conditions
    {Q f lam M β a b F U C₁₀ C₂₀ D₁₀ D₂₀ C₁₁ C₂₁ D₁₁ D₂₁ C₁₂ C₂₂ D₁₂ D₂₂ : ℝ}
    (hf : f ≠ 0)
    (h₀ : order0BoundaryConds Q f lam M U C₁₀ C₂₀ D₁₀ D₂₀)
    (h₁ : order1BoundaryConds f lam M β b F C₁₀ C₂₀ C₁₁ C₂₁ D₁₁ D₂₁)
    (h₂ : order2BoundaryConds f lam M β a b F C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ D₁₂ D₂₂)
    (ε : ℝ) :
    let u_p := pertSeries (largeDaPorous0 M C₁₀ C₂₀)
      (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)
      (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) ε
    let u_f := pertSeries (largeDaFluid0 Q f lam D₁₀ D₂₀)
      (largeDaFluid1 f lam D₁₁ D₂₁)
      (largeDaFluid2 f lam D₁₂ D₂₂) ε
    u_p 0 = 0 ∧
    u_f lam = u_p lam ∧
    u_f 1 = U ∧
    M * deriv u_p lam - deriv u_f lam - ε * β * b * u_p lam =
      -ε ^ 3 * β * b * largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ lam := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pertSeries_apply, h₀.1, h₁.1, h₂.1, mul_zero, add_zero]
  · simp only [pertSeries_apply, h₀.2.1, h₁.2.1, h₂.2.1]
  · simp only [pertSeries_apply, h₀.2.2.2, h₁.2.2.2, h₂.2.2.2, mul_zero, add_zero]
  · have hvisc_lam : 0 < 1 + f * (lam - lam) := by ring_nf; exact one_pos
    have hlam_ne : lam - (f * lam - 1) / f ≠ 0 := by
      have : lam - (f * lam - 1) / f = 1 / f := by field_simp [hf]; ring
      rw [this]; exact one_div_ne_zero hf
    rw [deriv_pertSeries_eq (contDiffAt_largeDaPorous0 M C₁₀ C₂₀ lam)
        (contDiffAt_largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ lam)
        (contDiffAt_largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ lam),
      deriv_pertSeries_eq ((contDiffAt_largeDaFluid0 hvisc_lam).of_le (by decide))
        ((contDiffAt_largeDaFluid1_of_ne hlam_ne).of_le (by decide))
        ((contDiffAt_largeDaFluid2_of_ne hlam_ne).of_le (by decide)),
      pertSeries_apply]
    linear_combination h₀.2.2.1 + ε * h₁.2.2.1 + ε ^ 2 * h₂.2.2.1

/-! ### Asymptotic PDE Residuals and Fig. 2(b) Non-Vacuity Witness -/

/-- Exact identity showing that the porous PDE residual of the three-term perturbation solution
equals `ε ^ 3` times `porousOpRem` whenever `M ≠ 0`. -/
theorem porousOp_pertSeries_residual_eq
    {M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ : ℝ} (hM : M ≠ 0) (ε y : ℝ) :
    porousOp M F a b ε
      (pertSeries (largeDaPorous0 M C₁₀ C₂₀)
        (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)
        (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) ε) y =
      ε ^ 3 * porousOpRem F a b ε
        (largeDaPorous0 M C₁₀ C₂₀)
        (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)
        (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) y := by
  rw [porousOp_pertSeries M F a b ε (contDiffAt_largeDaPorous0 M C₁₀ C₂₀ y)
    (contDiffAt_largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁ y)
    (contDiffAt_largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ y)]
  unfold porousOp0 porousOp1 porousOp2
  rw [porousOp0_largeDaPorous0 hM, porousOp1_largeDaPorous1 hM, porousOp2_largeDaPorous2 hM]
  ring

/-- Uniform `O(ε ^ 3)` residual bound for the nonlinear porous PDE on `[0, λ]` for all
`ε ∈ [0, 1]`. -/
theorem porousOp_pertSeries_uniform_bound
    {M F a b lam C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ : ℝ} (hM : M ≠ 0) :
    ∃ C ≥ 0, ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) lam,
      |porousOp M F a b ε
        (pertSeries (largeDaPorous0 M C₁₀ C₂₀)
          (largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁)
          (largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) ε) y| ≤
        C * ε ^ 3 := by
  set u₀ := largeDaPorous0 M C₁₀ C₂₀
  set u₁ := largeDaPorous1 M F b C₁₀ C₂₀ C₁₁ C₂₁
  set u₂ := largeDaPorous2 M F a b C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂
  have hc₀ : Continuous u₀ := by unfold u₀ largeDaPorous0; fun_prop
  have hc₁ : Continuous u₁ := by unfold u₁ largeDaPorous1; fun_prop
  have hc₂ : Continuous u₂ := by unfold u₂ largeDaPorous2; fun_prop
  have hcont : Continuous (fun p : ℝ × ℝ ↦ porousOpRem F a b p.1 u₀ u₁ u₂ p.2) := by
    unfold porousOpRem; fun_prop
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun ε hε y hy ↦ ?_⟩
  rw [porousOp_pertSeries_residual_eq hM ε y, abs_mul]
  have hε3_nonneg : 0 ≤ ε ^ 3 := pow_nonneg hε.1 3
  rw [abs_of_nonneg hε3_nonneg]
  have hrem_le : |porousOpRem F a b ε u₀ u₁ u₂ y| ≤ max C₀ 0 :=
    (hC₀ (ε, y) ⟨hε, hy⟩).trans (le_max_left C₀ 0)
  calc
    ε ^ 3 * |porousOpRem F a b ε u₀ u₁ u₂ y|
      ≤ ε ^ 3 * max C₀ 0 := mul_le_mul_of_nonneg_left hrem_le hε3_nonneg
    _ = max C₀ 0 * ε ^ 3 := mul_comm _ _

/-- Exact vanishing of the variable-viscosity fluid PDE residual on `[λ, 1]` for the three-term
perturbation solution when `f ≠ 0` and `0 < 1 + f (1 - λ)`. -/
theorem fluidOp_pertSeries_uniform_zero
    {Q f lam D₁₀ D₂₀ D₁₁ D₂₁ D₁₂ D₂₂ : ℝ}
    (hf : f ≠ 0) (hvisc : 0 < 1 + f * (1 - lam)) (ε : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc lam 1) :
    fluidOp f lam
      (pertSeries (largeDaFluid0 Q f lam D₁₀ D₂₀)
        (largeDaFluid1 f lam D₁₁ D₂₁)
        (largeDaFluid2 f lam D₁₂ D₂₂) ε) y + Q = 0 := by
  have hvisc_y : 0 < 1 + f * (y - lam) := by
    rcases le_or_gt 0 f with hf_pos | hf_neg
    · have : 0 ≤ f * (y - lam) := mul_nonneg hf_pos (sub_nonneg.mpr hy.1); linarith
    · have : f * (1 - lam) ≤ f * (y - lam) :=
        mul_le_mul_of_nonpos_left (sub_le_sub_right hy.2 lam) hf_neg.le
      linarith
  have hy_arg : y - (f * lam - 1) / f ≠ 0 := by
    intro hzero
    have : 1 + f * (y - lam) = 0 := by field_simp [hf] at hzero; linarith
    linarith
  rw [fluidOp_pertSeries Q f lam ε
    ((contDiffAt_largeDaFluid0 hvisc_y).of_le (by decide))
    ((contDiffAt_largeDaFluid1_of_ne hy_arg).of_le (by decide))
    ((contDiffAt_largeDaFluid2_of_ne hy_arg).of_le (by decide))]
  unfold fluidOp
  rw [fluidOp_largeDaFluid0 hf hvisc_y, fluidOp_largeDaFluid1_of_ne hf hy_arg,
    fluidOp_largeDaFluid2_of_ne hf hy_arg]
  ring

/-- Non-vacuity of the standing parameter hypotheses on the benchmark Fig. 2(b) parameters
`λ = 1 / 2, Q = 1, M = 1, β = 1 / 2, K = 1, F = 1, U = 1, f = 1` (with `a = b = 1`). -/
theorem fig2b_hypotheses_satisfied :
    let lam : ℝ := 1 / 2
    let M : ℝ := 1
    let f : ℝ := 1
    f ≠ 0 ∧ M ≠ 0 ∧ 0 < 1 + f * (1 - lam) ∧
      lam + M * Real.log (1 + f * (1 - lam)) / f ≠ 0 := by
  refine ⟨one_ne_zero, one_ne_zero, by norm_num, ?_⟩
  rw [show (1 : ℝ) + 1 * (1 - 1 / 2) = 3 / 2 by norm_num]
  have hlog : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  linarith

/-- Concrete non-vacuity witness on the benchmark Fig. 2(b) parameters
(`λ = 1 / 2, Q = 1, M = 1, β = 1 / 2, K = 1, F = 1, U = 1, f = 1`), exhibiting the unique
twelve perturbation constants, explicit closed-form leading-order constants, exact fluid PDE
satisfaction on `[1 / 2, 1]`, and the uniform `O(ε ^ 3)` porous PDE residual bound on
`[0, 1 / 2]` for `ε ∈ [0, 1]`. -/
theorem fig2b_nonvacuity_witness :
    ∃! c : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ),
      let ((C₁₀, C₂₀, D₁₀, D₂₀), (C₁₁, C₂₁, D₁₁, D₂₁), (C₁₂, C₂₂, D₁₂, D₂₂)) := c
      order0BoundaryConds 1 1 (1 / 2) 1 1 C₁₀ C₂₀ D₁₀ D₂₀ ∧
      order1BoundaryConds 1 (1 / 2) 1 (1 / 2) 1 1 C₁₀ C₂₀ C₁₁ C₂₁ D₁₁ D₂₁ ∧
      order2BoundaryConds 1 (1 / 2) 1 (1 / 2) 1 1 1 C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂ D₁₂ D₂₂ ∧
      C₁₀ = (13 / 8 - Real.log (3 / 2) / 2) / (1 / 2 + Real.log (3 / 2)) ∧
      C₂₀ = 0 ∧ D₁₀ = C₁₀ ∧ D₂₀ = 3 / 8 + C₁₀ / 2 ∧
      (∀ ε : ℝ, ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1,
        fluidOp 1 (1 / 2)
          (pertSeries (largeDaFluid0 1 1 (1 / 2) D₁₀ D₂₀)
            (largeDaFluid1 1 (1 / 2) D₁₁ D₂₁)
            (largeDaFluid2 1 (1 / 2) D₁₂ D₂₂) ε) y + 1 = 0) ∧
      (∃ C ≥ 0, ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
        |porousOp 1 1 1 1 ε
          (pertSeries (largeDaPorous0 1 C₁₀ C₂₀)
            (largeDaPorous1 1 1 1 C₁₀ C₂₀ C₁₁ C₂₁)
            (largeDaPorous2 1 1 1 1 C₁₀ C₂₀ C₁₁ C₂₁ C₁₂ C₂₂) ε) y| ≤
          C * ε ^ 3) := by
  obtain ⟨hf, hM, hvisc, hdet⟩ := fig2b_hypotheses_satisfied
  obtain ⟨c, hc, huniq⟩ :=
    existsUnique_largeDa_constants (Q := 1) (β := 1 / 2) (a := 1) (b := 1) (F := 1) (U := 1)
      hf hM hvisc hdet
  rcases c with ⟨⟨C₁₀, C₂₀, D₁₀, D₂₀⟩, ⟨C₁₁, C₂₁, D₁₁, D₂₁⟩, ⟨C₁₂, C₂₂, D₁₂, D₂₂⟩⟩
  have hord0 := existsUnique_order0_constants (Q := 1) (U := 1) hf hM hdet
  have hC₀_eq : (C₁₀, C₂₀, D₁₀, D₂₀) = order0Constants 1 1 (1 / 2) 1 1 :=
    hord0.unique (y₁ := (C₁₀, C₂₀, D₁₀, D₂₀)) (y₂ := order0Constants 1 1 (1 / 2) 1 1)
      hc.1 (order0Constants_spec hf hM hdet)
  have hL : (1 : ℝ) + 1 * (1 - 1 / 2) = 3 / 2 := by norm_num
  have hc10 : C₁₀ = (13 / 8 - Real.log (3 / 2) / 2) / (1 / 2 + Real.log (3 / 2)) := by
    have h := congrArg Prod.fst hC₀_eq
    dsimp only [order0Constants] at h; rw [hL] at h; rw [h]; ring
  have hc20 : C₂₀ = 0 := congrArg (fun x ↦ x.2.1) hC₀_eq
  have hd10 : D₁₀ = C₁₀ := by
    have h := congrArg (fun x ↦ x.2.2.1) hC₀_eq
    dsimp only [order0Constants] at h; rw [hL] at h; rw [hc10, h]; ring
  have hd20 : D₂₀ = 3 / 8 + C₁₀ / 2 := by
    have h := congrArg (fun x ↦ x.2.2.2) hC₀_eq
    dsimp only [order0Constants] at h; rw [hL] at h; rw [hc10, h]; ring
  refine ⟨((C₁₀, C₂₀, D₁₀, D₂₀), (C₁₁, C₂₁, D₁₁, D₂₁), (C₁₂, C₂₂, D₁₂, D₂₂)),
    ⟨hc.1, hc.2.1, hc.2.2, hc10, hc20, hd10, hd20,
      fun ε y hy ↦ fluidOp_pertSeries_uniform_zero hf hvisc ε hy,
      porousOp_pertSeries_uniform_bound hM⟩, ?_⟩
  rintro x hx
  exact huniq x ⟨hx.1, hx.2.1, hx.2.2.1⟩

attribute [nolint defsWithUnderscore]
  pertSeries porousOp porousOp0 porousOp1 porousOp2 porousOpRem fluidOp largeDaFluid0
  largeDaPorous0 largeDaFluid1 largeDaPorous1 largeDaFluid2 largeDaPorous2 order0Constants
  higherOrderConstants order1Constants order2Constants order0BoundaryConds order1BoundaryConds
  order2BoundaryConds

end Papers.arxiv_2510_08745
