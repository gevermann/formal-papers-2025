module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25980.BohmPotential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Madelung Wavefunction, Schrödinger Equivalence, and Spacetime Variational Calculus

Formalization under standard Lean axioms of the Madelung wavefunction transformation, the
equivalence between the time-dependent Schrödinger equation and the coupled continuity and Quantum
Hamilton–Jacobi system, and the spacetime integration-by-parts and first-variation derivations on
`EuclideanSpace ℝ (Fin d)` (Section 2.2 and Appendix A of `arXiv:2509.25980v1`, continuing
`Papers.arxiv_2509_25980.BohmPotential`):

1. **Madelung Wavefunction and Time-Dependent Schrödinger Equation**:
   Complex Madelung wavefunction `madelungWavefunction`, Born rule identity
   `madelungWavefunction_mul_conj`, complex Laplacian `complexEucLaplacian`, exact second-order
   Madelung expansion `complexEucLaplacian_madelungWavefunction`, time-derivative formula
   `hasDerivAt_madelungWavefunction`, and the equivalence theorems
   `schrodinger_eq_iff_continuity_and_quantumHJ` and
   `schrodinger_eq_iff_continuity_and_quantumHJ_time` between the time-dependent Schrödinger
   equation and the coupled continuity / quantum Hamilton–Jacobi system.
2. **Spacetime Integral Integration by Parts, First Variation, and Constant-Diffusivity Bridge**:
   Spatial divergence vanishing `integral_eucDiv_eq_zero_of_hasCompactSupport`, spatial
   Guerra–Morato equivalence `integral_qsbForwardIntegrand_eq_reduced`, spacetime
   Lagrange-multiplier IBP `intervalIntegral_integral_qsbLagrangeMultiplier_eq`, integrated first
   variation `hasDerivAt_spacetimeStationaryAction_perturbation` and variational deduction
   `quantumHJ_of_spacetimeStationary`, and constant-diffusivity bridge lemmas
   `qsbForwardIntegrand_const_beta` and `satisfiesQuantumHJ_const_beta`.

## Main declarations

* `Papers.arxiv_2509_25980.madelungWavefunction`,
  `Papers.arxiv_2509_25980.madelungWavefunction_ne_zero`,
  `Papers.arxiv_2509_25980.madelungWavefunction_mul_conj`,
  `Papers.arxiv_2509_25980.norm_sq_madelungWavefunction`,
  `Papers.arxiv_2509_25980.complexEucLaplacian`,
  `Papers.arxiv_2509_25980.eucLaplacian_mul`,
  `Papers.arxiv_2509_25980.complexEucLaplacian_madelungWavefunction`,
  `Papers.arxiv_2509_25980.madelung_time_deriv_factor`,
  `Papers.arxiv_2509_25980.hasDerivAt_madelungWavefunction`,
  `Papers.arxiv_2509_25980.schrodinger_eq_iff_continuity_and_quantumHJ`,
  `Papers.arxiv_2509_25980.schrodinger_eq_iff_continuity_and_quantumHJ_time`.
* `Papers.arxiv_2509_25980.integral_eucDiv_eq_zero_of_hasCompactSupport`,
  `Papers.arxiv_2509_25980.integral_qsbForwardIntegrand_eq_reduced`,
  `Papers.arxiv_2509_25980.intervalIntegral_integral_qsbLagrangeMultiplier_eq`,
  `Papers.arxiv_2509_25980.hasDerivAt_spacetimeStationaryAction_perturbation`,
  `Papers.arxiv_2509_25980.quantumHJ_of_spacetimeStationary`,
  `Papers.arxiv_2509_25980.qsbForwardIntegrand_const_beta`,
  `Papers.arxiv_2509_25980.satisfiesQuantumHJ_const_beta`.

## Source correspondence

`main_text_arxiv.tex`:
* Section 2.1, Definition 1:
  `integral_qsbForwardIntegrand_eq_reduced`, `qsbForwardIntegrand_const_beta`.
* Section 2.2 & Appendix A, Proposition 2 / Proposition 5:
  `integral_eucDiv_eq_zero_of_hasCompactSupport`,
  `intervalIntegral_integral_qsbLagrangeMultiplier_eq`,
  `hasDerivAt_spacetimeStationaryAction_perturbation`, `quantumHJ_of_spacetimeStationary`,
  `satisfiesQuantumHJ_const_beta`.
* Section 2.2 & Appendix A, Proposition 3 / Proposition 6: `madelungWavefunction`,
  `madelungWavefunction_mul_conj`, `complexEucLaplacian`,
  `complexEucLaplacian_madelungWavefunction`, `hasDerivAt_madelungWavefunction`,
  `schrodinger_eq_iff_continuity_and_quantumHJ`,
  `schrodinger_eq_iff_continuity_and_quantumHJ_time`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_25980

variable {d : ℕ}

private lemma contDiff_log_of_pos {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hp_pos : ∀ y, 0 < p y) :
    ContDiff ℝ 2 (fun y ↦ Real.log (p y)) := by
  rw [contDiff_iff_contDiffAt]
  exact fun y ↦ (Real.contDiffAt_log.mpr (hp_pos y).ne').comp y hp.contDiffAt

private lemma sqrt_eq_exp_half_log {u : ℝ} (hu : 0 < u) :
    √u = Real.exp ((1 / 2) * Real.log u) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu, mul_comm]

private lemma eucGrad_const_mul {c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    eucGrad (fun y ↦ c * f y) x = c • eucGrad f x := by
  simp [eucGrad_comp_scalar (φ := fun z ↦ c * z)
    ((hasDerivAt_id (f x)).const_mul c).differentiableAt hf]

/-! ### 1. Madelung Wavefunction and Time-Dependent Schrödinger Equation -/

/-- Complex Madelung wavefunction
$\psi(x) = \sqrt{p(x)} \exp\left(\frac{i}{2\beta} S(x)\right)$. -/
def madelungWavefunction (β : ℝ) (p S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (√(p x) : ℂ) * Complex.exp ((Complex.I / (2 * (β : ℂ))) * (S x : ℂ))

/-- Definitional unfolding of `madelungWavefunction`. -/
theorem madelungWavefunction_def (β : ℝ) (p S : EuclideanSpace ℝ (Fin d) → ℝ) :
    madelungWavefunction β p S =
      fun x ↦ (√(p x) : ℂ) * Complex.exp ((Complex.I / (2 * (β : ℂ))) * (S x : ℂ)) := by rfl

/-- Pointwise evaluation of `madelungWavefunction`. -/
@[simp, grind =]
theorem madelungWavefunction_apply (β : ℝ) (p S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    madelungWavefunction β p S x =
      (√(p x) : ℂ) * Complex.exp ((Complex.I / (2 * (β : ℂ))) * (S x : ℂ)) := by rfl

private lemma madelung_phase_eq_ofReal_mul_I (β : ℝ) (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Complex.I / (2 * (β : ℂ))) * (S x : ℂ) = (((S x / (2 * β) : ℝ) : ℂ) * Complex.I) := by
  push_cast; ring

/-- The Madelung wavefunction is nonvanishing wherever $p(x) > 0$. -/
theorem madelungWavefunction_ne_zero (β : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (S : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p x) :
    madelungWavefunction β p S x ≠ 0 := by
  rw [madelungWavefunction_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_pos).ne')
    (Complex.exp_ne_zero _)

/-- Born rule identity $\psi(x) \overline{\psi(x)} = p(x)$ for $p(x) \ge 0$. -/
theorem madelungWavefunction_mul_conj (β : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (S : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hp_nonneg : 0 ≤ p x) :
    madelungWavefunction β p S x * starRingEnd ℂ (madelungWavefunction β p S x) = (p x : ℂ) := by
  rw [madelungWavefunction_apply, madelung_phase_eq_ofReal_mul_I, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hexp :
      Complex.exp (((S x / (2 * β) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((S x / (2 * β) : ℝ) : ℂ) * -Complex.I) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  calc
    (√(p x) : ℂ) * Complex.exp (((S x / (2 * β) : ℝ) : ℂ) * Complex.I) *
        ((√(p x) : ℂ) * Complex.exp (((S x / (2 * β) : ℝ) : ℂ) * -Complex.I))
      = ((√(p x) : ℂ) * (√(p x) : ℂ)) *
          (Complex.exp (((S x / (2 * β) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((S x / (2 * β) : ℝ) : ℂ) * -Complex.I)) := by ring
    _ = (p x : ℂ) := by rw [hexp, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_nonneg]

/-- Squared norm identity $\|\psi(x)\|^2 = p(x)$ for $p(x) \ge 0$. -/
theorem norm_sq_madelungWavefunction (β : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (S : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hp_nonneg : 0 ≤ p x) :
    ‖madelungWavefunction β p S x‖ ^ 2 = p x := by
  rw [madelungWavefunction_apply, madelung_phase_eq_ofReal_mul_I, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hp_nonneg]

/-- Euclidean Laplacian of a complex-valued function $\psi : \mathbb{R}^d \to \mathbb{C}$,
defined via its real and imaginary parts $\Delta \psi = \Delta(\mathrm{Re}\,\psi) +
i\,\Delta(\mathrm{Im}\,\psi)$. -/
def complexEucLaplacian (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((eucLaplacian (fun y ↦ (ψ y).re) x : ℝ) : ℂ) +
    Complex.I * ((eucLaplacian (fun y ↦ (ψ y).im) x : ℝ) : ℂ)

/-- Definitional unfolding of `complexEucLaplacian`. -/
theorem complexEucLaplacian_def (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    complexEucLaplacian ψ =
      fun x ↦ ((eucLaplacian (fun y ↦ (ψ y).re) x : ℝ) : ℂ) +
        Complex.I * ((eucLaplacian (fun y ↦ (ψ y).im) x : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `complexEucLaplacian`. -/
@[simp, grind =]
theorem complexEucLaplacian_apply (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexEucLaplacian ψ x =
      ((eucLaplacian (fun y ↦ (ψ y).re) x : ℝ) : ℂ) +
        Complex.I * ((eucLaplacian (fun y ↦ (ψ y).im) x : ℝ) : ℂ) := by rfl

/-- Product rule for the Euclidean Laplacian of two $C^2$ real-valued functions:
$\Delta(u v) = (\Delta u) v + 2 \langle \nabla u, \nabla v \rangle + u (\Delta v)$. -/
theorem eucLaplacian_mul {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ u y * v y) x =
      eucLaplacian u x * v x + 2 * ⟪eucGrad u x, eucGrad v x⟫ + u x * eucLaplacian v x := by
  have hu_diff : ∀ y, DifferentiableAt ℝ u y := fun y ↦
    (hu.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hv_diff : ∀ y, DifferentiableAt ℝ v y := fun y ↦
    (hv.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hhess : ∀ i : Fin d, eucHessian i i (fun y ↦ u y * v y) x =
      eucHessian i i u x * v x + 2 * (eucPartial i u x * eucPartial i v x) +
        u x * eucHessian i i v x := fun i ↦ by
    have h1 : eucPartial i (fun y ↦ u y * v y) =
        fun y ↦ eucPartial i u y * v y + u y * eucPartial i v y :=
      funext fun y ↦ eucPartial_mul i (hu_diff y) (hv_diff y)
    have hdu_i : DifferentiableAt ℝ (eucPartial i u) x :=
      ((contDiff_one_eucPartial hu i).contDiffAt (x := x)).differentiableAt one_ne_zero
    have hdv_i : DifferentiableAt ℝ (eucPartial i v) x :=
      ((contDiff_one_eucPartial hv i).contDiffAt (x := x)).differentiableAt one_ne_zero
    rw [eucHessian_apply, h1,
      eucPartial_add i (hdu_i.fun_mul (hv_diff x)) ((hu_diff x).fun_mul hdv_i),
      eucPartial_mul i hdu_i (hv_diff x), eucPartial_mul i (hu_diff x) hdv_i]
    simp only [eucHessian_apply]; ring
  rw [eucLaplacian_apply, eucLaplacian_apply, eucLaplacian_apply, inner_eucGrad_eq_sum]
  simp_rw [hhess, eucGrad_coord]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]

private lemma eucLaplacian_const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ c * f y) x = c * eucLaplacian f x := by
  have h1 : deriv (fun z : ℝ ↦ c * z) = fun _ ↦ c := by ext z; simp
  have h2 : deriv (deriv (fun z : ℝ ↦ c * z)) (f x) = 0 := by rw [h1]; simp
  rw [eucLaplacian_comp_scalar (φ := fun z ↦ c * z) hf
      (Eventually.of_forall fun _ ↦ ((hasDerivAt_id _).const_mul c).differentiableAt)
      (by rw [h1]; exact differentiableAt_const c),
    h2, h1]
  ring

/-- Exact Madelung real and imaginary decomposition of the complex Laplacian $\Delta \psi$ of the
Madelung wavefunction $\psi = \sqrt{p} e^{\frac{i}{2\beta} S}$. -/
theorem complexEucLaplacian_madelungWavefunction {β : ℝ} {p S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hS : ContDiff ℝ 2 S) (hp_pos : ∀ y, 0 < p y)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexEucLaplacian (madelungWavefunction β p S) x =
      (((1 / 2) * eucLaplacian (fun y ↦ Real.log (p y)) x + (1 / 4) * ‖logGrad p x‖ ^ 2 -
          (1 / (4 * β ^ 2)) * ‖eucGrad S x‖ ^ 2 : ℝ) +
        Complex.I *
          (((1 / (2 * β)) * (eucLaplacian S x + ⟪logGrad p x, eucGrad S x⟫) : ℝ))) *
      madelungWavefunction β p S x := by
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ √(p y)
  set θ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / (2 * β)) * S y
  have hlog : ContDiff ℝ 2 (fun y ↦ Real.log (p y)) := contDiff_log_of_pos hp hp_pos
  have hu_cd : ContDiff ℝ 2 u := by
    have heq : u = fun y ↦ Real.exp ((1 / 2) * Real.log (p y)) :=
      funext fun y ↦ sqrt_eq_exp_half_log (hp_pos y)
    rw [heq]; exact Real.contDiff_exp.comp (contDiff_const.mul hlog)
  have hθ_cd : ContDiff ℝ 2 θ := contDiff_const.mul hS
  have hθ_diff : DifferentiableAt ℝ θ x :=
    (hθ_cd.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hS_diff : DifferentiableAt ℝ S x := (hS.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hψ_rect : ∀ y, madelungWavefunction β p S y =
      (u y : ℂ) * ((Real.cos (θ y) : ℂ) + (Real.sin (θ y) : ℂ) * Complex.I) := fun y ↦ by
    have hphase : (Complex.I / (2 * (β : ℂ))) * (S y : ℂ) = ((θ y : ℝ) : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [madelungWavefunction_apply, hphase, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hre_eq : (fun y ↦ (madelungWavefunction β p S y).re) = fun y ↦ u y * Real.cos (θ y) := by
    ext y
    rw [hψ_rect y]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him_eq : (fun y ↦ (madelungWavefunction β p S y).im) = fun y ↦ u y * Real.sin (θ y) := by
    ext y
    rw [hψ_rect y]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hcos_cd : ContDiff ℝ 2 (fun y ↦ Real.cos (θ y)) := Real.contDiff_cos.comp hθ_cd
  have hsin_cd : ContDiff ℝ 2 (fun y ↦ Real.sin (θ y)) := Real.contDiff_sin.comp hθ_cd
  have hgrad_cos : eucGrad (fun y ↦ Real.cos (θ y)) x = (-Real.sin (θ x)) • eucGrad θ x := by
    rw [eucGrad_comp_scalar Real.differentiableAt_cos hθ_diff, Real.deriv_cos]
  have hgrad_sin : eucGrad (fun y ↦ Real.sin (θ y)) x = Real.cos (θ x) • eucGrad θ x := by
    rw [eucGrad_comp_scalar Real.differentiableAt_sin hθ_diff, Real.deriv_sin]
  have hderiv_cos_fn : deriv Real.cos = fun z ↦ -Real.sin z := funext fun _ ↦ Real.deriv_cos
  have hderiv2_cos : deriv (deriv Real.cos) (θ x) = -Real.cos (θ x) := by
    rw [hderiv_cos_fn]; exact (Real.hasDerivAt_sin (θ x)).neg.deriv
  have hderiv2_sin : deriv (deriv Real.sin) (θ x) = -Real.sin (θ x) := by
    rw [Real.deriv_sin, Real.deriv_cos]
  have hlap_cos : eucLaplacian (fun y ↦ Real.cos (θ y)) x =
      -Real.cos (θ x) * ‖eucGrad θ x‖ ^ 2 - Real.sin (θ x) * eucLaplacian θ x := by
    rw [eucLaplacian_comp_scalar hθ_cd (Eventually.of_forall fun _ ↦ Real.differentiableAt_cos)
      (by rw [hderiv_cos_fn]; exact Real.differentiableAt_sin.neg), hderiv2_cos, Real.deriv_cos]
    ring
  have hlap_sin : eucLaplacian (fun y ↦ Real.sin (θ y)) x =
      -Real.sin (θ x) * ‖eucGrad θ x‖ ^ 2 + Real.cos (θ x) * eucLaplacian θ x := by
    rw [eucLaplacian_comp_scalar hθ_cd (Eventually.of_forall fun _ ↦ Real.differentiableAt_sin)
      (by rw [Real.deriv_sin]; exact Real.differentiableAt_cos), hderiv2_sin, Real.deriv_sin]
  have hgrad_u : eucGrad u x = ((1 / 2) * u x) • logGrad p x := eucGrad_sqrt hp hp_pos x
  have hlap_u : eucLaplacian u x =
      u x * ((1 / 4) * ‖logGrad p x‖ ^ 2 +
        (1 / 2) * eucLaplacian (fun y ↦ Real.log (p y)) x) := eucLaplacian_sqrt hp hp_pos x
  have hgrad_θ : eucGrad θ x = (1 / (2 * β)) • eucGrad S x := eucGrad_const_mul hS_diff
  have hlap_θ : eucLaplacian θ x = (1 / (2 * β)) * eucLaplacian S x :=
    eucLaplacian_const_mul (1 / (2 * β)) hS x
  have hnorm_θ : ‖eucGrad θ x‖ ^ 2 = (1 / (4 * β ^ 2)) * ‖eucGrad S x‖ ^ 2 := by
    rw [hgrad_θ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hinner_uθ : ⟪eucGrad u x, eucGrad θ x⟫ =
      (1 / (4 * β)) * u x * ⟪logGrad p x, eucGrad S x⟫ := by
    rw [hgrad_u, hgrad_θ, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  rw [complexEucLaplacian_apply, hre_eq, him_eq, eucLaplacian_mul hu_cd hcos_cd x,
    eucLaplacian_mul hu_cd hsin_cd x, hgrad_cos, hgrad_sin, inner_smul_right, inner_smul_right,
    hlap_cos, hlap_sin, hlap_u, hnorm_θ, hinner_uθ, hlap_θ, hψ_rect x]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination
    (-(u x : ℂ) * (Real.sin (θ x) : ℂ) * ((1 : ℂ) / (2 * (β : ℂ))) *
      ((eucLaplacian S x : ℂ) + (⟪logGrad p x, eucGrad S x⟫ : ℂ))) * hI2

/-- Time-derivative prefactor identity for the Madelung wavefunction:
$i \left(\frac{\partial_t p}{2p} + \frac{i}{2\beta} \partial_t S\right) \psi =
\left(-\frac{\partial_t S}{2\beta} + i \frac{\partial_t p}{2p}\right) \psi$. -/
theorem madelung_time_deriv_factor (β : ℝ) (p S dtp dtS : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Complex.I * (((dtp x / (2 * p x) : ℝ) : ℂ) +
        (Complex.I / (2 * (β : ℂ))) * (dtS x : ℂ)) *
      madelungWavefunction β p S x =
    (((-(dtS x / (2 * β)) : ℝ) : ℂ) + Complex.I * ((dtp x / (2 * p x) : ℝ) : ℂ)) *
      madelungWavefunction β p S x := by
  push_cast
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination ((dtS x : ℂ) / (2 * (β : ℂ)) * madelungWavefunction β p S x) * hI2

/-- Equivalence between the time-dependent Schrödinger equation
$i \partial_t \psi = -\beta \Delta \psi$ for the Madelung wavefunction
$\psi = \sqrt{p} e^{\frac{i}{2\beta} S}$ and the coupled system consisting of the continuity
equation $\partial_t p + \nabla \cdot (p \nabla S) = 0$ and the Quantum Hamilton–Jacobi Equation
$\partial_t S + \frac{1}{2} \|\nabla S\|^2 = -Q$. -/
theorem schrodinger_eq_iff_continuity_and_quantumHJ {β : ℝ}
    {p S : EuclideanSpace ℝ (Fin d) → ℝ} (dtp dtS : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : ContDiff ℝ 2 p) (hS : ContDiff ℝ 2 S) (hp_pos : ∀ y, 0 < p y) (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Complex.I * (((dtp x / (2 * p x) : ℝ) : ℂ) +
        (Complex.I / (2 * (β : ℂ))) * (dtS x : ℂ)) *
      madelungWavefunction β p S x =
      -(β : ℂ) * complexEucLaplacian (madelungWavefunction β p S) x ↔
      dtp x + eucDiv (fun y ↦ p y • eucGrad S y) x = 0 ∧
        SatisfiesQuantumHJ β p dtS S x := by
  have hψ_ne : madelungWavefunction β p S x ≠ 0 := madelungWavefunction_ne_zero β S (hp_pos x)
  have hp_ne : p x ≠ 0 := (hp_pos x).ne'
  have hp_diff : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hgradS_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ eucGrad S y i) x := fun i ↦ by
    have heq : (fun y ↦ eucGrad S y i) = eucPartial i S := funext fun y ↦ eucGrad_coord S y i
    rw [heq]
    exact ((contDiff_one_eucPartial hS i).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hdiv : eucDiv (fun y ↦ p y • eucGrad S y) x =
      p x * (eucLaplacian S x + ⟪logGrad p x, eucGrad S x⟫) := by
    rw [eucDiv_smul hp_diff hgradS_diff, ← smul_logGrad_eq_eucGrad (hp_pos x) hp_diff,
      inner_smul_left, RCLike.conj_to_real, ← eucLaplacian_eq_eucDiv_eucGrad]
    ring
  rw [madelung_time_deriv_factor, complexEucLaplacian_madelungWavefunction hp hS hp_pos x,
    ← mul_assoc (-(β : ℂ)), mul_left_inj' hψ_ne]
  have hrhs :
      -(β : ℂ) *
        ((((1 / 2) * eucLaplacian (fun y ↦ Real.log (p y)) x + (1 / 4) * ‖logGrad p x‖ ^ 2 -
            (1 / (4 * β ^ 2)) * ‖eucGrad S x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I *
            (((1 / (2 * β)) * (eucLaplacian S x + ⟪logGrad p x, eucGrad S x⟫) : ℝ) : ℂ)) =
      (((-β * ((1 / 2) * eucLaplacian (fun y ↦ Real.log (p y)) x +
            (1 / 4) * ‖logGrad p x‖ ^ 2 -
            (1 / (4 * β ^ 2)) * ‖eucGrad S x‖ ^ 2) : ℝ) : ℂ) +
        Complex.I *
          (((-β * ((1 / (2 * β)) *
            (eucLaplacian S x + ⟪logGrad p x, eucGrad S x⟫)) : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hrhs, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, one_mul, zero_add]
  rw [and_comm, hdiv, satisfiesQuantumHJ_iff, bohmPotential_apply]
  have him_simp : -β * (1 / (2 * β) * (eucLaplacian S x + ⟪logGrad p x, eucGrad S x⟫)) =
      -(1 / 2) * (eucLaplacian S x + ⟪logGrad p x, eucGrad S x⟫) := by field_simp [hβ]
  refine and_congr ?_ ?_
  · rw [him_simp, div_eq_iff (mul_ne_zero two_ne_zero hp_ne)]
    constructor <;> intro h <;> linarith
  · constructor
    · intro hre
      have hneg : dtS x / (2 * β) =
          β * (1 / 2 * eucLaplacian (fun y ↦ Real.log (p y)) x + 1 / 4 * ‖logGrad p x‖ ^ 2 -
            1 / (4 * β ^ 2) * ‖eucGrad S x‖ ^ 2) := by linarith
      have h1 := (div_eq_iff (mul_ne_zero two_ne_zero hβ)).mp hneg
      have h2 : β * (1 / 2 * eucLaplacian (fun y ↦ Real.log (p y)) x + 1 / 4 * ‖logGrad p x‖ ^ 2 -
            1 / (4 * β ^ 2) * ‖eucGrad S x‖ ^ 2) * (2 * β) =
          β ^ 2 * (eucLaplacian (fun y ↦ Real.log (p y)) x + 1 / 2 * ‖logGrad p x‖ ^ 2) -
            1 / 2 * ‖eucGrad S x‖ ^ 2 := by field_simp [hβ]; ring
      rw [h2] at h1; linarith
    · intro hhj
      have h1 : dtS x / (2 * β) =
          (β ^ 2 * (eucLaplacian (fun y ↦ Real.log (p y)) x + 1 / 2 * ‖logGrad p x‖ ^ 2) -
            1 / 2 * ‖eucGrad S x‖ ^ 2) / (2 * β) := by congr 1; linarith
      rw [h1]; field_simp [hβ]; ring

/-- Time derivative of the Madelung wavefunction $\psi(x, t) = \sqrt{p_t(x)}
e^{\frac{i}{2\beta} S(x, t)}$ with respect to $t$:
$\partial_t \psi = \left(\frac{\partial_t p}{2p} + \frac{i}{2\beta} \partial_t S\right) \psi$. -/
theorem hasDerivAt_madelungWavefunction (β : ℝ) {p S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {dtp dtS t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hp_pos : 0 < p t x)
    (hdtp : HasDerivAt (fun s ↦ p s x) dtp t) (hdtS : HasDerivAt (fun s ↦ S s x) dtS t) :
    HasDerivAt (fun s ↦ madelungWavefunction β (p s) (S s) x)
      ((((dtp / (2 * p t x) : ℝ) : ℂ) + (Complex.I / (2 * (β : ℂ))) * (dtS : ℂ)) *
        madelungWavefunction β (p t) (S t) x)
      t := by
  have hsqrt_real : HasDerivAt (fun s ↦ √(p s x)) (dtp / (2 * √(p t x))) t := by
    have h := (Real.hasDerivAt_sqrt hp_pos.ne').comp t hdtp
    rwa [one_div_mul_eq_div] at h
  have hmul :
      HasDerivAt (fun s ↦ madelungWavefunction β (p s) (S s) x)
        (((dtp / (2 * √(p t x)) : ℝ) : ℂ) *
            Complex.exp ((Complex.I / (2 * (β : ℂ))) * (S t x : ℂ)) +
          (√(p t x) : ℂ) *
            (Complex.exp ((Complex.I / (2 * (β : ℂ))) * (S t x : ℂ)) *
              ((Complex.I / (2 * (β : ℂ))) * (dtS : ℂ)))) t := by
    have h := hsqrt_real.ofReal_comp.fun_mul
      ((hdtS.ofReal_comp.const_mul (Complex.I / (2 * (β : ℂ)))).cexp)
    have heq : (fun s ↦ madelungWavefunction β (p s) (S s) x) =
        fun s ↦ (√(p s x) : ℂ) * Complex.exp ((Complex.I / (2 * (β : ℂ))) * (S s x : ℂ)) :=
      funext fun s ↦ madelungWavefunction_apply β (p s) (S s) x
    rwa [heq]
  have hfrac : dtp / (2 * √(p t x)) = dtp / (2 * p t x) * √(p t x) := by
    have hsq : √(p t x) ^ 2 = p t x := Real.sq_sqrt hp_pos.le
    field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hp_pos.ne']; rw [hsq]
  convert hmul using 1
  rw [madelungWavefunction_apply, hfrac, Complex.ofReal_mul]; ring

/-- Equivalence between the time-dependent Schrödinger equation
$i \partial_t \psi = -\beta \Delta \psi$ (with genuine Lean time derivatives) and the coupled
continuity / Quantum Hamilton–Jacobi system. -/
theorem schrodinger_eq_iff_continuity_and_quantumHJ_time {β : ℝ}
    {p S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiff ℝ 2 (p t)) (hS : ContDiff ℝ 2 (S t)) (hp_pos : ∀ y, 0 < p t y) (hβ : β ≠ 0)
    (hdtp : DifferentiableAt ℝ (fun s ↦ p s x) t)
    (hdtS : DifferentiableAt ℝ (fun s ↦ S s x) t) :
    Complex.I * deriv (fun s ↦ madelungWavefunction β (p s) (S s) x) t =
        -(β : ℂ) * complexEucLaplacian (madelungWavefunction β (p t) (S t)) x ↔
      deriv (fun s ↦ p s x) t + eucDiv (fun y ↦ p t y • eucGrad (S t) y) x = 0 ∧
        SatisfiesQuantumHJ β (p t) (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x := by
  have hderiv :=
    (hasDerivAt_madelungWavefunction β (hp_pos x) hdtp.hasDerivAt hdtS.hasDerivAt).deriv
  rw [hderiv, ← mul_assoc]
  exact schrodinger_eq_iff_continuity_and_quantumHJ
    (fun y ↦ deriv (fun s ↦ p s y) t) (fun y ↦ deriv (fun s ↦ S s y) t) hp hS hp_pos hβ x

/-! ### 2. Spacetime Integral Integration by Parts, First Variation, and Diffusivity Bridge -/

private lemma hasCompactSupport_coord {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsupp : HasCompactSupport F) (i : Fin d) : HasCompactSupport fun x ↦ F x i :=
  hsupp.mono fun x hx h0 ↦ hx (by simp [h0])

private lemma integrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ∧ ∫ x, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, hsum, Finset.sum_insert ha]⟩

private lemma eucDiv_eq_sum_fderiv (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    eucDiv F = fun x ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) :=
  funext fun x ↦ by simp only [eucDiv_apply, eucPartial_apply]

private lemma contDiff_coord {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (i : Fin d) : ContDiff ℝ 1 fun x ↦ F x i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using h

private lemma integrable_eucDiv_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) : Integrable (eucDiv F) := by
  rw [eucDiv_eq_sum_fderiv]
  exact (integrable_and_integral_finset_sum Finset.univ fun i _ ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (contDiff_coord hF i) (hasCompactSupport_coord hsupp i) _).1

/-- Divergence theorem on $\mathbb{R}^d$ without boundary: for a compactly supported $C^1$
vector field $F$, $\int_{\mathbb{R}^d} \nabla \cdot F(x)\,\mathrm{d}x = 0$. -/
theorem integral_eucDiv_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) :
    ∫ x, eucDiv F x = 0 := by
  rw [eucDiv_eq_sum_fderiv, (integrable_and_integral_finset_sum Finset.univ fun i _ ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport
      (contDiff_coord hF i) (hasCompactSupport_coord hsupp i) _).2]
  exact Finset.sum_eq_zero fun i _ ↦ TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (contDiff_coord hF i) (hasCompactSupport_coord hsupp i) _

/-- Spatial Guerra–Morato Lagrangian integral equivalence:
$\int_{\mathbb{R}^d} \mathrm{qsbForwardIntegrand}\,\beta\,\mathbf{b}_+\,p\,\mathrm{d}x =
\int_{\mathbb{R}^d} \mathrm{qsbReducedIntegrand}\,\beta\,\mathbf{b}_+\,p\,\mathrm{d}x$
when $p \mathbf{b}_+$ is $C^1$ and compactly supported. -/
theorem integral_qsbForwardIntegrand_eq_reduced (β : ℝ)
    {bPlus : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiff ℝ 1 bPlus) (hp_pos : ∀ x, 0 < p x)
    (hsupp : HasCompactSupport fun y ↦ p y • bPlus y)
    (hint : Integrable (qsbReducedIntegrand β bPlus p)) :
    ∫ x, qsbForwardIntegrand β bPlus p x = ∫ x, qsbReducedIntegrand β bPlus p x := by
  have hdiv_cd : ContDiff ℝ 1 fun y ↦ p y • bPlus y := hp.smul hb
  have hdiv_int : Integrable (fun x ↦ β * eucDiv (fun y ↦ p y • bPlus y) x) :=
    (integrable_eucDiv_of_hasCompactSupport hdiv_cd hsupp).const_mul β
  have heq : qsbForwardIntegrand β bPlus p =
      fun x ↦ qsbReducedIntegrand β bPlus p x + β * eucDiv (fun y ↦ p y • bPlus y) x :=
    funext fun x ↦ qsbForwardIntegrand_eq_qsbReducedIntegrand_add_eucDiv β (hp_pos x)
      ((hp.contDiffAt (x := x)).differentiableAt one_ne_zero)
      ((hb.contDiffAt (x := x)).differentiableAt one_ne_zero)
  rw [heq, integral_add hint hdiv_int, integral_const_mul,
    integral_eucDiv_eq_zero_of_hasCompactSupport hdiv_cd hsupp, mul_zero, add_zero]

/-- Spacetime Lagrange-multiplier integration-by-parts identity over $[0, 1] \times \mathbb{R}^d$
for compactly supported space-time fields vanishing at $t \in \{0, 1\}$. -/
theorem intervalIntegral_integral_qsbLagrangeMultiplier_eq (β : ℝ)
    {p S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {bPlus : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp_pos : ∀ t x, 0 < p t x)
    (hp_x : ∀ t, ContDiff ℝ 1 (p t)) (hS_x : ∀ t, ContDiff ℝ 1 (S t))
    (hb_x : ∀ t, ContDiff ℝ 1 (bPlus t))
    (hv_x : ∀ t, ContDiff ℝ 1 fun y ↦ p t y • driftVelocity β (bPlus t) (p t) y)
    (hdtp : ∀ t x, HasDerivAt (fun s ↦ p s x) (deriv (fun s ↦ p s x) t) t)
    (hdtS : ∀ t x, HasDerivAt (fun s ↦ S s x) (deriv (fun s ↦ S s x) t) t)
    (hb_supp : ∀ t, HasCompactSupport fun y ↦ p t y • bPlus t y)
    (hv_supp : ∀ t, HasCompactSupport fun y ↦ S t y • (p t y • driftVelocity β (bPlus t) (p t) y))
    (hSp_zero : ∀ x, S 1 x * p 1 x = S 0 x * p 0 x)
    (hint_con : Integrable (Function.uncurry fun t x ↦
      qsbConstrainedIntegrand β (bPlus t) (p t) (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume))
    (hint_dt : Integrable (Function.uncurry fun t x ↦ deriv (fun s ↦ S s x * p s x) t)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume))
    (hii_con : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Integrable (fun x ↦
      qsbConstrainedIntegrand β (bPlus t) (p t) (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x))
    (hii_dt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      Integrable (fun x ↦ deriv (fun s ↦ S s x * p s x) t))
    (hii_dt_x : ∀ x, IntervalIntegrable (fun t ↦ deriv (fun s ↦ S s x * p s x) t) volume 0 1) :
    ∫ t in (0 : ℝ)..1, ∫ x, qsbLagrangeMultiplierIntegrand β (bPlus t) (p t)
        (fun y ↦ deriv (fun s ↦ p s y) t) (S t) x =
      ∫ t in (0 : ℝ)..1, ∫ x, qsbConstrainedIntegrand β (bPlus t) (p t)
        (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x := by
  have hcongr_t : Set.EqOn
      (fun t ↦ ∫ x, qsbLagrangeMultiplierIntegrand β (bPlus t) (p t)
        (fun y ↦ deriv (fun s ↦ p s y) t) (S t) x)
      (fun t ↦ (∫ x, qsbConstrainedIntegrand β (bPlus t) (p t)
          (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x) +
        (∫ x, deriv (fun s ↦ S s x * p s x) t))
      (Set.uIcc (0 : ℝ) 1) := fun t ht ↦ by
    have hp_b_cd : ContDiff ℝ 1 fun y ↦ p t y • bPlus t y := (hp_x t).smul (hb_x t)
    have hS_v_cd : ContDiff ℝ 1 fun y ↦ S t y • (p t y • driftVelocity β (bPlus t) (p t) y) :=
      (hS_x t).smul (hv_x t)
    have h1 : Integrable (fun x ↦ β * eucDiv (fun y ↦ p t y • bPlus t y) x) :=
      (integrable_eucDiv_of_hasCompactSupport hp_b_cd (hb_supp t)).const_mul β
    have h2 : Integrable (eucDiv fun y ↦ S t y • (p t y • driftVelocity β (bPlus t) (p t) y)) :=
      integrable_eucDiv_of_hasCompactSupport hS_v_cd (hv_supp t)
    have hpt : ∀ x, qsbLagrangeMultiplierIntegrand β (bPlus t) (p t)
          (fun y ↦ deriv (fun s ↦ p s y) t) (S t) x =
        qsbConstrainedIntegrand β (bPlus t) (p t)
          (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x +
          deriv (fun s ↦ S s x * p s x) t +
          β * eucDiv (fun y ↦ p t y • bPlus t y) x +
          eucDiv (fun y ↦ S t y • (p t y • driftVelocity β (bPlus t) (p t) y)) x := fun x ↦ by
      have hv_diff : ∀ i : Fin d, DifferentiableAt ℝ
          (fun y ↦ (p t y • driftVelocity β (bPlus t) (p t) y) i) x := fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hv_x t)).differentiable one_ne_zero x
      simpa only [qsbLagrangeMultiplierIntegrand_apply, qsbConstrainedIntegrand_apply] using
        (qsbLagrangeMultiplier_eq_constrained_add_deriv_add_eucDiv β (hp_pos t x)
          ((hp_x t).differentiable one_ne_zero x) ((hS_x t).differentiable one_ne_zero x)
          ((hb_x t).differentiable one_ne_zero x) hv_diff (hdtp t x) (hdtS t x)).2
    have ha1 : Integrable (fun x ↦ qsbConstrainedIntegrand β (bPlus t) (p t)
        (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x + deriv (fun s ↦ S s x * p s x) t) :=
      (hii_con t ht).add (hii_dt t ht)
    have ha2 : Integrable (fun x ↦ (qsbConstrainedIntegrand β (bPlus t) (p t)
        (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x + deriv (fun s ↦ S s x * p s x) t) +
        β * eucDiv (fun y ↦ p t y • bPlus t y) x) := ha1.add h1
    simp_rw [hpt]
    rw [integral_add ha2 h2, integral_add ha1 h1, integral_add (hii_con t ht) (hii_dt t ht),
      integral_const_mul,
      integral_eucDiv_eq_zero_of_hasCompactSupport hp_b_cd (hb_supp t),
      integral_eucDiv_eq_zero_of_hasCompactSupport hS_v_cd (hv_supp t)]
    ring
  have h_ii_con : IntervalIntegrable (fun t ↦ ∫ x,
      qsbConstrainedIntegrand β (bPlus t) (p t) (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x)
      volume 0 1 := by
    refine ⟨?_, ?_⟩
    · have h := hint_con.integral_prod_left
      rw [Set.uIoc_of_le zero_le_one] at h
      exact h
    · rw [Set.Ioc_eq_empty (by norm_num)]
      exact integrableOn_empty
  have h_ii_dt : IntervalIntegrable (fun t ↦ ∫ x, deriv (fun s ↦ S s x * p s x) t)
      volume 0 1 := by
    refine ⟨?_, ?_⟩
    · have h := hint_dt.integral_prod_left
      rw [Set.uIoc_of_le zero_le_one] at h
      exact h
    · rw [Set.Ioc_eq_empty (by norm_num)]
      exact integrableOn_empty
  rw [intervalIntegral.integral_congr hcongr_t, intervalIntegral.integral_add h_ii_con h_ii_dt,
    intervalIntegral_integral_swap hint_dt]
  have hftc : ∀ x, ∫ t in (0 : ℝ)..1, deriv (fun s ↦ S s x * p s x) t = 0 := fun x ↦ by
    have hderiv_mul : ∀ t, HasDerivAt (fun s ↦ S s x * p s x)
        (deriv (fun s ↦ S s x * p s x) t) t := fun t ↦ by
      have h := (hdtS t x).mul (hdtp t x)
      rw [← h.deriv] at h
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv_mul t) (hii_dt_x x), hSp_zero x, sub_self]
  simp [hftc]

/-- Integrated Euler–Lagrange first variation at $\varepsilon = 0$ over $[0, 1] \times \mathbb{R}^d$
under a smooth compactly supported spatial density perturbation $p_t + \varepsilon \eta_t$. -/
theorem hasDerivAt_spacetimeStationaryAction_perturbation (β : ℝ)
    {p η dtS S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ t, ContDiff ℝ 2 (p t)) (hη : ∀ t, ContDiff ℝ 1 (η t))
    (hp_pos : ∀ t x, 0 < p t x)
    (hη_supp : ∀ t, HasCompactSupport fun y ↦ η t y • logGrad (p t) y)
    {r : ℝ} (hr : 0 < r)
    (h_int : ∀ ε ∈ Metric.ball (0 : ℝ) r, Integrable (Function.uncurry fun t x ↦
      qsbConstrainedIntegrand β (optimalForwardDrift β (fun y ↦ p t y + ε * η t y) (S t))
        (fun y ↦ p t y + ε * η t y) (dtS t) (S t) x)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume))
    {bound : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound_int : Integrable bound ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume))
    (hlip : ∀ᵐ q ∂((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume),
      LipschitzOnWith (Real.nnabs (bound q))
        (fun ε : ℝ ↦ qsbConstrainedIntegrand β
          (optimalForwardDrift β (fun y ↦ p q.1 y + ε * η q.1 y) (S q.1))
          (fun y ↦ p q.1 y + ε * η q.1 y) (dtS q.1) (S q.1) q.2)
        (Metric.ball (0 : ℝ) r))
    (hvar_int : ∀ t ∈ Set.uIoc (0 : ℝ) 1, Integrable (fun x ↦
      (-bohmPotential β (p t) x - dtS t x - (1 / 2) * ‖eucGrad (S t) x‖ ^ 2) * η t x)) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1, ∫ x,
        qsbConstrainedIntegrand β (optimalForwardDrift β (fun y ↦ p t y + ε * η t y) (S t))
          (fun y ↦ p t y + ε * η t y) (dtS t) (S t) x)
      (∫ t in (0 : ℝ)..1, ∫ x,
        (-bohmPotential β (p t) x - dtS t x - (1 / 2) * ‖eucGrad (S t) x‖ ^ 2) * η t x)
      0 := by
  let ν := (volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let F : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun ε q ↦
    qsbConstrainedIntegrand β (optimalForwardDrift β (fun y ↦ p q.1 y + ε * η q.1 y) (S q.1))
      (fun y ↦ p q.1 y + ε * η q.1 y) (dtS q.1) (S q.1) q.2
  let F' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (-bohmPotential β (p q.1) q.2 - dtS q.1 q.2 - (1 / 2) * ‖eucGrad (S q.1) q.2‖ ^ 2) *
      η q.1 q.2 - β ^ 2 * eucDiv (fun y ↦ η q.1 y • logGrad (p q.1) y) q.2
  have hdiff : ∀ᵐ q ∂ν, HasDerivAt (F · q) (F' q) 0 := ae_of_all ν fun q ↦
    hasDerivAt_qsbStationaryIntegrand_perturbation β (dtS q.1) (S q.1)
      (hp q.1) (hη q.1) (hp_pos q.1) q.2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  have hmeas_F' : AEStronglyMeasurable F' ν := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ) • (F (1 / ((n + N + 1 : ℕ) : ℝ)) - F 0))
      (fun n ↦ ?_) (ae_of_all ν fun q ↦ ?_)
    · have hball : (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left (N + 1) n) 0)) hN
      exact ((h_int _ hball).1.sub (h_int 0 (Metric.mem_ball_self hr)).1).const_smul _
    · have ht := (hasDerivAt_qsbStationaryIntegrand_perturbation β (dtS q.1) (S q.1)
        (hp q.1) (hη q.1) (hp_pos q.1) q.2).tendsto_slope_zero_right
      have hcomp : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ))
          Filter.atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)
      exact (ht.comp hcomp).congr fun n ↦ by
        dsimp only [Function.comp_def]
        rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul, one_div, inv_inv, zero_add]
  obtain ⟨hF'_int, hderiv_prod⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds 0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun ε hε ↦ (h_int ε hε).1)
    (h_int 0 (Metric.mem_ball_self hr)) hmeas_F' hlip hbound_int hdiff
  have hprod_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∫ q, F ε q ∂ν) = ∫ t in (0 : ℝ)..1, ∫ x,
        qsbConstrainedIntegrand β (optimalForwardDrift β (fun y ↦ p t y + ε * η t y) (S t))
          (fun y ↦ p t y + ε * η t y) (dtS t) (S t) x := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with ε hε
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_integral (h_int ε hε),
      Set.uIoc_of_le zero_le_one]
  have hderiv_iter := hderiv_prod.congr_of_eventuallyEq (hprod_eq.mono fun _ h ↦ h.symm)
  have hF'_eq : (∫ q, F' q ∂ν) = ∫ t in (0 : ℝ)..1, ∫ x,
      (-bohmPotential β (p t) x - dtS t x - (1 / 2) * ‖eucGrad (S t) x‖ ^ 2) * η t x := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← integral_integral (f := fun t x ↦ F' (t, x)) hF'_int, Set.uIoc_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht' : t ∈ Set.uIoc (0 : ℝ) 1 := by rwa [Set.uIoc_of_le zero_le_one]
    have hlogGrad_cd : ContDiff ℝ 1 (logGrad (p t)) := by
      rw [logGrad_def]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        ((contDiff_log_of_pos (hp t) (hp_pos t)).fderiv_right (m := 1) (by norm_num))
    have hη_logGrad_cd : ContDiff ℝ 1 fun y ↦ η t y • logGrad (p t) y :=
      (hη t).smul hlogGrad_cd
    have hdiv_int : Integrable (fun x ↦ β ^ 2 * eucDiv (fun y ↦ η t y • logGrad (p t) y) x) :=
      (integrable_eucDiv_of_hasCompactSupport hη_logGrad_cd (hη_supp t)).const_mul (β ^ 2)
    change ∫ x, ((-bohmPotential β (p t) x - dtS t x - (1 / 2) * ‖eucGrad (S t) x‖ ^ 2) *
        η t x - β ^ 2 * eucDiv (fun y ↦ η t y • logGrad (p t) y) x) = _
    rw [integral_sub (hvar_int t ht') hdiv_int, integral_const_mul,
      integral_eucDiv_eq_zero_of_hasCompactSupport hη_logGrad_cd (hη_supp t),
      mul_zero, sub_zero]
  rwa [hF'_eq] at hderiv_iter

/-- Fundamental lemma of calculus of variations on $(0, 1) \times \mathbb{R}^d$: if the integrated
first-variation pairing against every smooth compactly supported space-time variation $\eta$
vanishes, and the Euler–Lagrange residual is continuous on $(0, 1) \times \mathbb{R}^d$, then
`SatisfiesQuantumHJ` holds pointwise on $(0, 1) \times \mathbb{R}^d$. -/
theorem quantumHJ_of_spacetimeStationary (β : ℝ)
    {p dtS S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hres_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      -bohmPotential β (p q.1) q.2 - dtS q.1 q.2 - (1 / 2) * ‖eucGrad (S q.1) q.2‖ ^ 2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ))
    (hstat : ∀ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry η) →
      HasCompactSupport (Function.uncurry η) →
      tsupport (Function.uncurry η) ⊆
        Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) →
      ∫ t in (0 : ℝ)..1, ∫ x,
        (-bohmPotential β (p t) x - dtS t x - (1 / 2) * ‖eucGrad (S t) x‖ ^ 2) * η t x = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesQuantumHJ β (p t) (dtS t) (S t) x := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ
  let R : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    -bohmPotential β (p q.1) q.2 - dtS q.1 q.2 - (1 / 2) * ‖eucGrad (S q.1) q.2‖ ^ 2
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  by_contra hnot
  rw [satisfiesQuantumHJ_iff] at hnot
  set c : ℝ := R (t, x)
  have hc_ne : c ≠ 0 := fun h0 ↦ hnot (by simp only [c, R] at h0; linarith)
  have hs_nhds : U ∩ {q | 0 < c * R q} ∈ 𝓝 (t, x) :=
    Filter.inter_mem (hU_open.mem_nhds ⟨ht, trivial⟩)
      ((continuousAt_const.mul ((hres_cont (t, x) ⟨ht, trivial⟩).continuousAt
        (hU_open.mem_nhds ⟨ht, trivial⟩))).preimage_mem_nhds
        (Ioi_mem_nhds (mul_self_pos.mpr hc_ne)))
  obtain ⟨g, hg_sub, hg_supp, hg_cd, hg_range, hg_one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hs_nhds
  let η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ c * g (s, y)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry η) := contDiff_const.mul hg_cd
  have hη_supp : HasCompactSupport (Function.uncurry η) := hg_supp.mul_left
  have hη_sub : tsupport (Function.uncurry η) ⊆ U :=
    (tsupport_mul_subset_right (f := fun _ ↦ c) (g := g)).trans
      (hg_sub.trans Set.inter_subset_left)
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ g q * (c * R q)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro q₀
    by_cases hq₀ : q₀ ∈ U
    · exact hg_cd.continuous.continuousAt.mul
        (continuousAt_const.mul ((hres_cont q₀ hq₀).continuousAt (hU_open.mem_nhds hq₀)))
    · have hnot_g : q₀ ∉ tsupport g := fun h ↦ hq₀ (hg_sub.trans Set.inter_subset_left h)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot_g] with q hq
      simp [f, hq]
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hg_supp.mul_right
  have hf_nonneg : 0 ≤ f := fun q ↦ by
    by_cases hq : q ∈ tsupport g
    · exact mul_nonneg (hg_range (Set.mem_range_self q)).1 (hg_sub hq).2.le
    · simp [f, image_eq_zero_of_notMem_tsupport hq]
  have hf_pos : 0 < ∫ q, f q :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int hf_nonneg
      (x := (t, x)) (by dsimp [f]; rw [hg_one, one_mul]; exact mul_self_ne_zero.mpr hc_ne)
  have hf_eq : (∫ q, f q) = ∫ s in (0 : ℝ)..1, ∫ y, R (s, y) * η s y := by
    have hset : (∫ q, f q) = ∫ q in Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ, f q := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_).symm
      have hnot_g : q ∉ tsupport g := fun h ↦
        hq ⟨Set.Ioo_subset_Ioc_self (hg_sub.trans Set.inter_subset_left h).1, trivial⟩
      simp [f, image_eq_zero_of_notMem_tsupport hnot_g]
    have hf_int_prod : IntegrableOn f (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hf_int.integrableOn
    rw [hset, Measure.volume_eq_prod, setIntegral_prod f hf_int_prod,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [setIntegral_univ]
    exact integral_congr_ae (ae_of_all volume fun y ↦ by dsimp [f, η]; ring)
  linarith [hf_pos, hf_eq.trans (hstat η hη_cd hη_supp hη_sub)]

/-- Constant-diffusivity bridge for the Guerra–Morato forward integrand: when
$\beta(t) \equiv \beta$, the time-dependent integrand reduces to `qsbForwardIntegrand β`. -/
theorem qsbForwardIntegrand_const_beta (β : ℝ)
    (bPlus : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((1 / 2) * ‖bPlus t x‖ ^ 2 + (fun _ : ℝ ↦ β) t * eucDiv (bPlus t) x) * p t x =
      qsbForwardIntegrand β (bPlus t) (p t) x := by
  simp [qsbForwardIntegrand_apply]

/-- Constant-diffusivity bridge for the Quantum Hamilton–Jacobi equation: when
$\beta(t) \equiv \beta$, the time-dependent Bohm potential reduces to `bohmPotential β`. -/
theorem satisfiesQuantumHJ_const_beta (β : ℝ) (p dtS S : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (dtS t x + (1 / 2) * ‖eucGrad (S t) x‖ ^ 2 =
        -(-((fun _ : ℝ ↦ β) t) ^ 2 *
          (eucLaplacian (fun y ↦ Real.log (p t y)) x + (1 / 2) * ‖logGrad (p t) x‖ ^ 2))) ↔
      SatisfiesQuantumHJ β (p t) (dtS t) (S t) x := by
  simp [satisfiesQuantumHJ_iff, bohmPotential_apply]

end Papers.arxiv_2509_25980
