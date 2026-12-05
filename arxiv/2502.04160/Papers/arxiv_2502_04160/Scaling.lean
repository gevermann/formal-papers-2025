module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bondesan, Marco Menale, Giuseppe
   Toscani, Mattia Zanella, "Lotka–Volterra-type kinetic equations for interacting species",
   arXiv:2502.04160 (v2), https://arxiv.org/abs/2502.04160v2, DOI:
   https://doi.org/10.1088/1361-6544/addfa1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04160.Boltzmann
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Quasi-Invariant Scaling Limits, Transport Solutions, and Fokker–Planck Operators

Quasi-invariant scaling limits of the environmental redistribution and binary Boltzmann operators,
exact transport solutions for the homogeneous redistribution equation, and strong divergence-form
Fokker–Planck operators for `arXiv:2502.04160v2`, verified under standard Lean axioms.

## Main declarations

- `weakRedistOp_scaling_sub_le`, `tendsto_weakRedistOp_scaling`: Taylor remainder estimate and
  `ε → 0⁺` quasi-invariant scaling limit of `weakRedistOp`.
- `fpRedistOp`, `integral_fpRedistOp_eq_zero`, `integral_mul_fpRedistOp`: strong transport
  redistribution operator and its mass-preserving, mean-amplifying properties under no-flux
  boundary conditions.
- `homRedistSol`, `homRedistSol_zero`, `homRedistSol_eq_zero_of_lt_threshold`,
  `hasDerivAt_homRedistSol`, `posMass_homRedistSol`, `posMean_homRedistSol`,
  `differentiable_gammaPDFReal_three_one`, `homRedistSol_gammaPDFReal_three_one`: closed-form
  homogeneous redistribution solution, vacuum threshold propagation, moment evolution, and smooth
  Erlang witness on `ProbabilityTheory.gammaPDFReal 3 1`.
- `abs_setIntegral_cutoff_rpow_le`, `weakPreyCollOp_scaling_sub_le`,
  `tendsto_weakPreyCollOp_scaling`, `prey_scaling_drift_sign_discrepancy`,
  `weakPredatorCollOp_scaling_sub_le`, `tendsto_weakPredatorCollOp_scaling`,
  `tendsto_weakIntraPreyCollOp_scaling`: collision scaling remainder bounds, `O(ε ^ (1 + 2p))`
  cutoff estimate, and weak Fokker–Planck limits for Malthusian and logistic interactions.
- `fpMalthusianPreyOp`, `fpMalthusianPredatorOp`, `fpLogisticPreyOp`, `fpLogisticPredatorOp`,
  `deriv_fpFlux_eq_zero_of_eqOn`: strong Fokker–Planck spatial operators in flux-divergence form.

## Source correspondence

- Quasi-invariant redistribution scaling and homogeneous transport solution: `arXiv:2502.04160v2`,
  Section 3.1, `\eqref{eq:rescaled redistribution 1}` and `\eqref{eq:FP redistribution}`.
- Quasi-invariant collision scaling and Malthusian Fokker–Planck equations: Section 3.2,
  `\eqref{eq:scaled FP1}`, `\eqref{eq:scaled FP2}`, `\eqref{eq:FP Boltzmann}`, and
  `\eqref{eq:Fokker-Planck}`.
- Competitive (logistic) Fokker–Planck system: Section 4.2, `\eqref{eq:Fokker-Planck logistic}`.

## Formalization Notes

In `arXiv:2502.04160v2`, Section 3.2 (`Kinetic-Lotka-Volterra.tex`, line 546), the unnumbered
intermediate weak limit display omits the leading minus sign before
`\int_{\mathbb{R}_+ \times \mathbb{R}_+} \beta x y \varphi'(x) f_1(x, \tau) f_2(y, \tau) dx dy`,
whereas the preceding rescaled expansion `\eqref{eq:scaled FP1}` (line 502) and the integrated
strong equations `\eqref{eq:FP Boltzmann}` (line 555) and `\eqref{eq:Fokker-Planck}` (line 563)
carry the exact sign; see `prey_scaling_drift_sign_discrepancy` for a witness on
`ProbabilityTheory.gammaMeasure 1 1` with `φ = id` under Table 1 parameters.
-/

public section
namespace Papers.arxiv_2502_04160
open MeasureTheory

/-! ### Calculus, Taylor remainder, moment, and double-integral helpers -/
private lemma contDiff_two_unpack {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧ Continuous (deriv (deriv φ)) := by
  change ContDiff ℝ (1 + 1) φ at hφ
  rw [contDiff_succ_iff_deriv] at hφ
  exact ⟨hφ.1, (contDiff_one_iff_deriv.mp hφ.2.2).1, (contDiff_one_iff_deriv.mp hφ.2.2).2⟩

private lemma contDiff_three_unpack {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 2 φ ∧ Differentiable ℝ (deriv (deriv φ)) ∧
      Continuous (deriv (deriv (deriv φ))) := by
  refine ⟨hφ.of_le (by norm_num), ?_⟩
  change ContDiff ℝ (2 + 1) φ at hφ
  rw [contDiff_succ_iff_deriv] at hφ
  exact ⟨(contDiff_two_unpack hφ.2.2).2.1, (contDiff_two_unpack hφ.2.2).2.2⟩

private lemma abs_sub_le_of_hasDerivAt_unit {g g' U u : ℝ → ℝ}
    (hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (hU : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt U (u s) s) (hu : Continuous u)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g' s| ≤ u s) : |g 1 - g 0| ≤ U 1 - U 0 := by
  have hi₁ := hg'.intervalIntegrable (μ := volume) 0 1
  have hi₂ := hu.intervalIntegrable (μ := volume) 0 1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi₁,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hU hi₂,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine le_trans (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g') ?_
  exact setIntegral_mono_on hg'.abs.integrableOn_Ioc hu.integrableOn_Ioc measurableSet_Ioc
    fun s hs ↦ hb s ⟨hs.1.le, hs.2⟩

private lemma abs_deriv_le_linear {φ : ℝ → ℝ} {M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) (x : ℝ) : |deriv φ x| ≤ |deriv φ 0| + M₂ * |x| := by
  obtain ⟨_, hd₁, hc₂⟩ := contDiff_two_unpack hφ
  have hsub : |deriv φ (x * 1) - deriv φ (x * 0)| ≤
      (1 : ℝ) * (M₂ * |x|) - (0 : ℝ) * (M₂ * |x|) :=
    abs_sub_le_of_hasDerivAt_unit
      (g := fun s ↦ deriv φ (x * s)) (g' := fun s ↦ x * deriv (deriv φ) (x * s))
      (U := fun s ↦ s * (M₂ * |x|)) (u := fun _ ↦ M₂ * |x|)
      (fun s _ ↦ (((hd₁ (x * s)).hasDerivAt.comp s
        (((hasDerivAt_id s).const_mul x).congr_deriv (mul_one x)))).congr_deriv (by ring))
      (continuous_const.mul (hc₂.comp (continuous_const.mul continuous_id)))
      (fun s _ ↦ ((hasDerivAt_id s).mul_const (M₂ * |x|)).congr_deriv (one_mul _))
      continuous_const
      fun _ _ ↦ by
        rw [abs_mul, mul_comm |x|]; exact mul_le_mul_of_nonneg_right (hM₂ _) (abs_nonneg x)
  have htri : |deriv φ x| ≤ |deriv φ 0| + |deriv φ x - deriv φ 0| := by
    simpa using abs_add_le (deriv φ 0) (deriv φ x - deriv φ 0)
  rw [mul_one, mul_zero] at hsub; linarith

private lemma taylor_two_sub_le {φ : ℝ → ℝ} {M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) (x h : ℝ) :
    |φ (x + h) - φ x - h * deriv φ x| ≤ (1 / 2) * M₂ * h ^ 2 := by
  obtain ⟨hd₀, hd₁, hc₂⟩ := contDiff_two_unpack hφ
  let g : ℝ → ℝ := fun s ↦ φ (x + s * h) + (1 - s) * h * deriv φ (x + s * h)
  have hstep : |g 1 - g 0| ≤ ((1 : ℝ) - 1 ^ 2 / 2) * (M₂ * h ^ 2) -
      ((0 : ℝ) - 0 ^ 2 / 2) * (M₂ * h ^ 2) :=
    abs_sub_le_of_hasDerivAt_unit
      (g := g) (g' := fun s ↦ (1 - s) * h ^ 2 * deriv (deriv φ) (x + s * h))
      (U := fun s ↦ (s - s ^ 2 / 2) * (M₂ * h ^ 2))
      (u := fun s ↦ (1 - s) * (M₂ * h ^ 2))
      (fun s _ ↦ by
        have hlin : HasDerivAt (fun t ↦ x + t * h) h s :=
          (((hasDerivAt_id s).mul_const h).const_add x).congr_deriv (one_mul h)
        exact ((((hd₀ (x + s * h)).hasDerivAt.comp s hlin).add
          ((((hasDerivAt_id s).const_sub 1).mul_const h).mul
            ((hd₁ (x + s * h)).hasDerivAt.comp s hlin))).congr_deriv
              (by simp only [Function.comp_apply, id_eq]; ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))
      (by fun_prop)
      (fun s _ ↦ (((hasDerivAt_id s).sub (((hasDerivAt_id s).pow 2).div_const 2)).mul_const
        (M₂ * h ^ 2)).congr_deriv (by simp only [id_eq]; ring))
      (by fun_prop)
      fun s hs ↦ by
        have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        rw [abs_mul, abs_mul, abs_of_nonneg hs1, abs_of_nonneg (sq_nonneg h)]
        calc (1 - s) * h ^ 2 * |deriv (deriv φ) (x + s * h)|
            ≤ (1 - s) * h ^ 2 * M₂ :=
              mul_le_mul_of_nonneg_left (hM₂ _) (mul_nonneg hs1 (sq_nonneg h))
          _ = (1 - s) * (M₂ * h ^ 2) := by ring
  have hg : g 1 - g 0 = φ (x + h) - φ x - h * deriv φ x := by
    simp only [g, one_mul, zero_mul, add_zero, sub_self]; ring
  rw [hg] at hstep; linarith

private lemma taylor_three_sub_le {φ : ℝ → ℝ} {M₃ : ℝ} (hφ : ContDiff ℝ 3 φ)
    (hM₃ : ∀ x, |deriv (deriv (deriv φ)) x| ≤ M₃) (x h : ℝ) :
    |φ (x + h) - φ x - h * deriv φ x - (1 / 2) * h ^ 2 * deriv (deriv φ) x| ≤
      (1 / 6) * M₃ * |h| ^ 3 := by
  obtain ⟨hφ₂, hd₂, hc₃⟩ := contDiff_three_unpack hφ
  obtain ⟨hd₀, hd₁, _⟩ := contDiff_two_unpack hφ₂
  let g : ℝ → ℝ := fun s ↦ φ (x + s * h) + (1 - s) * h * deriv φ (x + s * h) +
    (1 / 2) * (1 - s) ^ 2 * h ^ 2 * deriv (deriv φ) (x + s * h)
  have hstep : |g 1 - g 0| ≤ -((1 - (1 : ℝ)) ^ 3 / 6) * (M₃ * |h| ^ 3) -
      (-((1 - (0 : ℝ)) ^ 3 / 6) * (M₃ * |h| ^ 3)) :=
    abs_sub_le_of_hasDerivAt_unit
      (g := g)
      (g' := fun s ↦ (1 / 2) * (1 - s) ^ 2 * h ^ 3 * deriv (deriv (deriv φ)) (x + s * h))
      (U := fun s ↦ -((1 - s) ^ 3 / 6) * (M₃ * |h| ^ 3))
      (u := fun s ↦ (1 / 2) * (1 - s) ^ 2 * (M₃ * |h| ^ 3))
      (fun s _ ↦ by
        have hlin : HasDerivAt (fun t ↦ x + t * h) h s :=
          (((hasDerivAt_id s).mul_const h).const_add x).congr_deriv (one_mul h)
        have h1 := (hd₀ (x + s * h)).hasDerivAt.comp s hlin
        have h2 := (((hasDerivAt_id s).const_sub 1).mul_const h).mul
          ((hd₁ (x + s * h)).hasDerivAt.comp s hlin)
        have h3 := (((((hasDerivAt_id s).const_sub 1).pow 2).const_mul (1 / 2 : ℝ)).mul_const
          (h ^ 2)).mul ((hd₂ (x + s * h)).hasDerivAt.comp s hlin)
        exact (((h1.add h2).add h3).congr_deriv
          (by simp only [Function.comp_apply, Pi.pow_apply, id_eq]; ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))
      (by fun_prop)
      (fun s _ ↦ ((((((hasDerivAt_id s).const_sub 1).pow 3).div_const 6).neg).mul_const
        (M₃ * |h| ^ 3)).congr_deriv (by simp only [id_eq]; ring))
      (by fun_prop)
      fun s _ ↦ by
        have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - s) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_pow]
        calc (1 / 2) * (1 - s) ^ 2 * |h| ^ 3 * |deriv (deriv (deriv φ)) (x + s * h)|
            ≤ (1 / 2) * (1 - s) ^ 2 * |h| ^ 3 * M₃ :=
              mul_le_mul_of_nonneg_left (hM₃ _) (mul_nonneg hnn (pow_nonneg (abs_nonneg h) 3))
          _ = (1 / 2) * (1 - s) ^ 2 * (M₃ * |h| ^ 3) := by ring
  have hg : g 1 - g 0 =
      φ (x + h) - φ x - h * deriv φ x - (1 / 2) * h ^ 2 * deriv (deriv φ) x := by
    simp only [g, one_mul, zero_mul, add_zero, sub_self]; ring
  rw [hg] at hstep; linarith

private lemma twoPoint_taylor_sub_le {φ : ℝ → ℝ} {M₃ : ℝ} (hφ : ContDiff ℝ 3 φ)
    (hM₃ : ∀ u, |deriv (deriv (deriv φ)) u| ≤ M₃) (x a c : ℝ) :
    |(2 : ℝ)⁻¹ * (φ (x + (a - c)) - φ x) + (2 : ℝ)⁻¹ * (φ (x + (a + c)) - φ x) -
        (a * deriv φ x + (1 / 2) * c ^ 2 * deriv (deriv φ) x)| ≤
      (1 / 2) * a ^ 2 * |deriv (deriv φ) x| + (2 / 3) * M₃ * (|a| ^ 3 + |c| ^ 3) := by
  have hM₃₀ : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0)
  let r : ℝ → ℝ := fun d ↦ φ (x + d) - φ x - d * deriv φ x - (1 / 2) * d ^ 2 * deriv (deriv φ) x
  have hid : (2 : ℝ)⁻¹ * (φ (x + (a - c)) - φ x) + (2 : ℝ)⁻¹ * (φ (x + (a + c)) - φ x) -
      (a * deriv φ x + (1 / 2) * c ^ 2 * deriv (deriv φ) x) =
      (1 / 2) * a ^ 2 * deriv (deriv φ) x + ((2 : ℝ)⁻¹ * r (a - c) + (2 : ℝ)⁻¹ * r (a + c)) := by
    dsimp [r]; ring
  have hr : ∀ d, |d| ≤ |a| + |c| → |r d| ≤ (2 / 3) * M₃ * (|a| ^ 3 + |c| ^ 3) := fun d hd ↦ by
    have ht : |r d| ≤ (1 / 6) * M₃ * |d| ^ 3 := taylor_three_sub_le hφ hM₃ x d
    have h2 : |d| ^ 3 ≤ (|a| + |c|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hd 3
    have h3 : (|a| + |c|) ^ 3 ≤ 4 * (|a| ^ 3 + |c| ^ 3) := by
      nlinarith [sq_nonneg (|a| - |c|), abs_nonneg a, abs_nonneg c]
    calc |r d| ≤ (1 / 6) * M₃ * (|a| + |c|) ^ 3 :=
          ht.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ (1 / 6) * M₃ * (4 * (|a| ^ 3 + |c| ^ 3)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 / 3) * M₃ * (|a| ^ 3 + |c| ^ 3) := by ring
  have h2 : |(2 : ℝ)⁻¹ * r (a - c) + (2 : ℝ)⁻¹ * r (a + c)| ≤
      (2 : ℝ)⁻¹ * |r (a - c)| + (2 : ℝ)⁻¹ * |r (a + c)| := by
    simpa [abs_mul] using abs_add_le ((2 : ℝ)⁻¹ * r (a - c)) ((2 : ℝ)⁻¹ * r (a + c))
  rw [hid]
  calc |(1 / 2) * a ^ 2 * deriv (deriv φ) x + ((2 : ℝ)⁻¹ * r (a - c) + (2 : ℝ)⁻¹ * r (a + c))|
      ≤ |(1 / 2) * a ^ 2 * deriv (deriv φ) x| +
          |(2 : ℝ)⁻¹ * r (a - c) + (2 : ℝ)⁻¹ * r (a + c)| := abs_add_le _ _
    _ ≤ (1 / 2) * a ^ 2 * |deriv (deriv φ) x| +
          ((2 : ℝ)⁻¹ * |r (a - c)| + (2 : ℝ)⁻¹ * |r (a + c)|) := by
        refine add_le_add ?_ h2
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg a))]
    _ ≤ (1 / 2) * a ^ 2 * |deriv (deriv φ) x| + (2 / 3) * M₃ * (|a| ^ 3 + |c| ^ 3) := by
        linarith [hr (a - c) (abs_sub a c), hr (a + c) (abs_add_le a c)]

private lemma integral_add3 {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + ∫ x, f₃ x ∂μ := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

private lemma integral_add4 {μ : Measure ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + ∫ x, f₄ x ∂μ := by
  have h123 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := (h₁.add h₂).add h₃
  rw [integral_add h123 h₄, integral_add3 h₁ h₂ h₃]

private lemma abs_double_integral_sub_le {f₁ f₂ : Measure ℝ} [IsFiniteMeasure f₂]
    {A B E : ℝ → ℝ → ℝ} (hAm : Measurable (Function.uncurry A))
    (hB_in : ∀ x, Integrable (B x) f₂) (hB_out : Integrable (fun x ↦ ∫ y, B x y ∂f₂) f₁)
    (hE_in : ∀ x, Integrable (E x) f₂) (hE_out : Integrable (fun x ↦ ∫ y, E x y ∂f₂) f₁)
    (hsub : ∀ᵐ x ∂f₁, ∀ᵐ y ∂f₂, |A x y - B x y| ≤ E x y) :
    |(∫ x, ∫ y, A x y ∂f₂ ∂f₁) - ∫ x, ∫ y, B x y ∂f₂ ∂f₁| ≤ ∫ x, ∫ y, E x y ∂f₂ ∂f₁ := by
  have hA_in : ∀ᵐ x ∂f₁, Integrable (A x) f₂ := hsub.mono fun x hx ↦
    ((hE_in x).add (hB_in x).norm).mono' hAm.of_uncurry_left.aestronglyMeasurable
      (hx.mono fun y hy ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (A x y) (B x y)])
  have hin_le : ∀ᵐ x ∂f₁, |(∫ y, A x y ∂f₂) - ∫ y, B x y ∂f₂| ≤ ∫ y, E x y ∂f₂ :=
    (hA_in.and hsub).mono fun x ⟨hAx, hx⟩ ↦ by
      rw [← integral_sub hAx (hB_in x)]
      exact le_trans (by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ A x y - B x y))
        (integral_mono_ae (hAx.sub (hB_in x)).norm (hE_in x) hx)
  have hA_out : Integrable (fun x ↦ ∫ y, A x y ∂f₂) f₁ :=
    (hE_out.add hB_out.norm).mono'
      hAm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (hin_le.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (∫ y, A x y ∂f₂) (∫ y, B x y ∂f₂)])
  rw [← integral_sub hA_out hB_out]
  exact le_trans (by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ (∫ y, A x y ∂f₂) - ∫ y, B x y ∂f₂))
    (integral_mono_ae (hA_out.sub hB_out).norm hE_out hin_le)

private lemma integrable_moments_of_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ x ∂μ, 0 ≤ x) (h3 : Integrable (· ^ 3) μ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    Integrable (fun x : ℝ ↦ x) μ ∧ Integrable (· ^ 2) μ ∧
      Integrable (fun x : ℝ ↦ x ^ (2 * p)) μ ∧ Integrable (fun x : ℝ ↦ x ^ (3 * p)) μ := by
  have hdom : Integrable (fun x : ℝ ↦ 1 + x ^ 3) μ := (integrable_const 1).add h3
  refine ⟨hdom.mono' measurable_id.aestronglyMeasurable (hnn.mono fun x hx ↦ ?_),
    hdom.mono' (measurable_id.pow_const 2).aestronglyMeasurable (hnn.mono fun x hx ↦ ?_),
    hdom.mono' (measurable_id.pow_const (2 * p)).aestronglyMeasurable (hnn.mono fun x hx ↦ ?_),
    hdom.mono' (measurable_id.pow_const (3 * p)).aestronglyMeasurable (hnn.mono fun x hx ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg hx]
    rcases le_or_gt x 1 with h1 | h1 <;> nlinarith [pow_nonneg hx 3, sq_nonneg (x - 1)]
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    rcases le_or_gt x 1 with h1 | h1 <;> nlinarith [pow_nonneg hx 3, sq_nonneg x]
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
    rcases le_or_gt x 1 with h1 | h1
    · linarith [Real.rpow_le_one hx h1 (by positivity : (0 : ℝ) ≤ 2 * p), pow_nonneg hx 3]
    · have hle := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : 2 * p ≤ (3 : ℝ))
      rw [Real.rpow_ofNat] at hle; linarith
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
    rcases le_or_gt x 1 with h1 | h1
    · linarith [Real.rpow_le_one hx h1 (by positivity : (0 : ℝ) ≤ 3 * p), pow_nonneg hx 3]
    · have hle := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : 3 * p ≤ (3 : ℝ))
      rw [Real.rpow_ofNat] at hle; linarith

/-! ### Section 3.1: Quasi-invariant scaling of environmental redistribution -/
/-- Explicit `O(ε)` Taylor remainder bound for the rescaled weak redistribution operator. -/
theorem weakRedistOp_scaling_sub_le {rate coeff M₂ ε : ℝ} {φ : ℝ → ℝ} {f env : Measure ℝ}
    [IsProbabilityMeasure f] [IsProbabilityMeasure env] (hφ : ContDiff ℝ 2 φ)
    (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) (hf₂ : Integrable (· ^ 2) f)
    (henv₂ : Integrable (· ^ 2) env) (hmean : ∫ z, z ∂env = (coeff + 1) * ∫ u, u ∂f)
    (hε : 0 < ε) :
    |(1 / ε) * weakRedistOp (ε * rate) coeff φ f env -
        ∫ x, rate * ((coeff + 1) * (∫ u, u ∂f) - coeff * x) * deriv φ x ∂f| ≤
      (ε / 2) * rate ^ 2 * M₂ * ∫ x, ∫ z, (z - coeff * x) ^ 2 ∂env ∂f := by
  have hM₂₀ : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hf₁ : Integrable (fun x : ℝ ↦ x) f :=
    ((integrable_const (1 : ℝ)).add hf₂).mono' measurable_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|x| - 1), sq_abs x])
  have henv₁ : Integrable (fun z : ℝ ↦ z) env :=
    ((integrable_const (1 : ℝ)).add henv₂).mono' measurable_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|z| - 1), sq_abs z])
  obtain ⟨hd₀, hd₁, _⟩ := contDiff_two_unpack hφ
  have hxd : Integrable (fun x ↦ x * deriv φ x) f :=
    ((hf₁.norm.const_mul |deriv φ 0|).add (hf₂.const_mul M₂)).mono'
      (measurable_id.mul hd₁.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, Real.norm_eq_abs]
        nlinarith [abs_deriv_le_linear hφ hM₂ x, abs_nonneg x, sq_abs x])
  have hd_int : Integrable (deriv φ) f :=
    ((integrable_const |deriv φ 0|).add (hf₁.norm.const_mul M₂)).mono'
      hd₁.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_deriv_le_linear hφ hM₂ x)
  let A : ℝ → ℝ → ℝ := fun x z ↦ (1 / ε) * (φ (redistributionUpdate (ε * rate) coeff x z) - φ x)
  let B : ℝ → ℝ → ℝ := fun x z ↦ rate * (z - coeff * x) * deriv φ x
  let E : ℝ → ℝ → ℝ := fun x z ↦ (ε / 2) * rate ^ 2 * M₂ * (z - coeff * x) ^ 2
  have hAm : Measurable (Function.uncurry A) := by
    refine measurable_const.mul ((hd₀.continuous.measurable.comp ?_).sub
      (hd₀.continuous.measurable.comp measurable_fst))
    have hEq : (fun q : ℝ × ℝ ↦ redistributionUpdate (ε * rate) coeff q.1 q.2) =
        fun q : ℝ × ℝ ↦ (1 - ε * rate * coeff) * q.1 + ε * rate * q.2 := by
      ext q; simp [redistributionUpdate_apply]; ring
    rw [hEq]; fun_prop
  have hB_in : ∀ x, Integrable (B x) env := fun x ↦ by
    have hEq : B x = fun z ↦ (rate * deriv φ x) * z - rate * coeff * x * deriv φ x := by
      ext z; dsimp only [B]; ring
    rw [hEq]; exact (henv₁.const_mul _).sub (integrable_const _)
  have hB_eval : ∀ x, ∫ z, B x z ∂env =
      rate * ((coeff + 1) * (∫ u, u ∂f) - coeff * x) * deriv φ x := fun x ↦ by
    have hEq : B x = fun z ↦ (rate * deriv φ x) * z + (-rate * coeff * x * deriv φ x) := by
      ext z; dsimp only [B]; ring
    rw [hEq, integral_add (henv₁.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, hmean]; ring
  have hB_out : Integrable (fun x ↦ ∫ z, B x z ∂env) f := by
    simp_rw [hB_eval]
    have hEq : (fun x ↦ rate * ((coeff + 1) * (∫ u, u ∂f) - coeff * x) * deriv φ x) =
        fun x ↦ (rate * (coeff + 1) * ∫ u, u ∂f) * deriv φ x -
          rate * coeff * (x * deriv φ x) := by ext x; ring
    rw [hEq]; exact (hd_int.const_mul _).sub (hxd.const_mul _)
  have hsq_in : ∀ x, Integrable (fun z ↦ (z - coeff * x) ^ 2) env := fun x ↦ by
    have hEq : (fun z ↦ (z - coeff * x) ^ 2) =
        fun z ↦ (z ^ 2 - 2 * coeff * x * z) + coeff ^ 2 * x ^ 2 := by ext z; ring
    rw [hEq]; exact (henv₂.sub (henv₁.const_mul _)).add (integrable_const _)
  have hsq_out : Integrable (fun x ↦ ∫ z, (z - coeff * x) ^ 2 ∂env) f := by
    have hEq : (fun x ↦ ∫ z, (z - coeff * x) ^ 2 ∂env) = fun x ↦
        ((∫ z, z ^ 2 ∂env) - 2 * coeff * (∫ z, z ∂env) * x) + coeff ^ 2 * x ^ 2 := by
      ext x
      have hx : (fun z ↦ (z - coeff * x) ^ 2) =
          fun z ↦ z ^ 2 + (-(2 * coeff * x)) * z + coeff ^ 2 * x ^ 2 := by ext z; ring
      rw [hx, integral_add3 henv₂ (henv₁.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul]; ring
    rw [hEq]; exact ((integrable_const _).sub (hf₁.const_mul _)).add (hf₂.const_mul _)
  have hsub : ∀ᵐ x ∂f, ∀ᵐ z ∂env, |A x z - B x z| ≤ E x z :=
    Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun z ↦ by
      dsimp only [A, B, E]; set h := ε * rate * (z - coeff * x)
      have hupd : redistributionUpdate (ε * rate) coeff x z = x + h := by
        rw [redistributionUpdate_apply]
      have halg : (1 / ε) * (φ (x + h) - φ x) - rate * (z - coeff * x) * deriv φ x =
          (1 / ε) * (φ (x + h) - φ x - h * deriv φ x) := by dsimp only [h]; field_simp [hε.ne']
      rw [hupd, halg, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      calc (1 / ε) * |φ (x + h) - φ x - h * deriv φ x|
          ≤ (1 / ε) * ((1 / 2) * M₂ * h ^ 2) :=
            mul_le_mul_of_nonneg_left (taylor_two_sub_le hφ hM₂ x h) (by positivity)
        _ = (ε / 2) * rate ^ 2 * M₂ * (z - coeff * x) ^ 2 := by dsimp only [h]; field_simp [hε.ne']
  have hA_int : (1 / ε) * weakRedistOp (ε * rate) coeff φ f env = ∫ x, ∫ z, A x z ∂env ∂f := by
    rw [weakRedistOp_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [A]; rw [← integral_const_mul])
  have hE_int : ∫ x, ∫ z, E x z ∂env ∂f =
      (ε / 2) * rate ^ 2 * M₂ * ∫ x, ∫ z, (z - coeff * x) ^ 2 ∂env ∂f := by
    dsimp only [E]; simp_rw [integral_const_mul]
  rw [hA_int, ← integral_congr_ae (Filter.Eventually.of_forall hB_eval), ← hE_int]
  exact abs_double_integral_sub_le hAm hB_in hB_out (fun x ↦ (hsq_in x).const_mul _)
    (by dsimp only [E]; simp_rw [integral_const_mul]; exact hsq_out.const_mul _) hsub

/-- Quasi-invariant scaling limit of `weakRedistOp` as `ε → 0⁺`. -/
theorem tendsto_weakRedistOp_scaling {rate coeff M₂ : ℝ} {φ : ℝ → ℝ} {f env : Measure ℝ}
    [IsProbabilityMeasure f] [IsProbabilityMeasure env] (hφ : ContDiff ℝ 2 φ)
    (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) (hf₂ : Integrable (· ^ 2) f)
    (henv₂ : Integrable (· ^ 2) env) (hmean : ∫ z, z ∂env = (coeff + 1) * ∫ u, u ∂f) :
    Filter.Tendsto (fun ε ↦ (1 / ε) * weakRedistOp (ε * rate) coeff φ f env)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, rate * ((coeff + 1) * (∫ u, u ∂f) - coeff * x) * deriv φ x ∂f)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  set C := (1 / 2 : ℝ) * rate ^ 2 * M₂ * ∫ x, ∫ z, (z - coeff * x) ^ 2 ∂env ∂f
  have ht : Filter.Tendsto (fun ε : ℝ ↦ ε * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ ↦ ε * C) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp ht δ hδ] with ε hε hεC
  rw [Real.dist_eq] at hεC ⊢; rw [sub_zero] at hεC
  have hb := weakRedistOp_scaling_sub_le (rate := rate) hφ hM₂ hf₂ henv₂ hmean hε
  exact lt_of_le_of_lt (hb.trans_eq (by dsimp only [C]; ring)) ((le_abs_self _).trans_lt hεC)

/-! ### Section 3.1: Strong redistribution operator and closed-form transport solution -/
/-- Strong environmental redistribution transport operator
`rate * ∂_x ((coeff * x - (coeff + 1) * mean) * f x)`. -/
noncomputable def fpRedistOp (rate coeff mean : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  rate * deriv (fun u ↦ (coeff * u - (coeff + 1) * mean) * f u) x
theorem fpRedistOp_def : fpRedistOp = fun rate coeff mean f x ↦
    rate * deriv (fun u ↦ (coeff * u - (coeff + 1) * mean) * f u) x := by rfl
@[simp, grind =] theorem fpRedistOp_apply (rate coeff mean : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fpRedistOp rate coeff mean f x =
      rate * deriv (fun u ↦ (coeff * u - (coeff + 1) * mean) * f u) x := by rfl

/-- Mass preservation `∫_{[0, ∞)} fpRedistOp = 0` under no-flux boundary conditions. -/
theorem integral_fpRedistOp_eq_zero {rate coeff mean : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : (coeff * 0 - (coeff + 1) * mean) * f 0 = 0)
    (htop : Filter.Tendsto (fun b ↦ (coeff * b - (coeff + 1) * mean) * f b) Filter.atTop (nhds 0))
    (hint : IntegrableOn (fpRedistOp rate coeff mean f) (Set.Ici 0)) :
    ∫ x in Set.Ici (0 : ℝ), fpRedistOp rate coeff mean f x = 0 := by
  let J : ℝ → ℝ := fun u ↦ (coeff * u - (coeff + 1) * mean) * f u
  have hJ : Differentiable ℝ J :=
    ((differentiable_id.const_mul coeff).sub_const ((coeff + 1) * mean)).mul hf
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun u ↦ rate * J u)
    (fun x _ ↦ by simpa [fpRedistOp_apply, J] using (hJ x).hasDerivAt.const_mul rate)
    (hint.mono_set Set.Ioi_subset_Ici_self) (by simpa [J] using htop.const_mul rate)]
  simp [J, h0]

/-- First-moment growth `∫_{[0, ∞)} x * fpRedistOp = rate * mean` under decay at `+∞`. -/
theorem integral_mul_fpRedistOp {rate coeff mean : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (htop : Filter.Tendsto (fun b ↦ b * ((coeff * b - (coeff + 1) * mean) * f b))
      Filter.atTop (nhds 0))
    (hf_int : IntegrableOn f (Set.Ici 0)) (huf_int : IntegrableOn (fun x ↦ x * f x) (Set.Ici 0))
    (hxop_int : IntegrableOn (fun x ↦ x * fpRedistOp rate coeff mean f x) (Set.Ici 0))
    (hmass : posMass f = 1) (hmean : posMean f = mean) :
    ∫ x in Set.Ici (0 : ℝ), x * fpRedistOp rate coeff mean f x = rate * mean := by
  let J : ℝ → ℝ := fun u ↦ (coeff * u - (coeff + 1) * mean) * f u
  have hJ_diff : Differentiable ℝ J :=
    ((differentiable_id.const_mul coeff).sub_const ((coeff + 1) * mean)).mul hf
  have hJ_eq : J = fun u ↦ coeff * (u * f u) - ((coeff + 1) * mean) * f u := by
    ext u; dsimp only [J]; ring
  have hJ_int : IntegrableOn J (Set.Ici 0) := by
    rw [hJ_eq]; exact (huf_int.const_mul coeff).sub (hf_int.const_mul _)
  have hJ_val : ∫ x in Set.Ici (0 : ℝ), J x = -mean := by
    rw [hJ_eq, integral_sub (huf_int.const_mul coeff) (hf_int.const_mul _), integral_const_mul,
      integral_const_mul, ← posMean_apply, ← posMass_apply, hmean, hmass]; ring
  have hsum : ∫ x in Set.Ici (0 : ℝ), (rate * J x + x * fpRedistOp rate coeff mean f x) = 0 := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun u ↦ u * (rate * J u))
          (rate * J x + x * fpRedistOp rate coeff mean f x) x := fun x _ ↦ by
      refine ((hasDerivAt_id x).mul ((hJ_diff x).hasDerivAt.const_mul rate)).congr_deriv ?_
      rw [fpRedistOp_apply]; simp only [J, id_eq]; ring
    have hint_sum : IntegrableOn
        (fun x ↦ rate * J x + x * fpRedistOp rate coeff mean f x) (Set.Ioi 0) :=
      (IntegrableOn.add (hJ_int.const_mul rate) hxop_int).mono_set Set.Ioi_subset_Ici_self
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun u ↦ u * (rate * J u)) hderiv hint_sum
      (by simpa [J, mul_left_comm] using htop.const_mul rate)]
    simp
  rw [integral_add (hJ_int.const_mul rate) hxop_int, integral_const_mul, hJ_val] at hsum; linarith

/-- Closed-form solution of the homogeneous redistribution transport equation. -/
noncomputable def homRedistSol (rate coeff m₀ : ℝ) (fInit : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  Real.exp (rate * coeff * τ) *
    fInit (Real.exp (rate * coeff * τ) * x - m₀ * (Real.exp (rate * (coeff + 1) * τ) - 1))
theorem homRedistSol_def : homRedistSol = fun rate coeff m₀ fInit x τ ↦
    Real.exp (rate * coeff * τ) *
      fInit (Real.exp (rate * coeff * τ) * x - m₀ * (Real.exp (rate * (coeff + 1) * τ) - 1)) := by
  rfl
@[simp, grind =] theorem homRedistSol_apply (rate coeff m₀ : ℝ) (fInit : ℝ → ℝ) (x τ : ℝ) :
    homRedistSol rate coeff m₀ fInit x τ = Real.exp (rate * coeff * τ) *
      fInit (Real.exp (rate * coeff * τ) * x - m₀ * (Real.exp (rate * (coeff + 1) * τ) - 1)) := by
  rfl

/-- At `τ = 0`, `homRedistSol` recovers `fInit`. -/
theorem homRedistSol_zero (rate coeff m₀ : ℝ) (fInit : ℝ → ℝ) (x : ℝ) :
    homRedistSol rate coeff m₀ fInit x 0 = fInit x := by simp [homRedistSol_apply]

/-- Vanishing of `homRedistSol` strictly below the moving vacuum threshold when `fInit = 0` on
`(-∞, 0)`. -/
theorem homRedistSol_eq_zero_of_lt_threshold {rate coeff m₀ x τ : ℝ} {fInit : ℝ → ℝ}
    (hsupp : ∀ u < 0, fInit u = 0)
    (hx : x < m₀ * (Real.exp (rate * (coeff + 1) * τ) - 1) / Real.exp (rate * coeff * τ)) :
    homRedistSol rate coeff m₀ fInit x τ = 0 := by
  rw [homRedistSol_apply, hsupp _ _, mul_zero]
  linarith [(lt_div_iff₀' (Real.exp_pos (rate * coeff * τ))).mp hx]

/-- Classical satisfaction of `∂_τ f = fpRedistOp rate coeff (m₀ * e ^ (rate * τ)) f` for any
differentiable initial profile `fInit`. -/
theorem hasDerivAt_homRedistSol {rate coeff m₀ : ℝ} {fInit : ℝ → ℝ} (hf : Differentiable ℝ fInit)
    (x τ : ℝ) :
    HasDerivAt (fun t ↦ homRedistSol rate coeff m₀ fInit x t)
      (fpRedistOp rate coeff (m₀ * Real.exp (rate * τ))
        (fun u ↦ homRedistSol rate coeff m₀ fInit u τ) x) τ := by
  set A := Real.exp (rate * coeff * τ)
  set B := m₀ * (Real.exp (rate * (coeff + 1) * τ) - 1)
  set ξ := A * x - B
  have hA : HasDerivAt (fun t ↦ Real.exp (rate * coeff * t)) (rate * coeff * A) τ := by
    simpa [A, mul_comm] using ((hasDerivAt_id τ).const_mul (rate * coeff)).exp
  have hB : HasDerivAt (fun t ↦ m₀ * (Real.exp (rate * (coeff + 1) * t) - 1))
      (m₀ * (rate * (coeff + 1) * Real.exp (rate * (coeff + 1) * τ))) τ := by
    have he : HasDerivAt (fun t ↦ Real.exp (rate * (coeff + 1) * t))
        (rate * (coeff + 1) * Real.exp (rate * (coeff + 1) * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (rate * (coeff + 1))).exp
    exact (he.sub_const 1).const_mul m₀
  have hinner : HasDerivAt
      (fun t ↦ Real.exp (rate * coeff * t) * x - m₀ * (Real.exp (rate * (coeff + 1) * t) - 1))
      (rate * coeff * A * x -
        m₀ * (rate * (coeff + 1) * Real.exp (rate * (coeff + 1) * τ))) τ :=
    (hA.mul_const x).sub hB
  have htime : HasDerivAt (fun t ↦ homRedistSol rate coeff m₀ fInit x t)
      (rate * coeff * A * fInit ξ +
        A * (deriv fInit ξ *
          (rate * coeff * A * x -
            m₀ * (rate * (coeff + 1) * Real.exp (rate * (coeff + 1) * τ))))) τ :=
    (hA.mul ((hf ξ).hasDerivAt.comp τ hinner)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp only [homRedistSol_apply]; rfl)
  have hspace : HasDerivAt
      (fun u ↦ (coeff * u - (coeff + 1) * (m₀ * Real.exp (rate * τ))) *
        homRedistSol rate coeff m₀ fInit u τ)
      (coeff * (A * fInit ξ) + (coeff * x - (coeff + 1) * (m₀ * Real.exp (rate * τ))) *
        (A * (deriv fInit ξ * A))) x := by
    have h1 : HasDerivAt (fun u ↦ coeff * u - (coeff + 1) * (m₀ * Real.exp (rate * τ)))
        coeff x := by
      simpa using ((hasDerivAt_id x).const_mul coeff).sub_const
        ((coeff + 1) * (m₀ * Real.exp (rate * τ)))
    have hin : HasDerivAt (fun u ↦ A * u - B) A x := by
      simpa using ((hasDerivAt_id x).const_mul A).sub_const B
    exact h1.mul (by simpa [homRedistSol_apply, A, B, ξ] using
      ((hf ξ).hasDerivAt.comp x hin).const_mul A)
  have hexp_sum : Real.exp (rate * τ) * A = Real.exp (rate * (coeff + 1) * τ) := by
    dsimp only [A]; rw [← Real.exp_add]; congr 1; ring
  refine htime.congr_deriv ?_
  rw [fpRedistOp_apply, hspace.deriv, ← hexp_sum]; ring

private lemma setIntegral_Ici_eq_univ_of_neg_zero {h : ℝ → ℝ} (hneg : ∀ x < 0, h x = 0) :
    ∫ x in Set.Ici (0 : ℝ), h x = ∫ x : ℝ, h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hneg x (lt_of_not_ge hx)

/-- Conservation of `posMass` along `homRedistSol` for `0 ≤ τ`, `0 ≤ m₀`, `0 ≤ rate`,
`-1 ≤ coeff`. -/
theorem posMass_homRedistSol {rate coeff m₀ τ : ℝ} {fInit : ℝ → ℝ} (hτ : 0 ≤ τ) (hm₀ : 0 ≤ m₀)
    (hrate : 0 ≤ rate) (hcoeff : -1 ≤ coeff) (hsupp : ∀ u < 0, fInit u = 0) :
    posMass (fun x ↦ homRedistSol rate coeff m₀ fInit x τ) = posMass fInit := by
  set A := Real.exp (rate * coeff * τ)
  set B := m₀ * (Real.exp (rate * (coeff + 1) * τ) - 1)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 ≤ B := mul_nonneg hm₀
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hrate (by linarith)) hτ)))
  rw [posMass_apply, posMass_apply, setIntegral_Ici_eq_univ_of_neg_zero fun x hx ↦
    homRedistSol_eq_zero_of_lt_threshold hsupp (lt_of_lt_of_le hx (div_nonneg hB hA.le)),
    setIntegral_Ici_eq_univ_of_neg_zero hsupp]
  simp_rw [homRedistSol_apply]
  change ∫ x : ℝ, A * fInit (A * x - B) = ∫ u : ℝ, fInit u
  rw [integral_const_mul,
    show (fun x : ℝ ↦ fInit (A * x - B)) = fun x : ℝ ↦ (fun y ↦ fInit (y - B)) (A * x) from rfl,
    Measure.integral_comp_mul_left (fun y ↦ fInit (y - B)) A, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hA), integral_sub_right_eq_self fInit B, ← mul_assoc,
    mul_inv_cancel₀ hA.ne', one_mul]

/-- Exponential mean evolution `posMean (homRedistSol · τ) = m₀ * e ^ (rate * τ)`. -/
theorem posMean_homRedistSol {rate coeff m₀ τ : ℝ} {fInit : ℝ → ℝ} (hτ : 0 ≤ τ) (hm₀ : 0 ≤ m₀)
    (hrate : 0 ≤ rate) (hcoeff : -1 ≤ coeff) (hsupp : ∀ u < 0, fInit u = 0)
    (hf : Integrable fInit) (huf : Integrable (fun u ↦ u * fInit u))
    (hmass : posMass fInit = 1) (hmean : posMean fInit = m₀) :
    posMean (fun x ↦ homRedistSol rate coeff m₀ fInit x τ) = m₀ * Real.exp (rate * τ) := by
  set A := Real.exp (rate * coeff * τ)
  set B := m₀ * (Real.exp (rate * (coeff + 1) * τ) - 1)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 ≤ B := mul_nonneg hm₀
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hrate (by linarith)) hτ)))
  rw [posMean_apply, setIntegral_Ici_eq_univ_of_neg_zero fun x hx ↦ by
    rw [homRedistSol_eq_zero_of_lt_threshold hsupp (lt_of_lt_of_le hx (div_nonneg hB hA.le)),
      mul_zero]]
  have hid : (fun x : ℝ ↦ x * homRedistSol rate coeff m₀ fInit x τ) =
      fun x : ℝ ↦ (fun y ↦ y * fInit (y - B)) (A * x) := by
    ext x; dsimp only [A, B]; rw [homRedistSol_apply]; ring
  have hshift : (fun y : ℝ ↦ y * fInit (y - B)) =
      fun y : ℝ ↦ (fun u ↦ u * fInit u + B * fInit u) (y - B) := by ext y; dsimp only; ring
  rw [hid, Measure.integral_comp_mul_left (fun y ↦ y * fInit (y - B)) A, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hA), hshift,
    integral_sub_right_eq_self (fun u ↦ u * fInit u + B * fInit u) B,
    integral_add huf (hf.const_mul B), integral_const_mul,
    ← setIntegral_Ici_eq_univ_of_neg_zero (fun u hu ↦ by rw [hsupp u hu, mul_zero]),
    ← setIntegral_Ici_eq_univ_of_neg_zero hsupp, ← posMean_apply, ← posMass_apply, hmean, hmass]
  have hexp : Real.exp (rate * (coeff + 1) * τ) = A * Real.exp (rate * τ) := by
    dsimp only [A]; rw [← Real.exp_add]; congr 1; ring
  dsimp only [B]; rw [hexp]; field_simp [hA.ne']; ring

private lemma gammaPDFReal_three_one_eq_zero_of_neg {u : ℝ} (hu : u < 0) :
    ProbabilityTheory.gammaPDFReal 3 1 u = 0 := by
  simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hu]

/-- Global differentiability on `ℝ` of `ProbabilityTheory.gammaPDFReal 3 1`. -/
theorem differentiable_gammaPDFReal_three_one :
    Differentiable ℝ (ProbabilityTheory.gammaPDFReal 3 1) := by
  have hform : ∀ x ≥ 0,
      ProbabilityTheory.gammaPDFReal 3 1 x = (1 / 2) * x ^ 2 * Real.exp (-x) := fun x hx ↦ by
    have h := TauCeti.Probability.gammaPDFReal_nat_eq (k := 3) (by decide) (r := 1) hx
    norm_num [Nat.factorial] at h ⊢; exact h
  intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun u hu ↦
        gammaPDFReal_three_one_eq_zero_of_neg hu)
  · refine HasDerivAt.differentiableAt (f' := 0) ?_
    rw [hasDerivAt_iff_tendsto]
    have h0 : ProbabilityTheory.gammaPDFReal 3 1 0 = 0 := by rw [hform 0 le_rfl]; norm_num
    refine squeeze_zero (fun _ ↦ by positivity) (fun u ↦ ?_)
      (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
    simp only [sub_zero, h0, smul_zero, Real.norm_eq_abs]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have habs : |ProbabilityTheory.gammaPDFReal 3 1 u| ≤ u ^ 2 := by
        rcases lt_or_ge u 0 with hlt | hge
        · rw [gammaPDFReal_three_one_eq_zero_of_neg hlt, abs_zero]; exact sq_nonneg u
        · rw [hform u hge, abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg u, Real.exp_pos (-u), Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
      calc |u|⁻¹ * |ProbabilityTheory.gammaPDFReal 3 1 u|
          ≤ |u|⁻¹ * (|u| * |u|) := mul_le_mul_of_nonneg_left
            (habs.trans_eq (by rw [← sq, sq_abs])) (inv_nonneg.mpr (abs_nonneg u))
        _ = |u| := inv_mul_cancel_left₀ (abs_ne_zero.mpr hu) |u|
  · exact (((differentiableAt_id.pow 2).const_mul (1 / 2)).mul
      differentiableAt_id.neg.exp).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun u (hu : 0 < u) ↦ hform u hu.le)

/-- Intended-domain smooth witness for `homRedistSol` on `ProbabilityTheory.gammaPDFReal 3 1`. -/
theorem homRedistSol_gammaPDFReal_three_one {rate coeff τ : ℝ} (hτ : 0 ≤ τ) (hrate : 0 ≤ rate)
    (hcoeff : -1 ≤ coeff) :
    let fInit := ProbabilityTheory.gammaPDFReal 3 1
    (∀ x t, HasDerivAt (fun s ↦ homRedistSol rate coeff 3 fInit x s)
      (fpRedistOp rate coeff (3 * Real.exp (rate * t))
        (fun u ↦ homRedistSol rate coeff 3 fInit u t) x) t) ∧
    (∀ x < 3 * (Real.exp (rate * (coeff + 1) * τ) - 1) / Real.exp (rate * coeff * τ),
      homRedistSol rate coeff 3 fInit x τ = 0) ∧
    posMass (fun x ↦ homRedistSol rate coeff 3 fInit x τ) = 1 ∧
    posMean (fun x ↦ homRedistSol rate coeff 3 fInit x τ) = 3 * Real.exp (rate * τ) := by
  intro fInit
  have hsupp : ∀ u < 0, fInit u = 0 := fun _ hu ↦ gammaPDFReal_three_one_eq_zero_of_neg hu
  have hm : posMass fInit = 1 := posMass_gammaPDFReal (by norm_num) one_pos
  have hmean : posMean fInit = 3 := by
    simpa using posMean_gammaPDFReal (a := 3) (r := 1) (by norm_num) one_pos
  have hf_int : Integrable fInit :=
    TauCeti.Probability.integrable_gammaPDFReal (by norm_num) one_pos
  have huf_int : Integrable (fun u ↦ u * fInit u) := by
    have h4 := TauCeti.Probability.integrable_gammaPDFReal (a := 4) (r := 1) (by norm_num) one_pos
    have hm3 := ProbabilityTheory.measurable_gammaPDFReal 3 1
    refine (h4.const_mul 3).mono' (measurable_id.mul hm3).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rcases lt_or_ge u 0 with hu | hu
    · simp [fInit, ProbabilityTheory.gammaPDFReal, not_le.mpr hu]
    · have h3eq := TauCeti.Probability.gammaPDFReal_nat_eq (k := 3) (by decide) (r := 1) hu
      have h4eq := TauCeti.Probability.gammaPDFReal_nat_eq (k := 4) (by decide) (r := 1) hu
      norm_num [Nat.factorial] at h3eq h4eq
      dsimp only [fInit]; rw [Real.norm_eq_abs, h3eq, h4eq]
      rw [abs_of_nonneg (by positivity)]; linarith [pow_nonneg hu 3, Real.exp_pos (-u)]
  exact ⟨fun x t ↦ hasDerivAt_homRedistSol differentiable_gammaPDFReal_three_one x t,
    fun _ hx ↦ homRedistSol_eq_zero_of_lt_threshold hsupp hx,
    (posMass_homRedistSol hτ (by norm_num) hrate hcoeff hsupp).trans hm,
    posMean_homRedistSol hτ (by norm_num) hrate hcoeff hsupp hf_int huf_int hm hmean⟩

/-! ### Sections 3.2 and 4.2: Quasi-invariant collision scaling and Fokker–Planck operators -/
/-- `O(ε ^ (1 + 2p))` bound on the small-population cutoff integral for bounded densities. -/
theorem abs_setIntegral_cutoff_rpow_le {p ε L : ℝ} {ρ₁ : ℝ → ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hε : 0 ≤ ε) (hρ_int : IntegrableOn (fun x ↦ x ^ (2 * p) * ρ₁ x) (Set.Icc 0 ((1 - p) * ε)))
    (hρ_le : ∀ x ∈ Set.Icc 0 ((1 - p) * ε), |ρ₁ x| ≤ L) :
    |∫ x in Set.Icc 0 ((1 - p) * ε), x ^ (2 * p) * ρ₁ x| ≤
      L * ((1 - p) * ε) ^ (1 + 2 * p) / (1 + 2 * p) := by
  set c := (1 - p) * ε
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr hp₁) hε
  have hL : 0 ≤ L := (abs_nonneg (ρ₁ 0)).trans (hρ_le 0 ⟨le_rfl, hc⟩)
  have hcont : Continuous fun x : ℝ ↦ L * x ^ (2 * p) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))
  have hmono : ∫ x in Set.Icc 0 c, |x ^ (2 * p) * ρ₁ x| ≤ ∫ x in Set.Icc 0 c, L * x ^ (2 * p) :=
    setIntegral_mono_on hρ_int.norm hcont.integrableOn_Icc measurableSet_Icc fun x hx ↦ by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1 _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hρ_le x hx) (Real.rpow_nonneg hx.1 _)
  have hval : ∫ x in Set.Icc 0 c, L * x ^ (2 * p) = L * c ^ (1 + 2 * p) / (1 + 2 * p) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ L * x ^ (1 + 2 * p) / (1 + 2 * p))
        (fun x _ ↦ (((Real.hasDerivAt_rpow_const (p := 1 + 2 * p)
          (Or.inr (by linarith))).const_mul L).div_const (1 + 2 * p)).congr_deriv (by
            have hne : 1 + 2 * p ≠ 0 := by positivity
            rw [show 1 + 2 * p - 1 = 2 * p by ring]; field_simp [hne]))
        (hcont.intervalIntegrable (μ := volume) 0 c), Real.zero_rpow (by positivity)]; ring
  exact le_trans
    (by simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ x ^ (2 * p) * ρ₁ x))
    (hmono.trans_eq hval)

private lemma collPointwise_sub_le {p ε σ M₂ M₃ D u v : ℝ} {φ : ℝ → ℝ} (hp₀ : 0 < p)
    (hε : 0 < ε) (hσ : 0 ≤ σ) (hφ : ContDiff ℝ 3 φ)
    (hM₂ : ∀ z, |deriv (deriv φ) z| ≤ M₂) (hM₃ : ∀ z, |deriv (deriv (deriv φ)) z| ≤ M₃)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let amp := hollingNoiseAmp (ε * σ) v
    let ind := (Set.Ici ((1 - p) * ε)).indicator (fun _ ↦ (1 : ℝ)) u
    let upd := fun η ↦ u + (ε * D / (1 + v)) * u + u ^ p * ind * η
    |(1 / ε) * (interactionFreq v *
        ((2 : ℝ)⁻¹ * (φ (upd (-amp)) - φ u) + (2 : ℝ)⁻¹ * (φ (upd amp) - φ u))) -
        (D * (u * deriv φ u) + (σ / 2) * v * (u ^ (2 * p) * deriv (deriv φ) u))| ≤
      (σ / 2) * M₂ * ε ^ (2 * p) * v + (ε / 2) * M₂ * D ^ 2 * u ^ 2 +
        (2 / 3) * ε ^ 2 * M₃ * |D| ^ 3 * u ^ 3 +
        (2 / 3) * M₃ * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p) := by
  have hM₂₀ : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hM₃₀ : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0)
  have hv1 : 0 < 1 + v := by linarith
  have hε_ne : ε ≠ 0 := hε.ne'
  have hv_mul_inv : (1 + v) * (1 + v)⁻¹ = 1 := mul_inv_cancel₀ hv1.ne'
  have hε_inv : (1 / ε) * ε = 1 := one_div_mul_cancel hε_ne
  intro amp ind upd
  set a := (ε * D / (1 + v)) * u
  set c := (u ^ p * ind) * amp
  have hamp_nn : 0 ≤ amp := by
    dsimp only [amp]; rw [hollingNoiseAmp_apply]; exact Real.sqrt_nonneg _
  have hamp_sq : amp ^ 2 = ε * σ * (v / (1 + v)) := by
    dsimp only [amp]; rw [hollingNoiseAmp_apply, max_eq_left hv, Real.sq_sqrt (by positivity)]
  have hamp_le : amp ≤ Real.sqrt (ε * σ) := by
    dsimp only [amp]; rw [hollingNoiseAmp_apply, max_eq_left hv]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (mul_nonneg hε.le hσ)
      ((div_le_one hv1).mpr (by linarith)))
  have hup2 : (u ^ p) ^ 2 = u ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; congr 1; push_cast; ring
  have hup3 : (u ^ p) ^ 3 = u ^ (3 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; congr 1; push_cast; ring
  have hind2 : ind ^ 2 = ind := by
    by_cases hm : u ∈ Set.Ici ((1 - p) * ε)
    · simp only [ind, Set.indicator_of_mem hm, one_pow]
    · simp only [ind, Set.indicator_of_notMem hm]; ring
  have hfa : (1 / ε) * ((1 + v) * a) = D * u := by
    dsimp only [a]; rw [div_eq_mul_inv]
    calc (1 / ε) * ((1 + v) * (ε * D * (1 + v)⁻¹ * u))
        = D * u * ((1 / ε) * ε) * ((1 + v) * (1 + v)⁻¹) := by ring
      _ = D * u := by rw [hε_inv, hv_mul_inv, mul_one, mul_one]
  have hfc2 : (1 / ε) * ((1 + v) * ((1 / 2) * c ^ 2)) = (σ / 2) * v * (u ^ (2 * p) * ind) := by
    have hstep : c ^ 2 = u ^ (2 * p) * ind * (ε * σ * (v * (1 + v)⁻¹)) := by
      dsimp only [c]
      rw [show (u ^ p * ind * amp) ^ 2 = (u ^ p) ^ 2 * ind ^ 2 * amp ^ 2 by ring,
        hup2, hind2, hamp_sq, div_eq_mul_inv]
    rw [hstep]
    set X := (σ / 2) * v * (u ^ (2 * p) * ind)
    calc (1 / ε) * ((1 + v) * ((1 / 2) * (u ^ (2 * p) * ind * (ε * σ * (v * (1 + v)⁻¹)))))
        = X * ((1 / ε) * ε) * ((1 + v) * (1 + v)⁻¹) := by dsimp only [X]; ring
      _ = X := by rw [hε_inv, hv_mul_inv, mul_one, mul_one]
  set avg := (2 : ℝ)⁻¹ * (φ (u + (a - c)) - φ u) + (2 : ℝ)⁻¹ * (φ (u + (a + c)) - φ u)
  have havg_eq : (2 : ℝ)⁻¹ * (φ (upd (-amp)) - φ u) + (2 : ℝ)⁻¹ * (φ (upd amp) - φ u) = avg := by
    have h1 : upd (-amp) = u + (a - c) := by dsimp only [upd, a, c]; ring
    have h2 : upd amp = u + (a + c) := by dsimp only [upd, a, c]; ring
    dsimp only [avg]; rw [h1, h2]
  have hdecomp : (1 / ε) * (interactionFreq v * avg) -
      (D * (u * deriv φ u) + (σ / 2) * v * (u ^ (2 * p) * deriv (deriv φ) u)) =
      (1 / ε) * (1 + v) * (avg - (a * deriv φ u + (1 / 2) * c ^ 2 * deriv (deriv φ) u)) +
        (σ / 2) * v * ((ind - 1) * u ^ (2 * p) * deriv (deriv φ) u) := by
    rw [interactionFreq_apply]
    linear_combination (deriv φ u) * hfa + (deriv (deriv φ) u) * hfc2
  have hcut : |(σ / 2) * v * ((ind - 1) * u ^ (2 * p) * deriv (deriv φ) u)| ≤
      (σ / 2) * M₂ * ε ^ (2 * p) * v := by
    by_cases hm : u ∈ Set.Ici ((1 - p) * ε)
    · simp only [ind, Set.indicator_of_mem hm, sub_self, zero_mul, mul_zero, abs_zero]; positivity
    · have hul : u ≤ ε := by
        have hlt : u < (1 - p) * ε := not_le.mp hm; nlinarith
      have hrp : u ^ (2 * p) ≤ ε ^ (2 * p) := Real.rpow_le_rpow hu hul (by positivity)
      have hprod : u ^ (2 * p) * |deriv (deriv φ) u| ≤ ε ^ (2 * p) * M₂ :=
        mul_le_mul hrp (hM₂ u) (abs_nonneg _) (by positivity)
      have hind0 : ind = 0 := Set.indicator_of_notMem hm _
      rw [hind0, zero_sub, neg_one_mul, neg_mul, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg hσ zero_le_two), abs_of_nonneg hv, abs_neg, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hu _)]
      calc (σ / 2) * v * (u ^ (2 * p) * |deriv (deriv φ) u|)
          ≤ (σ / 2) * v * (ε ^ (2 * p) * M₂) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (σ / 2) * M₂ * ε ^ (2 * p) * v := by ring
  have hfac : 0 ≤ (1 / ε) * (1 + v) := by positivity
  have htay : (1 / ε) * (1 + v) *
      |avg - (a * deriv φ u + (1 / 2) * c ^ 2 * deriv (deriv φ) u)| ≤
      (1 / ε) * (1 + v) * ((1 / 2) * a ^ 2 * |deriv (deriv φ) u|) +
        (1 / ε) * (1 + v) * ((2 / 3) * M₃ * |a| ^ 3) +
        (1 / ε) * (1 + v) * ((2 / 3) * M₃ * |c| ^ 3) :=
    (mul_le_mul_of_nonneg_left (twoPoint_taylor_sub_le hφ hM₃ u a c) hfac).trans_eq (by ring)
  have hv_inv : (1 + v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ha_sq : (1 / ε) * (1 + v) * ((1 / 2) * a ^ 2 * |deriv (deriv φ) u|) ≤
      (ε / 2) * M₂ * D ^ 2 * u ^ 2 := by
    have h1 : (1 + v) * a ^ 2 ≤ ε ^ 2 * D ^ 2 * u ^ 2 := by
      have heq : (1 + v) * a ^ 2 = (ε ^ 2 * D ^ 2 * u ^ 2) * (1 + v)⁻¹ := by
        dsimp only [a]; rw [div_eq_mul_inv]
        calc (1 + v) * (ε * D * (1 + v)⁻¹ * u) ^ 2
            = (ε ^ 2 * D ^ 2 * u ^ 2) * (1 + v)⁻¹ * ((1 + v) * (1 + v)⁻¹) := by ring
          _ = (ε ^ 2 * D ^ 2 * u ^ 2) * (1 + v)⁻¹ := by rw [hv_mul_inv, mul_one]
      rw [heq]; exact mul_le_of_le_one_right (by positivity) hv_inv
    calc (1 / ε) * (1 + v) * ((1 / 2) * a ^ 2 * |deriv (deriv φ) u|)
        = (1 / 2) * (1 / ε) * ((1 + v) * a ^ 2) * |deriv (deriv φ) u| := by ring
      _ ≤ (1 / 2) * (1 / ε) * (ε ^ 2 * D ^ 2 * u ^ 2) * M₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hM₂ u)
            (abs_nonneg _) (by positivity)
      _ = ((ε / 2) * M₂ * D ^ 2 * u ^ 2) * ((1 / ε) * ε) := by ring
      _ = (ε / 2) * M₂ * D ^ 2 * u ^ 2 := by rw [hε_inv, mul_one]
  have ha_cu : (1 / ε) * (1 + v) * ((2 / 3) * M₃ * |a| ^ 3) ≤
      (2 / 3) * ε ^ 2 * M₃ * |D| ^ 3 * u ^ 3 := by
    have h1 : (1 + v) * |a| ^ 3 ≤ ε ^ 3 * |D| ^ 3 * u ^ 3 := by
      have habs : |a| = ε * |D| * (1 + v)⁻¹ * u := by
        dsimp only [a]
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hε, abs_of_pos hv1, abs_of_nonneg hu,
          div_eq_mul_inv]
      have heq : (1 + v) * |a| ^ 3 = (ε ^ 3 * |D| ^ 3 * u ^ 3) * ((1 + v)⁻¹) ^ 2 := by
        rw [habs]
        calc (1 + v) * (ε * |D| * (1 + v)⁻¹ * u) ^ 3
            = (ε ^ 3 * |D| ^ 3 * u ^ 3) * ((1 + v)⁻¹) ^ 2 * ((1 + v) * (1 + v)⁻¹) := by ring
          _ = (ε ^ 3 * |D| ^ 3 * u ^ 3) * ((1 + v)⁻¹) ^ 2 := by rw [hv_mul_inv, mul_one]
      rw [heq]; exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (inv_nonneg.mpr hv1.le) hv_inv)
    calc (1 / ε) * (1 + v) * ((2 / 3) * M₃ * |a| ^ 3)
        = (2 / 3) * (1 / ε) * M₃ * ((1 + v) * |a| ^ 3) := by ring
      _ ≤ (2 / 3) * (1 / ε) * M₃ * (ε ^ 3 * |D| ^ 3 * u ^ 3) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 / 3) * ε ^ 2 * M₃ * |D| ^ 3 * u ^ 3) * ((1 / ε) * ε) := by ring
      _ = (2 / 3) * ε ^ 2 * M₃ * |D| ^ 3 * u ^ 3 := by rw [hε_inv, mul_one]
  have hc_cu : (1 / ε) * (1 + v) * ((2 / 3) * M₃ * |c| ^ 3) ≤
      (2 / 3) * M₃ * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p) := by
    have hind_le : |ind| ≤ 1 := by
      by_cases hm : u ∈ Set.Ici ((1 - p) * ε)
      · simp [ind, Set.indicator_of_mem hm]
      · simp [ind, Set.indicator_of_notMem hm]
    have hc1 : |c| ≤ u ^ p * amp := by
      dsimp only [c]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu _), abs_of_nonneg hamp_nn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_nonneg hu _) hind_le) hamp_nn
    have hc3 : (1 + v) * |c| ^ 3 ≤ ε * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p) := by
      calc (1 + v) * |c| ^ 3
          ≤ (1 + v) * (u ^ p * amp) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hc1 3) hv1.le
        _ = (1 + v) * (u ^ (3 * p) * (amp ^ 2 * amp)) := by rw [mul_pow, hup3]; ring
        _ ≤ (1 + v) * (u ^ (3 * p) * (ε * σ * (v / (1 + v)) * Real.sqrt (ε * σ))) := by
            rw [hamp_sq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hamp_le (by positivity)) (Real.rpow_nonneg hu _)) hv1.le
        _ = (ε * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p)) * ((1 + v) * (1 + v)⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = ε * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p) := by rw [hv_mul_inv, mul_one]
    calc (1 / ε) * (1 + v) * ((2 / 3) * M₃ * |c| ^ 3)
        = (2 / 3) * (1 / ε) * M₃ * ((1 + v) * |c| ^ 3) := by ring
      _ ≤ (2 / 3) * (1 / ε) * M₃ * (ε * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p)) :=
          mul_le_mul_of_nonneg_left hc3 (by positivity)
      _ = ((2 / 3) * M₃ * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p)) * ((1 / ε) * ε) := by ring
      _ = (2 / 3) * M₃ * σ * Real.sqrt (ε * σ) * v * u ^ (3 * p) := by rw [hε_inv, mul_one]
  rw [havg_eq, hdecomp]
  have htri := abs_add_le
    ((1 / ε) * (1 + v) * (avg - (a * deriv φ u + (1 / 2) * c ^ 2 * deriv (deriv φ) u)))
    ((σ / 2) * v * ((ind - 1) * u ^ (2 * p) * deriv (deriv φ) u))
  rw [abs_mul, abs_of_nonneg hfac] at htri; linarith

private lemma tendsto_collErr_zero {p σ c₁ c₂ c₃ c₄ : ℝ} (hp : 0 < p) :
    Filter.Tendsto
      (fun ε : ℝ ↦ c₁ * ε ^ (2 * p) + c₂ * ε + c₃ * ε ^ 2 + c₄ * Real.sqrt (ε * σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ c₁ * ε ^ (2 * p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hq : 0 < 2 * p := by positivity
    simpa [Real.zero_rpow hq.ne'] using
      (((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr hq.le)).tendsto.const_mul c₁).mono_left
        nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ c₂ * ε + c₃ * ε ^ 2 + c₄ * Real.sqrt (ε * σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ ↦ c₂ * ε + c₃ * ε ^ 2 + c₄ * Real.sqrt (ε * σ)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa [add_assoc] using h1.add h2

/-- Explicit remainder bound for the rescaled interspecific prey collision operator. -/
theorem weakPreyCollOp_scaling_sub_le {p β σ₁ M₂ M₃ ε : ℝ} {φ : ℝ → ℝ} {f₁ f₂ : Measure ℝ}
    [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂] (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hσ₁ : 0 ≤ σ₁) (hφ : ContDiff ℝ 3 φ) (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂)
    (hM₃ : ∀ x, |deriv (deriv (deriv φ)) x| ≤ M₃) (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x)
    (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_3 : Integrable (· ^ 3) f₁) (hf₂_3 : Integrable (· ^ 3) f₂)
    (hε : 0 < ε) :
    |(1 / ε) * weakPreyCollOp p ε (ε * β) (hollingNoiseMeasure (ε * σ₁)) φ f₁ f₂ -
        (-β * (∫ x, x * deriv φ x ∂f₁) * (∫ y, y ∂f₂) +
          (σ₁ / 2) * (∫ x, x ^ (2 * p) * deriv (deriv φ) x ∂f₁) * (∫ y, y ∂f₂))| ≤
      (σ₁ / 2) * M₂ * ε ^ (2 * p) * (∫ y, y ∂f₂) +
        (ε / 2) * M₂ * β ^ 2 * (∫ x, x ^ 2 ∂f₁) * (∫ y, y ^ 2 ∂f₂) +
        (2 / 3) * ε ^ 2 * M₃ * |β| ^ 3 * (∫ x, x ^ 3 ∂f₁) * (∫ y, y ^ 3 ∂f₂) +
        (2 / 3) * M₃ * σ₁ * Real.sqrt (ε * σ₁) * (∫ x, x ^ (3 * p) ∂f₁) * (∫ y, y ∂f₂) := by
  have hM₂₀ : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  obtain ⟨hφ₂, _, _⟩ := contDiff_three_unpack hφ
  obtain ⟨hd₀, hd₁, hc₂⟩ := contDiff_two_unpack hφ₂
  obtain ⟨hf₁_1, hf₁_2, hf₁_2p, hf₁_3p⟩ := integrable_moments_of_cube hf₁_nn hf₁_3 hp₀ hp₁
  obtain ⟨hf₂_1, hf₂_2, _, _⟩ := integrable_moments_of_cube hf₂_nn hf₂_3 hp₀ hp₁
  have hxd : Integrable (fun x ↦ x * deriv φ x) f₁ :=
    ((hf₁_1.norm.const_mul |deriv φ 0|).add (hf₁_2.const_mul M₂)).mono'
      (measurable_id.mul hd₁.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, Real.norm_eq_abs]
        nlinarith [abs_deriv_le_linear hφ₂ hM₂ x, abs_nonneg x, sq_abs x])
  have hx2pd : Integrable (fun x ↦ x ^ (2 * p) * deriv (deriv φ) x) f₁ :=
    (hf₁_2p.norm.mul_const M₂).mono'
      ((measurable_id.pow_const (2 * p)).mul hc₂.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM₂ x) (abs_nonneg _))
  let g₁ : ℝ → ℝ := fun x ↦ -β * (x * deriv φ x) + (σ₁ / 2) * (x ^ (2 * p) * deriv (deriv φ) x)
  have hg₁ : Integrable g₁ f₁ := (hxd.const_mul (-β)).add (hx2pd.const_mul (σ₁ / 2))
  let A : ℝ → ℝ → ℝ := fun x y ↦ (1 / ε) * (interactionFreq y *
    ((2 : ℝ)⁻¹ * (φ (microPreyUpdate p ε 1 (ε * β) x y (-hollingNoiseAmp (ε * σ₁) y)) - φ x) +
      (2 : ℝ)⁻¹ * (φ (microPreyUpdate p ε 1 (ε * β) x y (hollingNoiseAmp (ε * σ₁) y)) - φ x)))
  let B : ℝ → ℝ → ℝ := fun x y ↦ g₁ x * y
  let E : ℝ → ℝ → ℝ := fun x y ↦
    ((σ₁ / 2) * M₂ * ε ^ (2 * p) + (2 / 3) * M₃ * σ₁ * Real.sqrt (ε * σ₁) * x ^ (3 * p)) * y +
      ((ε / 2) * M₂ * β ^ 2 * x ^ 2) * y ^ 2 + ((2 / 3) * ε ^ 2 * M₃ * |β| ^ 3 * x ^ 3) * y ^ 3
  have hamp_m : Measurable (hollingNoiseAmp (ε * σ₁)) := by rw [hollingNoiseAmp_def]; fun_prop
  have hupd_m : ∀ s : ℝ, Measurable (fun q : ℝ × ℝ ↦
      microPreyUpdate p ε 1 (ε * β) q.1 q.2 (s * hollingNoiseAmp (ε * σ₁) q.2)) := fun s ↦ by
    have hEq : (fun q : ℝ × ℝ ↦
        microPreyUpdate p ε 1 (ε * β) q.1 q.2 (s * hollingNoiseAmp (ε * σ₁) q.2)) =
        fun q : ℝ × ℝ ↦ q.1 - (ε * β * (q.2 / (1 + q.2))) * q.1 +
          (q.1 / 1) ^ p * (Set.Ici ((1 - p) * ε)).indicator (fun _ ↦ (1 : ℝ)) q.1 *
            (s * hollingNoiseAmp (ε * σ₁) q.2) := by
      ext ⟨x, y⟩; simp [microPreyUpdate_apply, hollingPreyResponse_apply]
    rw [hEq]
    refine ((measurable_fst.sub ((measurable_const.mul
      (measurable_snd.div (measurable_const.add measurable_snd))).mul measurable_fst)).add ?_)
    exact (((measurable_fst.div_const 1).pow_const p).mul
      ((measurable_const.indicator measurableSet_Ici).comp measurable_fst)).mul
      (measurable_const.mul (hamp_m.comp measurable_snd))
  have hAm : Measurable (Function.uncurry A) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦
        φ (microPreyUpdate p ε 1 (ε * β) q.1 q.2 (-hollingNoiseAmp (ε * σ₁) q.2))) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          microPreyUpdate p ε 1 (ε * β) q.1 q.2 (-hollingNoiseAmp (ε * σ₁) q.2)) := by
        simpa only [neg_one_mul] using hupd_m (-1)
      exact hd₀.continuous.measurable.comp hm
    have h2 : Measurable (fun q : ℝ × ℝ ↦
        φ (microPreyUpdate p ε 1 (ε * β) q.1 q.2 (hollingNoiseAmp (ε * σ₁) q.2))) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          microPreyUpdate p ε 1 (ε * β) q.1 q.2 (hollingNoiseAmp (ε * σ₁) q.2)) := by
        simpa only [one_mul] using hupd_m 1
      exact hd₀.continuous.measurable.comp hm
    have hφ1 : Measurable (fun q : ℝ × ℝ ↦ φ q.1) :=
      hd₀.continuous.measurable.comp measurable_fst
    have hfreq : Measurable (fun q : ℝ × ℝ ↦ interactionFreq q.2) := by
      rw [interactionFreq_def]; fun_prop
    exact measurable_const.mul (hfreq.mul
      ((measurable_const.mul (h1.sub hφ1)).add (measurable_const.mul (h2.sub hφ1))))
  have hE_eval : ∀ x, ∫ y, E x y ∂f₂ =
      ((σ₁ / 2) * M₂ * ε ^ (2 * p) + (2 / 3) * M₃ * σ₁ * Real.sqrt (ε * σ₁) * x ^ (3 * p)) *
        (∫ y, y ∂f₂) +
      ((ε / 2) * M₂ * β ^ 2 * ∫ y, y ^ 2 ∂f₂) * x ^ 2 +
      ((2 / 3) * ε ^ 2 * M₃ * |β| ^ 3 * ∫ y, y ^ 3 ∂f₂) * x ^ 3 := fun x ↦ by
    dsimp only [E]
    rw [integral_add3 (hf₂_1.const_mul _) (hf₂_2.const_mul _) (hf₂_3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]; ring
  have hsub : ∀ᵐ x ∂f₁, ∀ᵐ y ∂f₂, |A x y - B x y| ≤ E x y :=
    hf₁_nn.mono fun x hx ↦ hf₂_nn.mono fun y hy ↦ by
      have hpt := collPointwise_sub_le (p := p) (ε := ε) (σ := σ₁) (D := -β * y)
        hp₀ hε hσ₁ hφ hM₂ hM₃ hx hy
      have hupd_eq : ∀ η, microPreyUpdate p ε 1 (ε * β) x y η =
          x + (ε * (-β * y) / (1 + y)) * x +
            x ^ p * (Set.Ici ((1 - p) * ε)).indicator (fun _ ↦ (1 : ℝ)) x * η := fun η ↦ by
        rw [microPreyUpdate_apply, hollingPreyResponse_apply, div_one]; ring
      have hd_abs : |-β * y| ^ 3 = |β| ^ 3 * y ^ 3 := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hy, mul_pow]
      dsimp only [A, B, g₁, E]
      simp_rw [hupd_eq]; rw [hd_abs] at hpt
      refine le_trans (le_of_eq_of_le ?_ hpt) (le_of_eq ?_)
      · congr 1; ring
      · ring
  have hA_eq : (1 / ε) * weakPreyCollOp p ε (ε * β) (hollingNoiseMeasure (ε * σ₁)) φ f₁ f₂ =
      ∫ x, ∫ y, A x y ∂f₂ ∂f₁ := by
    rw [weakPreyCollOp_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [A]; rw [integral_hollingNoiseMeasure, smul_eq_mul, smul_eq_mul])
  have hB_in_eq : ∀ x, ∫ y, B x y ∂f₂ = g₁ x * ∫ y, y ∂f₂ := fun x ↦
    integral_const_mul (g₁ x) (fun y ↦ y)
  have hB_eq : ∫ x, ∫ y, B x y ∂f₂ ∂f₁ =
      -β * (∫ x, x * deriv φ x ∂f₁) * (∫ y, y ∂f₂) +
        (σ₁ / 2) * (∫ x, x ^ (2 * p) * deriv (deriv φ) x ∂f₁) * (∫ y, y ∂f₂) := by
    simp_rw [hB_in_eq]; rw [integral_mul_const]; dsimp only [g₁]
    rw [integral_add (hxd.const_mul _) (hx2pd.const_mul _),
      integral_const_mul, integral_const_mul]; ring
  have hu_int : Integrable (fun x ↦ ((σ₁ / 2) * M₂ * ε ^ (2 * p) +
      (2 / 3) * M₃ * σ₁ * Real.sqrt (ε * σ₁) * x ^ (3 * p)) * (∫ y, y ∂f₂)) f₁ :=
    ((integrable_const _).add (hf₁_3p.const_mul _)).mul_const _
  have hE_eq : ∫ x, ∫ y, E x y ∂f₂ ∂f₁ =
      (σ₁ / 2) * M₂ * ε ^ (2 * p) * (∫ y, y ∂f₂) +
        (ε / 2) * M₂ * β ^ 2 * (∫ x, x ^ 2 ∂f₁) * (∫ y, y ^ 2 ∂f₂) +
        (2 / 3) * ε ^ 2 * M₃ * |β| ^ 3 * (∫ x, x ^ 3 ∂f₁) * (∫ y, y ^ 3 ∂f₂) +
        (2 / 3) * M₃ * σ₁ * Real.sqrt (ε * σ₁) * (∫ x, x ^ (3 * p) ∂f₁) * (∫ y, y ∂f₂) := by
    simp_rw [hE_eval]
    rw [integral_add3 hu_int (hf₁_2.const_mul _) (hf₁_3.const_mul _),
      integral_mul_const, integral_add (integrable_const _) (hf₁_3p.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul]; ring
  rw [hA_eq, ← hB_eq, ← hE_eq]
  exact abs_double_integral_sub_le hAm (fun x ↦ hf₂_1.const_mul (g₁ x))
    (by simp_rw [hB_in_eq]; exact hg₁.mul_const _)
    (fun x ↦ ((hf₂_1.const_mul _).add (hf₂_2.const_mul _)).add (hf₂_3.const_mul _))
    (by simp_rw [hE_eval]; exact (hu_int.add (hf₁_2.const_mul _)).add (hf₁_3.const_mul _)) hsub

/-- Quasi-invariant scaling limit of `weakPreyCollOp` as `ε → 0⁺`. -/
theorem tendsto_weakPreyCollOp_scaling {p β σ₁ M₂ M₃ : ℝ} {φ : ℝ → ℝ} {f₁ f₂ : Measure ℝ}
    [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂] (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hσ₁ : 0 ≤ σ₁) (hφ : ContDiff ℝ 3 φ) (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂)
    (hM₃ : ∀ x, |deriv (deriv (deriv φ)) x| ≤ M₃) (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x)
    (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y) (hf₁_3 : Integrable (· ^ 3) f₁) (hf₂_3 : Integrable (· ^ 3) f₂) :
    Filter.Tendsto
      (fun ε ↦ (1 / ε) * weakPreyCollOp p ε (ε * β) (hollingNoiseMeasure (ε * σ₁)) φ f₁ f₂)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-β * (∫ x, x * deriv φ x ∂f₁) * (∫ y, y ∂f₂) +
        (σ₁ / 2) * (∫ x, x ^ (2 * p) * deriv (deriv φ) x ∂f₁) * (∫ y, y ∂f₂))) := by
  have herr := tendsto_collErr_zero (p := p) (σ := σ₁)
    (c₁ := (σ₁ / 2) * M₂ * ∫ y, y ∂f₂)
    (c₂ := (1 / 2) * M₂ * β ^ 2 * (∫ x, x ^ 2 ∂f₁) * (∫ y, y ^ 2 ∂f₂))
    (c₃ := (2 / 3) * M₃ * |β| ^ 3 * (∫ x, x ^ 3 ∂f₁) * (∫ y, y ^ 3 ∂f₂))
    (c₄ := (2 / 3) * M₃ * σ₁ * (∫ x, x ^ (3 * p) ∂f₁) * (∫ y, y ∂f₂)) hp₀
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp herr δ hδ] with ε hε hεB
  rw [Real.dist_eq] at hεB ⊢; rw [sub_zero] at hεB
  have hb := weakPreyCollOp_scaling_sub_le (β := β) hp₀ hp₁ hσ₁ hφ hM₂ hM₃
    hf₁_nn hf₂_nn hf₁_3 hf₂_3 hε
  exact lt_of_le_of_lt (hb.trans_eq (by ring)) ((le_abs_self _).trans_lt hεB)

/-- Sign-discrepancy witness on `ProbabilityTheory.gammaMeasure 1 1` with `φ = id` under Table 1:
the rescaled prey collision operator converges to `-1 / 2`, strictly differing from `+1 / 2` on
line 546 of `Kinetic-Lotka-Volterra.tex`. -/
theorem prey_scaling_drift_sign_discrepancy {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    let f := ProbabilityTheory.gammaMeasure 1 1
    Filter.Tendsto
      (fun ε ↦ (1 / ε) * weakPreyCollOp p ε (ε * table1Beta)
        (hollingNoiseMeasure (ε * table1Sigma1)) id f f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 2)) ∧
    -table1Beta * (∫ x, x * deriv id x ∂f) * (∫ y, y ∂f) ≠
      table1Beta * (∫ x, x * deriv id x ∂f) * (∫ y, y ∂f) := by
  intro f
  have hpf : IsProbabilityMeasure f :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hnn : ∀ᵐ x ∂f, 0 ≤ x := (TauCeti.Probability.ae_pos_gammaMeasure 1 1).mono fun _ hx ↦ hx.le
  have h3 : Integrable (· ^ 3) f :=
    TauCeti.Probability.integrable_pow_gammaMeasure one_pos one_pos 3
  have hm : ∫ x, x ∂f = 1 := by
    rw [TauCeti.Probability.integral_id_gammaMeasure one_pos one_pos, div_one]
  have ht := tendsto_weakPreyCollOp_scaling (β := table1Beta) (σ₁ := table1Sigma1)
    (M₂ := 0) (M₃ := 0) hp₀ hp₁ (by norm_num [table1Sigma1_eq]) contDiff_id
    (fun _ ↦ by simp) (fun _ ↦ by simp) hnn hnn h3 h3
  have hlim : -table1Beta * (∫ x, x * deriv id x ∂f) * (∫ y, y ∂f) +
      (table1Sigma1 / 2) * (∫ x, x ^ (2 * p) * deriv (deriv id) x ∂f) * (∫ y, y ∂f) = -1 / 2 := by
    simp [hm, table1Beta_eq]; norm_num
  rw [hlim] at ht; refine ⟨ht, ?_⟩; simp [hm, table1Beta_eq]; norm_num

/-- Explicit remainder bound for the rescaled interspecific predator collision operator. -/
theorem weakPredatorCollOp_scaling_sub_le {p γ μ σ₂ M₂ M₃ ε : ℝ} {ψ : ℝ → ℝ}
    {f₁ f₂ : Measure ℝ} [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂]
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hσ₂ : 0 ≤ σ₂) (hψ : ContDiff ℝ 3 ψ)
    (hM₂ : ∀ y, |deriv (deriv ψ) y| ≤ M₂) (hM₃ : ∀ y, |deriv (deriv (deriv ψ)) y| ≤ M₃)
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y)
    (hf₁_3 : Integrable (· ^ 3) f₁) (hf₂_3 : Integrable (· ^ 3) f₂) (hε : 0 < ε) :
    |(1 / ε) * weakPredatorCollOp p ε (ε * γ) μ (hollingNoiseMeasure (ε * σ₂)) ψ f₁ f₂ -
        (γ * (∫ x, (x - μ) ∂f₁) * (∫ y, y * deriv ψ y ∂f₂) +
          (σ₂ / 2) * (∫ x, x ∂f₁) * (∫ y, y ^ (2 * p) * deriv (deriv ψ) y ∂f₂))| ≤
      (σ₂ / 2) * M₂ * ε ^ (2 * p) * (∫ x, x ∂f₁) +
        (ε / 2) * M₂ * γ ^ 2 * (∫ x, (x - μ) ^ 2 ∂f₁) * (∫ y, y ^ 2 ∂f₂) +
        (2 / 3) * ε ^ 2 * M₃ * |γ| ^ 3 * (∫ x, |x - μ| ^ 3 ∂f₁) * (∫ y, y ^ 3 ∂f₂) +
        (2 / 3) * M₃ * σ₂ * Real.sqrt (ε * σ₂) * (∫ x, x ∂f₁) * (∫ y, y ^ (3 * p) ∂f₂) := by
  have hM₂₀ : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  obtain ⟨hψ₂, _, _⟩ := contDiff_three_unpack hψ
  obtain ⟨hd₀, hd₁, hc₂⟩ := contDiff_two_unpack hψ₂
  obtain ⟨hf₁_1, hf₁_2, _, _⟩ := integrable_moments_of_cube hf₁_nn hf₁_3 hp₀ hp₁
  obtain ⟨hf₂_1, hf₂_2, hf₂_2p, hf₂_3p⟩ := integrable_moments_of_cube hf₂_nn hf₂_3 hp₀ hp₁
  have hx_sub : Integrable (fun x ↦ x - μ) f₁ := hf₁_1.sub (integrable_const μ)
  have hx_sub2 : Integrable (fun x ↦ (x - μ) ^ 2) f₁ := by
    have hEq : (fun x ↦ (x - μ) ^ 2) = fun x ↦ (x ^ 2 - 2 * μ * x) + μ ^ 2 := by ext x; ring
    rw [hEq]; exact (hf₁_2.sub (hf₁_1.const_mul _)).add (integrable_const _)
  have hx_sub3 : Integrable (fun x ↦ |x - μ| ^ 3) f₁ := by
    have hm_abs : Measurable (fun x : ℝ ↦ |x - μ| ^ 3) := by fun_prop
    exact ((hf₁_3.norm.add (integrable_const (|μ| ^ 3))).const_mul 4).mono'
      hm_abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        have h1 : |x - μ| ≤ |x| + |μ| := abs_sub x μ
        have h2 : |x - μ| ^ 3 ≤ (|x| + |μ|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
        have h3 : (|x| + |μ|) ^ 3 ≤ 4 * (|x| ^ 3 + |μ| ^ 3) := by
          nlinarith [sq_nonneg (|x| - |μ|), abs_nonneg x, abs_nonneg μ]
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3),
          Pi.add_apply, Real.norm_eq_abs, abs_pow]; change |x - μ| ^ 3 ≤ _; linarith)
  have hyd : Integrable (fun y ↦ y * deriv ψ y) f₂ :=
    ((hf₂_1.norm.const_mul |deriv ψ 0|).add (hf₂_2.const_mul M₂)).mono'
      (measurable_id.mul hd₁.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, Real.norm_eq_abs]
        nlinarith [abs_deriv_le_linear hψ₂ hM₂ y, abs_nonneg y, sq_abs y])
  have hy2pd : Integrable (fun y ↦ y ^ (2 * p) * deriv (deriv ψ) y) f₂ :=
    (hf₂_2p.norm.mul_const M₂).mono'
      ((measurable_id.pow_const (2 * p)).mul hc₂.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM₂ y) (abs_nonneg _))
  let A : ℝ → ℝ → ℝ := fun x y ↦ (1 / ε) * (interactionFreq x * ((2 : ℝ)⁻¹ *
    (ψ (microPredatorUpdate p ε 1 (ε * γ) μ x y (-hollingNoiseAmp (ε * σ₂) x)) - ψ y) +
    (2 : ℝ)⁻¹ * (ψ (microPredatorUpdate p ε 1 (ε * γ) μ x y (hollingNoiseAmp (ε * σ₂) x)) - ψ y)))
  let B : ℝ → ℝ → ℝ := fun x y ↦
    γ * (x - μ) * (y * deriv ψ y) + (σ₂ / 2) * x * (y ^ (2 * p) * deriv (deriv ψ) y)
  let E : ℝ → ℝ → ℝ := fun x y ↦
    (σ₂ / 2) * M₂ * ε ^ (2 * p) * x + (ε / 2) * M₂ * γ ^ 2 * (x - μ) ^ 2 * y ^ 2 +
      (2 / 3) * ε ^ 2 * M₃ * |γ| ^ 3 * |x - μ| ^ 3 * y ^ 3 +
      (2 / 3) * M₃ * σ₂ * Real.sqrt (ε * σ₂) * x * y ^ (3 * p)
  have hamp_m : Measurable (hollingNoiseAmp (ε * σ₂)) := by rw [hollingNoiseAmp_def]; fun_prop
  have hupd_m : ∀ s : ℝ, Measurable (fun q : ℝ × ℝ ↦
      microPredatorUpdate p ε 1 (ε * γ) μ q.1 q.2
        (s * hollingNoiseAmp (ε * σ₂) q.1)) := fun s ↦ by
    have hEq : (fun q : ℝ × ℝ ↦
        microPredatorUpdate p ε 1 (ε * γ) μ q.1 q.2 (s * hollingNoiseAmp (ε * σ₂) q.1)) =
        fun q : ℝ × ℝ ↦ q.2 + (ε * γ * ((q.1 - μ) / (1 + q.1))) * q.2 +
          (q.2 / 1) ^ p * (Set.Ici ((1 - p) * ε)).indicator (fun _ ↦ (1 : ℝ)) q.2 *
            (s * hollingNoiseAmp (ε * σ₂) q.1) := by
      ext ⟨x, y⟩; simp [microPredatorUpdate_apply, hollingPredatorResponse_apply]
    rw [hEq]
    refine ((measurable_snd.add ((measurable_const.mul
      ((measurable_fst.sub_const μ).div (measurable_const.add measurable_fst))).mul
      measurable_snd)).add ?_)
    exact (((measurable_snd.div_const 1).pow_const p).mul
      ((measurable_const.indicator measurableSet_Ici).comp measurable_snd)).mul
      (measurable_const.mul (hamp_m.comp measurable_fst))
  have hAm : Measurable (Function.uncurry A) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦
        ψ (microPredatorUpdate p ε 1 (ε * γ) μ q.1 q.2 (-hollingNoiseAmp (ε * σ₂) q.1))) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          microPredatorUpdate p ε 1 (ε * γ) μ q.1 q.2 (-hollingNoiseAmp (ε * σ₂) q.1)) := by
        simpa only [neg_one_mul] using hupd_m (-1)
      exact hd₀.continuous.measurable.comp hm
    have h2 : Measurable (fun q : ℝ × ℝ ↦
        ψ (microPredatorUpdate p ε 1 (ε * γ) μ q.1 q.2 (hollingNoiseAmp (ε * σ₂) q.1))) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          microPredatorUpdate p ε 1 (ε * γ) μ q.1 q.2 (hollingNoiseAmp (ε * σ₂) q.1)) := by
        simpa only [one_mul] using hupd_m 1
      exact hd₀.continuous.measurable.comp hm
    have hψ2 : Measurable (fun q : ℝ × ℝ ↦ ψ q.2) :=
      hd₀.continuous.measurable.comp measurable_snd
    have hfreq : Measurable (fun q : ℝ × ℝ ↦ interactionFreq q.1) := by
      rw [interactionFreq_def]; fun_prop
    exact measurable_const.mul (hfreq.mul
      ((measurable_const.mul (h1.sub hψ2)).add (measurable_const.mul (h2.sub hψ2))))
  have hB_eval : ∀ x, ∫ y, B x y ∂f₂ = γ * (∫ y, y * deriv ψ y ∂f₂) * (x - μ) +
      (σ₂ / 2) * (∫ y, y ^ (2 * p) * deriv (deriv ψ) y ∂f₂) * x := fun x ↦ by
    dsimp only [B]
    rw [integral_add (hyd.const_mul _) (hy2pd.const_mul _),
      integral_const_mul, integral_const_mul]; ring
  have hE_eval : ∀ x, ∫ y, E x y ∂f₂ =
      ((σ₂ / 2) * M₂ * ε ^ (2 * p)) * x +
        ((ε / 2) * M₂ * γ ^ 2 * ∫ y, y ^ 2 ∂f₂) * (x - μ) ^ 2 +
        ((2 / 3) * ε ^ 2 * M₃ * |γ| ^ 3 * ∫ y, y ^ 3 ∂f₂) * |x - μ| ^ 3 +
        ((2 / 3) * M₃ * σ₂ * Real.sqrt (ε * σ₂) * ∫ y, y ^ (3 * p) ∂f₂) * x := fun x ↦ by
    dsimp only [E]
    rw [integral_add4 (integrable_const _) (hf₂_2.const_mul _) (hf₂_3.const_mul _)
        (hf₂_3p.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul]; ring
  have hsub : ∀ᵐ x ∂f₁, ∀ᵐ y ∂f₂, |A x y - B x y| ≤ E x y :=
    hf₁_nn.mono fun x hx ↦ hf₂_nn.mono fun y hy ↦ by
      have hpt := collPointwise_sub_le (p := p) (ε := ε) (σ := σ₂) (D := γ * (x - μ))
        hp₀ hε hσ₂ hψ hM₂ hM₃ hy hx
      have hupd_eq : ∀ η, microPredatorUpdate p ε 1 (ε * γ) μ x y η =
          y + (ε * (γ * (x - μ)) / (1 + x)) * y +
            y ^ p * (Set.Ici ((1 - p) * ε)).indicator (fun _ ↦ (1 : ℝ)) y * η := fun η ↦ by
        rw [microPredatorUpdate_apply, hollingPredatorResponse_apply, div_one]; ring
      have hd_abs : |γ * (x - μ)| ^ 3 = |γ| ^ 3 * |x - μ| ^ 3 := by rw [abs_mul, mul_pow]
      dsimp only [A, B, E]; simp_rw [hupd_eq]; rw [hd_abs] at hpt
      refine le_trans (le_of_eq_of_le ?_ hpt) (le_of_eq ?_)
      · rfl
      · ring
  have hA_eq : (1 / ε) * weakPredatorCollOp p ε (ε * γ) μ (hollingNoiseMeasure (ε * σ₂)) ψ f₁ f₂ =
      ∫ x, ∫ y, A x y ∂f₂ ∂f₁ := by
    rw [weakPredatorCollOp_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [A]; rw [integral_hollingNoiseMeasure, smul_eq_mul, smul_eq_mul])
  have hB_eq : ∫ x, ∫ y, B x y ∂f₂ ∂f₁ =
      γ * (∫ x, (x - μ) ∂f₁) * (∫ y, y * deriv ψ y ∂f₂) +
        (σ₂ / 2) * (∫ x, x ∂f₁) * (∫ y, y ^ (2 * p) * deriv (deriv ψ) y ∂f₂) := by
    simp_rw [hB_eval]
    rw [integral_add (hx_sub.const_mul _) (hf₁_1.const_mul _),
      integral_const_mul, integral_const_mul]; ring
  have hE_eq : ∫ x, ∫ y, E x y ∂f₂ ∂f₁ =
      (σ₂ / 2) * M₂ * ε ^ (2 * p) * (∫ x, x ∂f₁) +
        (ε / 2) * M₂ * γ ^ 2 * (∫ x, (x - μ) ^ 2 ∂f₁) * (∫ y, y ^ 2 ∂f₂) +
        (2 / 3) * ε ^ 2 * M₃ * |γ| ^ 3 * (∫ x, |x - μ| ^ 3 ∂f₁) * (∫ y, y ^ 3 ∂f₂) +
        (2 / 3) * M₃ * σ₂ * Real.sqrt (ε * σ₂) * (∫ x, x ∂f₁) * (∫ y, y ^ (3 * p) ∂f₂) := by
    simp_rw [hE_eval]
    rw [integral_add4 (hf₁_1.const_mul _) (hx_sub2.const_mul _) (hx_sub3.const_mul _)
        (hf₁_1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  rw [hA_eq, ← hB_eq, ← hE_eq]
  exact abs_double_integral_sub_le hAm
    (fun x ↦ (hyd.const_mul _).add (hy2pd.const_mul _))
    (by simp_rw [hB_eval]; exact (hx_sub.const_mul _).add (hf₁_1.const_mul _))
    (fun _ ↦ (((integrable_const _).add (hf₂_2.const_mul _)).add (hf₂_3.const_mul _)).add
      (hf₂_3p.const_mul _))
    (by simp_rw [hE_eval]; exact (((hf₁_1.const_mul _).add (hx_sub2.const_mul _)).add
      (hx_sub3.const_mul _)).add (hf₁_1.const_mul _)) hsub

/-- Quasi-invariant scaling limit of `weakPredatorCollOp` as `ε → 0⁺`. -/
theorem tendsto_weakPredatorCollOp_scaling {p γ μ σ₂ M₂ M₃ : ℝ} {ψ : ℝ → ℝ}
    {f₁ f₂ : Measure ℝ} [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂]
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hσ₂ : 0 ≤ σ₂) (hψ : ContDiff ℝ 3 ψ)
    (hM₂ : ∀ y, |deriv (deriv ψ) y| ≤ M₂) (hM₃ : ∀ y, |deriv (deriv (deriv ψ)) y| ≤ M₃)
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₂_nn : ∀ᵐ y ∂f₂, 0 ≤ y)
    (hf₁_3 : Integrable (· ^ 3) f₁) (hf₂_3 : Integrable (· ^ 3) f₂) :
    Filter.Tendsto
      (fun ε ↦ (1 / ε) * weakPredatorCollOp p ε (ε * γ) μ (hollingNoiseMeasure (ε * σ₂)) ψ f₁ f₂)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (γ * (∫ x, (x - μ) ∂f₁) * (∫ y, y * deriv ψ y ∂f₂) +
        (σ₂ / 2) * (∫ x, x ∂f₁) * (∫ y, y ^ (2 * p) * deriv (deriv ψ) y ∂f₂))) := by
  have herr := tendsto_collErr_zero (p := p) (σ := σ₂)
    (c₁ := (σ₂ / 2) * M₂ * ∫ x, x ∂f₁)
    (c₂ := (1 / 2) * M₂ * γ ^ 2 * (∫ x, (x - μ) ^ 2 ∂f₁) * (∫ y, y ^ 2 ∂f₂))
    (c₃ := (2 / 3) * M₃ * |γ| ^ 3 * (∫ x, |x - μ| ^ 3 ∂f₁) * (∫ y, y ^ 3 ∂f₂))
    (c₄ := (2 / 3) * M₃ * σ₂ * (∫ x, x ∂f₁) * (∫ y, y ^ (3 * p) ∂f₂)) hp₀
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp herr δ hδ] with ε hε hεB
  rw [Real.dist_eq] at hεB ⊢; rw [sub_zero] at hεB
  have hb := weakPredatorCollOp_scaling_sub_le (γ := γ) (μ := μ) hp₀ hp₁ hσ₂ hψ hM₂ hM₃
    hf₁_nn hf₂_nn hf₁_3 hf₂_3 hε
  exact lt_of_le_of_lt (hb.trans_eq (by ring)) ((le_abs_self _).trans_lt hεB)

/-- Quasi-invariant scaling limit of `weakIntraPreyCollOp` (`p = 1 / 2`) as `ε → 0⁺`. -/
theorem tendsto_weakIntraPreyCollOp_scaling {α K σ₁ M₂ M₃ : ℝ} {φ : ℝ → ℝ} {f₁ : Measure ℝ}
    [IsProbabilityMeasure f₁] (hσ₁ : 0 ≤ σ₁) (hφ : ContDiff ℝ 3 φ)
    (hM₂ : ∀ x, |deriv (deriv φ) x| ≤ M₂) (hM₃ : ∀ x, |deriv (deriv (deriv φ)) x| ≤ M₃)
    (hf₁_nn : ∀ᵐ x ∂f₁, 0 ≤ x) (hf₁_3 : Integrable (· ^ 3) f₁) :
    Filter.Tendsto
      (fun ε ↦ (1 / ε) * weakIntraPreyCollOp ε (ε * α) K (hollingNoiseMeasure (ε * σ₁)) φ f₁)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(α / K) * (∫ x, x * deriv φ x ∂f₁) * (∫ xStar, xStar ∂f₁) +
        (σ₁ / 2) * (∫ x, x * deriv (deriv φ) x ∂f₁) * (∫ xStar, xStar ∂f₁))) := by
  have ht := tendsto_weakPreyCollOp_scaling (p := 1 / 2) (β := α / K) (by norm_num) (by norm_num)
    hσ₁ hφ hM₂ hM₃ hf₁_nn hf₁_nn hf₁_3 hf₁_3
  have hrpow : ∫ x, x ^ (2 * (1 / 2 : ℝ)) * deriv (deriv φ) x ∂f₁ =
      ∫ x, x * deriv (deriv φ) x ∂f₁ :=
    integral_congr_ae (hf₁_nn.mono fun _ _ ↦ by norm_num)
  rw [hrpow] at ht
  exact ht.congr fun _ ↦ by rw [weakIntraPreyCollOp_eq_weakPreyCollOp, mul_div_assoc]

/-- Strong Malthusian prey Fokker–Planck spatial operator in flux-divergence form. -/
noncomputable def fpMalthusianPreyOp (p α χ β σ₁ m₁ m₂ : ℝ) (f₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fpFlux (σ₁ * m₂) p (β * m₂ + α * χ) (α * (χ + 1) * m₁) f₁) x
theorem fpMalthusianPreyOp_def : fpMalthusianPreyOp = fun p α χ β σ₁ m₁ m₂ f₁ x ↦
    deriv (fpFlux (σ₁ * m₂) p (β * m₂ + α * χ) (α * (χ + 1) * m₁) f₁) x := by rfl
@[simp, grind =] theorem fpMalthusianPreyOp_apply (p α χ β σ₁ m₁ m₂ : ℝ) (f₁ : ℝ → ℝ) (x : ℝ) :
    fpMalthusianPreyOp p α χ β σ₁ m₁ m₂ f₁ x =
      deriv (fpFlux (σ₁ * m₂) p (β * m₂ + α * χ) (α * (χ + 1) * m₁) f₁) x := by rfl

/-- Strong Malthusian predator Fokker–Planck spatial operator in flux-divergence form. -/
noncomputable def fpMalthusianPredatorOp (p ν θ γ μ σ₂ m₁ m₂ : ℝ) (f₂ : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (fpFlux (σ₂ * m₁) p (γ * (μ - m₁) + ν * θ) (ν * (θ + 1) * m₂) f₂) y
theorem fpMalthusianPredatorOp_def : fpMalthusianPredatorOp = fun p ν θ γ μ σ₂ m₁ m₂ f₂ y ↦
    deriv (fpFlux (σ₂ * m₁) p (γ * (μ - m₁) + ν * θ) (ν * (θ + 1) * m₂) f₂) y := by rfl
@[simp, grind =] theorem fpMalthusianPredatorOp_apply (p ν θ γ μ σ₂ m₁ m₂ : ℝ) (f₂ : ℝ → ℝ)
    (y : ℝ) : fpMalthusianPredatorOp p ν θ γ μ σ₂ m₁ m₂ f₂ y =
      deriv (fpFlux (σ₂ * m₁) p (γ * (μ - m₁) + ν * θ) (ν * (θ + 1) * m₂) f₂) y := by rfl

/-- Strong competitive (logistic) prey Fokker–Planck spatial operator (`p = 1 / 2`). -/
noncomputable def fpLogisticPreyOp (α K χ β σ₁ m₁ m₂ : ℝ) (f₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fpFlux (σ₁ * (m₁ + m₂)) (1 / 2) (β * m₂ + (α / K) * m₁ + α * χ)
    (α * (χ + 1) * m₁) f₁) x
theorem fpLogisticPreyOp_def : fpLogisticPreyOp = fun α K χ β σ₁ m₁ m₂ f₁ x ↦
    deriv (fpFlux (σ₁ * (m₁ + m₂)) (1 / 2) (β * m₂ + (α / K) * m₁ + α * χ)
      (α * (χ + 1) * m₁) f₁) x := by rfl
@[simp, grind =] theorem fpLogisticPreyOp_apply (α K χ β σ₁ m₁ m₂ : ℝ) (f₁ : ℝ → ℝ) (x : ℝ) :
    fpLogisticPreyOp α K χ β σ₁ m₁ m₂ f₁ x =
      deriv (fpFlux (σ₁ * (m₁ + m₂)) (1 / 2) (β * m₂ + (α / K) * m₁ + α * χ)
        (α * (χ + 1) * m₁) f₁) x := by rfl

/-- Strong competitive (logistic) predator Fokker–Planck spatial operator (`p = 1 / 2`). -/
noncomputable def fpLogisticPredatorOp (ν θ γ μ σ₂ m₁ m₂ : ℝ) (f₂ : ℝ → ℝ) (y : ℝ) : ℝ :=
  fpMalthusianPredatorOp (1 / 2) ν θ γ μ σ₂ m₁ m₂ f₂ y
theorem fpLogisticPredatorOp_def : fpLogisticPredatorOp = fun ν θ γ μ σ₂ m₁ m₂ f₂ y ↦
    fpMalthusianPredatorOp (1 / 2) ν θ γ μ σ₂ m₁ m₂ f₂ y := by rfl
@[simp, grind =] theorem fpLogisticPredatorOp_apply (ν θ γ μ σ₂ m₁ m₂ : ℝ) (f₂ : ℝ → ℝ) (y : ℝ) :
    fpLogisticPredatorOp ν θ γ μ σ₂ m₁ m₂ f₂ y =
      fpMalthusianPredatorOp (1 / 2) ν θ γ μ σ₂ m₁ m₂ f₂ y := by rfl

/-- Vanishing of `fpFlux` on `(0, ∞)` implies stationarity for the flux-divergence operator. -/
theorem deriv_fpFlux_eq_zero_of_eqOn {σCoeff p driftLin driftConst : ℝ} {f : ℝ → ℝ}
    (hflux : ∀ u ∈ Set.Ioi (0 : ℝ), fpFlux σCoeff p driftLin driftConst f u = 0) {x : ℝ}
    (hx : x ∈ Set.Ioi (0 : ℝ)) : deriv (fpFlux σCoeff p driftLin driftConst f) x = 0 := by
  have hev : fpFlux σCoeff p driftLin driftConst f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) hflux
  rw [hev.deriv_eq, deriv_const]

end Papers.arxiv_2502_04160
end
