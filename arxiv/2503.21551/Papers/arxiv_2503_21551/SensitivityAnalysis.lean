module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Ferraro, Christian Grilletta,
   Emanuele Pigani, Samir Suweis, Sandro Azaele, Amos Maritan, "Synchronization and chaos in
   complex ecological communities with delayed interactions", arXiv:2503.21551 (v1),
   https://arxiv.org/abs/2503.21551v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2503_21551.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Independence.Integration

/-!
# Sensitivity Analysis: Sparse Networks and Nonlinear Functional Responses

Sensitivity-analysis theorems from `SI.tex` Section 4 of `arXiv:2503.21551v1`: exact finite-size
and large-`S` rescaled moments under sparse `Bernoulli(C)` interaction dilution, cooperative
non-oscillation and competitive Hopf bifurcation under global and local nonlinear functional
responses, automatic `τ = 0` stability for concave responses (`g(0) ≥ 0`, `J(0) ≥ 0`), explicit
counterexamples to the unconditioned universal `τ = 0` stability remark in `SI.tex` lines 215 and
245, and applications to global and local Holling type II functional responses, proved under
standard Lean axioms.

## Main declarations

- `bernoulli_first_second_moments`, `sparse_bernoulli_dilution_moments`,
  `sparse_bernoulli_scaled_cumulants_tendsto`: exact and large-`S` rescaled mean and variance under
  independent `Bernoulli(C)` link dilution.
- `global_functional_response_no_coop_oscillations`,
  `local_functional_response_no_coop_oscillations`: cooperative non-oscillation for global and
  local nonlinear functional responses when `μ_eff < 1`.
- `concave_global_response_tau_zero_stable`, `concave_local_response_tau_zero_stable`: automatic
  `τ = 0` stability (`μ_eff < 1`) and cooperative non-oscillation for concave increasing functional
  responses with `0 ≤ g(0)` / `0 ≤ J(0)`.
- `sigmoidResponseCounterexample`, `global_functional_response_tau_zero_unstable_counterexample`,
  `local_functional_response_tau_zero_unstable_counterexample`: smooth bounded strictly increasing
  counterexamples (`g(0) = J(0) = 0`) disproving the unconditioned `τ = 0` stability assertion in
  `SI.tex` lines 215 and 245.
- `local_functional_response_subcritical_no_oscillations`,
  `local_functional_response_competitive_hopf_exists`: full `SI.tex` line 251 classification for
  general local responses (`-1 < μ_eff < 1` rules out Hopf eigenvalues for all delays, while
  `μ_eff < -1` yields an explicit critical frequency `ω > 0` and delay `τ_c > 0`).
- `hollingTypeIIGlobal`, `hollingTypeIILocal`, `hollingTypeIIGlobal_no_coop_oscillations`,
  `hollingTypeIILocal_no_coop_oscillations`, `hollingTypeIILocal_competitive_witness`:
  global and local Holling type II functional responses, cooperative non-oscillation, and
  competitive oscillatory witness.

## Source correspondence

- `SI.tex`: lines 181–260 (`\label{eq:bounded-global-GLV}`, sparse interactions and
  Holling type II functional responses).
- `arXiv:2503.21551v1`.

## Formalization Notes

- `SI.tex` lines 215 and 245 state that a positive equilibrium `1 - x^* + g(μ x^*) = 0` (resp.
  `1 - x^* + μ J(x^*) = 0`) is stable at `τ = 0` (`μ_eff < 1`) for *any* bounded increasing
  response `g` (resp. `J`). Non-concave sigmoidal responses violate this (`μ_eff > 1`), as shown by
  `global_functional_response_tau_zero_unstable_counterexample` and
  `local_functional_response_tau_zero_unstable_counterexample`. Adding `μ_eff < 1` explicitly or
  assuming concavity on `[0, ∞)` with `0 ≤ g(0)` / `0 ≤ J(0)`
  (`concave_global_response_tau_zero_stable`, `concave_local_response_tau_zero_stable`, and
  Holling type II) restores `τ = 0` stability and cooperative non-oscillation; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_21551

open MeasureTheory ProbabilityTheory Filter

/-! ## Sparse Interaction Networks (`SI.tex` lines 181–189) -/

/-- First and second raw moments of a `Bernoulli(C)` random variable: `𝔼[ξ] = C` and
`𝔼[ξ²] = C`. -/
theorem bernoulli_first_second_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hξ : HasLaw ξ (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨C, hC0, hC1⟩) P) :
    ∫ ω, ξ ω ∂P = C ∧ ∫ ω, ξ ω ^ 2 ∂P = C := by
  have hm1 : ∫ ω, ξ ω ∂P = C := by
    change P[ξ] = C; rw [hξ.integral_eq, integral_bernoulliMeasure]; simp
  have hm2 : ∫ ω, ξ ω ^ 2 ∂P = C := by
    have hcomp := hξ.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [show (∫ ω, ξ ω ^ 2 ∂P) = P[(fun x : ℝ ↦ x ^ 2) ∘ ξ] from rfl, hcomp,
      integral_bernoulliMeasure]
    simp
  exact ⟨hm1, hm2⟩

/-- Exact mean and variance rescaling under independent `Bernoulli(C)` sparse link dilution:
if `ξ ~ Bernoulli(C)` and `α ∈ L²` are independent on a probability space, then
`𝔼[ξ α] = C 𝔼[α]` and `Var(ξ α) = C Var(α) + C (1 - C) 𝔼[α]²`. -/
theorem sparse_bernoulli_dilution_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ α : Ω → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hξ : HasLaw ξ (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨C, hC0, hC1⟩) P)
    (hα : MemLp α 2 P) (hindep : ξ ⟂ᵢ[P] α) :
    ∫ ω, ξ ω * α ω ∂P = C * ∫ ω, α ω ∂P ∧
      Var[fun ω ↦ ξ ω * α ω; P] = C * Var[α; P] + C * (1 - C) * (∫ ω, α ω ∂P) ^ 2 := by
  obtain ⟨hEξ, hEξ2⟩ := bernoulli_first_second_moments hC0 hC1 hξ
  have hξ_meas : AEStronglyMeasurable ξ P := hξ.aemeasurable.aestronglyMeasurable
  have hα_meas : AEStronglyMeasurable α P := hα.aestronglyMeasurable
  have hξ_sq_int : Integrable (fun ω ↦ ξ ω ^ 2) P := hξ.integrable_fun_comp
    (integrable_bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨C, hC0, hC1⟩ (fun x : ℝ ↦ x ^ 2))
  have hindep_sq : (fun ω ↦ ξ ω ^ 2) ⟂ᵢ[P] (fun ω ↦ α ω ^ 2) :=
    hindep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hprod_sq_int : Integrable (fun ω ↦ (ξ ω * α ω) ^ 2) P :=
    (hindep_sq.integrable_mul hξ_sq_int hα.integrable_sq).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [mul_pow])
  have hξα_lp : MemLp (fun ω ↦ ξ ω * α ω) 2 P :=
    (memLp_two_iff_integrable_sq (hξ_meas.mul hα_meas)).2 hprod_sq_int
  have hE_mul : ∫ ω, ξ ω * α ω ∂P = C * ∫ ω, α ω ∂P := by
    rw [hindep.integral_fun_mul_eq_mul_integral hξ_meas hα_meas]
    change P[ξ] * P[α] = C * P[α]; rw [hEξ]
  have hE_mul_sq : ∫ ω, (ξ ω * α ω) ^ 2 ∂P = C * ∫ ω, α ω ^ 2 ∂P := by
    have h1 : (fun ω ↦ (ξ ω * α ω) ^ 2) = fun ω ↦ ξ ω ^ 2 * α ω ^ 2 := by funext ω; ring
    rw [h1, hindep_sq.integral_fun_mul_eq_mul_integral (hξ_meas.pow 2) (hα_meas.pow 2)]
    change (∫ ω, ξ ω ^ 2 ∂P) * ∫ ω, α ω ^ 2 ∂P = C * ∫ ω, α ω ^ 2 ∂P; rw [hEξ2]
  have hα2 : ∫ ω, α ω ^ 2 ∂P = Var[α; P] + (∫ ω, α ω ∂P) ^ 2 := by
    have h := variance_eq_sub hα
    change Var[α; P] = (∫ ω, α ω ^ 2 ∂P) - (∫ ω, α ω ∂P) ^ 2 at h; linarith
  refine ⟨hE_mul, ?_⟩
  rw [variance_eq_sub hξα_lp]
  change (∫ ω, (ξ ω * α ω) ^ 2 ∂P) - (∫ ω, ξ ω * α ω ∂P) ^ 2 = _
  rw [hE_mul_sq, hE_mul, hα2]; ring

/-- Thermodynamic `S → ∞` rescaling under `Bernoulli(C)` dilution (`SI.tex` line 182): when raw
couplings `α_S` have mean `μ₀ / S` and variance `σ₀² / S`, the diluted couplings `ξ α_S` satisfy
`S 𝔼[ξ α_S] = C μ₀` for all `S ≥ 1` and `S Var(ξ α_S) → C σ₀²` as `S → ∞` (since the finite-size
correction `C (1 - C) μ₀² / S` vanishes). -/
theorem sparse_bernoulli_scaled_cumulants_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {α : ℕ → Ω → ℝ} {C μ₀ σ₀ : ℝ}
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hξ : HasLaw ξ (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨C, hC0, hC1⟩) P)
    (hα_lp : ∀ S : ℕ, 1 ≤ S → MemLp (α S) 2 P)
    (hindep : ∀ S : ℕ, 1 ≤ S → ξ ⟂ᵢ[P] (α S))
    (hmean : ∀ S : ℕ, 1 ≤ S → ∫ ω, α S ω ∂P = μ₀ / S)
    (hvar : ∀ S : ℕ, 1 ≤ S → Var[α S; P] = σ₀ ^ 2 / S) :
    (∀ S : ℕ, 1 ≤ S → (S : ℝ) * ∫ ω, ξ ω * α S ω ∂P = C * μ₀) ∧
      Tendsto (fun S : ℕ ↦ (S : ℝ) * Var[fun ω ↦ ξ ω * α S ω; P]) atTop
        (nhds (C * σ₀ ^ 2)) := by
  refine ⟨fun S hS ↦ ?_, ?_⟩
  · obtain ⟨hE, _⟩ := sparse_bernoulli_dilution_moments hC0 hC1 hξ (hα_lp S hS) (hindep S hS)
    have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hE, hmean S hS]
    field_simp [hS_ne]
  · have hlim :
        Tendsto (fun S : ℕ ↦ C * σ₀ ^ 2 + C * (1 - C) * μ₀ ^ 2 / (S : ℝ)) atTop
          (nhds (C * σ₀ ^ 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim
    refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun S hS ↦ ?_)
    dsimp only
    obtain ⟨_, hV⟩ := sparse_bernoulli_dilution_moments hC0 hC1 hξ (hα_lp S hS) (hindep S hS)
    have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hV, hvar S hS, hmean S hS]
    field_simp [hS_ne]

/-! ## Global and Local Nonlinear Functional Responses (`SI.tex` lines 191–260) -/

private lemma exp_neg_I_mul_prod (ω τ : ℝ) :
    Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
  have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = ((- (ω * τ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]; simp [sub_eq_add_neg]

private lemma no_hopf_of_abs_lt_one {xStar μEff : ℝ} (hxStar : 0 < xStar)
    (hlo : -1 < μEff) (hhi : μEff < 1) (ω τ : ℝ) :
    (Complex.I * ω : ℂ) ≠
      (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ)) := by
  intro heig
  have hre := congrArg Complex.re heig
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    simpa [mul_assoc] using exp_neg_I_mul_prod ω τ
  rw [hexp] at hre
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
  have hre' : xStar * (-1 + μEff * Real.cos (ω * τ)) = 0 := by linarith
  have hcos1 : μEff * Real.cos (ω * τ) = 1 := by
    rcases mul_eq_zero.mp hre' with hx | hcos <;> [exact absurd hx hxStar.ne'; linarith]
  have habs : |μEff * Real.cos (ω * τ)| < 1 := by
    rw [abs_mul]
    calc |μEff| * |Real.cos (ω * τ)| ≤ |μEff| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |μEff| := mul_one _
      _ < 1 := abs_lt.mpr ⟨hlo, hhi⟩
  rw [hcos1, abs_one] at habs
  exact lt_irrefl 1 habs

private lemma equilibrium_linearization_deriv {xStar k : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f k xStar) (heq : 1 - xStar + f xStar = 0) :
    HasDerivAt (fun x : ℝ ↦ x * (1 - x + f x)) (xStar * (-1 + k)) xStar := by
  have hfac : HasDerivAt (fun x : ℝ ↦ 1 - x + f x) (-1 + k) xStar := by
    convert ((hasDerivAt_const xStar (1 : ℝ)).fun_sub (hasDerivAt_id' xStar)).fun_add hf using 1
    ring
  convert (hasDerivAt_id' xStar).fun_mul hfac using 1
  rw [heq]; ring

/-- Absence of cooperative oscillations for a global nonlinear functional response `g`:
if `g` is differentiable with `∀ y, 0 < deriv g y`, `μ > 0`, `x^* > 0` satisfies
`1 - x^* + g(μ x^*) = 0`, and `μ_eff := μ g'(μ x^*) < 1`, then `0 < μ_eff < 1`, so `¬ (μ_eff < -1)`
and no purely imaginary Hopf eigenvalue `λ = i ω` exists for any `τ, ω : ℝ`. -/
theorem global_functional_response_no_coop_oscillations (g : ℝ → ℝ)
    (hg_diff : Differentiable ℝ g) (hg_pos : ∀ y, 0 < deriv g y)
    {μ xStar : ℝ} (hμ : 0 < μ) (hxStar : 0 < xStar)
    (heq : 1 - xStar + g (μ * xStar) = 0) (hstab : μ * deriv g (μ * xStar) < 1) :
    let μEff := μ * deriv g (μ * xStar)
    HasDerivAt (fun x : ℝ ↦ x * (1 - x + g (μ * x))) (xStar * (-1 + μEff)) xStar ∧
      (0 < μEff ∧ μEff < 1) ∧ ¬ (μEff < -1) ∧ (∀ ω τ : ℝ, (Complex.I * ω : ℂ) ≠
        (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ))) := by
  intro μEff
  have hgx : HasDerivAt (fun x : ℝ ↦ g (μ * x)) μEff xStar :=
    ((hg_diff (μ * xStar)).hasDerivAt.comp xStar
      (by simpa using (hasDerivAt_id' xStar).const_mul μ)).congr_deriv (mul_comm _ _)
  have hμEff_pos : 0 < μEff := mul_pos hμ (hg_pos (μ * xStar))
  exact ⟨equilibrium_linearization_deriv hgx heq, ⟨hμEff_pos, hstab⟩, by linarith,
    fun ω τ ↦ no_hopf_of_abs_lt_one hxStar (by linarith) hstab ω τ⟩

/-- Absence of cooperative oscillations for a local nonlinear functional response `J`:
if `J` is differentiable on `(0, ∞)` with `∀ x > 0, 0 < deriv J x`, `μ > 0`, `x^* > 0`
satisfies `1 - x^* + μ J(x^*) = 0`, and `μ_eff := μ J'(x^*) < 1`, then `0 < μ_eff < 1`, so
`¬ (μ_eff < -1)` and no purely imaginary Hopf eigenvalue `λ = i ω` exists for any `τ, ω : ℝ`. -/
theorem local_functional_response_no_coop_oscillations (J : ℝ → ℝ)
    (hJ_diff : ∀ x > 0, DifferentiableAt ℝ J x) (hJ_pos : ∀ x > 0, 0 < deriv J x)
    {μ xStar : ℝ} (hμ : 0 < μ) (hxStar : 0 < xStar)
    (heq : 1 - xStar + μ * J xStar = 0) (hstab : μ * deriv J xStar < 1) :
    let μEff := μ * deriv J xStar
    HasDerivAt (fun x : ℝ ↦ x * (1 - x + μ * J x)) (xStar * (-1 + μEff)) xStar ∧
      (0 < μEff ∧ μEff < 1) ∧ ¬ (μEff < -1) ∧ (∀ ω τ : ℝ, (Complex.I * ω : ℂ) ≠
        (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ))) := by
  intro μEff
  have hJx : HasDerivAt (fun x : ℝ ↦ μ * J x) μEff xStar :=
    ((hJ_diff xStar hxStar).hasDerivAt).const_mul μ
  have hμEff_pos : 0 < μEff := mul_pos hμ (hJ_pos xStar hxStar)
  exact ⟨equilibrium_linearization_deriv hJx heq, ⟨hμEff_pos, hstab⟩, by linarith,
    fun ω τ ↦ no_hopf_of_abs_lt_one hxStar (by linarith) hstab ω τ⟩

/-- Automatic `τ = 0` stability (`μ_eff < 1`) and cooperative non-oscillation for any concave
differentiable global response `g` on `[0, ∞)` with `0 ≤ g(0)` and positive derivative:
concavity implies `deriv g (μ x^*) ≤ (g(μ x^*) - g(0)) / (μ x^*) ≤ (x^* - 1) / (μ x^*) < 1 / μ`. -/
theorem concave_global_response_tau_zero_stable (g : ℝ → ℝ)
    (hg_diff : Differentiable ℝ g) (hg_pos : ∀ y, 0 < deriv g y)
    (hg_conc : ConcaveOn ℝ (Set.Ici 0) g) (hg0 : 0 ≤ g 0)
    {μ xStar : ℝ} (hμ : 0 < μ) (hxStar : 0 < xStar)
    (heq : 1 - xStar + g (μ * xStar) = 0) :
    let μEff := μ * deriv g (μ * xStar)
    μEff < 1 ∧
      (0 < μEff ∧ μEff < 1) ∧ ¬ (μEff < -1) ∧
      (∀ ω τ : ℝ, (Complex.I * ω : ℂ) ≠
        (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ))) := by
  intro μEff
  have hy : 0 < μ * xStar := mul_pos hμ hxStar
  have hslope := hg_conc.deriv_le_slope (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
    (hg_diff (μ * xStar))
  rw [slope_def_field, sub_zero] at hslope
  have hmul : μ * deriv g (μ * xStar) ≤ (g (μ * xStar) - g 0) / xStar := by
    have h1 := mul_le_mul_of_nonneg_left hslope hμ.le
    calc μ * deriv g (μ * xStar) ≤ μ * ((g (μ * xStar) - g 0) / (μ * xStar)) := h1
      _ = (g (μ * xStar) - g 0) / xStar := by field_simp [hμ.ne', hxStar.ne']
  have hstab : μ * deriv g (μ * xStar) < 1 := by
    have hnum : g (μ * xStar) - g 0 < xStar := by linarith
    exact lt_of_le_of_lt hmul ((div_lt_one hxStar).mpr hnum)
  have hres := global_functional_response_no_coop_oscillations g hg_diff hg_pos hμ hxStar heq hstab
  exact ⟨hstab, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Automatic `τ = 0` stability (`μ_eff < 1`) and cooperative non-oscillation for any concave
local response `J` on `[0, ∞)` differentiable on `(0, ∞)` with `0 ≤ J(0)` and positive
derivative. -/
theorem concave_local_response_tau_zero_stable (J : ℝ → ℝ)
    (hJ_diff : ∀ x > 0, DifferentiableAt ℝ J x) (hJ_pos : ∀ x > 0, 0 < deriv J x)
    (hJ_conc : ConcaveOn ℝ (Set.Ici 0) J) (hJ0 : 0 ≤ J 0)
    {μ xStar : ℝ} (hμ : 0 < μ) (hxStar : 0 < xStar)
    (heq : 1 - xStar + μ * J xStar = 0) :
    let μEff := μ * deriv J xStar
    μEff < 1 ∧
      (0 < μEff ∧ μEff < 1) ∧ ¬ (μEff < -1) ∧
      (∀ ω τ : ℝ, (Complex.I * ω : ℂ) ≠
        (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ))) := by
  intro μEff
  have hslope := hJ_conc.deriv_le_slope (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxStar.le) hxStar
    (hJ_diff xStar hxStar)
  rw [slope_def_field, sub_zero] at hslope
  have hmul : μ * deriv J xStar ≤ (μ * J xStar - μ * J 0) / xStar := by
    have h1 := mul_le_mul_of_nonneg_left hslope hμ.le
    calc μ * deriv J xStar ≤ μ * ((J xStar - J 0) / xStar) := h1
      _ = (μ * J xStar - μ * J 0) / xStar := by ring
  have hstab : μ * deriv J xStar < 1 := by
    have hμJ0 : 0 ≤ μ * J 0 := mul_nonneg hμ.le hJ0
    have hnum : μ * J xStar - μ * J 0 < xStar := by linarith
    exact lt_of_le_of_lt hmul ((div_lt_one hxStar).mpr hnum)
  have hres := local_functional_response_no_coop_oscillations J hJ_diff hJ_pos hμ hxStar heq hstab
  exact ⟨hstab, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-! ### Counterexamples to Unconditioned `τ = 0` Stability (`SI.tex` lines 215, 245) -/

/-- Smooth bounded strictly increasing sigmoidal response
`sigmoidResponseCounterexample x = arctan(10 (x - 3)) + arctan 30` vanishing at `0`. -/
@[expose] noncomputable def sigmoidResponseCounterexample (x : ℝ) : ℝ :=
  Real.arctan (10 * (x - 3)) + Real.arctan 30

@[simp] lemma sigmoidResponseCounterexample_apply (x : ℝ) :
    sigmoidResponseCounterexample x = Real.arctan (10 * (x - 3)) + Real.arctan 30 := rfl

private lemma hasDerivAt_sigmoidResponseCounterexample (x : ℝ) :
    HasDerivAt sigmoidResponseCounterexample (10 / (1 + (10 * (x - 3)) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 10 * (y - 3)) 10 x := by
    simpa using ((hasDerivAt_id' x).sub_const 3).const_mul 10
  have hat : HasDerivAt (fun y : ℝ ↦ Real.arctan (10 * (y - 3)))
      (1 / (1 + (10 * (x - 3)) ^ 2) * 10) x := hlin.arctan
  have hfun : sigmoidResponseCounterexample =
      fun y : ℝ ↦ Real.arctan (10 * (y - 3)) + Real.arctan 30 := rfl
  rw [hfun]
  exact (hat.add_const (Real.arctan 30)).congr_deriv (by ring)

/-- Counterexample to the unconditioned `τ = 0` stability remark in `SI.tex` line 245:
`J = sigmoidResponseCounterexample` is smooth, bounded (`|J(x)| < π`), strictly increasing
(`∀ x, 0 < deriv J x`) with `J(0) = 0`, and at `μ = 2 / arctan 30 > 0`, `x^* = 3 > 0` solves the
positive equilibrium equation `1 - x^* + μ J(x^*) = 0`, yet `μ J'(x^*) > 1` so the linearization
rate `x^* (-1 + μ J'(x^*)) > 0` is unstable at `τ = 0`. -/
theorem local_functional_response_tau_zero_unstable_counterexample :
    let J := sigmoidResponseCounterexample
    let μ : ℝ := 2 / Real.arctan 30
    let xStar : ℝ := 3
    Differentiable ℝ J ∧
      J 0 = 0 ∧
      (∀ x : ℝ, 0 < deriv J x) ∧
      (∀ x : ℝ, |J x| < Real.pi) ∧
      0 < μ ∧ 0 < xStar ∧
      1 - xStar + μ * J xStar = 0 ∧
      1 < μ * deriv J xStar ∧
      0 < xStar * (-1 + μ * deriv J xStar) := by
  intro J μ xStar
  have hat30_pos : 0 < Real.arctan 30 := Real.arctan_pos.mpr (by norm_num)
  have hat30_lt : Real.arctan 30 < Real.pi / 2 := Real.arctan_lt_pi_div_two 30
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hdiff : Differentiable ℝ J :=
    fun x ↦ (hasDerivAt_sigmoidResponseCounterexample x).differentiableAt
  have hJ0 : J 0 = 0 := by
    simp only [J, sigmoidResponseCounterexample_apply]
    rw [show (10 * ((0 : ℝ) - 3)) = -30 by norm_num, Real.arctan_neg]
    ring
  have hderiv_pos : ∀ x : ℝ, 0 < deriv J x := fun x ↦ by
    rw [(hasDerivAt_sigmoidResponseCounterexample x).deriv]
    positivity
  have hbdd : ∀ x : ℝ, |J x| < Real.pi := fun x ↦ by
    simp only [J, sigmoidResponseCounterexample_apply]
    have h1 := Real.neg_pi_div_two_lt_arctan (10 * (x - 3))
    have h2 := Real.arctan_lt_pi_div_two (10 * (x - 3))
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hμ_pos : 0 < μ := div_pos two_pos hat30_pos
  have hx_pos : 0 < xStar := by norm_num [xStar]
  have heq : 1 - xStar + μ * J xStar = 0 := by
    simp only [J, xStar, μ, sigmoidResponseCounterexample_apply, sub_self, mul_zero,
      Real.arctan_zero, zero_add]
    field_simp [hat30_pos.ne']
    norm_num
  have hderiv3 : deriv J xStar = 10 := by
    rw [(hasDerivAt_sigmoidResponseCounterexample xStar).deriv]
    norm_num [xStar]
  have hμEff_gt : 1 < μ * deriv J xStar := by
    rw [hderiv3]
    dsimp only [μ]
    rw [div_mul_eq_mul_div, one_lt_div hat30_pos]
    linarith
  exact ⟨hdiff, hJ0, hderiv_pos, hbdd, hμ_pos, hx_pos, heq, hμEff_gt,
    mul_pos hx_pos (by linarith)⟩

/-- Counterexample to the unconditioned `τ = 0` stability remark in `SI.tex` line 215:
`g(x) = (2 / arctan 30) * sigmoidResponseCounterexample x` is smooth, bounded, strictly
increasing (`∀ y, 0 < deriv g y`) with `g(0) = 0`, and at `μ = 1 > 0`, `x^* = 3 > 0` solves
`1 - x^* + g(μ x^*) = 0`, yet `μ g'(μ x^*) > 1` so `x^* (-1 + μ g'(μ x^*)) > 0` is unstable at
`τ = 0`. -/
theorem global_functional_response_tau_zero_unstable_counterexample :
    let c : ℝ := 2 / Real.arctan 30
    let g : ℝ → ℝ := fun x ↦ c * sigmoidResponseCounterexample x
    let μ : ℝ := 1
    let xStar : ℝ := 3
    Differentiable ℝ g ∧
      g 0 = 0 ∧
      (∀ y : ℝ, 0 < deriv g y) ∧
      (∃ M > 0, ∀ y : ℝ, |g y| < M) ∧
      0 < μ ∧ 0 < xStar ∧
      1 - xStar + g (μ * xStar) = 0 ∧
      1 < μ * deriv g (μ * xStar) ∧
      0 < xStar * (-1 + μ * deriv g (μ * xStar)) := by
  intro c g μ xStar
  obtain ⟨hJ_diff, hJ0, hJ_pos, hJ_bdd, hc_pos, hx_pos, heqJ, hEff_gt, hrate_pos⟩ :=
    local_functional_response_tau_zero_unstable_counterexample
  have hg_hasDeriv : ∀ y : ℝ, HasDerivAt g (c * deriv sigmoidResponseCounterexample y) y :=
    fun y ↦ ((hJ_diff y).hasDerivAt).const_mul c
  have hg_diff : Differentiable ℝ g := fun y ↦ (hg_hasDeriv y).differentiableAt
  have hg0 : g 0 = 0 := by
    change c * sigmoidResponseCounterexample 0 = 0
    rw [hJ0, mul_zero]
  have hg_pos : ∀ y : ℝ, 0 < deriv g y := fun y ↦ by
    rw [(hg_hasDeriv y).deriv]
    exact mul_pos hc_pos (hJ_pos y)
  have hg_bdd : ∃ M > 0, ∀ y : ℝ, |g y| < M := by
    refine ⟨c * Real.pi, mul_pos hc_pos Real.pi_pos, fun y ↦ ?_⟩
    change |c * sigmoidResponseCounterexample y| < c * Real.pi
    rw [abs_mul, abs_of_pos hc_pos]
    exact mul_lt_mul_of_pos_left (hJ_bdd y) hc_pos
  have heqg : 1 - xStar + g (μ * xStar) = 0 := by
    change 1 - xStar + c * sigmoidResponseCounterexample (1 * xStar) = 0
    rwa [one_mul]
  have hderiv3 : μ * deriv g (μ * xStar) = c * deriv sigmoidResponseCounterexample xStar := by
    dsimp only [μ]; rw [one_mul, one_mul, (hg_hasDeriv xStar).deriv]
  exact ⟨hg_diff, hg0, hg_pos, hg_bdd, one_pos, hx_pos, heqg,
    by rwa [hderiv3], by rwa [hderiv3]⟩

/-! ### Competitive Regime for Local Functional Responses (`SI.tex` line 251) -/

/-- Subcritical non-oscillation theorem for general local functional responses (`SI.tex` line 251):
whenever `x^* > 0` and `-1 < μ_eff < 1` (`μ_eff = μ J'(x^*)`), no purely imaginary Hopf eigenvalue
`λ = i ω` solves `i ω = x^* (-1 + μ_eff e^{-i ω τ})` for any frequency `ω` and delay `τ`. -/
theorem local_functional_response_subcritical_no_oscillations (J : ℝ → ℝ)
    {μ xStar : ℝ} (hxStar : 0 < xStar)
    (hlo : -1 < μ * deriv J xStar) (hhi : μ * deriv J xStar < 1) (ω τ : ℝ) :
    (Complex.I * ω : ℂ) ≠
      (xStar : ℂ) * (-1 + ((μ * deriv J xStar : ℝ) : ℂ) * Complex.exp (-Complex.I * ω * τ)) :=
  no_hopf_of_abs_lt_one hxStar hlo hhi ω τ

/-- Competitive Hopf threshold existence for general local functional responses (`SI.tex` line 251):
whenever `x^* > 0` and `μ_eff := μ J'(x^*) < -1`, there exist an explicit positive frequency
`ω_c = x^* √(μ_eff² - 1) > 0` and critical delay `τ_c = arccos(1 / μ_eff) / ω_c > 0` solving the
purely imaginary Hopf eigenvalue equation `i ω_c = x^* (-1 + μ_eff e^{-i ω_c τ_c})`. -/
theorem local_functional_response_competitive_hopf_exists (J : ℝ → ℝ)
    {μ xStar : ℝ} (hxStar : 0 < xStar) (hcomp : μ * deriv J xStar < -1) :
    let μEff := μ * deriv J xStar
    let ω := xStar * Real.sqrt (μEff ^ 2 - 1)
    let τ := Real.arccos (1 / μEff) / ω
    0 < ω ∧ 0 < τ ∧
      (Complex.I * ω : ℂ) =
        (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ)) := by
  intro μEff ω τ
  have hμEff_neg : μEff < 0 := by linarith
  have hμEff_ne : μEff ≠ 0 := hμEff_neg.ne
  have hrad_pos : 0 < μEff ^ 2 - 1 := by nlinarith
  have hω_pos : 0 < ω := mul_pos hxStar (Real.sqrt_pos.mpr hrad_pos)
  have hinv_lo : -1 < 1 / μEff := by
    rw [lt_div_iff_of_neg hμEff_neg]; linarith
  have hinv_neg : 1 / μEff < 0 := div_neg_of_pos_of_neg one_pos hμEff_neg
  have harccos_pos : 0 < Real.arccos (1 / μEff) := by
    have hgt : Real.pi / 2 < Real.arccos (1 / μEff) := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos hinv_lo.le hinv_neg zero_le_one
    linarith [Real.pi_pos]
  have hτ_pos : 0 < τ := div_pos harccos_pos hω_pos
  refine ⟨hω_pos, hτ_pos, ?_⟩
  have hprod : ω * τ = Real.arccos (1 / μEff) := mul_div_cancel₀ _ hω_pos.ne'
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    simpa [mul_assoc] using exp_neg_I_mul_prod ω τ
  have hcos : Real.cos (ω * τ) = 1 / μEff := by
    rw [hprod, Real.cos_arccos hinv_lo.le (by linarith)]
  have hsin : Real.sin (ω * τ) = Real.sqrt (μEff ^ 2 - 1) / (-μEff) := by
    rw [hprod, Real.sin_arccos]
    have h1 : 1 - (1 / μEff) ^ 2 = (μEff ^ 2 - 1) / (-μEff) ^ 2 := by field_simp [hμEff_ne]
    rw [h1, Real.sqrt_div hrad_pos.le, Real.sqrt_sq (by linarith : 0 ≤ -μEff)]
  rw [hexp, hcos, hsin, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    mul_zero, sub_self, zero_add]
  refine ⟨by field_simp [hμEff_ne]; ring, ?_⟩
  dsimp only [ω]
  field_simp [hμEff_ne, neg_ne_zero.mpr hμEff_ne]
  ring

/-! ## Holling Type II Global and Local Functional Responses -/

/-- Holling type II global response `g(x) = a x / (a + |x|)` with saturation scale `a > 0`. -/
@[expose] noncomputable def hollingTypeIIGlobal (a x : ℝ) : ℝ := a * x / (a + |x|)

@[simp] lemma hollingTypeIIGlobal_apply (a x : ℝ) :
    hollingTypeIIGlobal a x = a * x / (a + |x|) := rfl
lemma hollingTypeIIGlobal_def (a : ℝ) :
    hollingTypeIIGlobal a = fun x ↦ a * x / (a + |x|) := rfl

/-- Holling type II local response `J(x) = a x / (a + x)` with saturation scale `a > 0`. -/
@[expose] noncomputable def hollingTypeIILocal (a x : ℝ) : ℝ := a * x / (a + x)

@[simp] lemma hollingTypeIILocal_apply (a x : ℝ) :
    hollingTypeIILocal a x = a * x / (a + x) := rfl
lemma hollingTypeIILocal_def (a : ℝ) :
    hollingTypeIILocal a = fun x ↦ a * x / (a + x) := rfl

/-- Strict saturation bound `|a x / (a + |x|)| < a` for `a > 0` and all `x : ℝ`. -/
theorem hollingTypeIIGlobal_abs_lt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |hollingTypeIIGlobal a x| < a := by
  have hden : 0 < a + |x| := by positivity
  rw [hollingTypeIIGlobal_apply, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hden, div_lt_iff₀ hden]
  nlinarith [abs_nonneg x]

/-- Exact derivative `g'(x) = a² / (a + |x|)²` of `hollingTypeIIGlobal a` for `a > 0` at every
`x : ℝ` (including `x = 0`). -/
theorem hollingTypeIIGlobal_hasDerivAt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (hollingTypeIIGlobal a) (a ^ 2 / (a + |x|) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ a * y) a x := by simpa using (hasDerivAt_id' x).const_mul a
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_ev : hollingTypeIIGlobal a =ᶠ[nhds x] fun y : ℝ ↦ a * y / (a - y) := by
      filter_upwards [Iio_mem_nhds hx] with y hy; rw [hollingTypeIIGlobal_apply, abs_of_neg hy]; rfl
    have hden : HasDerivAt (fun y : ℝ ↦ a - y) (-1) x := by
      simpa using (hasDerivAt_const x a).fun_sub (hasDerivAt_id' x)
    refine ((hnum.fun_div hden (by linarith)).congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_neg hx]; ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have hslope : ∀ y ∈ ({0}ᶜ : Set ℝ), slope (hollingTypeIIGlobal a) 0 y = a / (a + |y|) := by
      intro y hy
      have hy0 : y ≠ 0 := hy
      rw [slope_def_field, hollingTypeIIGlobal_apply, hollingTypeIIGlobal_apply]
      simp only [mul_zero, zero_div, sub_zero]; field_simp [hy0]
    have hcont : ContinuousAt (fun y : ℝ ↦ a / (a + |y|)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuous_abs.continuousAt) (by positivity)
    have hlim : a / (a + |0|) = a ^ 2 / (a + |0|) ^ 2 := by
      simp only [abs_zero, add_zero]; field_simp [ha.ne']
    exact ((hlim ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr'
      (EventuallyEq.symm (eventually_nhdsWithin_of_forall hslope))
  · have h_ev : hollingTypeIIGlobal a =ᶠ[nhds x] fun y : ℝ ↦ a * y / (a + y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; rw [hollingTypeIIGlobal_apply, abs_of_pos hy]
    have hden : HasDerivAt (fun y : ℝ ↦ a + y) 1 x := by
      simpa using (hasDerivAt_const x a).fun_add (hasDerivAt_id' x)
    refine ((hnum.fun_div hden (by positivity)).congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_pos hx]; ring

/-- Global differentiability and strict positivity of `deriv (hollingTypeIIGlobal a)` for
`a > 0`. -/
theorem hollingTypeIIGlobal_deriv_pos {a : ℝ} (ha : 0 < a) :
    Differentiable ℝ (hollingTypeIIGlobal a) ∧ ∀ x : ℝ, 0 < deriv (hollingTypeIIGlobal a) x :=
  ⟨fun x ↦ (hollingTypeIIGlobal_hasDerivAt ha x).differentiableAt,
    fun x ↦ by rw [(hollingTypeIIGlobal_hasDerivAt ha x).deriv]; positivity⟩

/-- Bounds `0 ≤ hollingTypeIILocal a x < a` for `a > 0` and `0 ≤ x`. -/
theorem hollingTypeIILocal_bounds {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ hollingTypeIILocal a x ∧ hollingTypeIILocal a x < a := by
  have hden : 0 < a + x := by positivity
  rw [hollingTypeIILocal_apply]
  exact ⟨div_nonneg (mul_nonneg ha.le hx) hden.le, (div_lt_iff₀ hden).mpr (by nlinarith)⟩

/-- Exact derivative `J'(x) = a² / (a + x)²` of `hollingTypeIILocal a` for `a > 0` and `0 ≤ x`. -/
theorem hollingTypeIILocal_hasDerivAt {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (hollingTypeIILocal a) (a ^ 2 / (a + x) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ a * y) a x := by simpa using (hasDerivAt_id' x).const_mul a
  have hden : HasDerivAt (fun y : ℝ ↦ a + y) 1 x := by
    simpa using (hasDerivAt_const x a).fun_add (hasDerivAt_id' x)
  rw [hollingTypeIILocal_def]
  exact (hnum.fun_div hden (by positivity)).congr_deriv (by ring)

/-- Differentiability and strict positivity of `deriv (hollingTypeIILocal a)` on `[0, ∞)` for
`a > 0`. -/
theorem hollingTypeIILocal_deriv_pos {a : ℝ} (ha : 0 < a) :
    (∀ x ≥ 0, DifferentiableAt ℝ (hollingTypeIILocal a) x) ∧
      ∀ x ≥ 0, 0 < deriv (hollingTypeIILocal a) x :=
  ⟨fun x hx ↦ (hollingTypeIILocal_hasDerivAt ha hx).differentiableAt,
    fun x hx ↦ by rw [(hollingTypeIILocal_hasDerivAt ha hx).deriv]; positivity⟩

private lemma holling_eff_lt_one {a μ xStar y : ℝ} (ha : 0 < a) (hxStar : 0 < xStar) (hy : 0 < y)
    (hmul_eq : a * (μ * xStar) = (xStar - 1) * (a + y)) : μ * (a ^ 2 / (a + y) ^ 2) < 1 := by
  have hden : 0 < a + y := by positivity
  have h1 : xStar * (μ * a ^ 2) = (xStar - 1) * a * (a + y) := by linear_combination a * hmul_eq
  have h2 : (xStar - 1) * a * (a + y) < xStar * (a + y) ^ 2 := by
    rw [sq]; exact (mul_lt_mul_of_pos_right (by nlinarith : (xStar - 1) * a < xStar * (a + y))
      hden).trans_eq (mul_assoc _ _ _)
  have hprod_lt : μ * a ^ 2 < (a + y) ^ 2 := lt_of_mul_lt_mul_left (h1 ▸ h2) hxStar.le
  rw [← div_lt_one (by positivity : 0 < (a + y) ^ 2)] at hprod_lt
  simpa [mul_div_assoc] using hprod_lt

/-- Cooperative non-oscillation for `hollingTypeIIGlobal`: for any `a > 0`, `μ > 0`, and positive
equilibrium `x^* > 0` with `1 - x^* + g(μ x^*) = 0`, `0 < μ_eff < 1` holds automatically and no
purely imaginary Hopf eigenvalue exists for any `ω, τ : ℝ`. -/
theorem hollingTypeIIGlobal_no_coop_oscillations {a μ xStar : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hxStar : 0 < xStar) (heq : 1 - xStar + hollingTypeIIGlobal a (μ * xStar) = 0) :
    let μEff := μ * deriv (hollingTypeIIGlobal a) (μ * xStar)
    (0 < μEff ∧ μEff < 1) ∧ ¬ (μEff < -1) ∧
      (∀ ω τ : ℝ, (Complex.I * ω : ℂ) ≠
        (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ))) := by
  have hy : 0 < μ * xStar := mul_pos hμ hxStar
  have hgx : a * (μ * xStar) / (a + μ * xStar) = xStar - 1 := by
    rw [hollingTypeIIGlobal_apply, abs_of_pos hy] at heq; linarith
  have hstab : μ * deriv (hollingTypeIIGlobal a) (μ * xStar) < 1 := by
    rw [(hollingTypeIIGlobal_hasDerivAt ha (μ * xStar)).deriv, abs_of_pos hy]
    exact holling_eff_lt_one ha hxStar hy ((div_eq_iff (by positivity)).mp hgx)
  obtain ⟨hg_diff, hg_pos⟩ := hollingTypeIIGlobal_deriv_pos ha
  have hres := global_functional_response_no_coop_oscillations _ hg_diff hg_pos hμ hxStar heq hstab
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Cooperative non-oscillation for `hollingTypeIILocal`: for any `a > 0`, `μ > 0`, and positive
equilibrium `x^* > 0` with `1 - x^* + μ J(x^*) = 0`, `0 < μ_eff < 1` holds automatically and no
purely imaginary Hopf eigenvalue exists for any `ω, τ : ℝ`. -/
theorem hollingTypeIILocal_no_coop_oscillations {a μ xStar : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hxStar : 0 < xStar) (heq : 1 - xStar + μ * hollingTypeIILocal a xStar = 0) :
    let μEff := μ * deriv (hollingTypeIILocal a) xStar
    (0 < μEff ∧ μEff < 1) ∧ ¬ (μEff < -1) ∧
      (∀ ω τ : ℝ, (Complex.I * ω : ℂ) ≠
        (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ))) := by
  have hgx : a * (μ * xStar) / (a + xStar) = xStar - 1 := by
    rw [hollingTypeIILocal_apply] at heq
    linarith [show μ * (a * xStar / (a + xStar)) = a * (μ * xStar) / (a + xStar) by ring]
  have hstab : μ * deriv (hollingTypeIILocal a) xStar < 1 := by
    rw [(hollingTypeIILocal_hasDerivAt ha hxStar.le).deriv]
    exact holling_eff_lt_one ha hxStar hxStar ((div_eq_iff (by positivity)).mp hgx)
  obtain ⟨hJ_diff, hJ_pos⟩ := hollingTypeIILocal_deriv_pos ha
  have hres := local_functional_response_no_coop_oscillations (hollingTypeIILocal a)
    (fun x hx ↦ hJ_diff x hx.le) (fun x hx ↦ hJ_pos x hx.le) hμ hxStar heq hstab
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Concrete competitive oscillatory witness for the Holling type II local response (`a = 1`,
`μ = -15 / 4`, `x^* = 1 / 4`): `1 - x^* + μ J(x^*) = 0` and
`μ_eff = μ J'(x^*) = -12 / 5 < -1`, yielding an explicit critical Hopf frequency `ω > 0` and
delay `τ > 0` via `local_functional_response_competitive_hopf_exists`. -/
theorem hollingTypeIILocal_competitive_witness :
    let a : ℝ := 1; let μ : ℝ := -15 / 4; let xStar : ℝ := 1 / 4
    let μEff := μ * deriv (hollingTypeIILocal a) xStar
    0 < a ∧ 0 < xStar ∧ 1 - xStar + μ * hollingTypeIILocal a xStar = 0 ∧
      μEff = -12 / 5 ∧ μEff < -1 ∧
      ∃ ω : ℝ, 0 < ω ∧ ∃ τ : ℝ, 0 < τ ∧
        (Complex.I * ω : ℂ) =
          (xStar : ℂ) * (-1 + (μEff : ℂ) * Complex.exp (-Complex.I * ω * τ)) := by
  intro a μ xStar μEff
  have hderiv : deriv (hollingTypeIILocal 1) (1 / 4 : ℝ) = (1 : ℝ) ^ 2 / (1 + 1 / 4) ^ 2 :=
    (hollingTypeIILocal_hasDerivAt one_pos (by norm_num)).deriv
  have hμEff_eq : μEff = -12 / 5 := by dsimp only [μEff, a, μ, xStar]; rw [hderiv]; norm_num
  have hμEff_lt : μEff < -1 := by linarith
  obtain ⟨hω, hτ, heig⟩ :=
    local_functional_response_competitive_hopf_exists (hollingTypeIILocal a)
      (by norm_num : (0 : ℝ) < xStar) hμEff_lt
  exact ⟨by norm_num, by norm_num, by simp [a, μ, xStar, hollingTypeIILocal_apply]; norm_num,
    hμEff_eq, hμEff_lt, _, hω, _, hτ, heig⟩

end Papers.arxiv_2503_21551
