module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignon Oussa, "Translation--Modulation
   Identities, Ergodic Log-Products and a Conditional Obstruction for Schwartz Functions",
   arXiv:2508.18529, https://arxiv.org/abs/2508.18529. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Translation--Modulation Identities and Fourier-Side Reduction for Schwartz Functions

For a complex-valued Schwartz function `f ∈ 𝓢(ℝ, ℂ)`, a finite translation--modulation identity
asserts that a finite linear combination of translates `t ↦ f (t - x k)` coincides with a single
frequency modulation `t ↦ exp (-2πi b t) f t`. Under the unitary Fourier transform
`𝓕 f ξ = ∫ t, f t * exp (-2πi t ξ)`, translation by `x k` becomes multiplication by
`exp (-2πi x k ξ)` and modulation by `b` becomes frequency shift by `b`, turning the identity into
the multiplicative transfer equation `𝓕 f (ξ + b) = p ξ * 𝓕 f ξ` for the trigonometric polynomial
`p ξ = ∑ k, c k * exp (-2πi x k ξ)`.

Iterating the transfer equation expresses `𝓕 f (ξ + m * b)` and `𝓕 f (ξ - m * b)` along arithmetic
progressions in terms of finite products of values of `p`. On the two-sided nonvanishing locus
`Θ_{𝓕 f} = {ξ : ℝ | ∀ m : ℤ, 𝓕 f (ξ + m * b) ≠ 0}`, taking logarithms of norms turns those
products into Birkhoff-type ergodic sums of `log ‖p (ξ + j * b)‖`, which are contrasted against the
rapid decay of `𝓕 f` at infinity when `b ≠ 0`.

## Main declarations

* `Papers.«arxiv-2508.18529».modulateCLM`: modulation `f ↦ (t ↦ exp (-2πi b t) * f t)` as a
  continuous linear map on `𝓢(ℝ, ℂ)`.
* `Papers.«arxiv-2508.18529».translateComboCLM`: finite linear combination of translations
  `∑ k, c k • SchwartzMap.compSubConstCLM ℂ (x k)` on `𝓢(ℝ, ℂ)`.
* `Papers.«arxiv-2508.18529».trigPoly`, `Papers.«arxiv-2508.18529».trigPolyComplex`: the
  trigonometric polynomial symbol `ξ ↦ ∑ k, c k * exp (-2πi x k ξ)` and its entire complex
  extension, together with `analyticOnNhd_trigPolyComplex`, `trigPoly_eq_const_of_isOpen`, and
  `dense_setOf_trigPoly_ne_zero`.
* `Papers.«arxiv-2508.18529».fourier_apply_eq_integral`, `fourier_compSubConstCLM_apply`,
  `fourier_modulateCLM_apply`, `fourier_translateComboCLM_apply`: Fourier convention and
  intertwining identities for translation and modulation.
* `Papers.«arxiv-2508.18529».sum_compSubConstCLM_eq_modulateCLM_iff`,
  `Papers.«arxiv-2508.18529».translateComboCLM_eq_modulateCLM_iff`: equivalence between the
  time-side translation--modulation identity and the Fourier-side transfer equation.
* `Papers.«arxiv-2508.18529».translateComboCLM_ne_modulateCLM_of_ne_zero`,
  `Papers.«arxiv-2508.18529».eq_zero_of_translateComboCLM_eq_modulateCLM_zero`: operator
  distinctness for `b ≠ 0` and vanishing of solutions at `b = 0` when the operator identity is
  nontrivial.
* `Papers.«arxiv-2508.18529».fourier_add_nat_mul_eq_prod`,
  `Papers.«arxiv-2508.18529».fourier_eq_prod_mul_fourier_sub_nat_mul`,
  `Papers.«arxiv-2508.18529».fourier_sub_eq_div`,
  `Papers.«arxiv-2508.18529».fourier_sub_nat_mul_eq_prod_inv`: forward and backward iterated
  transfer identities along `ξ ± m * b`.
* `Papers.«arxiv-2508.18529».nonvanishingProgSet`: the two-sided progression nonvanishing set
  `Θ_{𝓕 f}`, with `nonempty_nonvanishingProgSet_of_ne_zero`, `log_norm_fourier_add_nat_mul`,
  `average_log_norm_fourier_add_nat_mul`, and `log_norm_fourier_sub_nat_mul`.
* `Papers.«arxiv-2508.18529».tendsto_norm_fourier_prog_cocompact`,
  `Papers.«arxiv-2508.18529».tendsto_norm_fourier_add_nat_mul_atTop`,
  `Papers.«arxiv-2508.18529».tendsto_norm_fourier_sub_nat_mul_atTop`,
  `Papers.«arxiv-2508.18529».exists_schwartz_ne_zero_not_tendsto_prog_zero`: decay of
  `‖𝓕 f (ξ + m * b)‖` as `|m| → ∞` for `b ≠ 0`, and a Gaussian witness at `b = 0` showing
  sharpness of `b ≠ 0`.

## Source correspondence

* `hrt.tex` (`arXiv:2508.18529`, 2025-12-13 revision, Section 1 and
  Section 3.2):
  * `\label{eq:TM-identity}` ↔ `modulateCLM`, `translateComboCLM`,
    `sum_compSubConstCLM_eq_modulateCLM_iff`.
  * Fourier convention and intertwining (lines 58--67) ↔ `fourier_apply_eq_integral`,
    `fourier_compSubConstCLM_apply`, `fourier_modulateCLM_apply`.
  * `\label{eq:transfer}` ↔ `trigPoly`, `sum_compSubConstCLM_eq_modulateCLM_iff`,
    `translateComboCLM_eq_modulateCLM_iff`.
  * `\label{eq:iterated-transfer}` and inverted transfer (lines 77--84, 217--222) ↔
    `fourier_add_nat_mul_eq_prod`, `fourier_eq_prod_mul_fourier_sub_nat_mul`,
    `fourier_sub_eq_div`, `fourier_sub_nat_mul_eq_prod_inv`.
  * Two-sided nonvanishing set `\Theta_{\widehat{f}}` and `\label{eq:average-log}` (lines 86--99) ↔
    `nonvanishingProgSet`, `average_log_norm_fourier_add_nat_mul`.
  * `\label{eq:Schwartz-decay}` ↔ `tendsto_norm_fourier_prog_cocompact`,
    `tendsto_norm_fourier_add_nat_mul_atTop`, `tendsto_norm_fourier_sub_nat_mul_atTop`.

## Formalization notes

* Formalization note on `\label{eq:Schwartz-decay}` (Section 1, lines 48--55 and 101--107): the
  setup introduces `b ∈ ℝ` without explicitly recording the standing assumption `b ≠ 0`. Decay of
  `‖𝓕 f (ξ + m * b)‖` as `|m| → ∞` requires `b ≠ 0`, made explicit in
  `tendsto_norm_fourier_prog_cocompact`; at `b = 0`, any Schwartz function with `𝓕 f ξ ≠ 0` (such
  as the Gaussian witness in `exists_schwartz_ne_zero_not_tendsto_prog_zero`) satisfies
  `\label{eq:TM-identity}` with `n = 1`, `c = ![1]`, `x = ![0]` while `m ↦ ‖𝓕 f (ξ + m * 0)‖` is
  a positive constant.
-/

@[expose] public section

open scoped Finset FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2508_18529

/-! ### Modulation and finite translation combinations on Schwartz space -/

private lemma hasTemperateGrowth_exp_modulate (b : ℝ) :
    Function.HasTemperateGrowth (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * b * t)) := by
  have hlin : Function.HasTemperateGrowth (fun t : ℝ ↦ -2 * Real.pi * b * t) := by fun_prop
  have heq :
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * b * t)) =
        (fun x : ℝ ↦ Complex.exp (x * Complex.I)) ∘ (fun t : ℝ ↦ -2 * Real.pi * b * t) := by
    ext t
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hlin

/-- Frequency modulation `f ↦ (t ↦ exp (-2πi b t) * f t)` as a continuous `ℂ`-linear map on the
Schwartz space `𝓢(ℝ, ℂ)`. -/
noncomputable def modulateCLM (b : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * b * t))

/-- Definitional expansion of `modulateCLM` in terms of `SchwartzMap.smulLeftCLM`. -/
theorem modulateCLM_def (b : ℝ) :
    modulateCLM b =
      SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * b * t)) :=
  rfl

@[simp, grind =]
theorem modulateCLM_apply (b : ℝ) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    modulateCLM b f t = Complex.exp (-2 * Real.pi * Complex.I * b * t) * f t := by
  rw [modulateCLM_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_modulate b),
    smul_eq_mul]

@[simp, grind =]
theorem modulateCLM_zero : modulateCLM 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f t
  simp

/-- Modulation is additive in the frequency parameter: modulating by `b₁ + b₂` equals modulating
by `b₂` followed by `b₁`. -/
theorem modulateCLM_add (b₁ b₂ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    modulateCLM (b₁ + b₂) f = modulateCLM b₁ (modulateCLM b₂ f) := by
  ext t
  simp only [modulateCLM_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Every modulation operator `modulateCLM b` is a bijection on `𝓢(ℝ, ℂ)`, with inverse
`modulateCLM (-b)`. -/
theorem modulateCLM_bijective (b : ℝ) : Function.Bijective (modulateCLM b) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨modulateCLM (-b), fun f ↦ ?_, fun f ↦ ?_⟩
  · simp [← modulateCLM_add]
  · simp [← modulateCLM_add]

/-- Finite linear combination of translation operators `∑ k, c k • T_{x k}` as a continuous
`ℂ`-linear map on `𝓢(ℝ, ℂ)`, where `T_a = SchwartzMap.compSubConstCLM ℂ a` sends `f` to
`t ↦ f (t - a)`. -/
noncomputable def translateComboCLM {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ∑ k, c k • SchwartzMap.compSubConstCLM ℂ (x k)

/-- Definitional expansion of `translateComboCLM` as a finite sum of scaled translation
operators. -/
theorem translateComboCLM_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) :
    translateComboCLM c x = ∑ k, c k • SchwartzMap.compSubConstCLM ℂ (x k) :=
  rfl

/-- Applying `translateComboCLM c x` to a Schwartz function `f` yields the finite sum
`∑ k, c k • f.compSubConstCLM ℂ (x k)` in `𝓢(ℝ, ℂ)`. -/
theorem translateComboCLM_eq_sum {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (f : 𝓢(ℝ, ℂ)) :
    translateComboCLM c x f = ∑ k, c k • f.compSubConstCLM ℂ (x k) := by
  simp [translateComboCLM_def]

@[simp, grind =]
theorem translateComboCLM_apply {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    translateComboCLM c x f t = ∑ k, c k * f (t - x k) := by
  simp [translateComboCLM_eq_sum]

/-! ### Trigonometric polynomial symbol and complex entire extension -/

/-- The trigonometric polynomial symbol `ξ ↦ ∑ k, c k * exp (-2πi x k ξ)` associated with
coefficients `c : Fin n → ℂ` and translation nodes `x : Fin n → ℝ`. -/
noncomputable def trigPoly {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) : ℂ :=
  ∑ k, c k * Complex.exp (-2 * Real.pi * Complex.I * x k * ξ)

/-- Definitional expansion of `trigPoly`. -/
theorem trigPoly_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) :
    trigPoly c x ξ = ∑ k, c k * Complex.exp (-2 * Real.pi * Complex.I * x k * ξ) :=
  rfl

@[simp, grind =]
theorem trigPoly_zero_right {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) :
    trigPoly c x 0 = ∑ k, c k := by
  simp [trigPoly_def]

/-- Every trigonometric polynomial `trigPoly c x` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_trigPoly {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) :
    Continuous (trigPoly c x) := by
  unfold trigPoly
  fun_prop

/-- Triangle-inequality uniform bound `‖trigPoly c x ξ‖ ≤ ∑ k, ‖c k‖` on `ℝ`. -/
theorem norm_trigPoly_le {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) :
    ‖trigPoly c x ξ‖ ≤ ∑ k, ‖c k‖ := by
  rw [trigPoly_def]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hexp :
      -2 * (Real.pi : ℂ) * Complex.I * (x k : ℂ) * (ξ : ℂ) =
        ((-2 * Real.pi * x k * ξ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Entire holomorphic extension `z ↦ ∑ k, c k * exp (-2πi x k z)` of `trigPoly` to `ℂ`. -/
noncomputable def trigPolyComplex {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ k, c k * Complex.exp (-2 * Real.pi * Complex.I * x k * z)

/-- Definitional expansion of `trigPolyComplex`. -/
theorem trigPolyComplex_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (z : ℂ) :
    trigPolyComplex c x z = ∑ k, c k * Complex.exp (-2 * Real.pi * Complex.I * x k * z) :=
  rfl

/-- The complex extension `trigPolyComplex c x` is entire (`AnalyticOnNhd ℂ` on `Set.univ`). -/
theorem analyticOnNhd_trigPolyComplex {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) :
    AnalyticOnNhd ℂ (trigPolyComplex c x) Set.univ := by
  intro z _
  unfold trigPolyComplex
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
    analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id))

@[simp, grind =]
theorem trigPolyComplex_ofReal {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) :
    trigPolyComplex c x ξ = trigPoly c x ξ :=
  rfl

/-- The nonvanishing set `{η : ℝ | trigPoly c x η ≠ 0}` of a trigonometric polynomial is open. -/
theorem isOpen_setOf_trigPoly_ne_zero {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) :
    IsOpen {η : ℝ | trigPoly c x η ≠ 0} :=
  isOpen_ne_fun (continuous_trigPoly c x) continuous_const

/-- Identity principle on `ℝ` for trigonometric polynomials: if `trigPoly c x` takes a constant
value `w` on a nonempty open subset `U ⊆ ℝ`, then `trigPoly c x` equals `w` everywhere on `ℝ`. -/
theorem trigPoly_eq_const_of_isOpen {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {w : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ η ∈ U, trigPoly c x η = w) :
    ∀ η : ℝ, trigPoly c x η = w := by
  obtain ⟨η₀, hη₀⟩ := hne
  have hev : ∀ᶠ η : ℝ in 𝓝[≠] η₀, trigPolyComplex c x (η : ℂ) = w := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hη₀)] with η hη
    exact (trigPolyComplex_ofReal c x η).trans (h η hη)
  have htend : Filter.Tendsto Complex.ofReal (𝓝[≠] η₀) (𝓝[≠] (η₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,
      eventually_nhdsWithin_of_forall fun _ hne' ↦ Complex.ofReal_inj.not.mpr hne'⟩
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (η₀ : ℂ), trigPolyComplex c x z = w := fun hnot ↦
    hev.frequently (htend.eventually hnot)
  have heq := (analyticOnNhd_trigPolyComplex c x).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ (η₀ : ℂ)) hfreq
  intro η
  exact (trigPolyComplex_ofReal c x η).symm.trans (heq (Set.mem_univ (η : ℂ)))

/-- If `trigPoly c x` does not vanish identically on `ℝ`, then its nonvanishing locus
`{η : ℝ | trigPoly c x η ≠ 0}` is dense in `ℝ`. -/
theorem dense_setOf_trigPoly_ne_zero {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    (hne : ∃ η : ℝ, trigPoly c x η ≠ 0) : Dense {η : ℝ | trigPoly c x η ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hzero : ∀ η ∈ U, trigPoly c x η = 0 := by
    intro η hη
    by_contra hη0
    have hmem : η ∈ U ∩ {η : ℝ | trigPoly c x η ≠ 0} := ⟨hη, hη0⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨η₁, hη₁⟩ := hne
  exact hη₁ (trigPoly_eq_const_of_isOpen hU hUne hzero η₁)

/-! ### Fourier convention, intertwining, and the transfer equation -/

/-- Pointwise integral formula for the Fourier transform on `𝓢(ℝ, ℂ)`:
`𝓕 f ξ = ∫ t : ℝ, f t * exp (-2πi t ξ)`. -/
theorem fourier_apply_eq_integral (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 f ξ = ∫ t : ℝ, f t * Complex.exp (-2 * Real.pi * Complex.I * t * ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- Intertwining of translation and the Fourier transform:
`𝓕 (f.compSubConstCLM ℂ a) ξ = exp (-2πi a ξ) * 𝓕 f ξ`. -/
theorem fourier_compSubConstCLM_apply (a : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (f.compSubConstCLM ℂ a) ξ =
      Complex.exp (-2 * Real.pi * Complex.I * a * ξ) * 𝓕 f ξ := by
  rw [fourier_apply_eq_integral, fourier_apply_eq_integral, ← MeasureTheory.integral_const_mul]
  simp only [SchwartzMap.compSubConstCLM_apply]
  rw [← MeasureTheory.integral_sub_right_eq_self
    (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * a * ξ) *
      (f t * Complex.exp (-2 * Real.pi * Complex.I * t * ξ))) a]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp, grind =]
theorem fourier_modulateCLM_apply (b : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (modulateCLM b f) ξ = 𝓕 f (ξ + b) := by
  rw [fourier_apply_eq_integral, fourier_apply_eq_integral]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [modulateCLM_apply, mul_comm _ (f t), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp, grind =]
theorem fourier_translateComboCLM_apply {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (f : 𝓢(ℝ, ℂ))
    (ξ : ℝ) :
    𝓕 (translateComboCLM c x f) ξ = trigPoly c x ξ * 𝓕 f ξ := by
  rw [translateComboCLM_eq_sum, FourierTransform.fourier_sum, sum_apply,
    trigPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FourierTransform.fourier_smul, smul_apply, fourier_compSubConstCLM_apply,
    smul_eq_mul]
  ring

private lemma fourier_inj_iff (g₁ g₂ : 𝓢(ℝ, ℂ)) : g₁ = g₂ ↔ ∀ ξ : ℝ, 𝓕 g₁ ξ = 𝓕 g₂ ξ := by
  refine ⟨fun h ξ ↦ by rw [h], fun h ↦ ?_⟩
  have hF : (𝓕 g₁ : 𝓢(ℝ, ℂ)) = (𝓕 g₂ : 𝓢(ℝ, ℂ)) := SchwartzMap.ext h
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) g₁,
    ← FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) g₂, hF]

private lemma exists_fourier_ne_zero_of_ne_zero {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) :
    ∃ ξ₀ : ℝ, 𝓕 f ξ₀ ≠ 0 := by
  by_contra! hall
  exact hf ((fourier_inj_iff f 0).mpr fun ξ ↦ by simp [hall ξ])

/-- A Schwartz function `f` satisfies `translateComboCLM c x f = modulateCLM b f` if and only if
its Fourier transform satisfies `𝓕 f (ξ + b) = trigPoly c x ξ * 𝓕 f ξ` for every `ξ : ℝ`. -/
theorem translateComboCLM_eq_modulateCLM_iff {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b : ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    (translateComboCLM c x f = modulateCLM b f) ↔
      ∀ ξ : ℝ, 𝓕 f (ξ + b) = trigPoly c x ξ * 𝓕 f ξ := by
  rw [fourier_inj_iff]
  refine forall_congr' fun ξ ↦ ?_
  rw [fourier_translateComboCLM_apply, fourier_modulateCLM_apply, eq_comm]

/-- Time--frequency equivalence for finite translation--modulation identities:
`∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f` holds in `𝓢(ℝ, ℂ)` if and only if
`𝓕 f (ξ + b) = trigPoly c x ξ * 𝓕 f ξ` holds for every `ξ : ℝ`. -/
theorem sum_compSubConstCLM_eq_modulateCLM_iff {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b : ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    (∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) ↔
      ∀ ξ : ℝ, 𝓕 f (ξ + b) = trigPoly c x ξ * 𝓕 f ξ := by
  rw [← translateComboCLM_eq_sum, translateComboCLM_eq_modulateCLM_iff]

private lemma fourier_gaussian_pi_apply (ξ : ℝ) :
    𝓕 (SchwartzMap.gaussian (V := ℝ) (b := Real.pi) (by simp [Real.pi_pos])) ξ =
      Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  have hb : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian,
    fourier_gaussian_innerProductSpace hb, div_self hpi, Complex.one_cpow, one_mul,
    Real.norm_eq_abs]
  congr 1
  have hsq : ((|ξ| : ℝ) : ℂ) ^ 2 = (ξ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  rw [hsq]
  field_simp [hpi]

/-- For every nonzero frequency shift `b ≠ 0`, no finite linear combination of translations equals
the modulation operator `modulateCLM b` as an operator on `𝓢(ℝ, ℂ)`. -/
theorem translateComboCLM_ne_modulateCLM_of_ne_zero {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    {b : ℝ} (hb : b ≠ 0) : translateComboCLM c x ≠ modulateCLM b := by
  intro hEq
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := Real.pi) (by simp [Real.pi_pos])
  have hgTM : translateComboCLM c x g = modulateCLM b g := DFunLike.congr_fun hEq g
  have htransfer := (translateComboCLM_eq_modulateCLM_iff c x b g).mp hgTM
  let C : ℝ := ∑ k, ‖c k‖
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let A : ℝ := (C + 1) / (2 * Real.pi * b)
  let ξ : ℝ := -(A + b / 2)
  have hAt := congrArg (‖·‖) (htransfer ξ)
  have hnormF (η : ℝ) : ‖𝓕 g η‖ = Real.exp (-Real.pi * η ^ 2) := by
    rw [fourier_gaussian_pi_apply]
    have hcast : -(Real.pi : ℂ) * (η : ℂ) ^ 2 = ((-Real.pi * η ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_exp_ofReal]
  rw [hnormF (ξ + b), norm_mul, hnormF ξ] at hAt
  have hexp_eq : -Real.pi * (ξ + b) ^ 2 = (C + 1) + (-Real.pi * ξ ^ 2) := by
    have hdiff : ξ ^ 2 - (ξ + b) ^ 2 = (C + 1) / Real.pi := by
      dsimp only [ξ, A]
      field_simp [hb, hpi]
      ring
    linarith [mul_div_cancel₀ (C + 1) hpi, congrArg (Real.pi * ·) hdiff]
  rw [hexp_eq, Real.exp_add] at hAt
  have hle : Real.exp (C + 1) * Real.exp (-Real.pi * ξ ^ 2) ≤ C * Real.exp (-Real.pi * ξ ^ 2) := by
    rw [hAt]
    exact mul_le_mul_of_nonneg_right (norm_trigPoly_le c x ξ) (Real.exp_nonneg _)
  have hC : Real.exp (C + 1) ≤ C := le_of_mul_le_mul_right hle (Real.exp_pos _)
  linarith [Real.add_one_le_exp (C + 1)]

/-- At zero frequency shift (`b = 0`), if `translateComboCLM c x ≠ modulateCLM 0` as operators on
`𝓢(ℝ, ℂ)`, then every Schwartz solution of `translateComboCLM c x f = modulateCLM 0 f` is `0`. -/
theorem eq_zero_of_translateComboCLM_eq_modulateCLM_zero {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    (hne : translateComboCLM c x ≠ modulateCLM 0) {f : 𝓢(ℝ, ℂ)}
    (hTM : translateComboCLM c x f = modulateCLM 0 f) : f = 0 := by
  by_contra hf
  obtain ⟨ξ₀, hξ₀⟩ := exists_fourier_ne_zero_of_ne_zero hf
  have htransfer := (translateComboCLM_eq_modulateCLM_iff c x 0 f).mp hTM
  have hUopen : IsOpen {η : ℝ | 𝓕 f η ≠ 0} := isOpen_ne_fun (𝓕 f).continuous continuous_const
  have hp1 : ∀ η ∈ {η : ℝ | 𝓕 f η ≠ 0}, trigPoly c x η = 1 := by
    intro η hη
    have hηeq := htransfer η
    rw [add_zero] at hηeq
    exact mul_right_cancel₀ hη (hηeq.symm.trans (one_mul _).symm)
  have hall1 := trigPoly_eq_const_of_isOpen hUopen ⟨ξ₀, hξ₀⟩ hp1
  apply hne
  ext g t
  have hg : translateComboCLM c x g = modulateCLM 0 g := by
    rw [translateComboCLM_eq_modulateCLM_iff]
    intro ξ
    rw [add_zero, hall1 ξ, one_mul]
  exact DFunLike.congr_fun hg t

/-! ### Iterated transfer equations along arithmetic progressions -/

/-- Forward `m`-step iteration of the transfer equation: along `ξ + m * b`, `𝓕 f (ξ + m * b)` equals
`(∏ j ∈ Finset.range m, trigPoly c x (ξ + j * b)) * 𝓕 f ξ`. -/
theorem fourier_add_nat_mul_eq_prod {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) (ξ : ℝ) (m : ℕ) :
    𝓕 f (ξ + (m : ℝ) * b) =
      (∏ j ∈ Finset.range m, trigPoly c x (ξ + (j : ℝ) * b)) * 𝓕 f ξ := by
  have htr := (sum_compSubConstCLM_eq_modulateCLM_iff c x b f).mp hTM
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ξ + ((m + 1 : ℕ) : ℝ) * b = (ξ + (m : ℝ) * b) + b := by push_cast; ring
    rw [hstep, htr (ξ + (m : ℝ) * b), ih, Finset.prod_range_succ]
    ring

/-- Backward `m`-step relation expressing `𝓕 f ξ` in terms of `𝓕 f (ξ - m * b)` and the product
`∏ j ∈ Finset.range m, trigPoly c x (ξ - (j + 1) * b)`. -/
theorem fourier_eq_prod_mul_fourier_sub_nat_mul {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ}
    {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) (ξ : ℝ)
    (m : ℕ) :
    𝓕 f ξ =
      (∏ j ∈ Finset.range m, trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b)) *
        𝓕 f (ξ - (m : ℝ) * b) := by
  have htr := (sum_compSubConstCLM_eq_modulateCLM_iff c x b f).mp hTM
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ξ - (m : ℝ) * b = (ξ - ((m + 1 : ℕ) : ℝ) * b) + b := by push_cast; ring
    rw [ih, hstep, htr (ξ - ((m + 1 : ℕ) : ℝ) * b), Finset.prod_range_succ, mul_assoc]

/-- Single-step backward transfer equation: whenever `trigPoly c x (ξ - b) ≠ 0`,
`𝓕 f (ξ - b) = 𝓕 f ξ / trigPoly c x (ξ - b)`. -/
theorem fourier_sub_eq_div {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hp : trigPoly c x (ξ - b) ≠ 0) :
    𝓕 f (ξ - b) = 𝓕 f ξ / trigPoly c x (ξ - b) := by
  have htr := (sum_compSubConstCLM_eq_modulateCLM_iff c x b f).mp hTM (ξ - b)
  rw [sub_add_cancel] at htr
  exact eq_div_of_mul_eq hp (mul_comm _ _ |>.trans htr.symm)

/-! ### Two-sided progression nonvanishing set and logarithmic averages -/

/-- The two-sided progression nonvanishing set
`Θ_{𝓕 f} = {ξ : ℝ | ∀ m : ℤ, 𝓕 f (ξ + m * b) ≠ 0}`. -/
def nonvanishingProgSet (b : ℝ) (f : 𝓢(ℝ, ℂ)) : Set ℝ :=
  {ξ : ℝ | ∀ m : ℤ, 𝓕 f (ξ + (m : ℝ) * b) ≠ 0}

/-- Definitional expansion of `nonvanishingProgSet`. -/
theorem nonvanishingProgSet_def (b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    nonvanishingProgSet b f = {ξ : ℝ | ∀ m : ℤ, 𝓕 f (ξ + (m : ℝ) * b) ≠ 0} :=
  rfl

@[simp, grind =]
theorem mem_nonvanishingProgSet_iff (b : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ξ ∈ nonvanishingProgSet b f ↔ ∀ m : ℤ, 𝓕 f (ξ + (m : ℝ) * b) ≠ 0 :=
  Iff.rfl

/-- Membership in `nonvanishingProgSet b f` is invariant under integer shifts by `b`. -/
theorem add_int_mul_mem_nonvanishingProgSet_iff (b : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) (k : ℤ) :
    ξ + (k : ℝ) * b ∈ nonvanishingProgSet b f ↔ ξ ∈ nonvanishingProgSet b f := by
  simp only [mem_nonvanishingProgSet_iff]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · have hm := h (m - k)
    convert hm using 2
    push_cast
    ring
  · have hm := h (k + m)
    convert hm using 2
    push_cast
    ring

/-- At every `ξ ∈ nonvanishingProgSet b f`, the Fourier transform `𝓕 f ξ` is nonzero. -/
theorem fourier_ne_zero_of_mem_nonvanishingProgSet {b : ℝ} {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) : 𝓕 f ξ ≠ 0 := by
  simpa using hξ 0

/-- If `nonvanishingProgSet b f` contains a point `ξ`, then the Schwartz function `f` is nonzero. -/
theorem ne_zero_of_mem_nonvanishingProgSet {b : ℝ} {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) : f ≠ 0 := by
  rintro rfl
  exact fourier_ne_zero_of_mem_nonvanishingProgSet hξ (by simp)

/-- If `f` satisfies the translation--modulation identity and `ξ ∈ nonvanishingProgSet b f`, then
the trigonometric polynomial `trigPoly c x` never vanishes along the two-sided progression
`ξ + j * b` (`j ∈ ℤ`). -/
theorem trigPoly_ne_zero_of_mem_nonvanishingProgSet {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f)
    {ξ : ℝ} (hξ : ξ ∈ nonvanishingProgSet b f) (j : ℤ) :
    trigPoly c x (ξ + (j : ℝ) * b) ≠ 0 := by
  have htr := (sum_compSubConstCLM_eq_modulateCLM_iff c x b f).mp hTM (ξ + (j : ℝ) * b)
  have hstep : (ξ + (j : ℝ) * b) + b = ξ + ((j + 1 : ℤ) : ℝ) * b := by push_cast; ring
  rw [hstep] at htr
  exact left_ne_zero_of_mul (htr ▸ hξ (j + 1))

private lemma sub_nat_mul_eq_add_intCast (ξ b : ℝ) (k : ℕ) :
    ξ - (k : ℝ) * b = ξ + (Int.cast (-(k : ℤ)) : ℝ) * b := by
  push_cast
  ring

/-- Backward `m`-step product formula on `nonvanishingProgSet b f`: `𝓕 f (ξ - m * b)` equals
`(∏ j ∈ Finset.range m, (trigPoly c x (ξ - (j + 1) * b))⁻¹) * 𝓕 f ξ`. -/
theorem fourier_sub_nat_mul_eq_prod_inv {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ}
    {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) (m : ℕ) :
    𝓕 f (ξ - (m : ℝ) * b) =
      (∏ j ∈ Finset.range m, (trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b))⁻¹) *
        𝓕 f ξ := by
  have hprod_ne :
      (∏ j ∈ Finset.range m, trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [sub_nat_mul_eq_add_intCast]
    exact trigPoly_ne_zero_of_mem_nonvanishingProgSet hTM hξ (-((j + 1 : ℕ) : ℤ))
  rw [Finset.prod_inv_distrib, fourier_eq_prod_mul_fourier_sub_nat_mul hTM ξ m,
    inv_mul_cancel_left₀ hprod_ne]

/-- Under the translation--modulation identity, two-sided progression nonvanishing
`ξ ∈ nonvanishingProgSet b f` is equivalent to `𝓕 f ξ ≠ 0` together with forward nonvanishing
`∀ j : ℕ, trigPoly c x (ξ + j * b) ≠ 0`. -/
theorem mem_nonvanishingProgSet_iff_fourier_ne_zero_and_forall_nat {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) (ξ : ℝ) :
    ξ ∈ nonvanishingProgSet b f ↔
      𝓕 f ξ ≠ 0 ∧ ∀ j : ℕ, trigPoly c x (ξ + (j : ℝ) * b) ≠ 0 := by
  refine ⟨fun hξ ↦ ⟨fourier_ne_zero_of_mem_nonvanishingProgSet hξ, fun j ↦ ?_⟩, ?_⟩
  · simpa using trigPoly_ne_zero_of_mem_nonvanishingProgSet hTM hξ j
  · rintro ⟨hF0, hp⟩ m
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [Int.cast_natCast, fourier_add_nat_mul_eq_prod hTM ξ k]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp j) hF0
    · rw [← sub_nat_mul_eq_add_intCast]
      intro hzero
      have hback := fourier_eq_prod_mul_fourier_sub_nat_mul hTM ξ k
      rw [hzero, mul_zero] at hback
      exact hF0 hback

/-- Every nonzero Schwartz solution `f ≠ 0` of the translation--modulation identity admits a
frequency `ξ ∈ nonvanishingProgSet b f` along whose entire two-sided `b`-progression `𝓕 f` never
vanishes. -/
theorem nonempty_nonvanishingProgSet_of_ne_zero {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ}
    {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) (hf : f ≠ 0) :
    (nonvanishingProgSet b f).Nonempty := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_fourier_ne_zero_of_ne_zero hf
  have htr := (sum_compSubConstCLM_eq_modulateCLM_iff c x b f).mp hTM (ξ₀ - b)
  rw [sub_add_cancel] at htr
  have hp_ne : ∃ η : ℝ, trigPoly c x η ≠ 0 :=
    ⟨ξ₀ - b, left_ne_zero_of_mul (htr ▸ hξ₀)⟩
  have hS_open : IsOpen {η : ℝ | trigPoly c x η ≠ 0} := isOpen_setOf_trigPoly_ne_zero c x
  have hS_dense : Dense {η : ℝ | trigPoly c x η ≠ 0} := dense_setOf_trigPoly_ne_zero hp_ne
  have h_open (j : ℕ) : IsOpen {ξ : ℝ | trigPoly c x (ξ + (j : ℝ) * b) ≠ 0} :=
    hS_open.preimage (Homeomorph.addRight ((j : ℝ) * b)).continuous
  have h_dense (j : ℕ) : Dense {ξ : ℝ | trigPoly c x (ξ + (j : ℝ) * b) ≠ 0} :=
    hS_dense.preimage (Homeomorph.addRight ((j : ℝ) * b)).isOpenMap
  have hInter_dense :
      Dense (⋂ j : ℕ, {ξ : ℝ | trigPoly c x (ξ + (j : ℝ) * b) ≠ 0}) :=
    dense_iInter_of_isOpen h_open h_dense
  have hV_open : IsOpen {ξ : ℝ | 𝓕 f ξ ≠ 0} := isOpen_ne_fun (𝓕 f).continuous continuous_const
  obtain ⟨ξ, hξV, hξI⟩ := hInter_dense.inter_open_nonempty _ hV_open ⟨ξ₀, hξ₀⟩
  refine ⟨ξ, (mem_nonvanishingProgSet_iff_fourier_ne_zero_and_forall_nat hTM ξ).mpr ⟨hξV, ?_⟩⟩
  intro j
  exact Set.mem_iInter.mp hξI j

/-- Strict positivity of `‖𝓕 f (ξ + m * b)‖` for `ξ ∈ nonvanishingProgSet b f` and `m : ℤ`,
guarding real logarithms along the progression. -/
theorem norm_fourier_pos_of_mem_nonvanishingProgSet {b : ℝ} {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) (m : ℤ) : 0 < ‖𝓕 f (ξ + (m : ℝ) * b)‖ :=
  norm_pos_iff.mpr (hξ m)

/-- Strict positivity of `‖𝓕 f ξ‖` for `ξ ∈ nonvanishingProgSet b f`. -/
theorem norm_fourier_self_pos_of_mem_nonvanishingProgSet {b : ℝ} {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) : 0 < ‖𝓕 f ξ‖ :=
  norm_pos_iff.mpr (fourier_ne_zero_of_mem_nonvanishingProgSet hξ)

/-- Strict positivity of `‖trigPoly c x (ξ + j * b)‖` for `ξ ∈ nonvanishingProgSet b f` and `j : ℤ`,
guarding real logarithms of the trigonometric factors. -/
theorem norm_trigPoly_pos_of_mem_nonvanishingProgSet {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f)
    {ξ : ℝ} (hξ : ξ ∈ nonvanishingProgSet b f) (j : ℤ) :
    0 < ‖trigPoly c x (ξ + (j : ℝ) * b)‖ :=
  norm_pos_iff.mpr (trigPoly_ne_zero_of_mem_nonvanishingProgSet hTM hξ j)

/-- Unaveraged forward logarithmic transfer identity on `nonvanishingProgSet b f`:
`log ‖𝓕 f (ξ + m * b)‖ = (∑ j ∈ Finset.range m, log ‖trigPoly c x (ξ + j * b)‖) + log ‖𝓕 f ξ‖`. -/
theorem log_norm_fourier_add_nat_mul {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) (m : ℕ) :
    Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖ =
      (∑ j ∈ Finset.range m, Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖) +
        Real.log ‖𝓕 f ξ‖ := by
  have hp_ne (j : ℕ) : ‖trigPoly c x (ξ + (j : ℝ) * b)‖ ≠ 0 := by
    simpa using (norm_trigPoly_pos_of_mem_nonvanishingProgSet hTM hξ j).ne'
  have hprod_ne :
      (∏ j ∈ Finset.range m, ‖trigPoly c x (ξ + (j : ℝ) * b)‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp_ne j
  have hF_ne : ‖𝓕 f ξ‖ ≠ 0 := (norm_fourier_self_pos_of_mem_nonvanishingProgSet hξ).ne'
  rw [fourier_add_nat_mul_eq_prod hTM ξ m, norm_mul, norm_prod, Real.log_mul hprod_ne hF_ne,
    Real.log_prod fun j _ ↦ hp_ne j]

/-- Averaged forward logarithmic transfer identity for `1 ≤ m` and `ξ ∈ nonvanishingProgSet b f`:
`(1 / m) * log ‖𝓕 f (ξ + m * b)‖` decomposes as the arithmetic mean of `log ‖trigPoly c x‖` along
the orbit plus `(1 / m) * log ‖𝓕 f ξ‖`. -/
theorem average_log_norm_fourier_add_nat_mul {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ}
    {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖ =
      (m : ℝ)⁻¹ *
          (∑ j ∈ Finset.range m, Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖) +
        (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_eq_iff_eq_mul₀ hm_ne, log_norm_fourier_add_nat_mul hTM hξ m, mul_add,
    mul_inv_cancel_left₀ hm_ne, mul_inv_cancel_left₀ hm_ne]

/-- Unaveraged backward logarithmic transfer identity on `nonvanishingProgSet b f`:
`log ‖𝓕 f (ξ - m * b)‖ = log ‖𝓕 f ξ‖ - ∑ j ∈ Finset.range m, log ‖trigPoly c x (ξ - (j + 1) * b)‖`.
-/
theorem log_norm_fourier_sub_nat_mul {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) (m : ℕ) :
    Real.log ‖𝓕 f (ξ - (m : ℝ) * b)‖ =
      Real.log ‖𝓕 f ξ‖ -
        ∑ j ∈ Finset.range m, Real.log ‖trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b)‖ := by
  have hp_ne (j : ℕ) : ‖trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b)‖ ≠ 0 := by
    rw [sub_nat_mul_eq_add_intCast]
    exact (norm_trigPoly_pos_of_mem_nonvanishingProgSet hTM hξ (-((j + 1 : ℕ) : ℤ))).ne'
  have hprod_ne :
      (∏ j ∈ Finset.range m, ‖trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b)‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp_ne j
  have hFsub_ne : ‖𝓕 f (ξ - (m : ℝ) * b)‖ ≠ 0 := by
    rw [sub_nat_mul_eq_add_intCast]
    exact (norm_fourier_pos_of_mem_nonvanishingProgSet hξ (-(m : ℤ))).ne'
  have hrel := congrArg (fun z : ℂ ↦ Real.log ‖z‖)
    (fourier_eq_prod_mul_fourier_sub_nat_mul hTM ξ m)
  rw [norm_mul, norm_prod, Real.log_mul hprod_ne hFsub_ne, Real.log_prod fun j _ ↦ hp_ne j] at hrel
  linarith

/-- Averaged backward logarithmic transfer identity for `1 ≤ m` and `ξ ∈ nonvanishingProgSet b f`.
-/
theorem average_log_norm_fourier_sub_nat_mul {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ} {b : ℝ}
    {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ - (m : ℝ) * b)‖ =
      (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖ -
        (m : ℝ)⁻¹ *
          ∑ j ∈ Finset.range m,
            Real.log ‖trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b)‖ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_eq_iff_eq_mul₀ hm_ne, log_norm_fourier_sub_nat_mul hTM hξ m, mul_sub,
    mul_inv_cancel_left₀ hm_ne, mul_inv_cancel_left₀ hm_ne]

/-! ### Schwartz decay along arithmetic progressions -/

private lemma tendsto_natCast_cocompact_int :
    Filter.Tendsto ((↑) : ℕ → ℤ) Filter.atTop (Filter.cocompact ℤ) := by
  rw [Filter.cocompact_eq_cofinite]
  exact Nat.cast_injective.tendsto_cofinite.mono_left Nat.cofinite_eq_atTop.ge

private lemma tendsto_neg_natCast_cocompact_int :
    Filter.Tendsto (fun m : ℕ ↦ -(m : ℤ)) Filter.atTop (Filter.cocompact ℤ) := by
  rw [Filter.cocompact_eq_cofinite]
  have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℤ)) := fun _ _ h ↦
    Nat.cast_injective (neg_inj.mp h)
  exact hinj.tendsto_cofinite.mono_left Nat.cofinite_eq_atTop.ge

/-- Two-sided Schwartz decay along a nondegenerate arithmetic progression: for `b ≠ 0`,
`f ∈ 𝓢(ℝ, ℂ)`, and `ξ : ℝ`, `‖𝓕 f (ξ + m * b)‖ → 0` along `Filter.cocompact ℤ`. -/
theorem tendsto_norm_fourier_prog_cocompact {b : ℝ} (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Filter.Tendsto (fun m : ℤ ↦ ‖𝓕 f (ξ + (m : ℝ) * b)‖) (Filter.cocompact ℤ) (nhds 0) := by
  have hcast : Filter.Tendsto ((↑) : ℤ → ℝ) (Filter.cocompact ℤ) (Filter.cocompact ℝ) :=
    Int.isClosedEmbedding_coe_real.tendsto_cocompact
  have hmul : Filter.Tendsto (fun m : ℤ ↦ (m : ℝ) * b) (Filter.cocompact ℤ) (Filter.cocompact ℝ) :=
    (Homeomorph.mulRight₀ b hb).isClosedEmbedding.tendsto_cocompact.comp hcast
  have hprog :
      Filter.Tendsto (fun m : ℤ ↦ ξ + (m : ℝ) * b) (Filter.cocompact ℤ) (Filter.cocompact ℝ) :=
    (Homeomorph.addLeft ξ).isClosedEmbedding.tendsto_cocompact.comp hmul
  have h0 : Filter.Tendsto (fun m : ℤ ↦ ‖𝓕 f (ξ + (m : ℝ) * b)‖) (Filter.cocompact ℤ)
      (nhds ‖(0 : ℂ)‖) :=
    (((𝓕 f).tendsto_cocompact.comp hprog).norm).congr fun _ ↦ rfl
  rwa [norm_zero] at h0

/-- Forward Schwartz decay along `ξ + m * b` as `m → ∞` in `ℕ` when `b ≠ 0`. -/
theorem tendsto_norm_fourier_add_nat_mul_atTop {b : ℝ} (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ ‖𝓕 f (ξ + (m : ℝ) * b)‖) Filter.atTop (nhds 0) :=
  ((tendsto_norm_fourier_prog_cocompact hb f ξ).comp tendsto_natCast_cocompact_int).congr
    fun m ↦ by simp

/-- Backward Schwartz decay along `ξ - m * b` as `m → ∞` in `ℕ` when `b ≠ 0`. -/
theorem tendsto_norm_fourier_sub_nat_mul_atTop {b : ℝ} (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ ‖𝓕 f (ξ - (m : ℝ) * b)‖) Filter.atTop (nhds 0) := by
  have h := (tendsto_norm_fourier_prog_cocompact hb f ξ).comp tendsto_neg_natCast_cocompact_int
  refine h.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  congr 2
  push_cast
  ring

/-- Sharpness of `b ≠ 0` for progression decay: at `b = 0`, the Gaussian `t ↦ exp (-π t²)` in
`𝓢(ℝ, ℂ)` is nonzero, satisfies the translation--modulation identity with `n = 1`, `c = ![1]`,
`x = ![0]`, and has `ξ ∈ nonvanishingProgSet 0 f` for every `ξ : ℝ`, yet `‖𝓕 f (ξ + m * 0)‖` fails
to converge to `0` along both `Filter.cocompact ℤ` and `Filter.atTop`. -/
theorem exists_schwartz_ne_zero_not_tendsto_prog_zero :
    ∃ (f : 𝓢(ℝ, ℂ)),
      f ≠ 0 ∧
      (∑ k : Fin 1, (![1] k : ℂ) • f.compSubConstCLM ℂ (![0] k) = modulateCLM 0 f) ∧
      (∀ ξ : ℝ, ξ ∈ nonvanishingProgSet 0 f) ∧
      (∀ ξ : ℝ,
        ¬ Filter.Tendsto (fun m : ℤ ↦ ‖𝓕 f (ξ + (m : ℝ) * (0 : ℝ))‖)
            (Filter.cocompact ℤ) (nhds 0)) ∧
      (∀ ξ : ℝ,
        ¬ Filter.Tendsto (fun m : ℕ ↦ ‖𝓕 f (ξ + (m : ℝ) * (0 : ℝ))‖)
            Filter.atTop (nhds 0)) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := Real.pi) (by simp [Real.pi_pos])
  have hg_ne : g ≠ 0 := by
    intro h0
    have hval := congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ φ 0) h0
    simp [g] at hval
  have hg_TM : ∑ k : Fin 1, (![1] k : ℂ) • g.compSubConstCLM ℂ (![0] k) = modulateCLM 0 g := by
    ext t
    simp
  have hg_Fne (ξ : ℝ) : 𝓕 g ξ ≠ 0 := by
    rw [fourier_gaussian_pi_apply]
    exact Complex.exp_ne_zero _
  have hg_prog (ξ : ℝ) : ξ ∈ nonvanishingProgSet 0 g := by
    intro m
    simpa using hg_Fne ξ
  have hg_not_nat (ξ : ℝ) :
      ¬ Filter.Tendsto (fun m : ℕ ↦ ‖𝓕 g (ξ + (m : ℝ) * (0 : ℝ))‖) Filter.atTop (nhds 0) := by
    simp only [mul_zero, add_zero]
    intro ht
    exact hg_Fne ξ (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht))
  have hg_not_int (ξ : ℝ) :
      ¬ Filter.Tendsto (fun m : ℤ ↦ ‖𝓕 g (ξ + (m : ℝ) * (0 : ℝ))‖)
          (Filter.cocompact ℤ) (nhds 0) :=
    fun ht ↦ hg_not_nat ξ ((ht.comp tendsto_natCast_cocompact_int).congr fun m ↦ by simp)
  exact ⟨g, hg_ne, hg_TM, hg_prog, hg_not_int, hg_not_nat⟩

end Papers.arxiv_2508_18529
