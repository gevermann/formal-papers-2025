module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalStockwellAsymptotics

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Relation Between Fractional Stockwell and Wavelet Transforms and Abelian Results

This module formalizes Section 4.2 (*Abelian results for the FRWT*) of Snježana Maksimović,
*Asymptotic results for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`) under standard Lean axioms, together with the necessary repairs:

1. **Repaired Lemma 4.4 (`\label{lema1}`, lines 413–418)**: `modulateCLM c g ∈ 𝓢₀(ℝ)` fails for
   generic `g ∈ 𝓢₀(ℝ)` when `c ≠ 0` (`erratum_lema1_counterexample`, noting `frftCsc α ≠ 0`
   whenever `Real.sin α ≠ 0`). We prove the exact equivalence
   `modulateCLM c g ∈ SchwartzMap.lizorkinSubmodule ℝ` iff `fourierSymmCLM g` is flat at `-c`
   (`modulateCLM_mem_lizorkinSubmodule_iff`), equivalently `g = modulateCLM (-c) ψ` with
   `ψ ∈ SchwartzMap.lizorkinSubmodule ℝ`.
2. **Eq. (4.5) `\eqref{veza}` and Repaired Proposition 4.5 (`\label{prop1}`, lines 409–423)**:
   Exact test-function identities `frstTestSchwartz_eq_frwtKernelSchwartz_modulateCLM`,
   `frwtKernelSchwartz_modulateCLM_eq_frstTestSchwartz`, and their `α = π / 2` classical
   specializations (`stockwellTestSchwartz_eq_waveletTestSchwartz_modulateCLM`,
   `waveletTestSchwartz_modulateCLM_eq_stockwellTestSchwartz`), yielding `\eqref{veza}` for every
   `α` with `Real.sin α ≠ 0`, `f : 𝓢'(ℝ, ℂ)`, `g : 𝓢(ℝ, ℂ)`, `x : ℝ`, and `ξ > 0`
   (Counterexample 6 shows it cannot be stated on `𝓢₀'(ℝ)`), as well as Schwartz/classical
   compatibility with `frstFun` and `frwtFun`.
3. **Half-plane convergence (`HasYPlusKernelConvergence`)**: Four-part convergence on
   `halfPlane` (`ℝ × ℝ⁺`) — pointwise, compact-uniform, eventual polynomial
   `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^s` bound, and weak `schwartzYPlusSubmodule` convergence — together
   with `tendsto_schwartzYPlus_integral_of_abelian` and lifting theorems from
   `HasYKernelConvergence`.
4. **Repaired Theorem 4.6 (`\label{te3}`, lines 426–444)**: Proved in the full four-part
   `HasYPlusKernelConvergence` sense on `𝓢'(ℝ, ℂ)` for every `α` with `0 < Real.sin α`
   (extending `(2kπ, (2k+1/2)π)` to `(2kπ, (2k+1)π)`), with the required modulation
   `distModulate (ξ * ((frftCsc α)⁻¹ - 1)) u` (reducing to `distModulate ((frftCsc α)⁻¹ - 1) u` at
   `ξ = 1`, per Counterexample 9), together with the equivalent modulation-free form
   `waveletDist (modulateCLM (frftCsc α) g) u`, the multiplicative-scale `(ε x, ε ξ)` form, and
   the classical `α = π / 2` case.

Repaired Theorem 4.7 lives in
`Papers.arxiv_2509_17909.WaveletStockwellHalfPlaneAsymptotics`.

## Main declarations

* `modulateCLM_mem_lizorkinSubmodule_iff`, `modulateCLM_mem_lizorkinSubmodule_iff_flatSubmodule`,
  `modulateCLM_mem_lizorkinSubmodule_iff_exists`: repaired Lemma 4.4.
* `frstTestSchwartz_eq_frwtKernelSchwartz_modulateCLM`,
  `frwtKernelSchwartz_modulateCLM_eq_frstTestSchwartz`,
  `stockwellTestSchwartz_eq_waveletTestSchwartz_modulateCLM`,
  `waveletTestSchwartz_modulateCLM_eq_stockwellTestSchwartz`,
  `frstDist_eq_frwtKernelDist_modulateCLM`, `frwtKernelDist_modulateCLM_eq_frstDist`,
  `frstFun_eq_frwtFun_modulateFun`: Eq. (4.5) `\eqref{veza}` and repaired Proposition 4.5.
* `HasYPlusKernelConvergence`, `hasYPlusKernelConvergence_iff`,
  `HasYPlusKernelConvergence.exists_Ioo_bound`, `aestronglyMeasurable_of_continuousOn_halfPlane`,
  `continuousOn_waveletTestSchwartz`, `continuousOn_frwtKernelSchwartz`,
  `aestronglyMeasurable_frwtKernelDist_scaled`, `tendsto_schwartzYPlus_integral_of_abelian`,
  `hasYPlusKernelConvergence_congr_halfPlane`,
  `hasYPlusKernelConvergence_of_hasYKernelConvergence_mul`,
  `hasYPlusKernelConvergence_comp_snd_inv`: half-plane convergence infrastructure.
* `distDilate_eq_rpow_smul_of_hasQuasiasymptoticAtZero`,
  `frwt_asymptotic_atZero_modulateCLM`, `frwt_asymptotic_atZero_modulateCLM_clean`,
  `frwt_asymptotic_atZero_modulateCLM_mul`, `frwt_asymptotic_atZero_pi_div_two`:
  homogeneity of quasiasymptotic limits and repaired Theorem 4.6.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 4.2 (`\eqref{veza}`, lines 406–444).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Repaired Lemma 4.4 (`\label{lema1}`, lines 413–418) -/

@[simp]
theorem modulateCLM_zero (g : 𝓢(ℝ, ℂ)) : modulateCLM 0 g = g := by
  ext x
  simp [modulateCLM_apply, modulateFun_apply]

theorem modulateCLM_modulateCLM (a b : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM a (modulateCLM b g) = modulateCLM (a + b) g := by
  ext x
  simp only [modulateCLM_apply, modulateFun_apply]
  have hexp : Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
      Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((a + b : ℝ) : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) * g x)
      = (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * (b : ℂ) * (x : ℂ))) * g x := by ring
    _ = _ := by rw [hexp]

@[simp]
theorem modulateCLM_neg_cancel (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM c (modulateCLM (-c) g) = g := by
  rw [modulateCLM_modulateCLM, add_neg_cancel, modulateCLM_zero]

@[simp]
theorem modulateCLM_cancel_neg (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM (-c) (modulateCLM c g) = g := by
  rw [modulateCLM_modulateCLM, neg_add_cancel, modulateCLM_zero]

@[simp]
theorem modulateCLM_eq_zero_iff (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM c g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 := congrArg (modulateCLM (-c)) h
  simpa using h1

theorem modulateCLM_ne_zero_iff (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM c g ≠ 0 ↔ g ≠ 0 :=
  (modulateCLM_eq_zero_iff c g).not

theorem fourierSymmCLM_modulateCLM_eq_compSubConst (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    fourierSymmCLM (modulateCLM c g) =
      SchwartzMap.compSubConstCLM ℂ c (fourierSymmCLM g) := by
  ext w
  rw [fourierSymmCLM_modulateCLM, SchwartzMap.compSubConstCLM_apply]

theorem mem_psiSubmodule_iff_iteratedDeriv {φ : 𝓢(ℝ, ℂ)} :
    φ ∈ SchwartzMap.psiSubmodule ℝ ↔ ∀ n : ℕ, iteratedDeriv n (φ : ℝ → ℂ) 0 = 0 := by
  rw [SchwartzMap.mem_psiSubmodule_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]

/-- **Repaired Lemma 4.4 (`\label{lema1}`, lines 413–418)**, flatness characterization:
for any `c : ℝ` and `g : 𝓢(ℝ, ℂ)`, `modulateCLM c g ∈ 𝓢₀(ℝ)` if and only if
`fourierSymmCLM g` is flat at `-c` (`∀ n, iteratedDeriv n (fourierSymmCLM g) (-c) = 0`).
In particular, when `Real.sin α ≠ 0` (`frftCsc α ≠ 0`), generic `g ∈ 𝓢₀(ℝ)` fail this condition
(flatness at `0` does not imply flatness at `-frftCsc α`). -/
theorem modulateCLM_mem_lizorkinSubmodule_iff (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM c g ∈ SchwartzMap.lizorkinSubmodule ℝ ↔
      ∀ n : ℕ, iteratedDeriv n (fourierSymmCLM g : ℝ → ℂ) (-c) = 0 := by
  rw [mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule,
    fourierSymmCLM_modulateCLM_eq_compSubConst, mem_psiSubmodule_iff_iteratedDeriv]
  refine forall_congr' fun n ↦ ?_
  have hcoe : (SchwartzMap.compSubConstCLM ℂ c (fourierSymmCLM g) : ℝ → ℂ) =
      fun w ↦ (fourierSymmCLM g : ℝ → ℂ) (w - c) := by
    ext w; simp [SchwartzMap.compSubConstCLM_apply]
  have hshift := congrFun (iteratedDeriv_comp_sub_const n (fourierSymmCLM g : ℝ → ℂ) c) 0
  rw [hcoe, hshift, zero_sub]

/-- Flat-submodule form of Repaired Lemma 4.4: `modulateCLM c g ∈ 𝓢₀(ℝ)` iff
`fourierSymmCLM g ∈ SchwartzMap.flatSubmodule ℂ {-c}`. -/
theorem modulateCLM_mem_lizorkinSubmodule_iff_flatSubmodule (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM c g ∈ SchwartzMap.lizorkinSubmodule ℝ ↔
      fourierSymmCLM g ∈ SchwartzMap.flatSubmodule ℂ ({-c} : Set ℝ) := by
  rw [modulateCLM_mem_lizorkinSubmodule_iff, SchwartzMap.mem_flatSubmodule_iff]
  constructor
  · intro h n x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]
    exact h n
  · intro h n
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]
    exact h n (-c) rfl

/-- Existential parametrization form of Repaired Lemma 4.4:
`modulateCLM c g ∈ 𝓢₀(ℝ)` iff `g = modulateCLM (-c) ψ` for some `ψ ∈ 𝓢₀(ℝ)`. -/
theorem modulateCLM_mem_lizorkinSubmodule_iff_exists (c : ℝ) (g : 𝓢(ℝ, ℂ)) :
    modulateCLM c g ∈ SchwartzMap.lizorkinSubmodule ℝ ↔
      ∃ ψ ∈ SchwartzMap.lizorkinSubmodule ℝ, g = modulateCLM (-c) ψ := by
  refine ⟨fun h ↦ ⟨modulateCLM c g, h, (modulateCLM_cancel_neg c g).symm⟩, ?_⟩
  rintro ⟨ψ, hψ, rfl⟩
  simpa using hψ

/-- Cancellation form of Repaired Lemma 4.4: `modulateCLM c (modulateCLM (-c) ψ) ∈ 𝓢₀(ℝ)` iff
`ψ ∈ 𝓢₀(ℝ)`, preserving `modulateCLM (-c) ψ ≠ 0 ↔ ψ ≠ 0`. -/
theorem modulateCLM_neg_mem_lizorkinSubmodule_iff (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    modulateCLM c (modulateCLM (-c) ψ) ∈ SchwartzMap.lizorkinSubmodule ℝ ↔
      ψ ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rw [modulateCLM_neg_cancel]

/-- At `c = 0`, `modulateCLM 0 g ∈ 𝓢₀(ℝ)` reduces directly to `g ∈ 𝓢₀(ℝ)`. -/
theorem modulateCLM_zero_mem_lizorkinSubmodule_iff (g : 𝓢(ℝ, ℂ)) :
    modulateCLM 0 g ∈ SchwartzMap.lizorkinSubmodule ℝ ↔
      g ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rw [modulateCLM_zero]

/-- Regularity and nonvanishing preservation for the frequency-shifted Lizorkin family
`g = modulateCLM (-c) ψ`. -/
theorem modulateCLM_neg_of_mem_lizorkinSubmodule (c : ℝ) {ψ : 𝓢(ℝ, ℂ)}
    (hψ : ψ ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    modulateCLM c (modulateCLM (-c) ψ) ∈ SchwartzMap.lizorkinSubmodule ℝ ∧
      (∀ n : ℕ, iteratedDeriv n (fourierSymmCLM (modulateCLM (-c) ψ) : ℝ → ℂ) (-c) = 0) ∧
      (ψ ≠ 0 → modulateCLM (-c) ψ ≠ 0) := by
  have hmem : modulateCLM c (modulateCLM (-c) ψ) ∈ SchwartzMap.lizorkinSubmodule ℝ := by
    rwa [modulateCLM_neg_cancel]
  exact ⟨hmem, (modulateCLM_mem_lizorkinSubmodule_iff c (modulateCLM (-c) ψ)).mp hmem,
    fun hne ↦ (modulateCLM_ne_zero_iff (-c) ψ).mpr hne⟩

private lemma star_cexp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := by
  rw [← starRingEnd_apply, ← Complex.exp_conj, starRingEnd_apply]

/-! ### 2. Eq. (4.5) `\eqref{veza}` and Repaired Proposition 4.5 (`\label{prop1}`, lines 409–423) -/

/-- Test-function form of Eq. (4.5) (`\eqref{veza}`) relating `frstTestSchwartz α g x ξ` and
`frwtKernelSchwartz α (modulateCLM (frftCsc α) g) x ξ⁻¹` for `Real.sin α ≠ 0` and `ξ > 0`. -/
theorem frstTestSchwartz_eq_frwtKernelSchwartz_modulateCLM {α : ℝ} (_hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) •
        frstTestSchwartz α g x ξ =
      (((Real.sqrt ξ : ℝ) : ℂ) * frftConst α *
        Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ : ℝ) : ℂ))) •
        frwtKernelSchwartz α (modulateCLM (frftCsc α) g) x ξ⁻¹ := by
  have hξ_inv : 0 < ξ⁻¹ := inv_pos.mpr hξ
  ext t
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, frstTestSchwartz_apply, frstKernel_def,
    frftKernel_def, frwtKernelSchwartz_apply_of_pos α (modulateCLM (frftCsc α) g) x hξ_inv t,
    div_inv_eq_mul, mul_comm (t - x) ξ, modulateCLM_apply, modulateFun_apply, star_mul',
    star_cexp, Real.sqrt_inv, inv_inv, abs_of_pos hξ,
    chirpFun_apply, chirpFun_apply]
  have hconj :
      Complex.exp (star (Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ)) := by
    congr 1
    simp only [← starRingEnd_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt ξ : ℝ) : ℂ) * ((Real.sqrt ξ : ℝ) : ℂ) = (ξ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hξ.le]
  have hexp_lhs :
      Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((frftCot α * t ^ 2 / 2 - frftCsc α * t * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_rhs :
      Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2)) =
        Complex.exp (Complex.I * ((frftCot α * t ^ 2 / 2 - frftCsc α * t * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hconj]
  calc Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) *
        ((ξ : ℂ) * star (g (ξ * (t - x))) * (frftConst α *
          Complex.exp (Complex.I *
            (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ))))
      = (ξ : ℂ) * frftConst α * star (g (ξ * (t - x))) *
          (Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ))) := by
          ring
    _ = (ξ : ℂ) * frftConst α * star (g (ξ * (t - x))) *
          Complex.exp (Complex.I * ((frftCot α * t ^ 2 / 2 - frftCsc α * t * ξ : ℝ) : ℂ)) := by
          rw [hexp_lhs]
    _ = (((Real.sqrt ξ : ℝ) : ℂ) * ((Real.sqrt ξ : ℝ) : ℂ)) * frftConst α *
          star (g (ξ * (t - x))) *
          (Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
              Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2))) := by
          rw [hsqrt, hexp_rhs]
    _ = _ := by ring

/-- Inverted test-function form of Eq. (4.5) (`\eqref{veza}`) expressing
`frwtKernelSchwartz α (modulateCLM (frftCsc α) g) x ξ` in terms of `frstTestSchwartz α g x ξ⁻¹`
for `Real.sin α ≠ 0` and `ξ > 0`. -/
theorem frwtKernelSchwartz_modulateCLM_eq_frstTestSchwartz {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    frwtKernelSchwartz α (modulateCLM (frftCsc α) g) x ξ =
      (((Real.sqrt ξ : ℝ) : ℂ) * (frftConst α)⁻¹ *
        Complex.exp (Complex.I *
          ((-frftCot α * x ^ 2 / 2 + frftCsc α * x * ξ⁻¹ -
            frftCot α * (ξ⁻¹) ^ 2 / 2 : ℝ) : ℂ))) •
        frstTestSchwartz α g x ξ⁻¹ := by
  have hξ_inv : 0 < ξ⁻¹ := inv_pos.mpr hξ
  have hveza := frstTestSchwartz_eq_frwtKernelSchwartz_modulateCLM hsin g x hξ_inv
  rw [inv_inv] at hveza
  let c : ℂ := ((Real.sqrt ξ : ℝ) : ℂ) * (frftConst α)⁻¹ *
    Complex.exp (-Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ))
  have hact := congrArg (c • ·) hveza.symm
  rw [smul_smul, smul_smul] at hact
  have hleft : c * (((Real.sqrt ξ⁻¹ : ℝ) : ℂ) * frftConst α *
      Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ))) = 1 := by
    have hs : ((Real.sqrt ξ : ℝ) : ℂ) * ((Real.sqrt ξ⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Real.sqrt_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hξ).ne', Complex.ofReal_one]
    have hexp : Complex.exp (-Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    calc c * (((Real.sqrt ξ⁻¹ : ℝ) : ℂ) * frftConst α *
          Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ)))
        = (((Real.sqrt ξ : ℝ) : ℂ) * ((Real.sqrt ξ⁻¹ : ℝ) : ℂ)) *
            ((frftConst α)⁻¹ * frftConst α) *
            (Complex.exp (-Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ)) *
              Complex.exp (Complex.I *
                ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ))) := by
          dsimp [c]; ring
      _ = 1 := by rw [hs, inv_mul_cancel₀ (frftConst_ne_zero_all α), hexp, mul_one, mul_one]
  rw [hleft, one_smul] at hact
  refine hact.trans ?_
  congr 1
  have hexp_r :
      Complex.exp (-Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((frftCot α * (ξ⁻¹) ^ 2 / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I *
          ((-frftCot α * x ^ 2 / 2 + frftCsc α * x * ξ⁻¹ -
            frftCot α * (ξ⁻¹) ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc c * Complex.exp (-Complex.I * ((frftCot α * (ξ⁻¹) ^ 2 / 2 : ℝ) : ℂ))
      = ((Real.sqrt ξ : ℝ) : ℂ) * (frftConst α)⁻¹ *
          (Complex.exp (-Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ⁻¹ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((frftCot α * (ξ⁻¹) ^ 2 / 2 : ℝ) : ℂ))) := by
          dsimp [c]; ring
    _ = _ := by rw [hexp_r]

/-- Classical `α = π / 2` test-function identity expressing `stockwellTestSchwartz g x ξ` in
terms of `waveletTestSchwartz (modulateCLM 1 g) x ξ⁻¹` for `ξ > 0`. -/
theorem stockwellTestSchwartz_eq_waveletTestSchwartz_modulateCLM (g : 𝓢(ℝ, ℂ)) (x : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    stockwellTestSchwartz g x ξ =
      (((Real.sqrt ξ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) •
        waveletTestSchwartz (modulateCLM 1 g) x ξ⁻¹ := by
  have hcot : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def, Real.cos_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by simp [frftCsc_def, Real.sin_pi_div_two]
  have hveza := frstTestSchwartz_eq_frwtKernelSchwartz_modulateCLM
    (by simp : Real.sin (Real.pi / 2) ≠ 0) g x hξ
  rw [hcot, hcsc, frftConst_pi_div_two, ← stockwellTestSchwartz_eq_frstTestSchwartz] at hveza
  simp only [zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul, zero_sub, one_mul] at hveza
  rw [hveza]
  congr 1
  · rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    congr 2
    push_cast
    ring
  · ext t
    simp only [frwtKernelSchwartz_apply_of_pos _ _ x (inv_pos.mpr hξ) t,
      waveletTestSchwartz_apply_of_pos _ x (inv_pos.mpr hξ) t, hcot, neg_zero, chirpFun_zero,
      mul_one]

/-- Classical `α = π / 2` test-function identity expressing
`waveletTestSchwartz (modulateCLM 1 g) x ξ` in terms of `stockwellTestSchwartz g x ξ⁻¹` for
`ξ > 0`. -/
theorem waveletTestSchwartz_modulateCLM_eq_stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) (x : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    waveletTestSchwartz (modulateCLM 1 g) x ξ =
      (((Real.sqrt (2 * Real.pi * ξ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (ξ⁻¹ : ℂ))) •
        stockwellTestSchwartz g x ξ⁻¹ := by
  have hst := stockwellTestSchwartz_eq_waveletTestSchwartz_modulateCLM g x (inv_pos.mpr hξ)
  rw [inv_inv] at hst
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs_pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hs_ξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  let c : ℂ := ((Real.sqrt (2 * Real.pi * ξ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (x : ℂ) * (ξ⁻¹ : ℂ))
  have hact := congrArg (c • ·) hst.symm
  rw [smul_smul] at hact
  have hc : c * (((Real.sqrt ξ⁻¹ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (x : ℂ) * ((ξ⁻¹ : ℝ) : ℂ))) = 1 := by
    have hreal : Real.sqrt (2 * Real.pi * ξ) * (Real.sqrt ξ⁻¹ / Real.sqrt (2 * Real.pi)) = 1 := by
      rw [Real.sqrt_mul hpi_pos.le, Real.sqrt_inv]
      field_simp [hs_pi, hs_ξ]
    have hexp : Complex.exp (Complex.I * (x : ℂ) * (ξ⁻¹ : ℂ)) *
        Complex.exp (-Complex.I * (x : ℂ) * ((ξ⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (x : ℂ) * (ξ⁻¹ : ℂ) +
          -Complex.I * (x : ℂ) * ((ξ⁻¹ : ℝ) : ℂ) = 0 := by
        push_cast
        ring
      rw [h0, Complex.exp_zero]
    calc c * (((Real.sqrt ξ⁻¹ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (x : ℂ) * ((ξ⁻¹ : ℝ) : ℂ)))
        = (((Real.sqrt (2 * Real.pi * ξ) *
            (Real.sqrt ξ⁻¹ / Real.sqrt (2 * Real.pi)) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (x : ℂ) * (ξ⁻¹ : ℂ)) *
              Complex.exp (-Complex.I * (x : ℂ) * ((ξ⁻¹ : ℝ) : ℂ))) := by
          dsimp [c]; push_cast; ring
      _ = 1 := by rw [hreal, hexp, Complex.ofReal_one, one_mul]
  rw [hc, one_smul] at hact
  exact hact

/-- **Repaired Proposition 4.5 (`\label{prop1}`, Eq. (4.5) `\eqref{veza}`, lines 409–423)**:
for every `α` with `Real.sin α ≠ 0`, tempered distribution `f : 𝓢'(ℝ, ℂ)` (Counterexample 6 shows
this fails on `𝓢₀'(ℝ)`), window `g : 𝓢(ℝ, ℂ)`, `x : ℝ`, and `ξ > 0`,
`e^{-i c₁ ξ² / 2} S_g^α f(x, ξ) = √ξ C_α e^{i c₁ x² / 2 - i c₂ x ξ} W_{M_{c₂} g}^α f(x, ξ⁻¹)`. -/
theorem frstDist_eq_frwtKernelDist_modulateCLM {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) * frstDist α g f x ξ =
      (((Real.sqrt ξ : ℝ) : ℂ) * frftConst α *
        Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ : ℝ) : ℂ))) *
        frwtKernelDist α (modulateCLM (frftCsc α) g) f x ξ⁻¹ := by
  simp only [frstDist_def, frwtKernelDist_def, ← smul_eq_mul, ← map_smul]
  exact congrArg f (frstTestSchwartz_eq_frwtKernelSchwartz_modulateCLM hsin g x hξ)

/-- Inverted distributional form of Proposition 4.5 (`\label{prop1}` / `\eqref{veza}`) on
`𝓢'(ℝ, ℂ)`, expressing `frwtKernelDist α (modulateCLM (frftCsc α) g) f x ξ` in terms of
`frstDist α g f x ξ⁻¹` for `Real.sin α ≠ 0` and `ξ > 0`. -/
theorem frwtKernelDist_modulateCLM_eq_frstDist {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    frwtKernelDist α (modulateCLM (frftCsc α) g) f x ξ =
      (((Real.sqrt ξ : ℝ) : ℂ) * (frftConst α)⁻¹ *
        Complex.exp (Complex.I *
          ((-frftCot α * x ^ 2 / 2 + frftCsc α * x * ξ⁻¹ -
            frftCot α * (ξ⁻¹) ^ 2 / 2 : ℝ) : ℂ))) *
        frstDist α g f x ξ⁻¹ := by
  simp only [frstDist_def, frwtKernelDist_def, ← smul_eq_mul, ← map_smul]
  exact congrArg f (frwtKernelSchwartz_modulateCLM_eq_frstTestSchwartz hsin g x hξ)

/-- Classical `α = π / 2` distributional Stockwell–wavelet relation on `𝓢'(ℝ, ℂ)` for `ξ > 0`. -/
theorem stockwellDist_eq_waveletDist_modulateCLM (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    stockwellDist g f x ξ =
      (((Real.sqrt ξ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) *
        waveletDist (modulateCLM 1 g) f x ξ⁻¹ := by
  simp only [stockwellDist_def, waveletDist_def, ← smul_eq_mul, ← map_smul]
  exact congrArg f (stockwellTestSchwartz_eq_waveletTestSchwartz_modulateCLM g x hξ)

/-- Inverted classical `α = π / 2` distributional wavelet–Stockwell relation on `𝓢'(ℝ, ℂ)` for
`ξ > 0`. -/
theorem waveletDist_modulateCLM_eq_stockwellDist (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    waveletDist (modulateCLM 1 g) f x ξ =
      (((Real.sqrt (2 * Real.pi * ξ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (ξ⁻¹ : ℂ))) *
        stockwellDist g f x ξ⁻¹ := by
  simp only [stockwellDist_def, waveletDist_def, ← smul_eq_mul, ← map_smul]
  exact congrArg f (waveletTestSchwartz_modulateCLM_eq_stockwellTestSchwartz g x hξ)

/-- Distributional `frstDist` agrees with `frstFun` when applied to Schwartz functions. -/
theorem frstDist_coe_schwartz (α : ℝ) (g f : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    frstDist α g (f : 𝓢'(ℝ, ℂ)) x ξ = frstFun α g f x ξ := by
  rw [frstDist_def, SchwartzMap.coe_apply, frstFun_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, frstTestSchwartz_apply]

/-- Distributional `frwtKernelDist` agrees with `frwtFun` when applied to Schwartz functions for
`ξ > 0`. -/
theorem frwtKernelDist_coe_schwartz (α : ℝ) (g f : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    frwtKernelDist α g (f : 𝓢'(ℝ, ℂ)) x ξ = frwtFun α g f x ξ := by
  rw [frwtKernelDist_def, SchwartzMap.coe_apply, frwtFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, frwtKernelSchwartz_apply_of_pos α g x hξ t, Complex.ofReal_inv]
  ring

/-- Distributional `stockwellDist` agrees with `stockwellFun` on Schwartz functions. -/
theorem stockwellDist_coe_schwartz (g f : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    stockwellDist g (f : 𝓢'(ℝ, ℂ)) x ξ = stockwellFun g f x ξ := by
  rw [← frstDist_pi_div_two, frstDist_coe_schwartz, frstFun_pi_div_two]

/-- Distributional `waveletDist` agrees with `waveletFun` on Schwartz functions for `ξ > 0`. -/
theorem waveletDist_coe_schwartz (g f : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    waveletDist g (f : 𝓢'(ℝ, ℂ)) x ξ = waveletFun g f x ξ := by
  rw [waveletDist_def, SchwartzMap.coe_apply, waveletFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, waveletTestSchwartz_apply_of_pos g x hξ t, Complex.ofReal_inv]
  ring

/-- Classical Eq. (4.5) (`\eqref{veza}`) for `frstFun` and `frwtFun` on functions `f g : ℝ → ℂ`
for `Real.sin α ≠ 0`, `x : ℝ`, and `ξ > 0`. -/
theorem frstFun_eq_frwtFun_modulateFun {α : ℝ} (_hsin : Real.sin α ≠ 0) (g f : ℝ → ℂ) (x : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) * frstFun α g f x ξ =
      (((Real.sqrt ξ : ℝ) : ℂ) * frftConst α *
        Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ : ℝ) : ℂ))) *
        frwtFun α (modulateFun (frftCsc α) g) f x ξ⁻¹ := by
  rw [frstFun_def, frwtFun_def, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [frstKernel_def, frftKernel_def, div_inv_eq_mul, mul_comm (t - x) ξ, modulateFun_apply,
    star_mul', star_cexp, Real.sqrt_inv, Complex.ofReal_inv, inv_inv, abs_of_pos hξ,
    chirpFun_apply, chirpFun_apply]
  have hconj :
      Complex.exp (star (Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ)) := by
    congr 1
    simp only [← starRingEnd_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt ξ : ℝ) : ℂ) * ((Real.sqrt ξ : ℝ) : ℂ) = (ξ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hξ.le]
  have hexp_lhs :
      Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((frftCot α * t ^ 2 / 2 - frftCsc α * t * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_rhs :
      Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2)) =
        Complex.exp (Complex.I * ((frftCot α * t ^ 2 / 2 - frftCsc α * t * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hconj]
  calc Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) *
        (f t * (((ξ : ℂ) * star (g (ξ * (t - x)))) *
          (frftConst α * Complex.exp (Complex.I *
            (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ)))))
      = f t * (ξ : ℂ) * frftConst α * star (g (ξ * (t - x))) *
          (Complex.exp (-Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ))) := by
          ring
    _ = f t * (ξ : ℂ) * frftConst α * star (g (ξ * (t - x))) *
          Complex.exp (Complex.I * ((frftCot α * t ^ 2 / 2 - frftCsc α * t * ξ : ℝ) : ℂ)) := by
          rw [hexp_lhs]
    _ = f t * (((Real.sqrt ξ : ℝ) : ℂ) * ((Real.sqrt ξ : ℝ) : ℂ)) * frftConst α *
          star (g (ξ * (t - x))) *
          (Complex.exp (Complex.I * ((frftCot α * x ^ 2 / 2 - frftCsc α * x * ξ : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((ξ * (t - x) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
              Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2))) := by
          rw [hsqrt, hexp_rhs]
    _ = _ := by ring

/-! ### 3. Homogeneity and Repaired Theorem 4.6 (`\label{te3}`, lines 426–444) -/

theorem distDilate_comp (a : ℝ) (ha : a ≠ 0) (b : ℝ) (hb : b ≠ 0) (f : 𝓢'(ℝ, ℂ)) :
    distDilate a ha (distDilate b hb f) = distDilate (a * b) (mul_ne_zero ha hb) f := by
  ext ψ
  simp only [distDilate_apply]
  have heq : dilateCLM b⁻¹ (inv_ne_zero hb) (dilateCLM a⁻¹ (inv_ne_zero ha) ψ) =
      dilateCLM (a * b)⁻¹ (inv_ne_zero (mul_ne_zero ha hb)) ψ := by
    ext t
    simp only [dilateCLM_apply, dilateFun_apply]
    congr 1
    field_simp [ha, hb]
  rw [heq, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, abs_mul]

/-- Any quasiasymptotic limit distribution `u` at `0⁺` of degree `m` is homogeneous of degree `m`:
`distDilate a ha u = (a ^ m : ℝ) • u` for every `a > 0`. -/
theorem distDilate_eq_rpow_smul_of_hasQuasiasymptoticAtZero {f u : 𝓢'(ℝ, ℂ)} {m : ℝ}
    {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L) {a : ℝ} (ha : 0 < a) :
    distDilate a ha.ne' u = ((a ^ m : ℝ) : ℂ) • u := by
  ext ψ
  rw [smul_apply, smul_eq_mul]
  obtain ⟨_, hlim⟩ := (hasQuasiasymptoticAtZero_iff f u 0 m L).mp hf
  have hshift0 : distShift 0 f = f := by ext φ; simp
  let ψ₁ : 𝓢(ℝ, ℂ) := dilateCLM a⁻¹ (inv_ne_zero ha.ne') ψ
  have hleft : Tendsto (fun ε : ℝ ↦
      if hε : ε = 0 then 0
      else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * distDilate (ε / a⁻¹) (div_ne_zero hε (inv_ne_zero ha.ne'))
        f ψ)
      (𝓝[>] (0 : ℝ)) (𝓝 (distDilate a ha.ne' u ψ)) := by
    have hmul : Tendsto (fun ε : ℝ ↦ (((|a|⁻¹ : ℝ) : ℂ)) *
        (if hε : ε = 0 then 0
         else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * distDilate ε hε (distShift 0 f) ψ₁))
        (𝓝[>] (0 : ℝ)) (𝓝 ((((|a|⁻¹ : ℝ) : ℂ)) * u ψ₁)) :=
      tendsto_const_nhds.mul (hlim ψ₁)
    rw [show (((|a|⁻¹ : ℝ) : ℂ)) * u ψ₁ = distDilate a ha.ne' u ψ from by
      simp [ψ₁, distDilate_apply]] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε_ne : ε ≠ 0 := hε.ne'
    have hεa : ε / a⁻¹ = a * ε := by rw [div_inv_eq_mul, mul_comm]
    simp only [hε_ne, ↓reduceDIte, hshift0, distDilate_apply]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← mul_assoc ((((ε ^ m * L ε)⁻¹ : ℝ) : ℂ)), ← Complex.ofReal_mul]
    congr 1
    · congr 1
      rw [hεa, abs_mul, mul_inv]
      ring
    · congr 1
      ext t
      simp only [ψ₁, dilateCLM_apply, dilateFun_apply]
      congr 1
      field_simp [ha.ne', hε_ne]
  have hright := hasQuasiasymptoticAtZero_div_const hf (inv_pos.mpr ha) ψ
  rw [Real.inv_rpow ha.le, inv_inv] at hright
  exact tendsto_nhds_unique hleft hright

/-- Scaling test-function identity for a quasiasymptotic limit distribution `u` of degree `m`:
`u (t ↦ φ (c * t)) = (c ^ (m + 1))⁻¹ * u φ` for `c > 0`. -/
theorem apply_dilateCLM_of_hasQuasiasymptoticAtZero {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasQuasiasymptoticAtZero f u 0 m L) {c : ℝ} (hc : 0 < c) (φ : 𝓢(ℝ, ℂ)) :
    u (dilateCLM c hc.ne' φ) = (((c ^ (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) * u φ := by
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have hhom := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T φ)
    (distDilate_eq_rpow_smul_of_hasQuasiasymptoticAtZero hf hc_inv)
  rw [distDilate_apply, abs_of_pos hc_inv, smul_apply, smul_eq_mul,
    Real.inv_rpow hc.le] at hhom
  have hdil_eq : dilateCLM c⁻¹⁻¹ (inv_ne_zero hc_inv.ne') φ = dilateCLM c hc.ne' φ := by
    ext t; simp [dilateCLM_apply, dilateFun_apply]
  rw [hdil_eq, inv_inv] at hhom
  have hmul := congrArg (((c⁻¹ : ℝ) : ℂ) * ·) hhom
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hpow : (c⁻¹ : ℝ) * (c ^ m)⁻¹ = (c ^ (m + 1))⁻¹ := by
    rw [Real.rpow_add hc, Real.rpow_one, mul_inv, mul_comm]
  calc u (dilateCLM c hc.ne' φ)
      = ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * u (dilateCLM c hc.ne' φ)) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
            one_mul]
    _ = ((c⁻¹ : ℝ) : ℂ) * ((((c ^ m)⁻¹ : ℝ) : ℂ) * u φ) := hmul
    _ = (((c ^ (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) * u φ := by
          rw [← mul_assoc, ← Complex.ofReal_mul, hpow]

/-- Algebraic simplification linking the two equivalent RHS expressions of Repaired Theorem 4.6
for `0 < c₂` and `0 < ξ`:
`e^{i x ξ (c₂ - 1)} W_{M₁ g}(M_{ξ (c₂⁻¹ - 1)} u)(x c₂, c₂ / ξ) = W_{M_{c₂} g} u(x c₂, c₂ / ξ)`. -/
theorem cexp_mul_waveletDist_modulateCLM_one_distModulate_eq (g : 𝓢(ℝ, ℂ)) (u : 𝓢'(ℝ, ℂ))
    (x : ℝ) {c₂ ξ : ℝ} (hc₂ : 0 < c₂) (hξ : 0 < ξ) :
    Complex.exp (Complex.I * ((x * ξ * (c₂ - 1) : ℝ) : ℂ)) *
      waveletDist (modulateCLM 1 g) (distModulate (ξ * (c₂⁻¹ - 1)) u) (x * c₂) (c₂ / ξ) =
      waveletDist (modulateCLM c₂ g) u (x * c₂) (c₂ / ξ) := by
  have hscale : 0 < c₂ / ξ := div_pos hc₂ hξ
  rw [waveletDist_def, waveletDist_def, distModulate_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  ext t
  rw [smul_apply, smul_eq_mul, modulateCLM_apply, modulateFun_apply,
    waveletTestSchwartz_apply_of_pos (modulateCLM 1 g) (x * c₂) hscale t,
    waveletTestSchwartz_apply_of_pos (modulateCLM c₂ g) (x * c₂) hscale t,
    modulateCLM_apply, modulateFun_apply, modulateCLM_apply, modulateFun_apply,
    star_mul', star_mul', star_cexp, star_cexp]
  have hconj1 :
      Complex.exp (star (Complex.I * ((1 : ℝ) : ℂ) *
        (((t - x * c₂) / (c₂ / ξ) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * (((t - x * c₂) / (c₂ / ξ) : ℝ) : ℂ)) := by
    congr 1
    simp only [← starRingEnd_apply, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_one, mul_one]
  have hconj2 :
      Complex.exp (star (Complex.I * (c₂ : ℂ) *
        (((t - x * c₂) / (c₂ / ξ) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * (c₂ : ℂ) * (((t - x * c₂) / (c₂ / ξ) : ℝ) : ℂ)) := by
    congr 1
    simp only [← starRingEnd_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp :
      Complex.exp (Complex.I * ((x * ξ * (c₂ - 1) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((ξ * (c₂⁻¹ - 1) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (((t - x * c₂) / (c₂ / ξ) : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * (c₂ : ℂ) * (((t - x * c₂) / (c₂ / ξ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hc₂.ne', hξ.ne']
    ring
  rw [hconj1, hconj2]
  calc _
      = (((Real.sqrt (c₂ / ξ))⁻¹ : ℝ) : ℂ) * star (g ((t - x * c₂) / (c₂ / ξ))) *
          (Complex.exp (Complex.I * ((x * ξ * (c₂ - 1) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((ξ * (c₂⁻¹ - 1) : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (((t - x * c₂) / (c₂ / ξ) : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [hexp]; ring

/-! ### 4. Half-plane convergence (`HasYPlusKernelConvergence`) and `𝓢₊(𝕐)` helpers -/

/-- Joint four-part convergence on the upper half-plane `halfPlane` (`ℝ × ℝ⁺`) along `l`:
1. pointwise convergence for every `x : ℝ` and `0 < ξ`,
2. uniform convergence on compact subsets of `halfPlane`,
3. eventual uniform polynomial `(1 + |x|)^r * (|ξ| + |ξ|⁻¹)^s` bound on `halfPlane`, and
4. weak convergence against every `Φ : schwartzYPlusSubmodule`. -/
def HasYPlusKernelConvergence (F : ℝ → ℝ × ℝ → ℂ) (F_lim : ℝ × ℝ → ℂ)
    (l : Filter ℝ) : Prop :=
  (∀ x ξ : ℝ, 0 < ξ → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ)))) ∧
  (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ halfPlane → TendstoUniformlyOn F F_lim l K) ∧
  (∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ t ∈ S, ∀ x ξ : ℝ, 0 < ξ → ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) ∧
  (∀ Φ : schwartzYPlusSubmodule,
    Tendsto (fun t ↦ ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F t p) l
      (𝓝 (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p)))

@[simp]
theorem hasYPlusKernelConvergence_iff (F : ℝ → ℝ × ℝ → ℂ) (F_lim : ℝ × ℝ → ℂ)
    (l : Filter ℝ) :
    HasYPlusKernelConvergence F F_lim l ↔
      (∀ x ξ : ℝ, 0 < ξ → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ)))) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ halfPlane → TendstoUniformlyOn F F_lim l K) ∧
      (∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ t ∈ S, ∀ x ξ : ℝ, 0 < ξ →
          ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) ∧
      (∀ Φ : schwartzYPlusSubmodule,
        Tendsto (fun t ↦ ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F t p) l
          (𝓝 (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p))) := by
  rfl

/-- Extract the explicit `(0, ε₀)` uniform polynomial `(x, ξ)` bound from
`HasYPlusKernelConvergence` at `𝓝[>] (0 : ℝ)`. -/
theorem HasYPlusKernelConvergence.exists_Ioo_bound {F : ℝ → ℝ × ℝ → ℂ} {F_lim : ℝ × ℝ → ℂ}
    (h : HasYPlusKernelConvergence F F_lim (𝓝[>] (0 : ℝ))) :
    ∃ ε₀ > 0, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ x ξ : ℝ, 0 < ξ →
        ‖F ε (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
  obtain ⟨S, hS, r, s, C, hC, hbd⟩ := h.2.2.1
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hS
  obtain ⟨ε₀, hε₀, hsub⟩ := hS
  exact ⟨ε₀, hε₀, r, s, C, hC, fun ε hε x ξ hξ ↦ hbd ε (hsub hε) x ξ hξ⟩

/-- Any function `F : ℝ × ℝ → ℂ` that is `ContinuousOn` `halfPlane` and vanishes for `ξ ≤ 0` is
`AEStronglyMeasurable` on `ℝ × ℝ`. -/
theorem aestronglyMeasurable_of_continuousOn_halfPlane {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F halfPlane) (hF0 : ∀ x ξ : ℝ, ξ ≤ 0 → F (x, ξ) = 0) :
    AEStronglyMeasurable F volume := by
  have hset : halfPlane = (fun p : ℝ × ℝ ↦ p.2) ⁻¹' Ioi 0 := by
    ext p; simp [mem_halfPlane_iff]
  have hh_open : IsOpen halfPlane := by
    rw [hset]
    exact isOpen_Ioi.preimage continuous_snd
  have heq : F = halfPlane.indicator F := by
    ext ⟨x, ξ⟩
    by_cases hξ : 0 < ξ
    · exact (Set.indicator_of_mem ((mem_halfPlane_iff (x, ξ)).mpr hξ) F).symm
    · have hnot : (x, ξ) ∉ halfPlane := by simp [hξ]
      rw [Set.indicator_of_notMem hnot]
      exact hF0 x ξ (not_lt.mp hξ)
  rw [heq, aestronglyMeasurable_indicator_iff hh_open.measurableSet]
  exact hF.aestronglyMeasurable hh_open.measurableSet

/-- For any `F : ℝ × ℝ → ℂ` that is `ContinuousOn` `halfPlane`, its indicator
`halfPlane.indicator F` is `AEStronglyMeasurable` on `ℝ × ℝ`. -/
theorem aestronglyMeasurable_indicator_halfPlane_of_continuousOn {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F halfPlane) :
    AEStronglyMeasurable (halfPlane.indicator F) volume :=
  aestronglyMeasurable_of_continuousOn_halfPlane
    (hF.congr fun _ hp ↦ Set.indicator_of_mem hp F)
    fun x ξ hξ ↦ Set.indicator_of_notMem (by simp [hξ]) F

/-- Continuity of `(x, ξ) ↦ waveletTestSchwartz g x ξ` from `halfPlane` to `𝓢(ℝ, ℂ)`. -/
theorem continuousOn_waveletTestSchwartz (g : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ waveletTestSchwartz g p.1 p.2) halfPlane := by
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2⁻¹)) halfPlane :=
    continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.inv₀ fun p hp ↦ ((mem_halfPlane_iff p).mp hp).ne')
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2⁻¹)) halfPlane ySpace := fun p hp ↦
    (mem_ySpace_iff _).mpr (inv_ne_zero ((mem_halfPlane_iff p).mp hp).ne')
  have hsc : ContinuousOn (fun p : ℝ × ℝ ↦ ((Real.sqrt (2 * Real.pi * p.2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (p.1 : ℂ) * (p.2⁻¹ : ℂ))) halfPlane := by
    have hsqrt : Continuous (fun p : ℝ × ℝ ↦ ((Real.sqrt (2 * Real.pi * p.2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd).sqrt
    have hexp : ContinuousOn (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.1 : ℂ) * (p.2⁻¹ : ℂ))) halfPlane :=
      Complex.continuous_exp.comp_continuousOn
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).continuousOn).mul
          ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.inv₀ fun p hp ↦
            Complex.ofReal_ne_zero.mpr ((mem_halfPlane_iff p).mp hp).ne'))
    exact hsqrt.continuousOn.mul hexp
  have hst : ContinuousOn (fun p : ℝ × ℝ ↦
      stockwellTestSchwartz (modulateCLM (-1) g) p.1 p.2⁻¹) halfPlane :=
    (continuousOn_stockwellTestSchwartz (modulateCLM (-1) g)).comp hinv_cont hmaps
  refine (hsc.smul hst).congr fun p hp ↦ ?_
  have h := waveletTestSchwartz_modulateCLM_eq_stockwellTestSchwartz (modulateCLM (-1) g) p.1
    ((mem_halfPlane_iff p).mp hp)
  simpa only [Pi.smul_apply', modulateCLM_neg_cancel] using h

/-- Continuity of `(x, ξ) ↦ frwtKernelSchwartz α g x ξ` from `halfPlane` to `𝓢(ℝ, ℂ)`. -/
theorem continuousOn_frwtKernelSchwartz (α : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frwtKernelSchwartz α g p.1 p.2) halfPlane := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ chirpFun (-frftCot α) p.1 •
      chirpCLM (frftCot α) (waveletTestSchwartz g p.1 p.2)) halfPlane :=
    (((hasTemperateGrowth_chirpFun (-frftCot α)).1.continuous.comp
      continuous_fst).continuousOn).smul
      ((chirpCLM (frftCot α)).continuous.comp_continuousOn (continuousOn_waveletTestSchwartz g))
  refine hc.congr fun p hp ↦ ?_
  ext t
  rw [smul_apply, smul_eq_mul, chirpCLM_apply,
    frwtKernelSchwartz_apply_of_pos α g p.1 ((mem_halfPlane_iff p).mp hp) t,
    waveletTestSchwartz_apply_of_pos g p.1 ((mem_halfPlane_iff p).mp hp) t]
  ring

/-- Continuity on `halfPlane` of `p ↦ frwtKernelDist α g f (s * p.1) (r * p.2)` for `0 < r`. -/
theorem continuousOn_frwtKernelDist_scaled (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (s : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frwtKernelDist α g f (s * p.1) (r * p.2)) halfPlane := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (s * p.1, r * p.2)) halfPlane :=
    ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)).continuousOn
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (s * p.1, r * p.2)) halfPlane halfPlane := fun p hp ↦
    (mem_halfPlane_iff _).mpr (mul_pos hr ((mem_halfPlane_iff p).mp hp))
  exact (f.continuous.comp_continuousOn
    ((continuousOn_frwtKernelSchwartz α g).comp hc hmaps)).congr fun p _ ↦
    frwtKernelDist_def α g f (s * p.1) (r * p.2)

/-- Continuity on `halfPlane` of `p ↦ frwtKernelDist α g f (s * p.1) (r / p.2)` for `0 < r`. -/
theorem continuousOn_frwtKernelDist_div_scaled (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (s : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frwtKernelDist α g f (s * p.1) (r / p.2)) halfPlane := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ (s * p.1, r / p.2)) halfPlane :=
    (continuous_const.mul continuous_fst).continuousOn.prodMk
      (continuousOn_const.div continuous_snd.continuousOn fun p hp ↦
        ((mem_halfPlane_iff p).mp hp).ne')
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (s * p.1, r / p.2)) halfPlane halfPlane := fun p hp ↦
    (mem_halfPlane_iff _).mpr (div_pos hr ((mem_halfPlane_iff p).mp hp))
  exact (f.continuous.comp_continuousOn
    ((continuousOn_frwtKernelSchwartz α g).comp hc hmaps)).congr fun p _ ↦
    frwtKernelDist_def α g f (s * p.1) (r / p.2)

/-- `AEStronglyMeasurable` on `ℝ × ℝ` for the upper half-plane restriction of
`p ↦ frwtKernelDist α g f (s * p.1) (r * p.2)` whenever `0 < r`. -/
theorem aestronglyMeasurable_frwtKernelDist_scaled (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (s : ℝ) {r : ℝ} (hr : 0 < r) :
    AEStronglyMeasurable
      (halfPlane.indicator fun p : ℝ × ℝ ↦ frwtKernelDist α g f (s * p.1) (r * p.2)) volume :=
  aestronglyMeasurable_indicator_halfPlane_of_continuousOn
    (continuousOn_frwtKernelDist_scaled α g f s hr)

/-- `AEStronglyMeasurable` on `ℝ × ℝ` for the upper half-plane restriction of
`p ↦ frwtKernelDist α g f (s * p.1) (r / p.2)` whenever `0 < r`. -/
theorem aestronglyMeasurable_frwtKernelDist_div_scaled (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ))
    (s : ℝ) {r : ℝ} (hr : 0 < r) :
    AEStronglyMeasurable
      (halfPlane.indicator fun p : ℝ × ℝ ↦ frwtKernelDist α g f (s * p.1) (r / p.2)) volume :=
  aestronglyMeasurable_indicator_halfPlane_of_continuousOn
    (continuousOn_frwtKernelDist_div_scaled α g f s hr)

/-- **Dominated convergence on `𝓢₊(𝕐)`**: any family `F : ℝ → ℝ × ℝ → ℂ` whose upper
half-plane indicator is eventually `AEStronglyMeasurable`, which converges pointwise on
`halfPlane` to `F_lim`, and satisfies an eventual uniform polynomial bound
`C * (1 + |x|)^r * (|ξ| + |ξ|⁻¹)^s` on `halfPlane` converges weakly against every
`Φ : schwartzYPlusSubmodule`. -/
theorem tendsto_schwartzYPlus_integral_of_abelian
    {l : Filter ℝ} [l.IsCountablyGenerated]
    {F : ℝ → ℝ × ℝ → ℂ} {F_lim : ℝ × ℝ → ℂ}
    (hF_meas : ∀ᶠ t in l, AEStronglyMeasurable (halfPlane.indicator (F t)) volume)
    (hF_lim : ∀ x ξ : ℝ, 0 < ξ → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ))))
    (hF_bd : ∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ S, ∀ x ξ : ℝ, 0 < ξ →
      ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s)
    (Φ : schwartzYPlusSubmodule) :
    Tendsto (fun t ↦ ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F t p) l
      (𝓝 (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p)) := by
  let F_ext : ℝ → ℝ × ℝ → ℂ := fun t ↦ halfPlane.indicator (F t)
  let F_lim_ext : ℝ × ℝ → ℂ := halfPlane.indicator F_lim
  have h_lim_ext : ∀ x ξ : ℝ, ξ ≠ 0 →
      Tendsto (fun t ↦ F_ext t (x, ξ)) l (𝓝 (F_lim_ext (x, ξ))) := by
    intro x ξ _hξ
    by_cases hpos : 0 < ξ
    · simpa [F_ext, F_lim_ext, Set.indicator_of_mem ((mem_halfPlane_iff (x, ξ)).mpr hpos)]
        using hF_lim x ξ hpos
    · have hnot : (x, ξ) ∉ halfPlane := by simp [hpos]
      simpa [F_ext, F_lim_ext, Set.indicator_of_notMem hnot] using tendsto_const_nhds
  have h_bd_ext : ∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 →
      ‖F_ext t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
    obtain ⟨S, hS, r, s, C, hC, hbd⟩ := hF_bd
    refine ⟨S, hS, r, s, C, hC, fun t ht x ξ _hξ ↦ ?_⟩
    by_cases hpos : 0 < ξ
    · rw [show F_ext t (x, ξ) = F t (x, ξ) from
        Set.indicator_of_mem ((mem_halfPlane_iff (x, ξ)).mpr hpos) (F t)]
      exact hbd t ht x ξ hpos
    · have hnot : (x, ξ) ∉ halfPlane := by simp [hpos]
      rw [show F_ext t (x, ξ) = 0 from Set.indicator_of_notMem hnot (F t), norm_zero]
      positivity
  have hY := tendsto_schwartzY_integral_of_abelian hF_meas h_lim_ext h_bd_ext
    (schwartzYPlusToYCLM Φ)
  have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
    rw [← schwartzYPlusSubmodule_def]; exact Φ.2
  have heq_t (t : ℝ) : (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F t p) =
      ∫ p : ℝ × ℝ, ((schwartzYPlusToYCLM Φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p *
        F_ext t p := by
    refine congrArg (integral volume) (funext fun p ↦ ?_)
    rw [schwartzYPlusToYCLM_apply_coe]
    by_cases hp : 0 < p.2
    · dsimp only [F_ext]
      rw [Set.indicator_of_mem ((mem_halfPlane_iff p).mpr hp) (F t)]
    · have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
      simp [h0]
  have heq_lim : (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p) =
      ∫ p : ℝ × ℝ, ((schwartzYPlusToYCLM Φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p *
        F_lim_ext p := by
    refine congrArg (integral volume) (funext fun p ↦ ?_)
    rw [schwartzYPlusToYCLM_apply_coe]
    by_cases hp : 0 < p.2
    · dsimp only [F_lim_ext]
      rw [Set.indicator_of_mem ((mem_halfPlane_iff p).mpr hp) F_lim]
    · have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
      simp [h0]
  simpa only [heq_t, heq_lim] using hY

/-- Half-plane congruence invariance for `HasYPlusKernelConvergence`: changing `F t` (eventually)
and `F_lim` on `halfPlane` preserves `HasYPlusKernelConvergence` with no extra measurability
hypotheses (since every `Φ : schwartzYPlusSubmodule` vanishes for `p.2 ≤ 0`). -/
theorem hasYPlusKernelConvergence_congr_halfPlane {l : Filter ℝ}
    {F F' : ℝ → ℝ × ℝ → ℂ} {F_lim F'_lim : ℝ × ℝ → ℂ}
    (hF : HasYPlusKernelConvergence F F_lim l)
    (hF_eq : ∀ᶠ t in l, ∀ x ξ : ℝ, 0 < ξ → F' t (x, ξ) = F t (x, ξ))
    (hFlim_eq : ∀ x ξ : ℝ, 0 < ξ → F'_lim (x, ξ) = F_lim (x, ξ)) :
    HasYPlusKernelConvergence F' F'_lim l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x ξ hξ
    rw [hFlim_eq x ξ hξ]
    exact (hF.1 x ξ hξ).congr' (by filter_upwards [hF_eq] with t ht; exact (ht x ξ hξ).symm)
  · intro K hK_cpt hK_sub
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr_pos
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hF.2.1 K hK_cpt hK_sub) r hr_pos
    filter_upwards [hunif, hF_eq] with t ht ht_eq p hp
    have hp0 : 0 < p.2 := (mem_halfPlane_iff p).mp (hK_sub hp)
    rw [hFlim_eq p.1 p.2 hp0, ht_eq p.1 p.2 hp0]
    exact ht p hp
  · obtain ⟨S, hS, r, s, C, hC, hbd⟩ := hF.2.2.1
    refine ⟨S ∩ {t | ∀ x ξ : ℝ, 0 < ξ → F' t (x, ξ) = F t (x, ξ)},
      Filter.inter_mem hS hF_eq, r, s, C, hC, fun t ⟨htS, ht_eq⟩ x ξ hξ ↦ ?_⟩
    rw [ht_eq x ξ hξ]
    exact hbd t htS x ξ hξ
  · intro Φ
    have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
      rw [← schwartzYPlusSubmodule_def]; exact Φ.2
    have h_lim_int : (∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F'_lim p) =
        ∫ p : ℝ × ℝ, (Φ : 𝓢(ℝ × ℝ, ℂ)) p * F_lim p := by
      refine congrArg (integral volume) (funext fun p ↦ ?_)
      by_cases hp : 0 < p.2
      · rw [hFlim_eq p.1 p.2 hp]
      · have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
        simp [h0]
    rw [h_lim_int]
    refine (hF.2.2.2 Φ).congr' ?_
    filter_upwards [hF_eq] with t ht_eq
    refine congrArg (integral volume) (funext fun p ↦ ?_)
    by_cases hp : 0 < p.2
    · rw [ht_eq p.1 p.2 hp]
    · have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
      simp [h0]

/-- Lift `HasYKernelConvergence G G_lim l` multiplied on `halfPlane` (`0 < ξ`) by a
`ContinuousOn halfPlane` factor `M` of polynomial `(x, ξ, ξ⁻¹)` growth to
`HasYPlusKernelConvergence F F_lim l`. -/
theorem hasYPlusKernelConvergence_of_hasYKernelConvergence_mul
    {l : Filter ℝ} [l.IsCountablyGenerated]
    {G : ℝ → ℝ × ℝ → ℂ} {G_lim : ℝ × ℝ → ℂ}
    (hG : HasYKernelConvergence G G_lim l)
    {M : ℝ × ℝ → ℂ} (hM_cont : ContinuousOn M halfPlane)
    (hM_bd : ∃ (rM sM : ℕ) (CM : ℝ), 0 ≤ CM ∧ ∀ x ξ : ℝ, 0 < ξ →
      ‖M (x, ξ)‖ ≤ CM * (1 + |x|) ^ rM * (|ξ| + |ξ|⁻¹) ^ sM)
    {F : ℝ → ℝ × ℝ → ℂ} {F_lim : ℝ × ℝ → ℂ}
    (hF_meas : ∀ᶠ t in l, AEStronglyMeasurable (halfPlane.indicator (F t)) volume)
    (hF_eq : ∀ᶠ t in l, ∀ x ξ : ℝ, 0 < ξ → F t (x, ξ) = M (x, ξ) * G t (x, ξ))
    (hFlim_eq : ∀ x ξ : ℝ, 0 < ξ → F_lim (x, ξ) = M (x, ξ) * G_lim (x, ξ)) :
    HasYPlusKernelConvergence F F_lim l := by
  obtain ⟨hG1, hG2, hG3, _⟩ := (hasYKernelConvergence_iff G G_lim l).mp hG
  have h1 : ∀ x ξ : ℝ, 0 < ξ → Tendsto (fun t ↦ F t (x, ξ)) l (𝓝 (F_lim (x, ξ))) := by
    intro x ξ hξ
    rw [hFlim_eq x ξ hξ]
    exact (tendsto_const_nhds.mul (hG1 x ξ hξ.ne')).congr' (by
      filter_upwards [hF_eq] with t ht; exact (ht x ξ hξ).symm)
  have h2 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ halfPlane →
      TendstoUniformlyOn F F_lim l K := by
    intro K hK_cpt hK_sub
    have hK_y : K ⊆ ySpace := fun p hp ↦
      (mem_ySpace_iff p).mpr ((mem_halfPlane_iff p).mp (hK_sub hp)).ne'
    obtain ⟨BM, hBM⟩ := (hK_cpt.image_of_continuousOn (hM_cont.norm.mono hK_sub)).bddAbove
    let BM' : ℝ := max BM 1
    have hBM'_pos : 0 < BM' := by positivity
    have hBM'_bd : ∀ p ∈ K, ‖M p‖ ≤ BM' := fun p hp ↦
      (hBM (mem_image_of_mem _ hp)).trans (le_max_left _ _)
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr_pos
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hG2 K hK_cpt hK_y) (r / BM')
      (div_pos hr_pos hBM'_pos)
    filter_upwards [hunif, hF_eq] with t ht ht_eq p hp
    have hp0 : 0 < p.2 := (mem_halfPlane_iff p).mp (hK_sub hp)
    rw [dist_eq_norm, norm_sub_rev, ht_eq p.1 p.2 hp0, hFlim_eq p.1 p.2 hp0, ← mul_sub, norm_mul]
    have ht' := ht p hp
    rw [dist_eq_norm, norm_sub_rev] at ht'
    calc ‖M p‖ * ‖G t p - G_lim p‖ ≤ BM' * ‖G t p - G_lim p‖ :=
          mul_le_mul_of_nonneg_right (hBM'_bd p hp) (norm_nonneg _)
      _ < BM' * (r / BM') := mul_lt_mul_of_pos_left ht' hBM'_pos
      _ = r := by field_simp [hBM'_pos.ne']
  have h3 : ∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ t ∈ S, ∀ x ξ : ℝ, 0 < ξ →
        ‖F t (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
    obtain ⟨SG, hSG, rG, sG, CG, hCG, hbdG⟩ := hG3
    obtain ⟨rM, sM, CM, hCM, hbdM⟩ := hM_bd
    refine ⟨SG ∩ {t | ∀ x ξ : ℝ, 0 < ξ → F t (x, ξ) = M (x, ξ) * G t (x, ξ)},
      Filter.inter_mem hSG hF_eq, rM + rG, sM + sG, CM * CG, mul_nonneg hCM hCG,
      fun t ⟨htS, ht_eq⟩ x ξ hξ ↦ ?_⟩
    rw [ht_eq x ξ hξ, norm_mul]
    calc ‖M (x, ξ)‖ * ‖G t (x, ξ)‖
        ≤ (CM * (1 + |x|) ^ rM * (|ξ| + |ξ|⁻¹) ^ sM) *
            (CG * (1 + |x|) ^ rG * (|ξ| + |ξ|⁻¹) ^ sG) :=
          mul_le_mul (hbdM x ξ hξ) (hbdG t htS x ξ hξ.ne') (norm_nonneg _) (by positivity)
      _ = (CM * CG) * (1 + |x|) ^ (rM + rG) * (|ξ| + |ξ|⁻¹) ^ (sM + sG) := by
          simp only [pow_add]; ring
  exact ⟨h1, h2, h3, fun Φ ↦ tendsto_schwartzYPlus_integral_of_abelian hF_meas h1 h3 Φ⟩

/-- Transform `HasYPlusKernelConvergence F F_lim l` under frequency inversion `ξ ↦ ξ⁻¹` on
`halfPlane`. -/
theorem hasYPlusKernelConvergence_comp_snd_inv
    {l : Filter ℝ} [l.IsCountablyGenerated]
    {F : ℝ → ℝ × ℝ → ℂ} {F_lim : ℝ × ℝ → ℂ}
    (hF : HasYPlusKernelConvergence F F_lim l)
    (hF_meas : ∀ᶠ t in l, AEStronglyMeasurable
      (halfPlane.indicator (fun p : ℝ × ℝ ↦ F t (p.1, p.2⁻¹))) volume) :
    HasYPlusKernelConvergence (fun t p ↦ F t (p.1, p.2⁻¹)) (fun p ↦ F_lim (p.1, p.2⁻¹)) l := by
  have h1 : ∀ x ξ : ℝ, 0 < ξ →
      Tendsto (fun t ↦ F t (x, ξ⁻¹)) l (𝓝 (F_lim (x, ξ⁻¹))) :=
    fun x ξ hξ ↦ hF.1 x ξ⁻¹ (inv_pos.mpr hξ)
  have h2 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ halfPlane →
      TendstoUniformlyOn (fun t p ↦ F t (p.1, p.2⁻¹)) (fun p ↦ F_lim (p.1, p.2⁻¹)) l K := by
    intro K hK_cpt hK_sub
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2⁻¹)
    have hφ_cont : ContinuousOn φ halfPlane :=
      continuous_fst.continuousOn.prodMk
        (continuous_snd.continuousOn.inv₀ fun p hp ↦ ((mem_halfPlane_iff p).mp hp).ne')
    have hK'_cpt : IsCompact (φ '' K) := hK_cpt.image_of_continuousOn (hφ_cont.mono hK_sub)
    have hK'_sub : φ '' K ⊆ halfPlane := by
      rintro q ⟨p, hp, rfl⟩
      exact (mem_halfPlane_iff _).mpr (inv_pos.mpr ((mem_halfPlane_iff p).mp (hK_sub hp)))
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr_pos
    have hunif := Metric.tendstoUniformlyOn_iff.mp (hF.2.1 (φ '' K) hK'_cpt hK'_sub) r hr_pos
    filter_upwards [hunif] with t ht p hp
    exact ht (φ p) (mem_image_of_mem φ hp)
  have h3 : ∃ S ∈ l, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ t ∈ S, ∀ x ξ : ℝ, 0 < ξ →
        ‖F t (x, ξ⁻¹)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
    obtain ⟨S, hS, r, s, C, hC, hbd⟩ := hF.2.2.1
    refine ⟨S, hS, r, s, C, hC, fun t ht x ξ hξ ↦ ?_⟩
    have h := hbd t ht x ξ⁻¹ (inv_pos.mpr hξ)
    simpa only [abs_inv, inv_inv, add_comm |ξ|⁻¹ |ξ|] using h
  exact ⟨h1, h2, h3, fun Φ ↦ tendsto_schwartzYPlus_integral_of_abelian hF_meas h1 h3 Φ⟩

/-! ### 5. Repaired Theorem 4.6 (`\label{te3}`, lines 426–444) -/

/-- **Repaired Theorem 4.6 (`\label{te3}`, lines 426–444)** on `𝓢'(ℝ, ℂ)`:
for any `α` with `0 < Real.sin α` (covering `(2kπ, (2k+1)π)`, strictly extending the paper's
`(2kπ, (2k+1/2)π)`), if `HasQuasiasymptoticAtZero f u 0 m L`, then for every `g : 𝓢(ℝ, ℂ)`,
`e^{i c₁ (ε x)² / 2} W_{M_{c₂} g}^α f(ε x, ε / ξ) / (ε^{m + 1/2} L(ε))`
converges as `ε → 0⁺` to
`c₂^{-(m + 1/2)} e^{i x ξ (c₂ - 1)} W_{M₁ g}(M_{ξ (c₂⁻¹ - 1)} u)(x c₂, c₂ / ξ)`
in the full four-part `HasYPlusKernelConvergence` sense (pointwise on `halfPlane`,
compact-uniform on `K ⊆ halfPlane`, eventual uniform polynomial `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^s`
bound on `halfPlane`, and weakly against every `Φ : schwartzYPlusSubmodule`).
(At `ξ = 1`, `distModulate (ξ * ((frftCsc α)⁻¹ - 1)) u` reduces to
`distModulate ((frftCsc α)⁻¹ - 1) u`; Counterexample 9 shows the modulation on `u` cannot be
omitted, and Counterexample 6 shows the theorem fails on `𝓢₀'(ℝ)`.) -/
theorem frwt_asymptotic_atZero_modulateCLM {α : ℝ} (hsin : 0 < Real.sin α)
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (g : 𝓢(ℝ, ℂ)) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if _hε : 0 < ε then
          (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((frftCot α * (ε * p.1) ^ 2 / 2 : ℝ) : ℂ)) *
            frwtKernelDist α (modulateCLM (frftCsc α) g) f (ε * p.1) (ε / p.2)
        else 0)
      (fun p ↦
        (((frftCsc α ^ (m + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((p.1 * p.2 * (frftCsc α - 1) : ℝ) : ℂ)) *
          waveletDist (modulateCLM 1 g)
            (distModulate (p.2 * ((frftCsc α)⁻¹ - 1)) u) (p.1 * frftCsc α) (frftCsc α / p.2))
      (𝓝[>] (0 : ℝ)) := by
  have hc₂ : 0 < frftCsc α := by rw [frftCsc_def]; exact inv_pos.mpr hsin
  let M : ℝ × ℝ → ℂ := fun p ↦
    (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((frftCsc α * p.1 * p.2 : ℝ) : ℂ)) * (frftConst α)⁻¹
  have hM_cont : ContinuousOn M halfPlane := by
    have hsqrt : ContinuousOn (fun p : ℝ × ℝ ↦ (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ)) halfPlane :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuous_snd.sqrt.continuousOn.inv₀ fun p hp ↦
          (Real.sqrt_pos.mpr ((mem_halfPlane_iff p).mp hp)).ne')
    have hexp : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((frftCsc α * p.1 * p.2 : ℝ) : ℂ))) := by fun_prop
    exact (hsqrt.mul hexp.continuousOn).mul continuousOn_const
  have hM_bd : ∃ (rM sM : ℕ) (CM : ℝ), 0 ≤ CM ∧ ∀ x ξ : ℝ, 0 < ξ →
      ‖M (x, ξ)‖ ≤ CM * (1 + |x|) ^ rM * (|ξ| + |ξ|⁻¹) ^ sM := by
    refine ⟨0, 1, ‖(frftConst α)⁻¹‖, norm_nonneg _, fun x ξ hξ ↦ ?_⟩
    simp only [M, pow_zero, mul_one, pow_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Complex.norm_exp_I_mul_ofReal, mul_one]
    have hsqrt_le : (Real.sqrt ξ)⁻¹ ≤ |ξ| + |ξ|⁻¹ := by
      rcases le_total 1 ξ with h1 | h1
      · have hinv : (Real.sqrt ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)
        have hxi1 : (1 : ℝ) ≤ |ξ| := h1.trans (le_abs_self ξ)
        linarith [inv_nonneg.mpr (abs_nonneg ξ)]
      · have hle : ξ ≤ Real.sqrt ξ := by
          have hs1 : Real.sqrt ξ ≤ 1 := Real.sqrt_le_one.mpr h1
          calc ξ = Real.sqrt ξ * Real.sqrt ξ := (Real.mul_self_sqrt hξ.le).symm
            _ ≤ Real.sqrt ξ * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
            _ = Real.sqrt ξ := mul_one _
        have hinv : (Real.sqrt ξ)⁻¹ ≤ ξ⁻¹ := inv_anti₀ hξ hle
        rw [abs_of_pos hξ]
        linarith
    calc (Real.sqrt ξ)⁻¹ * ‖(frftConst α)⁻¹‖ = ‖(frftConst α)⁻¹‖ * (Real.sqrt ξ)⁻¹ := mul_comm _ _
      _ ≤ ‖(frftConst α)⁻¹‖ * (|ξ| + |ξ|⁻¹) :=
          mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (halfPlane.indicator
      fun p : ℝ × ℝ ↦ if _hε : 0 < ε then
        (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((frftCot α * (ε * p.1) ^ 2 / 2 : ℝ) : ℂ)) *
          frwtKernelDist α (modulateCLM (frftCsc α) g) f (ε * p.1) (ε / p.2)
      else 0) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine aestronglyMeasurable_indicator_halfPlane_of_continuousOn ?_
    have hc_pre : Continuous (fun p : ℝ × ℝ ↦
        (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((frftCot α * (ε * p.1) ^ 2 / 2 : ℝ) : ℂ))) := by fun_prop
    have hc_frwt := continuousOn_frwtKernelDist_div_scaled α (modulateCLM (frftCsc α) g) f ε hε
    exact (hc_pre.continuousOn.mul hc_frwt).congr fun p _ ↦ by simp [hε]
  refine hasYPlusKernelConvergence_of_hasYKernelConvergence_mul
    (frstDist_hasQuasiasymptoticAtZero_limit hsin g hf) hM_cont hM_bd hF_meas ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ hξ
    simp only [hε, ↓reduceDIte, hε.ne', M]
    rw [mul_assoc _ (Complex.exp _),
      frwtKernelDist_modulateCLM_eq_frstDist hsin.ne' g f (ε * x) (div_pos hε hξ), inv_div]
    have hcoeff : (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (ε / ξ) : ℝ) : ℂ) * (frftConst α)⁻¹) =
        (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
          (((ε ^ m * L ε : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hreal : (ε ^ (m + 1 / 2) * L ε)⁻¹ * Real.sqrt (ε / ξ) =
          (Real.sqrt ξ)⁻¹ * (ε ^ m * L ε)⁻¹ := by
        by_cases hL : L ε = 0
        · simp [hL]
        · have hε_pow : ε ^ (m + 1 / 2) * L ε = (ε ^ m * L ε) * Real.sqrt ε := by
            rw [Real.rpow_add hε, ← Real.sqrt_eq_rpow]; ring
          rw [hε_pow, Real.sqrt_div hε.le]
          field_simp [(Real.sqrt_pos.mpr hε).ne', (Real.sqrt_pos.mpr hξ).ne', hL]
      calc (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (ε / ξ) : ℝ) : ℂ) * (frftConst α)⁻¹)
          = ((((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ * Real.sqrt (ε / ξ) : ℝ) : ℂ)) *
              (frftConst α)⁻¹ := by push_cast; ring
        _ = ((((Real.sqrt ξ)⁻¹ * (ε ^ m * L ε)⁻¹ : ℝ) : ℂ)) * (frftConst α)⁻¹ := by
              rw [hreal]
        _ = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
              (((ε ^ m * L ε : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have hexp :
        Complex.exp (Complex.I * ((frftCot α * (ε * x) ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ξ / ε) -
              frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((frftCsc α * x * ξ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
      ring
    calc (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((frftCot α * (ε * x) ^ 2 / 2 : ℝ) : ℂ)) *
            ((((Real.sqrt (ε / ξ) : ℝ) : ℂ) * (frftConst α)⁻¹ *
              Complex.exp (Complex.I *
                ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ξ / ε) -
                  frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ))) *
              frstDist α g f (ε * x) (ξ / ε)))
        = ((((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (ε / ξ) : ℝ) : ℂ) * (frftConst α)⁻¹)) *
            (Complex.exp (Complex.I * ((frftCot α * (ε * x) ^ 2 / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I *
                ((-frftCot α * (ε * x) ^ 2 / 2 + frftCsc α * (ε * x) * (ξ / ε) -
                  frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ))) *
            frstDist α g f (ε * x) (ξ / ε) := by ring
      _ = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * (frftConst α)⁻¹ *
            (((ε ^ m * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((frftCsc α * x * ξ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((frftCot α * (ξ / ε) ^ 2 / 2 : ℝ) : ℂ))) *
            frstDist α g f (ε * x) (ξ / ε) := by rw [hcoeff, hexp]
      _ = _ := by ring
  · intro x ξ hξ
    dsimp only [M]
    rw [stockwellDist_eq_waveletDist_modulateCLM g (distModulate (ξ * ((frftCsc α)⁻¹ - 1)) u)
      (x * frftCsc α) (div_pos hξ hc₂), inv_div, ← frftConst_mul_sqrt_two_pi α]
    have hfrft_cancel : (frftConst α)⁻¹ *
        (frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [← mul_assoc, inv_mul_cancel₀ (frftConst_ne_zero_all α), one_mul]
    have hc_pow : (Real.sqrt ξ)⁻¹ * Real.sqrt (2 * Real.pi) * (frftCsc α ^ m)⁻¹ *
        (Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi)) =
        (frftCsc α ^ (m + 1 / 2))⁻¹ := by
      have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs_ξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
      have hs_c : Real.sqrt (frftCsc α) ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
      have hpow : frftCsc α ^ (m + 1 / 2) = frftCsc α ^ m * Real.sqrt (frftCsc α) := by
        rw [Real.rpow_add hc₂, ← Real.sqrt_eq_rpow]
      rw [Real.sqrt_div hξ.le, hpow]
      field_simp [h2pi_ne, hs_ξ, hs_c, (Real.rpow_pos_of_pos hc₂ m).ne']
    have hexp :
        Complex.exp (Complex.I * ((frftCsc α * x * ξ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((x * frftCsc α : ℝ) : ℂ) * ((ξ / frftCsc α : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((x * ξ * (frftCsc α - 1) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hc₂.ne']
      ring
    have hdiv : frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) /
          (((frftCsc α) ^ m : ℝ) : ℂ) =
        frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (((frftCsc α ^ m : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Complex.ofReal_inv]
    symm
    calc (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((frftCsc α * x * ξ : ℝ) : ℂ)) *
          (frftConst α)⁻¹ *
          ((frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) /
              (((frftCsc α) ^ m : ℝ) : ℂ)) *
            ((((Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              Complex.exp
                (-Complex.I * ((x * frftCsc α : ℝ) : ℂ) * ((ξ / frftCsc α : ℝ) : ℂ))) *
              waveletDist (modulateCLM 1 g) (distModulate (ξ * ((frftCsc α)⁻¹ - 1)) u)
                (x * frftCsc α) (frftCsc α / ξ)))
        = (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) *
            ((frftConst α)⁻¹ * (frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ))) *
            (((frftCsc α ^ m : ℝ)⁻¹ : ℝ) : ℂ) *
            ((Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((frftCsc α * x * ξ : ℝ) : ℂ)) *
              Complex.exp
                (-Complex.I * ((x * frftCsc α : ℝ) : ℂ) * ((ξ / frftCsc α : ℝ) : ℂ))) *
            waveletDist (modulateCLM 1 g) (distModulate (ξ * ((frftCsc α)⁻¹ - 1)) u)
              (x * frftCsc α) (frftCsc α / ξ) := by
          rw [hdiv]; ring
      _ = (((Real.sqrt ξ)⁻¹ * Real.sqrt (2 * Real.pi) * (frftCsc α ^ m)⁻¹ *
              (Real.sqrt (ξ / frftCsc α) / Real.sqrt (2 * Real.pi)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((frftCsc α * x * ξ : ℝ) : ℂ)) *
              Complex.exp
                (-Complex.I * ((x * frftCsc α : ℝ) : ℂ) * ((ξ / frftCsc α : ℝ) : ℂ))) *
            waveletDist (modulateCLM 1 g) (distModulate (ξ * ((frftCsc α)⁻¹ - 1)) u)
              (x * frftCsc α) (frftCsc α / ξ) := by
          rw [hfrft_cancel]; push_cast; ring
      _ = _ := by rw [hc_pow, hexp]

/-- Equivalent modulation-free form of Repaired Theorem 4.6, expressing the limit
in `HasYPlusKernelConvergence` directly as `c₂^{-(m + 1/2)} W_{M_{c₂} g} u(x c₂, c₂ / ξ)`. -/
theorem frwt_asymptotic_atZero_modulateCLM_clean {α : ℝ} (hsin : 0 < Real.sin α)
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (g : 𝓢(ℝ, ℂ)) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if _hε : 0 < ε then
          (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((frftCot α * (ε * p.1) ^ 2 / 2 : ℝ) : ℂ)) *
            frwtKernelDist α (modulateCLM (frftCsc α) g) f (ε * p.1) (ε / p.2)
        else 0)
      (fun p ↦
        (((frftCsc α ^ (m + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          waveletDist (modulateCLM (frftCsc α) g) u (p.1 * frftCsc α) (frftCsc α / p.2))
      (𝓝[>] (0 : ℝ)) := by
  have hc₂ : 0 < frftCsc α := by rw [frftCsc_def]; exact inv_pos.mpr hsin
  refine hasYPlusKernelConvergence_congr_halfPlane (frwt_asymptotic_atZero_modulateCLM hsin hf g)
    (.of_forall fun _ _ _ _ ↦ rfl) fun x ξ hξ ↦ ?_
  rw [mul_assoc, cexp_mul_waveletDist_modulateCLM_one_distModulate_eq g u x hc₂ hξ]

/-- Multiplicative-scale `(ε * x, ε * ξ)` variant of Repaired Theorem 4.6 in
`HasYPlusKernelConvergence`. -/
theorem frwt_asymptotic_atZero_modulateCLM_mul {α : ℝ} (hsin : 0 < Real.sin α)
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (g : 𝓢(ℝ, ℂ)) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if _hε : 0 < ε then
          (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((frftCot α * (ε * p.1) ^ 2 / 2 : ℝ) : ℂ)) *
            frwtKernelDist α (modulateCLM (frftCsc α) g) f (ε * p.1) (ε * p.2)
        else 0)
      (fun p ↦
        (((frftCsc α ^ (m + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((p.1 * p.2⁻¹ * (frftCsc α - 1) : ℝ) : ℂ)) *
          waveletDist (modulateCLM 1 g)
            (distModulate (p.2⁻¹ * ((frftCsc α)⁻¹ - 1)) u) (p.1 * frftCsc α) (frftCsc α * p.2))
      (𝓝[>] (0 : ℝ)) := by
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (halfPlane.indicator fun p : ℝ × ℝ ↦
      if _hε : 0 < ε then
        (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((frftCot α * (ε * p.1) ^ 2 / 2 : ℝ) : ℂ)) *
          frwtKernelDist α (modulateCLM (frftCsc α) g) f (ε * p.1) (ε / p.2⁻¹)
      else 0) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine aestronglyMeasurable_indicator_halfPlane_of_continuousOn ?_
    have hc_pre : Continuous (fun p : ℝ × ℝ ↦
        (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((frftCot α * (ε * p.1) ^ 2 / 2 : ℝ) : ℂ))) := by fun_prop
    have hc_frwt := continuousOn_frwtKernelDist_scaled α (modulateCLM (frftCsc α) g) f ε hε
    exact (hc_pre.continuousOn.mul hc_frwt).congr fun p _ ↦ by simp [hε, div_inv_eq_mul]
  have hcomp := hasYPlusKernelConvergence_comp_snd_inv
    (frwt_asymptotic_atZero_modulateCLM hsin hf g) hmeas
  refine hasYPlusKernelConvergence_congr_halfPlane hcomp ?_ fun x ξ _hξ ↦ by simp [div_inv_eq_mul]
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ _hξ
  simp [hε, div_inv_eq_mul]

/-- Classical `α = π / 2` (`c₂ = 1`, `c₁ = 0`) specialization of Repaired Theorem 4.6 in
`HasYPlusKernelConvergence`, where `distModulate 0 u = u`. -/
theorem frwt_asymptotic_atZero_pi_div_two
    {f u : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} (hf : HasQuasiasymptoticAtZero f u 0 m L)
    (g : 𝓢(ℝ, ℂ)) :
    HasYPlusKernelConvergence
      (fun ε p ↦
        if _hε : 0 < ε then
          (((ε ^ (m + 1 / 2) * L ε : ℝ)⁻¹ : ℝ) : ℂ) *
            waveletDist (modulateCLM 1 g) f (ε * p.1) (ε / p.2)
        else 0)
      (fun p ↦ waveletDist (modulateCLM 1 g) u p.1 p.2⁻¹)
      (𝓝[>] (0 : ℝ)) := by
  have hsin : 0 < Real.sin (Real.pi / 2) := by simp [Real.sin_pi_div_two]
  have hcot : frftCot (Real.pi / 2) = 0 := by simp [frftCot_def, Real.cos_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by simp [frftCsc_def, Real.sin_pi_div_two]
  have hfrwt_eq (x' : ℝ) {ξ' : ℝ} (hξ' : 0 < ξ') :
      frwtKernelDist (Real.pi / 2) (modulateCLM 1 g) f x' ξ' =
        waveletDist (modulateCLM 1 g) f x' ξ' := by
    rw [frwtKernelDist_def, waveletDist_def]
    congr 1
    ext t
    simp only [frwtKernelSchwartz_apply_of_pos _ _ x' hξ' t,
      waveletTestSchwartz_apply_of_pos _ x' hξ' t, hcot, neg_zero, chirpFun_zero, mul_one]
  refine hasYPlusKernelConvergence_congr_halfPlane (frwt_asymptotic_atZero_modulateCLM hsin hf g)
    ?_ fun x ξ _hξ ↦ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x ξ hξ
    simp only [hε, ↓reduceDIte, hcot, hcsc, zero_mul, zero_div, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, hfrwt_eq (ε * x) (div_pos hε hξ)]
  · have hmod0 : distModulate 0 u = u := by
      ext φ
      simp [distModulate_apply]
    simp only [hcsc, Real.one_rpow, inv_one, Complex.ofReal_one, sub_self, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one, one_mul, hmod0, one_div]

end Papers.arxiv_2509_17909
