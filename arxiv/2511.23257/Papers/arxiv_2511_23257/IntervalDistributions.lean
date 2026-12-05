module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.PointSupport
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TensorProduct
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Distributions on `[0, L]`, Symmetrization, Fourier Basis, and Quadratic Form

Formalizes the foundational Section 4 constructions and Section 4.1 kernel computations of
Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral
Action* (`arXiv:2511.23257v1`, `Araki-final-oct25.tex`).

## Main declarations

* `intervalCutoff`, `pairInterval`,
  `pairIntervalℂ`, `intervalFunDist`,
  `dsupport_delta_zero_subset_Icc`,
  `dsupport_deltaDeriv_zero_one_subset_Icc`:
  canonical pairing of distributions `T : 𝓓'((⊤ : Opens ℝ), ℝ)` supported in `[0, L]` with smooth
  real and complex functions, differentiation under the pairing, Dirac point-mass and derivative
  evaluations, and distributions induced by continuous functions on `[0, L]`.
* `negCLE`, `reflectTestFunction`,
  `symmetrizeDist`: even symmetrization `T(f) + T(f(-·))` (Eq. (4)).
* `basisU`, `basisULp`,
  `intervalL2EquivAddCircle`, `basisUHilbertBasis`,
  `orthonormal_basisULp`, `span_basisULp_closure_eq_top`:
  orthonormal Fourier basis `U_n(x) = L^{-1/2} exp(2π i n x / L)` on `L²([0, L])` (Eq. (5))
  and Hilbert basis equivalence with `AddCircle.fourierBasis`.
* `convStar`, `realConv`, `kernelMN`,
  `realConv_convStar_basisU_ne`,
  `realConv_convStar_basisU_self`,
  `symreal_basisU_ne`, `symreal_basisU_self`,
  `quadFormMatrix`, `trigSubmodule`,
  `trigBasis`, `quadFormTrig`,
  `quadFormMatrix_delta_zero`, `quadFormTrig_delta_zero`:
  involution `f^*`, convolution `f * g`, explicit symmetric kernel formulas Eq. (8) and
  Eq. (9), quadratic form matrix Eq. (7), Hermitian sesquilinear form
  Eq. (6) on trigonometric polynomials, and Dirac mass identity `2 δ_{mn}`.

## Source correspondence

* `Araki-final-oct25.tex`:
  - Section 4 (Eqs. (4)–(7), lines 993–1032): `pairInterval`, `symmetrizeDist`,
    `basisU`, `basisULp`, `convStar`, `realConv`, `quadFormMatrix`, `quadFormTrig`,
    `quadFormMatrix_delta_zero`, `quadFormTrig_delta_zero`.
  - Section 4.1 (Eq. (8), Eq. (9), lines 1033–1056):
    `realConv_convStar_basisU_ne`, `realConv_convStar_basisU_self`,
    `symreal_basisU_ne`, `symreal_basisU_self`, `kernelMN`, `kernelMN_eq_symreal`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_23257

/-! ### Canonical interval pairings and distributions on `[0, L]` -/

section IntervalPairing

/-- A smooth compactly supported test function on `ℝ` equal to `1` on a neighborhood of
`[0, L]`. -/
@[expose] def intervalCutoff (L : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  (TestFunction.exists_eventually_eq_one (n := ⊤) (isCompact_Icc (a := (0 : ℝ)) (b := L))
    (Set.subset_univ _)).choose

/-- `intervalCutoff L` is identically `1` on a neighborhood of `[0, L]`. -/
theorem intervalCutoff_eventuallyEq_one (L : ℝ) :
    ∀ᶠ x in 𝓝ˢ (Set.Icc 0 L), intervalCutoff L x = 1 :=
  (TestFunction.exists_eventually_eq_one (n := ⊤) (isCompact_Icc (a := (0 : ℝ)) (b := L))
    (Set.subset_univ _)).choose_spec.1

@[simp] theorem intervalCutoff_eq_one_of_mem {L x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    intervalCutoff L x = 1 := (intervalCutoff_eventuallyEq_one L).self_of_nhdsSet x hx

/-- Canonical pairing of a real distribution `T` on `ℝ` with a real function `g` localized to
`[0, L]` via `intervalCutoff L` (returning `0` when `g` is not smooth). -/
@[expose] def pairInterval (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℝ) : ℝ :=
  @dite ℝ (ContDiff ℝ (⊤ : ℕ∞) g) (Classical.propDecidable _)
    (fun hg ↦ T (TestFunction.smulLeftCLM hg (intervalCutoff L))) (fun _ ↦ 0)

theorem pairInterval_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℝ) :
    pairInterval T L g = @dite ℝ (ContDiff ℝ (⊤ : ℕ∞) g) (Classical.propDecidable _)
      (fun hg ↦ T (TestFunction.smulLeftCLM hg (intervalCutoff L))) (fun _ ↦ 0) := rfl

@[simp, grind =] theorem pairInterval_apply (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairInterval T L g = T (TestFunction.smulLeftCLM hg (intervalCutoff L)) := by
  rw [pairInterval_def, dite_eq_left hg]

/-- `pairInterval` evaluates to `0` on non-smooth functions `g`. -/
theorem pairInterval_of_not_contDiff (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {g : ℝ → ℝ}
    (hg : ¬ ContDiff ℝ (⊤ : ℕ∞) g) : pairInterval T L g = 0 := by
  rw [pairInterval_def, dite_eq_right hg]

/-- For a distribution `T` supported in `[0, L]`, `pairInterval T L g` is independent of the
choice of cutoff test function equal to `1` near `[0, L]`. -/
theorem pairInterval_eq_of_cutoff {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ}
    (hT : Distribution.dsupport T ⊆ Set.Icc 0 L) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {χ : 𝓓((⊤ : Opens ℝ), ℝ)} (hχ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 L), χ x = 1) :
    pairInterval T L g = T (TestFunction.smulLeftCLM hg χ) := by
  rw [pairInterval_apply T L hg]; refine Distribution.map_eq_map_of_eventuallyEq T ?_
  filter_upwards [(intervalCutoff_eventuallyEq_one L).filter_mono (nhdsSet_mono hT),
    hχ.filter_mono (nhdsSet_mono hT)] with x hx₁ hx₂
  simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul, hx₁, hx₂]

/-- For a distribution `T` supported in `[0, L]`, `pairInterval T L` depends only on the germ
of a smooth function on a neighborhood of `[0, L]`. -/
theorem pairInterval_eq_of_eventuallyEq {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ}
    (hT : Distribution.dsupport T ⊆ Set.Icc 0 L) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (heq : g₁ =ᶠ[𝓝ˢ (Set.Icc 0 L)] g₂) : pairInterval T L g₁ = pairInterval T L g₂ := by
  rw [pairInterval_apply T L hg₁, pairInterval_apply T L hg₂]
  refine Distribution.map_eq_map_of_eventuallyEq T ?_
  filter_upwards [heq.filter_mono (nhdsSet_mono hT)] with x hx
  simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul, hx]

@[simp] theorem pairInterval_zero_left (L : ℝ) (g : ℝ → ℝ) : pairInterval 0 L g = 0 := by
  by_cases hg : ContDiff ℝ (⊤ : ℕ∞) g <;> simp [pairInterval_def, hg]

/-- `pairInterval` is additive in the distribution argument. -/
theorem pairInterval_add_left (T₁ T₂ : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℝ) :
    pairInterval (T₁ + T₂) L g = pairInterval T₁ L g + pairInterval T₂ L g := by
  by_cases hg : ContDiff ℝ (⊤ : ℕ∞) g <;> simp [pairInterval_def, hg]

/-- `pairInterval` is homogeneous in the distribution argument. -/
theorem pairInterval_smul_left (c : ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℝ) :
    pairInterval (c • T) L g = c * pairInterval T L g := by
  by_cases hg : ContDiff ℝ (⊤ : ℕ∞) g <;> simp [pairInterval_def, hg, smul_eq_mul]

@[simp] theorem pairInterval_fun_zero_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) :
    pairInterval T L (fun _ ↦ 0) = 0 := by
  rw [pairInterval_apply T L (contDiff_const (c := (0 : ℝ)))]; convert map_zero T; ext x; simp

/-- `pairInterval` vanishes on the zero function `0 : ℝ → ℝ`. -/
theorem pairInterval_zero_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) : pairInterval T L 0 = 0 :=
  pairInterval_fun_zero_right T L

/-- `pairInterval` is additive on smooth test functions. -/
theorem pairInterval_add_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) :
    pairInterval T L (fun x ↦ g₁ x + g₂ x) = pairInterval T L g₁ + pairInterval T L g₂ := by
  have hadd : TestFunction.smulLeftCLM (hg₁.add hg₂) (intervalCutoff L) =
      TestFunction.smulLeftCLM hg₁ (intervalCutoff L) +
        TestFunction.smulLeftCLM hg₂ (intervalCutoff L) := by ext x; simp [add_mul]
  rw [pairInterval_apply T L (hg₁.add hg₂), pairInterval_apply T L hg₁,
    pairInterval_apply T L hg₂, hadd, map_add]

/-- `pairInterval` commutes with negation on smooth functions. -/
theorem pairInterval_neg_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : pairInterval T L (fun x ↦ -g x) = -pairInterval T L g := by
  have hneg : TestFunction.smulLeftCLM hg.neg (intervalCutoff L) =
      -TestFunction.smulLeftCLM hg (intervalCutoff L) := by ext x; simp
  rw [pairInterval_apply T L hg.neg, pairInterval_apply T L hg, hneg, map_neg]

/-- `pairInterval` commutes with subtraction on smooth functions. -/
theorem pairInterval_sub_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) :
    pairInterval T L (fun x ↦ g₁ x - g₂ x) = pairInterval T L g₁ - pairInterval T L g₂ := by
  simpa only [sub_eq_add_neg] using
    (pairInterval_add_right T L hg₁ hg₂.neg).trans (by rw [pairInterval_neg_right T L hg₂])

/-- `pairInterval` commutes with real scalar multiplication on smooth functions. -/
theorem pairInterval_smul_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (c : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairInterval T L (fun x ↦ c * g x) = c * pairInterval T L g := by
  have hcg : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ c * g x) := (contDiff_const (c := c)).mul hg
  have hsmul : TestFunction.smulLeftCLM hcg (intervalCutoff L) =
      c • TestFunction.smulLeftCLM hg (intervalCutoff L) := by ext x; simp [mul_assoc]
  rw [pairInterval_apply T L hcg, pairInterval_apply T L hg, hsmul, map_smul, smul_eq_mul]

/-- Complex-linear extension of `pairInterval` obtained by pairing real and imaginary parts
separately. -/
@[expose] def pairIntervalℂ (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℂ) : ℂ :=
  (pairInterval T L (fun y ↦ (g y).re) : ℂ) +
    Complex.I * (pairInterval T L (fun y ↦ (g y).im) : ℂ)

theorem pairIntervalℂ_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℂ) :
    pairIntervalℂ T L g = (pairInterval T L (fun y ↦ (g y).re) : ℂ) +
      Complex.I * (pairInterval T L (fun y ↦ (g y).im) : ℂ) := rfl

@[simp, grind =] theorem re_pairIntervalℂ (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℂ) :
    (pairIntervalℂ T L g).re = pairInterval T L (fun y ↦ (g y).re) := by simp [pairIntervalℂ_def]

@[simp, grind =] theorem im_pairIntervalℂ (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℂ) :
    (pairIntervalℂ T L g).im = pairInterval T L (fun y ↦ (g y).im) := by simp [pairIntervalℂ_def]

@[simp] theorem pairIntervalℂ_ofReal (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (g : ℝ → ℝ) :
    pairIntervalℂ T L (fun y ↦ (g y : ℂ)) = (pairInterval T L g : ℂ) := by simp [pairIntervalℂ_def]

@[simp] theorem pairIntervalℂ_zero_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) :
    pairIntervalℂ T L 0 = 0 := by simp [pairIntervalℂ_def]

/-- `pairIntervalℂ` commutes with complex conjugation on smooth complex functions. -/
theorem pairIntervalℂ_conj (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairIntervalℂ T L (fun y ↦ star (g y)) = star (pairIntervalℂ T L g) := by
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g y).im) := Complex.imCLM.contDiff.comp hg
  apply Complex.ext <;> simp [pairInterval_neg_right T L him]

/-- `pairIntervalℂ` is additive on smooth complex functions. -/
theorem pairIntervalℂ_add_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) :
    pairIntervalℂ T L (fun y ↦ g₁ y + g₂ y) = pairIntervalℂ T L g₁ + pairIntervalℂ T L g₂ := by
  have hre₁ : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g₁ y).re) := Complex.reCLM.contDiff.comp hg₁
  have hre₂ : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g₂ y).re) := Complex.reCLM.contDiff.comp hg₂
  have him₁ : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g₁ y).im) := Complex.imCLM.contDiff.comp hg₁
  have him₂ : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g₂ y).im) := Complex.imCLM.contDiff.comp hg₂
  apply Complex.ext
  · simp [pairInterval_add_right T L hre₁ hre₂]
  · simp [pairInterval_add_right T L him₁ him₂]

/-- `pairIntervalℂ` commutes with complex scalar multiplication on smooth complex functions. -/
theorem pairIntervalℂ_smul_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (c : ℂ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairIntervalℂ T L (fun y ↦ c * g y) = c * pairIntervalℂ T L g := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g y).re) := Complex.reCLM.contDiff.comp hg
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g y).im) := Complex.imCLM.contDiff.comp hg
  apply Complex.ext
  · simp only [re_pairIntervalℂ, Complex.mul_re, im_pairIntervalℂ]
    rw [← pairInterval_smul_right T L c.re hre, ← pairInterval_smul_right T L c.im him,
      ← pairInterval_sub_right T L ((contDiff_const (c := c.re)).mul hre)
        ((contDiff_const (c := c.im)).mul him)]
  · simp only [im_pairIntervalℂ, Complex.mul_im, re_pairIntervalℂ]
    rw [← pairInterval_smul_right T L c.re him, ← pairInterval_smul_right T L c.im hre,
      ← pairInterval_add_right T L ((contDiff_const (c := c.re)).mul him)
        ((contDiff_const (c := c.im)).mul hre)]

private theorem prod_opens_univ_subset :
    ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) := by simp

private noncomputable def localizedProdTest (L : ℝ) {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (ρ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) :=
  TestFunction.smulLeftCLM hF (TestFunction.prodSMulCLM (intervalCutoff L) (Set.subset_univ _) ρ)

private theorem exists_cutoff_nhds (x₀ : ℝ) :
    ∃ ρ : 𝓓((⊤ : Opens ℝ), ℝ), (ρ : ℝ → ℝ) =ᶠ[𝓝 x₀] 1 := by
  obtain ⟨ρ, hρ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    (isCompact_singleton (x := x₀)) (Set.singleton_subset_iff.mpr trivial)
  rw [nhdsSet_singleton] at hρ; exact ⟨ρ, hρ.mono fun _ hx ↦ hx⟩

private theorem partialPairing_localized_eq (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L x₀ : ℝ)
    {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    {ρ : 𝓓((⊤ : Opens ℝ), ℝ)} (hρ : (ρ : ℝ → ℝ) =ᶠ[𝓝 x₀] 1) :
    (T.partialPairing prod_opens_univ_subset (localizedProdTest L hF ρ) : ℝ → ℝ) =ᶠ[𝓝 x₀]
      fun x ↦ pairInterval T L (fun y ↦ F x y) := by
  filter_upwards [hρ] with x hx
  have hx1 : ρ x = 1 := hx
  have hFx : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ F x y) := hF.comp (contDiff_const.prodMk contDiff_id)
  rw [pairInterval_apply T L hFx, Distribution.partialPairing_apply]; congr 1; ext y
  simp [localizedProdTest, TestFunction.sliceRight_apply, TestFunction.smulLeftCLM_apply,
    TestFunction.prodSMulCLM_apply, smul_eq_mul, hx1]

/-- Pairing a real distribution with a jointly smooth family `F x y` via `pairInterval` produces
a smooth function of the parameter `x`. -/
theorem contDiff_pairInterval (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ pairInterval T L (fun y ↦ F x y)) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_
  obtain ⟨ρ, hρ⟩ := exists_cutoff_nhds x₀
  exact (T.partialPairing prod_opens_univ_subset
    (localizedProdTest L hF ρ)).contDiff.contDiffAt.congr_of_eventuallyEq
      (partialPairing_localized_eq T L x₀ hF hρ).symm

/-- Differentiation under `pairInterval` for a jointly smooth two-variable function `F x y`. -/
theorem hasDerivAt_pairInterval (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ pairInterval T L (fun y ↦ F x y))
      (pairInterval T L (fun y ↦ deriv (fun x ↦ F x y) x₀)) x₀ := by
  obtain ⟨ρ, hρ⟩ := exists_cutoff_nhds x₀
  let Φ := localizedProdTest L hF ρ
  let g : 𝓓((⊤ : Opens ℝ), ℝ) := T.partialPairing prod_opens_univ_subset Φ
  have hgderiv : HasDerivAt (g : ℝ → ℝ) (∂_{(1 : ℝ)} g x₀) x₀ := by
    rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
    exact (g.contDiff.differentiable (by simp) x₀).hasDerivAt
  have hFd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ deriv (fun x ↦ F x y) x₀) := by
    have hfd : (fun y ↦ deriv (fun x ↦ F x y) x₀) =
        fun y ↦ fderiv ℝ (Function.uncurry F) (x₀, y) (1, 0) := funext fun y ↦ by
      have h1 := ((hF.differentiable (by simp) (x₀, y)).hasFDerivAt.comp x₀
        ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ y))).hasDerivAt
      exact (by simpa [Function.comp_def] using h1 : HasDerivAt (fun x ↦ F x y) _ x₀).deriv
    rw [hfd]
    exact ((hF.fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hline : ∂_{(1 : ℝ)} g x₀ = pairInterval T L (fun y ↦ deriv (fun x ↦ F x y) x₀) := by
    rw [pairInterval_apply T L hFd]
    change (∂_{(1 : ℝ)} (T.partialPairing prod_opens_univ_subset Φ)) x₀ =
      T (TestFunction.smulLeftCLM hFd (intervalCutoff L))
    rw [Distribution.lineDerivOp_partialPairing, Distribution.partialPairing_apply]
    congr 1; ext y
    rw [TestFunction.sliceRight_apply, TestFunction.lineDerivOp_apply_eq_fderiv,
      TestFunction.smulLeftCLM_apply, smul_eq_mul]
    have hρ0 : ρ x₀ = 1 := hρ.eq_of_nhds
    have hρd : deriv (ρ : ℝ → ℝ) x₀ = 0 := by rw [hρ.deriv_eq]; simp
    have hderiv_slice : HasDerivAt (fun x ↦ Φ (x, y))
        (fderiv ℝ (Φ : ℝ × ℝ → ℝ) (x₀, y) (1, 0)) x₀ := by
      have h1 := ((Φ.contDiff.differentiable (by simp) (x₀, y)).hasFDerivAt.comp x₀
        ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ y))).hasDerivAt
      simpa [Function.comp_def] using h1
    have hFxy : HasDerivAt (fun x ↦ F x y) (deriv (fun x ↦ F x y) x₀) x₀ :=
      ((hF.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable
        (by simp) x₀).hasDerivAt
    have hρxy : HasDerivAt (fun x ↦ ρ x) 0 x₀ := by
      simpa [hρd] using (ρ.contDiff.differentiable (by simp) x₀).hasDerivAt
    have hderiv_prod : HasDerivAt (fun x ↦ F x y * (intervalCutoff L y * ρ x))
        (deriv (fun x ↦ F x y) x₀ * intervalCutoff L y) x₀ := by
      convert hFxy.mul ((hasDerivAt_const x₀ (intervalCutoff L y)).mul hρxy) using 1
      · simp [hρ0]
    have hΦeq : (fun x ↦ Φ (x, y)) = fun x ↦ F x y * (intervalCutoff L y * ρ x) := by
      ext x; simp [Φ, localizedProdTest, TestFunction.smulLeftCLM_apply,
        TestFunction.prodSMulCLM_apply, smul_eq_mul]
    rw [hΦeq] at hderiv_slice; rw [hderiv_slice.unique hderiv_prod, mul_comm]
  rw [hline] at hgderiv
  exact hgderiv.congr_of_eventuallyEq (partialPairing_localized_eq T L x₀ hF hρ).symm

/-- `deriv` form of differentiation under `pairInterval`. -/
theorem deriv_pairInterval (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (x₀ : ℝ) :
    deriv (fun x ↦ pairInterval T L (fun y ↦ F x y)) x₀ =
      pairInterval T L (fun y ↦ deriv (fun x ↦ F x y) x₀) :=
  (hasDerivAt_pairInterval T L hF x₀).deriv

/-- For `0 ≤ L`, the Dirac point mass `δ_0` is supported in `[0, L]`. -/
theorem dsupport_delta_zero_subset_Icc {L : ℝ} (hL : 0 ≤ L) :
    Distribution.dsupport (Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ)) ⊆ Set.Icc 0 L := by
  rw [Distribution.dsupport_delta (0 : ℝ) trivial, Set.singleton_subset_iff]; exact ⟨le_rfl, hL⟩

/-- Pairing the Dirac mass `δ_0` with a smooth function `g` on `[0, L]` (`0 ≤ L`) returns `g 0`. -/
theorem pairInterval_delta_zero {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairInterval (Distribution.delta (0 : ℝ)) L g = g 0 := by
  rw [pairInterval_apply _ _ hg, Distribution.delta_apply, TestFunction.smulLeftCLM_apply,
    smul_eq_mul, intervalCutoff_eq_one_of_mem ⟨le_rfl, hL⟩, mul_one]

/-- For `0 ≤ L`, the first Dirac derivative `δ'_0` is supported in `[0, L]`. -/
theorem dsupport_deltaDeriv_zero_one_subset_Icc {L : ℝ} (hL : 0 ≤ L) :
    Distribution.dsupport (Distribution.deltaDeriv (0 : ℝ) 1 : 𝓓'((⊤ : Opens ℝ), ℝ)) ⊆
      Set.Icc 0 L :=
  (Distribution.dsupport_deltaDeriv_subset 0 1).trans (Set.singleton_subset_iff.mpr ⟨le_rfl, hL⟩)

/-- Pairing the first Dirac derivative `δ'_0` with a smooth function `g` on `[0, L]` (`0 ≤ L`)
returns `-deriv g 0`. -/
theorem pairInterval_deltaDeriv_zero_one {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairInterval (Distribution.deltaDeriv (0 : ℝ) 1) L g = -deriv g 0 := by
  rw [pairInterval_apply _ _ hg, Distribution.deltaDeriv_apply]
  simp only [pow_one, iteratedDeriv_one, neg_mul, one_mul]
  have heq : (TestFunction.smulLeftCLM hg (intervalCutoff L) : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] g := by
    have hnhds : (intervalCutoff L : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] 1 :=
      Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp (intervalCutoff_eventuallyEq_one L) 0
        ⟨le_rfl, hL⟩) fun _ hy ↦ hy
    filter_upwards [hnhds] with y hy
    have hy1 : intervalCutoff L y = 1 := hy
    simp [TestFunction.smulLeftCLM_apply, smul_eq_mul, hy1]
  rw [heq.deriv_eq]

/-- Distribution on `ℝ` induced by a function `h : ℝ → ℝ` integrated against Lebesgue measure
restricted to `[0, L]`. -/
@[expose] def intervalFunDist (L : ℝ) (h : ℝ → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ) h (volume.restrict (Set.Icc 0 L)) ⊤

theorem intervalFunDist_def (L : ℝ) (h : ℝ → ℝ) :
    intervalFunDist L h = Distribution.ofFun (⊤ : Opens ℝ) h (volume.restrict (Set.Icc 0 L)) ⊤ :=
  rfl

private theorem locallyIntegrableOn_Icc {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 L)) :
    LocallyIntegrableOn h (⊤ : Opens ℝ) (volume.restrict (Set.Icc 0 L)) :=
  (hh.integrableOn_Icc :
    Integrable h (volume.restrict (Set.Icc 0 L))).locallyIntegrable.locallyIntegrableOn _

@[simp, grind =] theorem intervalFunDist_apply {L : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 L)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    intervalFunDist L h φ = ∫ x in Set.Icc 0 L, h x * φ x := by
  rw [intervalFunDist_def, Distribution.ofFun_apply (locallyIntegrableOn_Icc hh)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])

/-- The distributional support of `intervalFunDist L h` is contained in `[0, L]`. -/
theorem dsupport_intervalFunDist_subset (L : ℝ) (h : ℝ → ℝ) :
    Distribution.dsupport (intervalFunDist L h) ⊆ Set.Icc 0 L := by
  rw [← Set.disjoint_compl_left_iff_subset]
  exact (Distribution.isVanishingOn_iff_disjoint_dsupport (intervalFunDist L h)
    isClosed_Icc.isOpen_compl).mp fun φ hφ ↦ by
    by_cases hloc : LocallyIntegrableOn h (⊤ : Opens ℝ) (volume.restrict (Set.Icc 0 L))
    · rw [intervalFunDist_def, Distribution.ofFun_apply hloc]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hφ hm hx]
    · rw [intervalFunDist_def, Distribution.ofFun_eq_zero hloc, zero_apply]

/-- Pairing `intervalFunDist L h` with a smooth real function `g` equals `∫ x in 0..L, h x * g x`
whenever `0 ≤ L` and `h` is continuous on `[0, L]`. -/
theorem pairInterval_intervalFunDist {L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 L)) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairInterval (intervalFunDist L h) L g = ∫ x in (0 : ℝ)..L, h x * g x := by
  rw [pairInterval_apply _ _ hg, intervalFunDist_apply hh, intervalIntegral.integral_of_le hL,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
    simp [TestFunction.smulLeftCLM_apply, smul_eq_mul, intervalCutoff_eq_one_of_mem hx]

/-- Complex-valued pairing of `intervalFunDist L h` with a smooth function `g : ℝ → ℂ` equals
`∫ x in 0..L, (h x : ℂ) * g x` whenever `0 ≤ L` and `h` is continuous on `[0, L]`. -/
theorem pairIntervalℂ_intervalFunDist {L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 L)) {g : ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    pairIntervalℂ (intervalFunDist L h) L g = ∫ x in (0 : ℝ)..L, (h x : ℂ) * g x := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g y).re) := Complex.reCLM.contDiff.comp hg
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g y).im) := Complex.imCLM.contDiff.comp hg
  have hint_re : IntervalIntegrable (fun x ↦ h x * (g x).re) volume 0 L :=
    (hh.mul hre.continuous.continuousOn).intervalIntegrable_of_Icc hL
  have hint_im : IntervalIntegrable (fun x ↦ h x * (g x).im) volume 0 L :=
    (hh.mul him.continuous.continuousOn).intervalIntegrable_of_Icc hL
  have hi1 : IntervalIntegrable (fun x ↦ ((h x * (g x).re : ℝ) : ℂ)) volume 0 L :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hh.mul hre.continuous.continuousOn)).intervalIntegrable_of_Icc hL
  have hi2 : IntervalIntegrable (fun x ↦ Complex.I * ((h x * (g x).im : ℝ) : ℂ)) volume 0 L :=
    (continuous_const.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (hh.mul him.continuous.continuousOn))).intervalIntegrable_of_Icc hL
  rw [pairIntervalℂ_def, pairInterval_intervalFunDist hL hh hre,
    pairInterval_intervalFunDist hL hh him,
    ← Complex.ofRealCLM_apply (∫ x in (0 : ℝ)..L, h x * (g x).re),
    ← Complex.ofRealCLM_apply (∫ x in (0 : ℝ)..L, h x * (g x).im),
    ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_re,
    ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_im]
  simp only [Complex.ofRealCLM_apply]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun x _ ↦ by apply Complex.ext <;> simp

end IntervalPairing

/-! ### Symmetrization (Eq. (4)) -/

section Symmetrization

/-- Negation `x ↦ -x` as a continuous linear equivalence on `ℝ`. -/
@[expose] def negCLE : ℝ ≃L[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
@[simp, grind =] theorem negCLE_apply (x : ℝ) : negCLE x = -x := rfl
@[simp, grind =] theorem negCLE_symm_apply (x : ℝ) : negCLE.symm x = -x := rfl

/-- `negCLE` maps `(⊤ : Opens ℝ)` into itself. -/
theorem mapsTo_negCLE_univ :
    Set.MapsTo negCLE ((⊤ : Opens ℝ) : Set ℝ) ((⊤ : Opens ℝ) : Set ℝ) := fun _ _ ↦ trivial

/-- Reflection `φ ↦ (x ↦ φ (-x))` on compactly supported smooth test functions on `ℝ`. -/
@[expose] def reflectTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  negCLE.transportTestFunction mapsTo_negCLE_univ φ

theorem reflectTestFunction_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    reflectTestFunction φ = negCLE.transportTestFunction mapsTo_negCLE_univ φ := rfl
@[simp, grind =] theorem reflectTestFunction_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    reflectTestFunction φ x = φ (-x) := by simp [reflectTestFunction_def]
@[simp] theorem reflectTestFunction_reflectTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    reflectTestFunction (reflectTestFunction φ) = φ := by ext x; simp

/-- Even symmetrization `T(φ) + T(φ(-·))` of a real distribution on `ℝ`. -/
@[expose] def symmetrizeDist (T : 𝓓'((⊤ : Opens ℝ), ℝ)) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  T + Distribution.transportCLM negCLE mapsTo_negCLE_univ T

theorem symmetrizeDist_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    symmetrizeDist T = T + Distribution.transportCLM negCLE mapsTo_negCLE_univ T := rfl
@[simp, grind =] theorem symmetrizeDist_apply (T : 𝓓'((⊤ : Opens ℝ), ℝ))
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : symmetrizeDist T φ = T φ + T (reflectTestFunction φ) := by
  simp [symmetrizeDist_def, reflectTestFunction_def]

/-- `symmetrizeDist T` is invariant under negation transport. -/
theorem symmetrizeDist_even (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    Distribution.transportCLM negCLE mapsTo_negCLE_univ (symmetrizeDist T) =
      symmetrizeDist T := by
  ext φ
  simp only [Distribution.transportCLM_apply, symmetrizeDist_apply, ← reflectTestFunction_def,
    reflectTestFunction_reflectTestFunction]
  rw [add_comm]

/-- If `T` is supported in `[0, L]`, then `symmetrizeDist T` is supported in `[-L, L]`. -/
theorem dsupport_symmetrizeDist_subset {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ}
    (hT : Distribution.dsupport T ⊆ Set.Icc 0 L) :
    Distribution.dsupport (symmetrizeDist T) ⊆ Set.Icc (-L) L := by
  have h1 : Distribution.dsupport T ⊆ Set.Icc (-L) L :=
    hT.trans fun x hx ↦ ⟨by linarith [hx.1, hx.2], hx.2⟩
  have h2 : Distribution.dsupport
      (Distribution.transportCLM negCLE mapsTo_negCLE_univ T) ⊆ Set.Icc (-L) L := by
    refine (Distribution.dsupport_transportCLM_subset negCLE mapsTo_negCLE_univ T).trans ?_
    intro x hx; have hnx := hT hx; rw [negCLE_apply] at hnx
    exact ⟨by linarith [hnx.1, hnx.2], by linarith [hnx.1, hnx.2]⟩
  exact (Distribution.dsupport_add_subset ⇑T
    ⇑(Distribution.transportCLM negCLE mapsTo_negCLE_univ T)).trans (Set.union_subset h1 h2)

end Symmetrization

/-! ### Orthonormal basis `U_n` on `L²([0, L])` (Eq. (5)) and Hilbert basis -/

section BasisU

/-- Normalized Fourier basis function `U_n(x) = L^{-1/2} exp(2π i n x / L)` on `[0, L]`,
extended by `0` outside `[0, L]`. -/
@[expose] def basisU (L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  if x ∈ Set.Icc 0 L then
    ((L ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x / L)
  else 0

theorem basisU_def (L : ℝ) (n : ℤ) (x : ℝ) :
    basisU L n x = if x ∈ Set.Icc 0 L then
      ((L ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x / L)
    else 0 := rfl

@[simp, grind =] theorem basisU_of_mem {L : ℝ} (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    basisU L n x =
      ((L ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x / L) :=
  ite_eq_left hx

@[simp, grind =] theorem basisU_of_notMem {L : ℝ} (n : ℤ) {x : ℝ} (hx : x ∉ Set.Icc 0 L) :
    basisU L n x = 0 := ite_eq_right hx

/-- For `L > 0` and `x ∈ [0, L]`, `basisU L n x = (Real.sqrt L)⁻¹ * exp(2π i n x / L)`. -/
theorem basisU_eq_sqrt_of_mem {L : ℝ} (hL : 0 < L) (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    basisU L n x = ((Real.sqrt L)⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x / L) := by
  rw [basisU_of_mem n hx, Real.rpow_neg hL.le, ← Real.sqrt_eq_rpow]; simp

/-- `basisU L n` is continuous on `[0, L]`. -/
theorem continuousOn_basisU (L : ℝ) (n : ℤ) : ContinuousOn (basisU L n) (Set.Icc 0 L) :=
  ContinuousOn.congr (f := fun x : ℝ ↦
      ((L ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x / L))
    (by fun_prop) (fun x hx ↦ basisU_of_mem n hx)

/-- `basisU L n` belongs to `L²([0, L])`. -/
theorem memLp_basisU (L : ℝ) (n : ℤ) : MemLp (basisU L n) 2 (volume.restrict (Set.Icc 0 L)) := by
  have hfin : Fact (volume (Set.Icc (0 : ℝ) L) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  refine MemLp.of_bound
    ((continuousOn_basisU L n).aestronglyMeasurable measurableSet_Icc) |L ^ (-(1 / 2 : ℝ))| ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [basisU_of_mem n hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show 2 * Real.pi * Complex.I * n * x / L =
      ((2 * Real.pi * n * x / L : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp]
  simp

/-- The element of `L²([0, L], ℂ)` represented by `basisU L n`. -/
@[expose] def basisULp (L : ℝ) (n : ℤ) : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) :=
  (memLp_basisU L n).toLp (basisU L n)

theorem basisULp_def (L : ℝ) (n : ℤ) : basisULp L n = (memLp_basisU L n).toLp (basisU L n) := rfl

/-- Almost-everywhere representative of `basisULp L n` on `[0, L]`. -/
theorem coeFn_basisULp (L : ℝ) (n : ℤ) :
    (basisULp L n : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 L)] basisU L n :=
  (memLp_basisU L n).coeFn_toLp

private theorem restrict_Icc_eq_Ioc (L : ℝ) :
    (volume.restrict (Set.Icc 0 L) : Measure ℝ) = volume.restrict (Set.Ioc 0 L) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private theorem measurePreserving_coe_addCircle (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving ((↑) : ℝ → AddCircle L) (volume.restrict (Set.Icc 0 L)) volume := by
  rw [restrict_Icc_eq_Ioc]; simpa using AddCircle.measurePreserving_mk L 0

private theorem haarAddCircle_ae_eq_volume {L : ℝ} [Fact (0 < L)]
    {f g : AddCircle L → ℂ} (h : f =ᵐ[AddCircle.haarAddCircle (T := L)] g) : f =ᵐ[volume] g := by
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := L)]; exact Measure.ae_smul_measure h _

private def addCircleToIntervalLpFun (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := L))) :
    Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) :=
  ((Real.sqrt L)⁻¹ : ℂ) • Lp.compMeasurePreservingₗᵢ ℂ ((↑) : ℝ → AddCircle L)
    (measurePreserving_coe_addCircle L) ((Lp.memLp u).of_haarAddCircle.toLp u)

private theorem coeFn_addCircleToIntervalLpFun (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := L))) :
    (addCircleToIntervalLpFun L u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 L)]
      fun x : ℝ ↦ ((Real.sqrt L)⁻¹ : ℂ) * u (x : AddCircle L) := by
  let uVol : Lp ℂ 2 (volume : Measure (AddCircle L)) := (Lp.memLp u).of_haarAddCircle.toLp u
  let fLp := Lp.compMeasurePreserving ((↑) : ℝ → AddCircle L)
    (measurePreserving_coe_addCircle L) uVol
  have h1 := Lp.coeFn_smul ((Real.sqrt L)⁻¹ : ℂ) fLp
  have h2 := Lp.coeFn_compMeasurePreserving uVol (measurePreserving_coe_addCircle L)
  have h3 := (measurePreserving_coe_addCircle L).quasiMeasurePreserving.ae_eq_comp
    ((Lp.memLp u).of_haarAddCircle.coeFn_toLp)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Pi.smul_apply, smul_eq_mul] at hx1
  have h1' : (addCircleToIntervalLpFun L u : ℝ → ℂ) x = ((Real.sqrt L)⁻¹ : ℂ) * fLp x := hx1
  have h2' : (fLp : ℝ → ℂ) x = (uVol : AddCircle L → ℂ) (x : AddCircle L) := hx2
  have h3' : (uVol : AddCircle L → ℂ) (x : AddCircle L) = u (x : AddCircle L) := hx3
  rw [h1', h2', h3']

private theorem memLp_Ioc_of_Icc {L : ℝ} (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioc 0 (0 + L))) := by
  rw [zero_add, ← restrict_Icc_eq_Ioc]; exact Lp.memLp f

private def intervalToAddCircleLpFun (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := L)) :=
  (Real.sqrt L : ℂ) • ((memLp_Ioc_of_Icc f).memLp_liftIoc.haarAddCircle.toLp _)

private theorem coeFn_intervalToAddCircleLpFun (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    (intervalToAddCircleLpFun L f : AddCircle L → ℂ) =ᵐ[AddCircle.haarAddCircle (T := L)]
      fun t : AddCircle L ↦ (Real.sqrt L : ℂ) * AddCircle.liftIoc L 0 (f : ℝ → ℂ) t := by
  have h1 := Lp.coeFn_smul (Real.sqrt L : ℂ)
    ((memLp_Ioc_of_Icc f).memLp_liftIoc.haarAddCircle.toLp _)
  have h2 := (memLp_Ioc_of_Icc f).memLp_liftIoc.haarAddCircle.coeFn_toLp
  filter_upwards [h1, h2] with t ht1 ht2
  simp only [Pi.smul_apply, smul_eq_mul] at ht1
  have ht1' : (intervalToAddCircleLpFun L f : AddCircle L → ℂ) t =
      (Real.sqrt L : ℂ) * ((memLp_Ioc_of_Icc f).memLp_liftIoc.haarAddCircle.toLp _ t) := ht1
  rw [ht1', ht2]

private def addCircleToIntervalLp (L : ℝ) [hL : Fact (0 < L)] :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := L)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) where
  toFun := addCircleToIntervalLpFun L
  invFun := intervalToAddCircleLpFun L
  map_add' u v := by
    unfold addCircleToIntervalLpFun
    have hadd : ((Lp.memLp (u + v)).of_haarAddCircle.toLp (u + v)) =
        ((Lp.memLp u).of_haarAddCircle.toLp u) + ((Lp.memLp v).of_haarAddCircle.toLp v) := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (haarAddCircle_ae_eq_volume (Lp.coeFn_add u v))
    rw [hadd, map_add, smul_add]
  map_smul' c u := by
    unfold addCircleToIntervalLpFun
    have hsmul : ((Lp.memLp (c • u)).of_haarAddCircle.toLp (c • u)) =
        c • ((Lp.memLp u).of_haarAddCircle.toLp u) := by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (haarAddCircle_ae_eq_volume (Lp.coeFn_smul c u))
    rw [hsmul, map_smul, smul_comm, RingHom.id_apply]
  left_inv u := by
    refine Lp.ext ?_
    have hmp_ioc := (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc L (a := (0 : ℝ)))
    have hqmp : QuasiMeasurePreserving (Subtype.val ∘ AddCircle.equivIoc L (0 : ℝ))
        AddCircle.haarAddCircle (volume.restrict (Set.Ioc 0 (0 + L))) := by
      have h := hmp_ioc.quasiMeasurePreserving
      rw [AddCircle.volume_eq_smul_haarAddCircle (T := L)] at h
      exact h.mono_left (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hL.out).ne')
    have hcoe_ioc : (addCircleToIntervalLpFun L u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioc 0 (0 + L))]
        fun x : ℝ ↦ ((Real.sqrt L)⁻¹ : ℂ) * u (x : AddCircle L) := by
      rw [zero_add, ← restrict_Icc_eq_Ioc]; exact coeFn_addCircleToIntervalLpFun L u
    filter_upwards [coeFn_intervalToAddCircleLpFun L (addCircleToIntervalLpFun L u),
      hqmp.ae_eq_comp hcoe_ioc] with t ht1 ht2
    rw [ht1]
    have ht2' : AddCircle.liftIoc L 0 (addCircleToIntervalLpFun L u : ℝ → ℂ) t =
        ((Real.sqrt L)⁻¹ : ℂ) * u ((AddCircle.equivIoc L 0 t : ℝ) : AddCircle L) := ht2
    rw [ht2', AddCircle.coe_equivIoc, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hL.out).ne', Complex.ofReal_one, one_mul]
  right_inv f := by
    refine Lp.ext ?_
    have h1 := coeFn_addCircleToIntervalLpFun L (intervalToAddCircleLpFun L f)
    have h2 := (measurePreserving_coe_addCircle L).quasiMeasurePreserving.ae_eq_comp
      (haarAddCircle_ae_eq_volume (coeFn_intervalToAddCircleLpFun L f))
    have hmem : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 L)), x ∈ Set.Ioc 0 (0 + L) := by
      rw [zero_add, restrict_Icc_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [h1, h2, hmem] with x hx1 hx2 hxm
    have hx2' : intervalToAddCircleLpFun L f (x : AddCircle L) =
        (Real.sqrt L : ℂ) * AddCircle.liftIoc L 0 (f : ℝ → ℂ) (x : AddCircle L) := hx2
    rw [hx1, hx2', AddCircle.liftIoc_coe_apply hxm, ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hL.out).ne', Complex.ofReal_one,
      one_mul]
  norm_map' u := by
    change ‖addCircleToIntervalLpFun L u‖ = ‖u‖
    unfold addCircleToIntervalLpFun
    rw [norm_smul, LinearIsometry.norm_map, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.memLp u).of_haarAddCircle.coeFn_toLp,
      AddCircle.volume_eq_smul_haarAddCircle (T := L),
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hL.out).ne',
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_pos hL.out, ← Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg L), norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hL.out).ne', one_mul]

/-- Isometric linear equivalence between `L²([0, L], dx)` and `L²(AddCircle L, haarAddCircle)`
for `L > 0`. -/
def intervalL2EquivAddCircle (L : ℝ) [Fact (0 < L)] :
    Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := L)) :=
  (addCircleToIntervalLp L).symm

/-- The inverse of `intervalL2EquivAddCircle L` sends `fourierLp 2 n` to `basisULp L n`. -/
theorem intervalL2EquivAddCircle_symm_fourierLp (L : ℝ) [hL : Fact (0 < L)] (n : ℤ) :
    (intervalL2EquivAddCircle L).symm (fourierLp 2 n) = basisULp L n := by
  change addCircleToIntervalLpFun L (fourierLp 2 n) = basisULp L n
  refine Lp.ext ?_
  have h3 := (measurePreserving_coe_addCircle L).quasiMeasurePreserving.ae_eq_comp
    (haarAddCircle_ae_eq_volume (coeFn_fourierLp 2 n))
  filter_upwards [coeFn_addCircleToIntervalLpFun L (fourierLp 2 n), h3,
    coeFn_basisULp L n, ae_restrict_mem measurableSet_Icc] with x hx1 hx3 hxb hxm
  have hx3' : (fourierLp 2 n : AddCircle L → ℂ) (x : AddCircle L) =
      fourier n (x : AddCircle L) := hx3
  rw [hx1, hx3', hxb, basisU_eq_sqrt_of_mem hL.out n hxm, fourier_coe_apply]

/-- Orthonormal Hilbert basis of `L²([0, L], ℂ)` given by `{U_n}_{n ∈ ℤ}` for `L > 0`. -/
def basisUHilbertBasis (L : ℝ) [Fact (0 < L)] :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :=
  HilbertBasis.ofRepr ((intervalL2EquivAddCircle L).trans (fourierBasis (T := L)).repr)

@[simp] theorem coe_basisUHilbertBasis (L : ℝ) [Fact (0 < L)] :
    ⇑(basisUHilbertBasis L) = basisULp L := by
  ext n : 1
  rw [← (basisUHilbertBasis L).repr_symm_single n]
  change ((intervalL2EquivAddCircle L).trans (fourierBasis (T := L)).repr).symm
    (lp.single 2 n 1) = basisULp L n
  rw [LinearIsometryEquiv.coe_symm_trans, Function.comp_apply,
    (fourierBasis (T := L)).repr_symm_single, coe_fourierBasis,
    intervalL2EquivAddCircle_symm_fourierLp]

/-- The family `{basisULp L n}_{n ∈ ℤ}` is orthonormal in `L²([0, L], ℂ)` for `L > 0`. -/
theorem orthonormal_basisULp {L : ℝ} (hL : 0 < L) : Orthonormal ℂ (basisULp L) := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [← coe_basisUHilbertBasis L]; exact (basisUHilbertBasis L).orthonormal

/-- The linear span of `{basisULp L n}_{n ∈ ℤ}` is dense in `L²([0, L], ℂ)` for `L > 0`. -/
theorem span_basisULp_closure_eq_top {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℂ (Set.range (basisULp L))).topologicalClosure = ⊤ := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [← coe_basisUHilbertBasis L]; exact (basisUHilbertBasis L).dense_span

end BasisU

/-! ### Involution, convolution, and quadratic form `Q` (Eq. (6), Eq. (7)) -/

section ConvolutionAndQuadraticForm

/-- Convolution involution `f^*(x) = star (f (-x))` on `ℝ → ℂ`. -/
@[expose] def convStar (f : ℝ → ℂ) (x : ℝ) : ℂ := star (f (-x))
theorem convStar_def (f : ℝ → ℂ) (x : ℝ) : convStar f x = star (f (-x)) := rfl
@[simp, grind =] theorem convStar_apply (f : ℝ → ℂ) (x : ℝ) : convStar f x = star (f (-x)) := rfl
@[simp] theorem convStar_convStar (f : ℝ → ℂ) : convStar (convStar f) = f := by ext x; simp

/-- Convolution `(f * g)(y) = ∫ x, f x * g (y - x)` on `ℝ → ℂ`. -/
@[expose] def realConv (f g : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x, f x * g (y - x)
theorem realConv_def (f g : ℝ → ℂ) (y : ℝ) : realConv f g y = ∫ x, f x * g (y - x) := rfl

/-- Convolution on `ℝ` is commutative. -/
theorem realConv_comm (f g : ℝ → ℂ) (y : ℝ) : realConv f g y = realConv g f y := by
  rw [realConv_def, realConv_def, ← integral_sub_left_eq_self (fun x ↦ f x * g (y - x)) volume y]
  exact integral_congr_ae (.of_forall fun u ↦ by simp [mul_comm])

/-- Conjugation-reflection symmetry `(f^* * g)(-y) = star ((g^* * f)(y))`. -/
theorem realConv_convStar_neg (f g : ℝ → ℂ) (y : ℝ) :
    realConv (convStar f) g (-y) = star (realConv (convStar g) f y) := by
  rw [realConv_def, realConv_def, Complex.star_def, ← integral_conj,
    ← integral_sub_left_eq_self (fun u ↦ convStar f u * g (-y - u)) volume (-y),
    ← integral_neg_eq_self (fun u ↦ (starRingEnd ℂ) (convStar g u * f (y - u))) volume]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [convStar_apply, ← Complex.star_def, star_mul', star_star, neg_neg, sub_neg_eq_add,
    show -y - (-y - v) = v by ring, show -(-y - v) = y + v by ring, mul_comm]

private theorem realConv_convStar_basisU_eq_intervalIntegral {L : ℝ} (hL : 0 < L)
    (m n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    realConv (convStar (basisU L m)) (basisU L n) y =
      ((L⁻¹ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * y / L) *
        ∫ u in y..L, Complex.exp (2 * Real.pi * Complex.I * (n - m) * u / L) := by
  rw [realConv_comm, realConv_def, ← intervalIntegral.integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc y L)]
  · rw [intervalIntegral.integral_of_le hy.2, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    have hum : u ∈ Set.Icc 0 L := ⟨hy.1.trans hu.1, hu.2⟩
    have huy : u - y ∈ Set.Icc 0 L := ⟨sub_nonneg.mpr hu.1, by linarith [hy.1, hu.2]⟩
    rw [convStar_apply, neg_sub, basisU_eq_sqrt_of_mem hL n hum, basisU_eq_sqrt_of_mem hL m huy]
    have hconj : star (((Real.sqrt L)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * m * ((u - y : ℝ) : ℂ) / L)) =
        ((Real.sqrt L)⁻¹ : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * m * ((u - y : ℝ) : ℂ) / L)) := by
      rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
        show 2 * Real.pi * Complex.I * m * ((u - y : ℝ) : ℂ) / L =
          ((2 * Real.pi * m * (u - y) / L : ℝ) : ℂ) * Complex.I by push_cast; ring,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2; push_cast; ring
    have hinv : ((Real.sqrt L)⁻¹ : ℂ) * ((Real.sqrt L)⁻¹ : ℂ) = ((L⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hL.le]
    rw [hconj]
    calc ((Real.sqrt L)⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * u / L) *
          (((Real.sqrt L)⁻¹ : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * m * ((u - y : ℝ) : ℂ) / L)))
        = (((Real.sqrt L)⁻¹ : ℂ) * ((Real.sqrt L)⁻¹ : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * n * u / L) *
              Complex.exp (-(2 * Real.pi * Complex.I * m * ((u - y : ℝ) : ℂ) / L))) := by ring
      _ = ((L⁻¹ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * y / L) *
            Complex.exp (2 * Real.pi * Complex.I * (n - m) * u / L) := by
          rw [hinv, ← Complex.exp_add]
          conv_rhs => rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
  · intro u hu
    by_cases huy : y ≤ u
    · simp [basisU_of_notMem n (fun hm ↦ hu ⟨huy, hm.2⟩)]
    · simp [convStar_apply, neg_sub, basisU_of_notMem m (fun hm ↦ huy (sub_nonneg.mp hm.1))]

/-- Off-diagonal convolution `(U_m^* * U_n)(y)` for `L > 0`, `m ≠ n`, and `y ∈ [0, L]`. -/
theorem realConv_convStar_basisU_ne {L : ℝ} (hL : 0 < L) {m n : ℤ} (hmn : m ≠ n) {y : ℝ}
    (hy : y ∈ Set.Icc 0 L) :
    realConv (convStar (basisU L m)) (basisU L n) y =
      (Complex.exp (2 * Real.pi * Complex.I * m * y / L) -
          Complex.exp (2 * Real.pi * Complex.I * n * y / L)) /
        (2 * Real.pi * Complex.I * (n - m)) := by
  rw [realConv_convStar_basisU_eq_intervalIntegral hL m n hy]
  let c : ℂ := 2 * Real.pi * Complex.I * (n - m) / L
  have hnm : ((n : ℂ) - m) ≠ 0 := sub_ne_zero.mpr (mod_cast hmn.symm)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hnm)
    (Complex.ofReal_ne_zero.mpr hL.ne')
  have hderiv : ∀ u ∈ Set.uIcc y L,
      HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * t))
        (Complex.exp (2 * Real.pi * Complex.I * (n - m) * u / L)) u := fun u _ ↦ by
    have hc1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul c
    convert ((Complex.hasDerivAt_exp (c * u)).comp u hc1).const_mul c⁻¹ using 1
    · ext t; simp
    · simp only [c]; field_simp [hc, hL.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) y L)]
  have hexpL : Complex.exp (c * L) = 1 := by
    rw [show c * L = ((n - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [c, Int.cast_sub]; field_simp [hL.ne']]
    exact Complex.exp_int_mul_two_pi_mul_I (n - m)
  have hexp_diff : Complex.exp (2 * Real.pi * Complex.I * m * y / L) *
      Complex.exp (2 * Real.pi * Complex.I * (n - m) * y / L) =
      Complex.exp (2 * Real.pi * Complex.I * n * y / L) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexpL, show c * y = 2 * Real.pi * Complex.I * (n - m) * y / L by simp only [c]; ring]
  calc ((L⁻¹ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * y / L) *
        (c⁻¹ * 1 - c⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (n - m) * y / L))
      = ((L⁻¹ : ℝ) : ℂ) * c⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * m * y / L) -
          Complex.exp (2 * Real.pi * Complex.I * m * y / L) *
            Complex.exp (2 * Real.pi * Complex.I * (n - m) * y / L)) := by ring
    _ = ((L⁻¹ : ℝ) : ℂ) * c⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * m * y / L) -
          Complex.exp (2 * Real.pi * Complex.I * n * y / L)) := by rw [hexp_diff]
    _ = _ := by simp only [c, Complex.ofReal_inv]; field_simp [hL.ne', hnm, Real.pi_ne_zero]

/-- Diagonal convolution `(U_n^* * U_n)(y) = (1 - y / L) exp(2π i n y / L)` for `L > 0` and
`y ∈ [0, L]`. -/
theorem realConv_convStar_basisU_self {L : ℝ} (hL : 0 < L) (n : ℤ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 L) :
    realConv (convStar (basisU L n)) (basisU L n) y =
      ((1 - y / L : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * y / L) := by
  rw [realConv_convStar_basisU_eq_intervalIntegral hL n n hy]
  simp only [sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero,
    intervalIntegral.integral_const, Complex.real_smul]
  push_cast; field_simp [hL.ne']

/-- Off-diagonal symmetrized convolution kernel `(U_m^* * U_n)(y) + (U_m^* * U_n)(-y)` for
`L > 0`, `m ≠ n`, and `y ∈ [0, L]`. -/
theorem symreal_basisU_ne {L : ℝ} (hL : 0 < L) {m n : ℤ} (hmn : m ≠ n) {y : ℝ}
    (hy : y ∈ Set.Icc 0 L) :
    realConv (convStar (basisU L m)) (basisU L n) y +
        realConv (convStar (basisU L m)) (basisU L n) (-y) =
      (((Real.sin (2 * Real.pi * m * y / L) - Real.sin (2 * Real.pi * n * y / L)) /
        (Real.pi * (n - m)) : ℝ) : ℂ) := by
  rw [realConv_convStar_neg, realConv_convStar_basisU_ne hL hmn hy,
    realConv_convStar_basisU_ne hL hmn.symm hy]
  have hsym : (Complex.exp (2 * Real.pi * Complex.I * n * y / L) -
        Complex.exp (2 * Real.pi * Complex.I * m * y / L)) /
      (2 * Real.pi * Complex.I * (m - n)) =
      (Complex.exp (2 * Real.pi * Complex.I * m * y / L) -
        Complex.exp (2 * Real.pi * Complex.I * n * y / L)) /
      (2 * Real.pi * Complex.I * (n - m)) := by
    have hnm : (2 * Real.pi * Complex.I * ((m : ℂ) - n)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (sub_ne_zero.mpr (mod_cast hmn))
    have hmn' : (2 * Real.pi * Complex.I * ((n : ℂ) - m)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (sub_ne_zero.mpr (mod_cast hmn.symm))
    rw [div_eq_div_iff hnm hmn']; ring
  rw [hsym, Complex.star_def, Complex.add_conj]
  have hdiv_im (z : ℂ) (r : ℝ) : (z / ((r : ℂ) * Complex.I)).re = z.im / r := by
    rw [← div_div, Complex.div_I]; simp [Complex.div_ofReal_re]
  have hexp_im (k : ℤ) :
      (Complex.exp (2 * Real.pi * Complex.I * k * y / L)).im =
        Real.sin (2 * Real.pi * k * y / L) := by
    rw [show 2 * Real.pi * Complex.I * k * y / L =
        ((2 * Real.pi * k * y / L : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
  rw [show 2 * Real.pi * Complex.I * ((n : ℂ) - m) =
      ((2 * Real.pi * ((n : ℝ) - m) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    hdiv_im, Complex.sub_im, hexp_im m, hexp_im n]
  congr 1; have hnm : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (mod_cast hmn.symm)
  field_simp [Real.pi_ne_zero, hnm]

/-- Diagonal symmetrized convolution kernel `(U_n^* * U_n)(y) + (U_n^* * U_n)(-y)` for `L > 0`
and `y ∈ [0, L]`. -/
theorem symreal_basisU_self {L : ℝ} (hL : 0 < L) (n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    realConv (convStar (basisU L n)) (basisU L n) y +
        realConv (convStar (basisU L n)) (basisU L n) (-y) =
      ((2 * (1 - y / L) * Real.cos (2 * Real.pi * n * y / L) : ℝ) : ℂ) := by
  rw [realConv_convStar_neg, realConv_convStar_basisU_self hL n hy,
    show 2 * Real.pi * Complex.I * n * y / L =
      ((2 * Real.pi * n * y / L : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, add_zero]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, mul_one, zero_add]
    ring

/-- Explicit real smooth kernel representing `(U_m^* * U_n)(y) + (U_m^* * U_n)(-y)` on `[0, L]`. -/
@[expose] def kernelMN (L : ℝ) (m n : ℤ) (y : ℝ) : ℝ :=
  if m = n then 2 * (1 - y / L) * Real.cos (2 * Real.pi * n * y / L)
  else (Real.sin (2 * Real.pi * m * y / L) - Real.sin (2 * Real.pi * n * y / L)) /
    (Real.pi * (n - m))

theorem kernelMN_def (L : ℝ) (m n : ℤ) (y : ℝ) :
    kernelMN L m n y = if m = n then 2 * (1 - y / L) * Real.cos (2 * Real.pi * n * y / L)
      else (Real.sin (2 * Real.pi * m * y / L) - Real.sin (2 * Real.pi * n * y / L)) /
        (Real.pi * (n - m)) := rfl

@[simp, grind =] theorem kernelMN_self (L : ℝ) (n : ℤ) (y : ℝ) :
    kernelMN L n n y = 2 * (1 - y / L) * Real.cos (2 * Real.pi * n * y / L) := ite_eq_left rfl

@[simp, grind =] theorem kernelMN_of_ne (L : ℝ) {m n : ℤ} (hmn : m ≠ n) (y : ℝ) :
    kernelMN L m n y = (Real.sin (2 * Real.pi * m * y / L) - Real.sin (2 * Real.pi * n * y / L)) /
      (Real.pi * (n - m)) := ite_eq_right hmn

/-- `kernelMN L m n` is symmetric in `m` and `n`. -/
theorem kernelMN_comm (L : ℝ) (m n : ℤ) (y : ℝ) : kernelMN L m n y = kernelMN L n m y := by
  by_cases hmn : m = n
  · subst hmn; rfl
  · rw [kernelMN_of_ne L hmn, kernelMN_of_ne L (Ne.symm hmn)]
    have h1 : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (mod_cast Ne.symm hmn)
    have h2 : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (mod_cast hmn)
    field_simp [Real.pi_ne_zero, h1, h2]; ring

/-- `kernelMN L m n` is smooth on `ℝ`. -/
theorem contDiff_kernelMN (L : ℝ) (m n : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (kernelMN L m n) := by
  by_cases hmn : m = n
  · subst hmn; rw [show kernelMN L m m = _ from funext (kernelMN_self L m)]; fun_prop
  · rw [show kernelMN L m n = _ from funext (kernelMN_of_ne L hmn)]; fun_prop

/-- On `[0, L]` with `L > 0`, `kernelMN L m n y` coincides with the symmetrized convolution
`(U_m^* * U_n)(y) + (U_m^* * U_n)(-y)`. -/
theorem kernelMN_eq_symreal {L : ℝ} (hL : 0 < L) (m n : ℤ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    (kernelMN L m n y : ℂ) =
      realConv (convStar (basisU L m)) (basisU L n) y +
        realConv (convStar (basisU L m)) (basisU L n) (-y) := by
  by_cases hmn : m = n
  · subst hmn; rw [kernelMN_self, symreal_basisU_self hL m hy]
  · rw [kernelMN_of_ne L hmn, symreal_basisU_ne hL hmn hy]

/-- Matrix entry `⟨U_m | U_n⟩_Q = pairInterval T L (kernelMN L m n)` of the quadratic form
associated to a real distribution `T` on `[0, L]`. -/
@[expose] def quadFormMatrix (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (m n : ℤ) : ℝ :=
  pairInterval T L (kernelMN L m n)

theorem quadFormMatrix_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (m n : ℤ) :
    quadFormMatrix T L m n = pairInterval T L (kernelMN L m n) := rfl

/-- The quadratic form matrix `quadFormMatrix T L` is symmetric. -/
theorem quadFormMatrix_symm (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (m n : ℤ) :
    quadFormMatrix T L m n = quadFormMatrix T L n m := by
  simp only [quadFormMatrix_def]; congr 1; exact funext (kernelMN_comm L m n)

/-- For `0 ≤ L`, the quadratic form matrix of the Dirac mass `δ_0` is `2 δ_{mn}`. -/
theorem quadFormMatrix_delta_zero {L : ℝ} (hL : 0 ≤ L) (m n : ℤ) :
    quadFormMatrix (Distribution.delta (0 : ℝ)) L m n = 2 * (if m = n then 1 else 0) := by
  rw [quadFormMatrix_def, pairInterval_delta_zero hL (contDiff_kernelMN L m n)]
  by_cases hmn : m = n <;> simp [hmn]

/-- The dense subspace of trigonometric polynomials in `L²([0, L], ℂ)` spanned by `basisULp L`. -/
@[expose] def trigSubmodule (L : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :=
  Submodule.span ℂ (Set.range (basisULp L))

/-- The algebraic basis `{U_n}_{n ∈ ℤ}` of `trigSubmodule L` for `L > 0`. -/
@[expose] def trigBasis {L : ℝ} (hL : 0 < L) : Module.Basis ℤ ℂ (trigSubmodule L) :=
  Module.Basis.span (orthonormal_basisULp hL).linearIndependent

private def quadFormTrigFun (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (f g : trigSubmodule L) : ℂ :=
  ((trigBasis hL).repr f).sum fun m a ↦
    ((trigBasis hL).repr g).sum fun n c ↦ star a * c * (quadFormMatrix T L m n : ℂ)

private theorem quadFormTrigFun_add_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (f g₁ g₂ : trigSubmodule L) :
    quadFormTrigFun T hL f (g₁ + g₂) = quadFormTrigFun T hL f g₁ + quadFormTrigFun T hL f g₂ := by
  simp only [quadFormTrigFun, map_add]
  have hinner (m : ℤ) (a : ℂ) :
      (((trigBasis hL).repr g₁ + (trigBasis hL).repr g₂).sum fun n c ↦
        star a * c * (quadFormMatrix T L m n : ℂ)) =
      (((trigBasis hL).repr g₁).sum fun n c ↦ star a * c * (quadFormMatrix T L m n : ℂ)) +
      (((trigBasis hL).repr g₂).sum fun n c ↦ star a * c * (quadFormMatrix T L m n : ℂ)) :=
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
  simp_rw [hinner]; exact Finsupp.sum_add

private theorem quadFormTrigFun_smul_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (f : trigSubmodule L) (r : ℂ) (g : trigSubmodule L) :
    quadFormTrigFun T hL f (r • g) = r * quadFormTrigFun T hL f g := by
  simp only [quadFormTrigFun, map_smul]
  have hinner (m : ℤ) (a : ℂ) :
      ((r • (trigBasis hL).repr g).sum fun n c ↦
        star a * c * (quadFormMatrix T L m n : ℂ)) =
      r * (((trigBasis hL).repr g).sum fun n c ↦ star a * c * (quadFormMatrix T L m n : ℂ)) := by
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul]; ring
  simp_rw [hinner, ← Finsupp.mul_sum]

private theorem quadFormTrigFun_add_left (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (f₁ f₂ g : trigSubmodule L) :
    quadFormTrigFun T hL (f₁ + f₂) g = quadFormTrigFun T hL f₁ g + quadFormTrigFun T hL f₂ g := by
  simp only [quadFormTrigFun, map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun m _ _ ↦ by
    rw [← Finsupp.sum_add]; exact Finset.sum_congr rfl fun n _ ↦ by simp only [star_add]; ring

private theorem quadFormTrigFun_smul_left (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (r : ℂ) (f g : trigSubmodule L) :
    quadFormTrigFun T hL (r • f) g = star r * quadFormTrigFun T hL f g := by
  simp only [quadFormTrigFun, map_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  have hrow (m : ℤ) (c : ℂ) :
      (((trigBasis hL).repr g).sum fun n c₁ ↦ star (r • c) * c₁ * (quadFormMatrix T L m n : ℂ)) =
      star r * (((trigBasis hL).repr g).sum fun n c₁ ↦
        star c * c₁ * (quadFormMatrix T L m n : ℂ)) := by
    rw [Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul, star_mul']; ring
  simp_rw [hrow, ← Finsupp.mul_sum]

/-- Sesquilinear quadratic form `⟨f | g⟩_Q` on trigonometric polynomials `trigSubmodule L`
associated to a distribution `T` on `[0, L]` (`L > 0`). -/
def quadFormTrig (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L) :
    trigSubmodule L →ₗ⋆[ℂ] trigSubmodule L →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (quadFormTrigFun T hL)
    (quadFormTrigFun_add_left T hL) (quadFormTrigFun_smul_left T hL)
    (quadFormTrigFun_add_right T hL) (fun c f g ↦ by
      simpa using quadFormTrigFun_smul_right T hL f c g)

@[simp] theorem quadFormTrig_basis (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L) (m n : ℤ) :
    quadFormTrig T hL (trigBasis hL m) (trigBasis hL n) = (quadFormMatrix T L m n : ℂ) := by
  change quadFormTrigFun T hL _ _ = _; simp [quadFormTrigFun]

/-- The sesquilinear form `quadFormTrig T hL` is Hermitian. -/
theorem quadFormTrig_hermitian (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (f g : trigSubmodule L) : quadFormTrig T hL g f = star (quadFormTrig T hL f g) := by
  change quadFormTrigFun T hL g f = star (quadFormTrigFun T hL f g)
  simp only [quadFormTrigFun, Finsupp.sum, star_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
    quadFormMatrix_symm]
  ring

private theorem coe_trigSubmodule_eq_sum {L : ℝ} (hL : 0 < L) (f : trigSubmodule L) :
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) =
      ∑ k ∈ ((trigBasis hL).repr f).support, (trigBasis hL).repr f k • basisULp L k := by
  have hlin := congrArg (Subtype.val : trigSubmodule L → Lp ℂ 2 _)
    ((trigBasis hL).linearCombination_repr f)
  have hsp (k : ℤ) : ((trigBasis hL k : trigSubmodule L) : Lp ℂ 2 _) = basisULp L k := by
    change ((Module.Basis.span (orthonormal_basisULp hL).linearIndependent k :
      trigSubmodule L) : Lp ℂ 2 _) = basisULp L k
    rw [Module.Basis.span_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hlin
  simp_rw [SetLike.val_smul, hsp] at hlin
  exact hlin.symm

private theorem repr_trigBasis_eq_inner {L : ℝ} (hL : 0 < L) (f : trigSubmodule L) (m : ℤ) :
    (trigBasis hL).repr f m =
      ⟪basisULp L m, (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))⟫_ℂ := by
  conv_rhs => rw [coe_trigSubmodule_eq_sum hL f]
  rw [inner_sum]; simp_rw [inner_smul_right]
  have hite : ∀ k ∈ ((trigBasis hL).repr f).support,
      (trigBasis hL).repr f k * ⟪basisULp L m, basisULp L k⟫_ℂ =
        if k = m then (trigBasis hL).repr f m else 0 := fun k _ ↦ by
    by_cases hkm : k = m
    · subst hkm
      have horth := orthonormal_iff_ite.mp (orthonormal_basisULp hL) k k
      rw [ite_eq_left rfl] at horth
      rw [horth, mul_one, ite_eq_left rfl]
    · have horth := orthonormal_iff_ite.mp (orthonormal_basisULp hL) m k
      rw [ite_eq_right (Ne.symm hkm)] at horth
      rw [horth, mul_zero, ite_eq_right hkm]
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact Finsupp.notMem_support_iff.mp hm

/-- For `L > 0`, the quadratic form of the Dirac mass `δ_0` on trigonometric polynomials equals
twice the `L²([0, L])` inner product. -/
theorem quadFormTrig_delta_zero {L : ℝ} (hL : 0 < L) (f g : trigSubmodule L) :
    quadFormTrig (Distribution.delta (0 : ℝ)) hL f g =
      2 * ⟪(f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))),
        (g : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))⟫_ℂ := by
  change quadFormTrigFun (Distribution.delta (0 : ℝ)) hL f g = _
  simp only [quadFormTrigFun, quadFormMatrix_delta_zero hL.le]
  have hterm : ∀ m ∈ ((trigBasis hL).repr f).support,
      (((trigBasis hL).repr g).sum fun n c ↦
        star ((trigBasis hL).repr f m) * c * ((2 * (if m = n then (1 : ℝ) else 0) : ℝ) : ℂ)) =
      2 * (star ((trigBasis hL).repr f m) * (trigBasis hL).repr g m) := fun m _ ↦ by
    rw [Finsupp.sum]
    have hin (n : ℤ) :
        star ((trigBasis hL).repr f m) * (trigBasis hL).repr g n *
            ((2 * (if m = n then (1 : ℝ) else 0) : ℝ) : ℂ) =
          if n = m then 2 * (star ((trigBasis hL).repr f m) * (trigBasis hL).repr g m) else 0 := by
      by_cases hnm : n = m
      · subst hnm; simp; ring
      · simp [hnm, Ne.symm hnm]
    rw [Finset.sum_congr rfl fun n _ ↦ hin n, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · simp [Finsupp.notMem_support_iff.mp hm]
  rw [Finsupp.sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  conv_rhs => rw [coe_trigSubmodule_eq_sum hL f]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [inner_smul_left, ← repr_trigBasis_eq_inner hL g m]; rfl

end ConvolutionAndQuadraticForm

end Papers.arxiv_2511_23257
