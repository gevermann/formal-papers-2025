module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20918.FourierModes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosine Nemytskii Map, Mean-Cosine Functional, and Classical Periodic Representatives

Real-analytic cosine Nemytskii composition `cosH3Odd : H3Odd → L2Even`, the mean-cosine
functional `meanCos : H3Odd → ℝ` governing the curve-length formula
$L = 4\pi^2 / \int_0^{2\pi} \cos(\theta(\sigma))\,d\sigma$, continuous classical evaluation maps
`evalReal`, `evalRealDeriv`, and `evalRealDeriv2` lifting $H^3_{\mathrm{odd}}$ loops to $2\pi$-
periodic $C^2(\mathbb{R}, \mathbb{R})$ functions, and an explicit vanishing witness for `meanCos`
along the first Fourier sine mode, supporting Sultan Aitzhan, Benjamin F. Akers, and David M.
Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`).

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Cosine Nemytskii map and mean cosine**:
  - `cosH3Odd`, `coe_cosH3Odd`, `contDiff_cosH3Odd`, `cosH3Odd_zero`,
    `hasFDerivAt_cosH3Odd_zero`, `meanCos`, `meanCos_def`, `contDiff_meanCos`, `meanCos_zero`,
    `hasFDerivAt_meanCos_zero`.
- **Classical $C^2$ periodic representatives on $\mathbb{R}$**:
  - `evalReal`, `evalRealDeriv`, `evalRealDeriv2`, `periodic_evalReal`, `periodic_evalRealDeriv`,
    `periodic_evalRealDeriv2`, `evalReal_neg`, `evalReal_zero`, `evalRealDeriv_neg`,
    `evalRealDeriv2_neg`, `hasDerivAt_evalReal`, `hasDerivAt_evalRealDeriv`, `contDiff_evalReal`,
    `evalReal_sinMode`.
- **Integral representation and denominator-vanishing witness**:
  - `meanCos_eq_integral`, `exists_sinMode_meanCos_eq_zero`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 2 (`\label{formulationSection}`): `\eqref{lengthFormula}`
    (`meanCos`, `meanCos_eq_integral`, `exists_sinMode_meanCos_eq_zero`).
  - Section 3 (`\label{existenceSection}`, `\label{firstExistenceTheorem}`,
    `\label{secondExistenceTheorem}`): smoothness and Fréchet derivatives at `0` of
    `θ ↦ cos(θ)` and `θ ↦ s_σ⁻¹` on $H^3_{\mathrm{odd}}$ (`contDiff_cosH3Odd`,
    `hasFDerivAt_cosH3Odd_zero`, `contDiff_meanCos`, `hasFDerivAt_meanCos_zero`), and classical
    $C^2$ regularity of reconstructed profiles (`contDiff_evalReal`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory TauCeti Topology
open scoped Real

namespace Papers.arxiv_2507_20918

local instance instFactHalfLtThree : Fact ((1 / 2 : ℝ) < 3) := ⟨by norm_num⟩

/-! ### 1. Cosine Nemytskii Map and `meanCos` -/

private lemma nemytskii_cos_mem_l2Even (θ : H3Odd) :
    CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num)
      (CircleSobolev.nemytskii Complex.cos θ.1) ∈ L2Even :=
  ⟨(θ.2.1.nemytskii_cos).inclusion _, (θ.2.2.nemytskii_cos).inclusion _⟩

/-- The cosine Nemytskii map `θ ↦ cos ∘ θ` as a real-analytic map `H^3_odd → L^2_even`. -/
def cosH3Odd (θ : H3Odd) : L2Even :=
  ⟨CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num)
    (CircleSobolev.nemytskii Complex.cos θ.1),
    nemytskii_cos_mem_l2Even θ⟩

/-- Coercion of `cosH3Odd θ` to `CircleSobolev 0 ℂ`. -/
@[simp]
theorem coe_cosH3Odd (θ : H3Odd) :
    (cosH3Odd θ : CircleSobolev 0 ℂ) =
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num)
        (CircleSobolev.nemytskii Complex.cos θ.1) := (rfl)

private lemma cosH3Odd_eq_projRealEven :
    cosH3Odd =
      (AddCircle.projRealEvenSobolev 0).comp
        ((CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num)).restrictScalars ℝ) ∘
        (CircleSobolev.nemytskii (s := 3) Complex.cos) ∘ H3Odd.subtypeL := by
  funext θ
  exact (AddCircle.projRealEvenSobolev_coe_self (cosH3Odd θ)).symm

/-- `cosH3Odd` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_cosH3Odd : ContDiff ℝ ⊤ cosH3Odd := by
  rw [cosH3Odd_eq_projRealEven]
  have hnem_an : AnalyticOnNhd ℂ (CircleSobolev.nemytskii (s := 3) Complex.cos) Set.univ :=
    fun u _ ↦ CircleSobolev.analyticAt_nemytskii Complex.differentiable_cos u
  exact (ContinuousLinearMap.contDiff _).comp
    ((hnem_an.contDiff.restrict_scalars ℝ).comp (ContinuousLinearMap.contDiff _))

/-- At `θ = 0`, `cosH3Odd 0 = constL2Even 1`. -/
@[simp]
theorem cosH3Odd_zero : cosH3Odd 0 = constL2Even 1 := by
  apply Subtype.ext
  apply CircleSobolev.ext
  ext n
  rw [coe_cosH3Odd, Submodule.coe_zero, CircleSobolev.nemytskii_zero Complex.cos]
  simp [coe_constL2Even]

/-- The Fréchet derivative of `cosH3Odd` at `0` vanishes (`cos'(0) = -sin(0) = 0`). -/
theorem hasFDerivAt_cosH3Odd_zero : HasFDerivAt cosH3Odd (0 : H3Odd →L[ℝ] L2Even) 0 := by
  have hnem := CircleSobolev.hasFDerivAt_nemytskii_zero (s := (3 : ℝ))
    isOpen_univ Complex.differentiable_cos.differentiableOn (Set.mem_univ (0 : ℂ))
  rw [Complex.deriv_cos, Complex.sin_zero, neg_zero, zero_smul] at hnem
  have hcomp := (((AddCircle.projRealEvenSobolev 0).comp
      ((CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num)).restrictScalars ℝ)).hasFDerivAt.comp
      0 ((hnem.restrictScalars ℝ).comp (0 : H3Odd) H3Odd.subtypeL.hasFDerivAt))
  rw [← cosH3Odd_eq_projRealEven] at hcomp
  simpa using hcomp

/-- Mean cosine functional `θ ↦ (2π)⁻¹ ∫₀^{2π} cos(θ(σ)) dσ`, expressed as the zeroth Fourier
cosine coefficient of `cosH3Odd θ`. -/
@[expose] def meanCos (θ : H3Odd) : ℝ :=
  cosCoeffEven 0 (cosH3Odd θ)

/-- Definitional unfolding of `meanCos`. -/
theorem meanCos_def (θ : H3Odd) : meanCos θ = cosCoeffEven 0 (cosH3Odd θ) := rfl

/-- `meanCos` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_meanCos : ContDiff ℝ ⊤ meanCos :=
  (cosCoeffEven 0).contDiff.comp contDiff_cosH3Odd

/-- At `θ = 0`, `meanCos 0 = 1`. -/
@[simp]
theorem meanCos_zero : meanCos 0 = 1 := by
  simp [meanCos_def, cosH3Odd_zero]

/-- The Fréchet derivative of `meanCos` at `0` vanishes. -/
theorem hasFDerivAt_meanCos_zero : HasFDerivAt meanCos (0 : H3Odd →L[ℝ] ℝ) 0 :=
  ((cosCoeffEven 0).hasFDerivAt.comp 0 hasFDerivAt_cosH3Odd_zero).congr_fderiv
    (ContinuousLinearMap.comp_zero _)

/-! ### 2. Continuous Periodic Representatives on `ℝ` -/

private def toRealContinuousMap {s : ℝ} (hs : 1 / 2 < s) :
    CircleSobolev s ℂ →L[ℝ] C(ℝ, ℝ) :=
  (ContinuousMap.compCLM (R := ℝ) ℝ
    (⟨((↑) : ℝ → AddCircle (2 * Real.pi)), AddCircle.continuous_mk' (2 * Real.pi)⟩ :
      C(ℝ, AddCircle (2 * Real.pi)))).comp
    ((ContinuousLinearMap.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) Complex.reCLM).comp
      ((CircleSobolev.toContinuousMap (2 * Real.pi) hs).restrictScalars ℝ))

@[simp]
private lemma toRealContinuousMap_apply {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ)
    (σ : ℝ) :
    toRealContinuousMap hs a σ =
      (CircleSobolev.toContinuousMap (2 * Real.pi) hs a (σ : AddCircle (2 * Real.pi))).re := (rfl)

/-- Continuous evaluation map `H^3_odd →L[ℝ] C(ℝ, ℝ)` lifting a loop to `ℝ`. -/
def evalReal : H3Odd →L[ℝ] C(ℝ, ℝ) :=
  (toRealContinuousMap (show (1 / 2 : ℝ) < 3 by norm_num)).comp H3Odd.subtypeL

/-- Pointwise evaluation formula for `evalReal θ σ`. -/
@[grind =]
theorem evalReal_apply (θ : H3Odd) (σ : ℝ) :
    evalReal θ σ =
      (CircleSobolev.toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 3 by norm_num) θ.1
        (σ : AddCircle (2 * Real.pi))).re := (rfl)

/-- Continuous first-derivative evaluation map `H^3_odd →L[ℝ] C(ℝ, ℝ)` (via `H^2_even`). -/
def evalRealDeriv : H3Odd →L[ℝ] C(ℝ, ℝ) :=
  (toRealContinuousMap (show (1 / 2 : ℝ) < 2 by norm_num)).comp
    (H2Even.subtypeL.comp derivH3Odd)

/-- Pointwise evaluation formula for `evalRealDeriv θ σ`. -/
@[simp, grind =]
theorem evalRealDeriv_apply (θ : H3Odd) (σ : ℝ) :
    evalRealDeriv θ σ =
      (CircleSobolev.toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num)
        (derivH3Odd θ).1 (σ : AddCircle (2 * Real.pi))).re := (rfl)

/-- Continuous second-derivative evaluation map `H^3_odd →L[ℝ] C(ℝ, ℝ)` (via `H^1`). -/
def evalRealDeriv2 : H3Odd →L[ℝ] C(ℝ, ℝ) :=
  (toRealContinuousMap (show (1 / 2 : ℝ) < 1 by norm_num)).comp
    (((CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)).restrictScalars
      ℝ).comp (H2Even.subtypeL.comp derivH3Odd))

/-- Pointwise evaluation formula for `evalRealDeriv2 θ σ`. -/
@[simp, grind =]
theorem evalRealDeriv2_apply (θ : H3Odd) (σ : ℝ) :
    evalRealDeriv2 θ σ =
      (CircleSobolev.toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 1 by norm_num)
        (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
          (derivH3Odd θ).1) (σ : AddCircle (2 * Real.pi))).re := (rfl)

/-- `evalReal θ` is `2π`-periodic on `ℝ`. -/
theorem periodic_evalReal (θ : H3Odd) : Function.Periodic (evalReal θ) (2 * Real.pi) :=
  fun _ ↦ by simp [evalReal_apply]

/-- `evalRealDeriv θ` is `2π`-periodic on `ℝ`. -/
theorem periodic_evalRealDeriv (θ : H3Odd) :
    Function.Periodic (evalRealDeriv θ) (2 * Real.pi) := fun _ ↦ by simp

/-- `evalRealDeriv2 θ` is `2π`-periodic on `ℝ`. -/
theorem periodic_evalRealDeriv2 (θ : H3Odd) :
    Function.Periodic (evalRealDeriv2 θ) (2 * Real.pi) := fun _ ↦ by simp

/-- `evalReal θ` is an odd function on `ℝ`. -/
theorem evalReal_neg (θ : H3Odd) (σ : ℝ) : evalReal θ (-σ) = -evalReal θ σ := by
  have hodd := (CircleSobolev.isOdd_iff_forall_toContinuousMap_neg (2 * Real.pi)
    (show (1 / 2 : ℝ) < 3 by norm_num) θ.1).1 θ.2.2 (σ : AddCircle (2 * Real.pi))
  rw [evalReal_apply, evalReal_apply, AddCircle.coe_neg, hodd, Complex.neg_re]

/-- Every odd periodic profile `evalReal θ` vanishes at `σ = 0`. -/
@[simp]
theorem evalReal_zero (θ : H3Odd) : evalReal θ 0 = 0 := by
  have h := evalReal_neg θ 0
  rw [neg_zero] at h
  linarith

/-- `evalRealDeriv θ` is an even function on `ℝ`. -/
theorem evalRealDeriv_neg (θ : H3Odd) (σ : ℝ) :
    evalRealDeriv θ (-σ) = evalRealDeriv θ σ := by
  have heven := (CircleSobolev.isEven_iff_forall_toContinuousMap_neg (2 * Real.pi)
    (show (1 / 2 : ℝ) < 2 by norm_num) (derivH3Odd θ).1).1 (derivH3Odd θ).2.2
    (σ : AddCircle (2 * Real.pi))
  rw [evalRealDeriv_apply, evalRealDeriv_apply, AddCircle.coe_neg, heven]

/-- `evalRealDeriv2 θ` is an odd function on `ℝ`. -/
theorem evalRealDeriv2_neg (θ : H3Odd) (σ : ℝ) :
    evalRealDeriv2 θ (-σ) = -evalRealDeriv2 θ σ := by
  have hodd_d2 : (CircleSobolev.derivative (2 * Real.pi)
      (show (1 : ℝ) + 1 ≤ 2 by norm_num) (derivH3Odd θ).1).IsOdd :=
    (derivH3Odd θ).2.2.derivative (2 * Real.pi) _
  have hodd := (CircleSobolev.isOdd_iff_forall_toContinuousMap_neg (2 * Real.pi)
    (show (1 / 2 : ℝ) < 1 by norm_num) _).1 hodd_d2 (σ : AddCircle (2 * Real.pi))
  rw [evalRealDeriv2_apply, evalRealDeriv2_apply, AddCircle.coe_neg, hodd, Complex.neg_re]

/-- The classical derivative of `evalReal θ` is `evalRealDeriv θ`. -/
theorem hasDerivAt_evalReal (θ : H3Odd) (σ : ℝ) :
    HasDerivAt (evalReal θ) (evalRealDeriv θ σ) σ := by
  have h := CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi)
    (show (1 / 2 : ℝ) < 2 by norm_num) (show (2 : ℝ) + 1 ≤ 3 by norm_num) θ.1 σ
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ h using 1
  · ext y; simp [evalReal_apply]
  · simp [evalRealDeriv_apply, coe_derivH3Odd]

/-- The classical derivative of `evalRealDeriv θ` is `evalRealDeriv2 θ`. -/
theorem hasDerivAt_evalRealDeriv (θ : H3Odd) (σ : ℝ) :
    HasDerivAt (evalRealDeriv θ) (evalRealDeriv2 θ σ) σ := by
  have h := CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi)
    (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) + 1 ≤ 2 by norm_num) (derivH3Odd θ).1 σ
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ h using 1
  · ext y; simp [evalRealDeriv_apply]
  · simp [evalRealDeriv2_apply]

/-- `evalReal θ` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_evalReal (θ : H3Odd) : ContDiff ℝ 2 (evalReal θ) := by
  have hd1 : Differentiable ℝ (evalReal θ) := fun σ ↦ (hasDerivAt_evalReal θ σ).differentiableAt
  have hderiv1 : deriv (evalReal θ) = evalRealDeriv θ :=
    funext fun σ ↦ (hasDerivAt_evalReal θ σ).deriv
  have hd2 : Differentiable ℝ (evalRealDeriv θ) :=
    fun σ ↦ (hasDerivAt_evalRealDeriv θ σ).differentiableAt
  have hderiv2 : deriv (evalRealDeriv θ) = evalRealDeriv2 θ :=
    funext fun σ ↦ (hasDerivAt_evalRealDeriv θ σ).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd1, by simp, ?_⟩
  rw [hderiv1, contDiff_one_iff_deriv]
  exact ⟨hd2, by rw [hderiv2]; exact (evalRealDeriv2 θ).continuous⟩

/-- Evaluating the `k`-th sine mode on `ℝ` gives `σ ↦ sin(k σ)`. -/
@[simp]
theorem evalReal_sinMode (k : ℕ) (σ : ℝ) :
    evalReal (sinMode k) σ = Real.sin ((k : ℝ) * σ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hf1 : fourier (T := 2 * Real.pi) (k : ℤ) (σ : AddCircle (2 * Real.pi)) =
        Complex.exp (((k : ℝ) * σ : ℝ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp
    have hf2 : fourier (T := 2 * Real.pi) (-(k : ℤ)) (σ : AddCircle (2 * Real.pi)) =
        Complex.exp (-((k : ℝ) * σ : ℝ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp
    have hsin : Complex.exp (((k : ℝ) * σ : ℝ) * Complex.I) * (-Complex.I / 2) +
        Complex.exp (-((k : ℝ) * σ : ℝ) * Complex.I) * (Complex.I / 2) =
        ((Real.sin ((k : ℝ) * σ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]; push_cast; ring
    rw [evalReal_apply, coe_sinMode_of_pos hk, map_add, ContinuousMap.add_apply,
      CircleSobolev.toContinuousMap_single, CircleSobolev.toContinuousMap_single,
      ContinuousMap.smul_apply', ContinuousMap.smul_apply',
      ContinuousMap.const_apply, ContinuousMap.const_apply,
      smul_eq_mul, smul_eq_mul, hf1, hf2, hsin, Complex.ofReal_re]

/-! ### 3. Integral Formula for `meanCos` and Vanishing-Denominator Witness -/

/-- Integral representation of `meanCos`:
`meanCos θ = (2π)⁻¹ ∫₀^{2π} cos(evalReal θ σ) dσ`. -/
theorem meanCos_eq_integral (θ : H3Odd) :
    meanCos θ = (2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ σ) := by
  have hreal_pt : ∀ σ : ℝ,
      CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtThree.out θ.1
          (σ : AddCircle (2 * Real.pi)) = ((evalReal θ σ : ℝ) : ℂ) := fun σ ↦
    Complex.ext rfl ((CircleSobolev.isReal_iff_forall_toContinuousMap_im_eq_zero (2 * Real.pi)
      instFactHalfLtThree.out θ.1).1 θ.2.1 (σ : AddCircle (2 * Real.pi)))
  have hnem_pt : ∀ σ : ℝ,
      CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtThree.out
          (CircleSobolev.nemytskii Complex.cos θ.1) (σ : AddCircle (2 * Real.pi)) =
        ((Real.cos (evalReal θ σ) : ℝ) : ℂ) := fun σ ↦ by
    rw [CircleSobolev.toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
      Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _),
      hreal_pt σ, ← Complex.ofReal_cos]
  have hcoeff : (cosH3Odd θ).1.coeff 0 =
      fourierCoeff (CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtThree.out
        (CircleSobolev.nemytskii Complex.cos θ.1)) 0 := by
    rw [coe_cosH3Odd, CircleSobolev.coeff_inclusion,
      CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) instFactHalfLtThree.out]
  rw [meanCos_def, cosCoeffEven_zero_apply, hcoeff, fourierCoeff_eq_intervalIntegral _ 0 0,
    zero_add]
  simp only [neg_zero, fourier_zero, one_smul, Complex.real_smul, one_div]
  have hint_congr :
      ∫ σ in (0 : ℝ)..(2 * Real.pi),
        CircleSobolev.toContinuousMap (2 * Real.pi) instFactHalfLtThree.out
          (CircleSobolev.nemytskii Complex.cos θ.1) (σ : AddCircle (2 * Real.pi)) =
      ((∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ σ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun σ _ ↦ hnem_pt σ
  rw [hint_congr, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integral_cos_pi_sin_two_pi :
    ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.pi * Real.sin σ) =
      4 * ∫ σ in (0 : ℝ)..(Real.pi / 2), Real.cos (Real.pi * Real.sin σ) := by
  have hint_full : Continuous fun σ : ℝ ↦ Real.cos (Real.pi * Real.sin σ) := by fun_prop
  have hsplit1 :
      (∫ σ in (0 : ℝ)..Real.pi, Real.cos (Real.pi * Real.sin σ)) +
        (∫ σ in Real.pi..(2 * Real.pi), Real.cos (Real.pi * Real.sin σ)) =
      ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.pi * Real.sin σ) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_full.intervalIntegrable 0 Real.pi)
      (hint_full.intervalIntegrable Real.pi (2 * Real.pi))
  have hshift : ∫ σ in Real.pi..(2 * Real.pi), Real.cos (Real.pi * Real.sin σ) =
      ∫ σ in (0 : ℝ)..Real.pi, Real.cos (Real.pi * Real.sin σ) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun σ : ℝ ↦ Real.cos (Real.pi * Real.sin σ)) Real.pi (a := 0) (b := Real.pi)
    simp only [zero_add, Real.sin_add_pi, mul_neg, Real.cos_neg] at h
    rw [two_mul]
    exact h.symm
  have hsplit2 :
      (∫ σ in (0 : ℝ)..(Real.pi / 2), Real.cos (Real.pi * Real.sin σ)) +
        (∫ σ in (Real.pi / 2)..Real.pi, Real.cos (Real.pi * Real.sin σ)) =
      ∫ σ in (0 : ℝ)..Real.pi, Real.cos (Real.pi * Real.sin σ) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_full.intervalIntegrable 0 (Real.pi / 2))
      (hint_full.intervalIntegrable (Real.pi / 2) Real.pi)
  have href : ∫ σ in (Real.pi / 2)..Real.pi, Real.cos (Real.pi * Real.sin σ) =
      ∫ σ in (0 : ℝ)..(Real.pi / 2), Real.cos (Real.pi * Real.sin σ) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun σ : ℝ ↦ Real.cos (Real.pi * Real.sin σ)) Real.pi (a := 0) (b := Real.pi / 2)
    simp only [sub_zero, Real.sin_pi_sub] at h
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    exact h.symm
  linarith

private lemma meanCos_pi_sinMode_one_lt_zero :
    meanCos (Real.pi • sinMode 1) < 0 := by
  have hmean : meanCos (Real.pi • sinMode 1) =
      (2 * Real.pi)⁻¹ * ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.pi * Real.sin σ) := by
    rw [meanCos_eq_integral]
    congr 1
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, evalReal_sinMode,
      Nat.cast_one, one_mul]
  rw [hmean, integral_cos_pi_sin_two_pi]
  have hcont : Continuous fun σ : ℝ ↦ Real.cos (Real.pi * Real.sin σ) := by fun_prop
  have h01 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have h12 : Real.pi / 6 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have h23 : Real.pi / 4 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have h34 : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have i1 : ∫ σ in (0 : ℝ)..(Real.pi / 6), Real.cos (Real.pi * Real.sin σ) ≤ Real.pi / 6 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) h01
      (hcont.intervalIntegrable 0 (Real.pi / 6))
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 (Real.pi / 6))
      fun σ _ ↦ Real.cos_le_one _
    simpa using h
  have i2 : ∫ σ in (Real.pi / 6)..(Real.pi / 4), Real.cos (Real.pi * Real.sin σ) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) h12
      (hcont.intervalIntegrable (Real.pi / 6) (Real.pi / 4))
      ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).intervalIntegrable
        (Real.pi / 6) (Real.pi / 4))
      fun σ hσ ↦ by
        have hsin1 : 1 / 2 ≤ Real.sin σ := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (hσ.2.trans (h23.trans h34)) hσ.1
        have hsin2 : Real.sin σ ≤ 1 := Real.sin_le_one σ
        rw [← Real.cos_pi_div_two]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    simpa using h
  have i3 : ∫ σ in (Real.pi / 4)..(Real.pi / 3), Real.cos (Real.pi * Real.sin σ) ≤
      -(Real.pi / 24) := by
    have hsqrt2 : (2 / 3 : ℝ) ≤ Real.sqrt 2 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h := intervalIntegral.integral_mono_on (μ := volume) h23
      (hcont.intervalIntegrable (Real.pi / 4) (Real.pi / 3))
      ((continuous_const : Continuous fun _ : ℝ ↦ -(1 / 2 : ℝ)).intervalIntegrable
        (Real.pi / 4) (Real.pi / 3))
      fun σ hσ ↦ by
        have hsin1 : Real.sqrt 2 / 2 ≤ Real.sin σ := by
          rw [← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (hσ.2.trans h34) hσ.1
        have hsin2 : Real.sin σ ≤ 1 := Real.sin_le_one σ
        have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_three]
        rw [← hcos]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hsqrt2])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have i4 : ∫ σ in (Real.pi / 3)..(Real.pi / 2), Real.cos (Real.pi * Real.sin σ) ≤
      -(Real.sqrt 3 * Real.pi / 12) := by
    have hsqrt3 : (5 / 6 : ℝ) ≤ Real.sqrt 3 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have h := intervalIntegral.integral_mono_on (μ := volume) h34
      (hcont.intervalIntegrable (Real.pi / 3) (Real.pi / 2))
      ((continuous_const : Continuous fun _ : ℝ ↦ -(Real.sqrt 3 / 2)).intervalIntegrable
        (Real.pi / 3) (Real.pi / 2))
      fun σ hσ ↦ by
        have hsin1 : Real.sqrt 3 / 2 ≤ Real.sin σ := by
          rw [← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) hσ.2 hσ.1
        have hsin2 : Real.sin σ ≤ 1 := Real.sin_le_one σ
        have hcos : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
          rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_six]
        rw [← hcos]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hsqrt3])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have s1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (Real.pi / 6))
    (hcont.intervalIntegrable (Real.pi / 6) (Real.pi / 4))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (Real.pi / 4))
    (hcont.intervalIntegrable (Real.pi / 4) (Real.pi / 3))
  have s3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (Real.pi / 3))
    (hcont.intervalIntegrable (Real.pi / 3) (Real.pi / 2))
  have hsqrt3_gt : 3 < 2 * Real.sqrt 3 := by
    have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h_neg_piece :
      ∫ σ in (0 : ℝ)..(Real.pi / 2), Real.cos (Real.pi * Real.sin σ) < 0 := by
    have hlt : (3 - 2 * Real.sqrt 3) * Real.pi / 24 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hsqrt3_gt) Real.pi_pos)
        (by norm_num)
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by norm_num) h_neg_piece)

/-- There exists an amplitude `c ∈ (0, π)` for which `meanCos (c • sinMode 1) = 0`. -/
theorem exists_sinMode_meanCos_eq_zero :
    ∃ c ∈ Set.Ioo (0 : ℝ) Real.pi, meanCos (c • sinMode 1) = 0 := by
  let f : ℝ → ℝ := fun c ↦ meanCos (c • sinMode 1)
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) :=
    ((contDiff_meanCos.continuous).comp (continuous_id.smul continuous_const)).continuousOn
  have hf0 : f 0 = 1 := by simp [f]
  have hfpi : f Real.pi < 0 := meanCos_pi_sinMode_one_lt_zero
  have h0_mem : (0 : ℝ) ∈ f '' Set.Icc 0 Real.pi := by
    apply intermediate_value_Icc' Real.pi_pos.le hf_cont
    exact ⟨hfpi.le, by simp [hf0]⟩
  obtain ⟨c, hcIcc, hfc⟩ := h0_mem
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    linarith
  have hc_nepi : c ≠ Real.pi := by
    rintro rfl
    linarith
  exact ⟨c, ⟨lt_of_le_of_ne hcIcc.1 hc_ne0.symm, lt_of_le_of_ne hcIcc.2 hc_nepi⟩, hfc⟩

end Papers.arxiv_2507_20918
