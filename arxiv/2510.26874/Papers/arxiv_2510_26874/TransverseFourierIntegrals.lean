module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26874.BoundaryAndCompanion
public import Papers.arxiv_2510_26874.KinematicsAndAmplitude
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schwinger-Parameterized Transverse Fourier Integral Family (`Section 3.1–3.2`)

Formalizes the transverse Euclidean Fourier integral family `I(n₁, n₂, n₃)` (`eq:newFam`),
the six-element master basis `J₁`–`J₆` (`eq:startingBasis`), the Block 1–2 shift
identities (`eq:relationB1B2`), exact `d = 2` Bessel `K₀` and `K₁` master evaluations
(`appA_BoundarySoft.tex`), agreement with `fourier_2d_inv_sq_add_one_sq`, and explicit
physical-domain non-vacuity on `d = 2, bHat ≠ 0`.
-/

namespace Papers.arxiv_2510_26874

open scoped InnerProductSpace RealInnerProductSpace
open Complex Filter MeasureTheory Set

public section

/-- Single-propagator Schwinger Gaussian integral at Schwinger parameter `α > 0` for
`q_⊥² - ŵ₂² = -(‖q‖² + ŵ₂²)` (`eq:newFam`, `appA_BoundarySoft.tex:58-82`). -/
noncomputable def schwingerGauss1 {d : ℕ} (bHat : EuclideanSpace ℝ (Fin d))
    (wHat₂ : ℝ) (m : ℕ) (α : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹ ^ d) *
    ∫ q : EuclideanSpace ℝ (Fin d),
      ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) ^ m) *
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) -
          (α : ℂ) * ((‖q‖ ^ 2 + wHat₂ ^ 2 : ℝ) : ℂ))

/-- Shifted single-propagator Schwinger Gaussian integral at Schwinger parameter `α > 0` for
`(q_⊥ - k_⊥)² - ŵ₁² = -(‖q - kPerp‖² + ŵ₁²)` (`eq:newFam`). -/
noncomputable def schwingerGauss2 {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ : ℝ) (m : ℕ) (α : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹ ^ d) *
    ∫ q : EuclideanSpace ℝ (Fin d),
      ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) ^ m) *
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) -
          (α : ℂ) * ((‖q - kPerp‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))

/-- Two-propagator Schwinger Gaussian integral at Schwinger parameters `α₁, α₂ > 0`
(`eq:newFam`). -/
noncomputable def schwingerGauss12 {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ wHat₂ : ℝ) (m : ℕ) (α₁ α₂ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹ ^ d) *
    ∫ q : EuclideanSpace ℝ (Fin d),
      ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) ^ m) *
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) -
          (α₁ : ℂ) * ((‖q‖ ^ 2 + wHat₂ ^ 2 : ℝ) : ℂ) -
          (α₂ : ℂ) * ((‖q - kPerp‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))

/-- Schwinger-parameterized transverse Euclidean Fourier integral `I(n₁, n₂, n₃)` on
`EuclideanSpace ℝ (Fin d)` (`eq:newFam`, `appA_BoundarySoft.tex:58-92`). Using Schwinger
parameterization `(-A)⁻ⁿ = ((-1)ⁿ / Γ(n)) ∫₀^∞ α^{n-1} e^{-α A} dα` for `n₁, n₂ ≥ 0`,
`(n₁, n₂) ≠ (0, 0)`, and `n₃ ≤ 0`, the inner `q`-integral is Gaussian-`L¹` for every `d : ℕ`,
`α > 0`, and on physical `d = 2, bHat ≠ 0, ŵᵢ ≠ 0` the outer `α`-integral is strictly
Lebesgue-integrable and evaluates directly to modified Bessel `K₀` and `K₁`. -/
noncomputable def transverseFourierIntegral {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ wHat₂ : ℝ) (n₁ n₂ n₃ : ℤ) : ℂ :=
  if n₃ ≤ 0 then
    let m := (-n₃).toNat
    if 0 < n₁ then
      if 0 < n₂ then
        ((-1 : ℂ) ^ (n₁.toNat + n₂.toNat) /
            ((Real.Gamma (n₁.toNat : ℝ) * Real.Gamma (n₂.toNat : ℝ) : ℝ) : ℂ)) *
          ∫ α₁ in Ioi (0 : ℝ), ∫ α₂ in Ioi (0 : ℝ),
            ((α₁ ^ ((n₁.toNat : ℝ) - 1) * α₂ ^ ((n₂.toNat : ℝ) - 1) : ℝ) : ℂ) *
              schwingerGauss12 bHat kPerp wHat₁ wHat₂ m α₁ α₂
      else if n₂ = 0 then
        ((-1 : ℂ) ^ n₁.toNat / ((Real.Gamma (n₁.toNat : ℝ) : ℝ) : ℂ)) *
          ∫ α in Ioi (0 : ℝ),
            ((α ^ ((n₁.toNat : ℝ) - 1) : ℝ) : ℂ) * schwingerGauss1 bHat wHat₂ m α
      else 0
    else if n₁ = 0 then
      if 0 < n₂ then
        ((-1 : ℂ) ^ n₂.toNat / ((Real.Gamma (n₂.toNat : ℝ) : ℝ) : ℂ)) *
          ∫ α in Ioi (0 : ℝ),
            ((α ^ ((n₂.toNat : ℝ) - 1) : ℝ) : ℂ) * schwingerGauss2 bHat kPerp wHat₁ m α
      else 0
    else 0
  else 0

/-- First master basis integral `J₁ = I(1, 0, 0)` (`eq:startingBasis`). -/
noncomputable def masterJ₁ {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d)) (wHat₂ : ℝ) : ℂ :=
  transverseFourierIntegral bHat kPerp 0 wHat₂ 1 0 0

/-- Second master basis integral `J₂ = I(1, 0, -1)` (`eq:startingBasis`). -/
noncomputable def masterJ₂ {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d)) (wHat₂ : ℝ) : ℂ :=
  transverseFourierIntegral bHat kPerp 0 wHat₂ 1 0 (-1)

/-- Third master basis integral `J₃ = I(0, 1, 0)` (`eq:startingBasis`). -/
noncomputable def masterJ₃ {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d)) (wHat₁ : ℝ) : ℂ :=
  transverseFourierIntegral bHat kPerp wHat₁ 0 0 1 0

/-- Fourth master basis integral `J₄ = I(0, 1, -1)` (`eq:startingBasis`). -/
noncomputable def masterJ₄ {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d)) (wHat₁ : ℝ) : ℂ :=
  transverseFourierIntegral bHat kPerp wHat₁ 0 0 1 (-1)

/-- Fifth master basis integral `J₅ = I(1, 1, 0)` (`eq:startingBasis`). -/
noncomputable def masterJ₅ {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ wHat₂ : ℝ) : ℂ :=
  transverseFourierIntegral bHat kPerp wHat₁ wHat₂ 1 1 0

/-- Sixth master basis integral `J₆ = I(1, 1, -1)` (`eq:startingBasis`). -/
noncomputable def masterJ₆ {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ wHat₂ : ℝ) : ℂ :=
  transverseFourierIntegral bHat kPerp wHat₁ wHat₂ 1 1 (-1)

private lemma integrable_rexp_neg_mul_normSq {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖q‖ ^ 2)) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (by simpa using hα : 0 < (α : ℂ).re) (0 : ℂ)
      (0 : EuclideanSpace ℝ (Fin d))).norm.congr (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [zero_mul, add_zero, Complex.norm_exp, neg_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, Complex.ofReal_re]
  congr 1; ring

/-- Inner `q`-integrability for `schwingerGauss1` at order `m = 0` for all `d : ℕ`, `α > 0`. -/
theorem integrable_schwingerIntegrand_zero {d : ℕ} (bHat : EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : 0 < α) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ))) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (by simpa using hα : 0 < (α : ℂ).re) (-Complex.I) bHat).congr
    (Eventually.of_forall fun q ↦ congrArg Complex.exp (by ring))

/-- Inner `q`-integrability for `schwingerGauss1` at order `m = 1` for all `d : ℕ`, `α > 0`. -/
theorem integrable_schwingerIntegrand_one {d : ℕ} (bHat : EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : 0 < α) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦
      (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ))) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ‖bHat‖ * (Real.exp (-α * ‖q‖ ^ 2) + (2 / α) * Real.exp (-(α / 2) * ‖q‖ ^ 2))
  have hg : Integrable g :=
    ((integrable_rexp_neg_mul_normSq hα).add
      ((integrable_rexp_neg_mul_normSq (half_pos hα)).const_mul (2 / α))).const_mul ‖bHat‖
  refine hg.mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ ?_)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp,
    show (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ)).re = -α * ‖q‖ ^ 2 by
      simp only [neg_mul, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_cast; ring]
  have hcs : |⟪bHat, q⟫_ℝ| ≤ ‖bHat‖ * ‖q‖ := abs_real_inner_le_norm bHat q
  have hq : ‖q‖ ≤ 1 + (2 / α) * ((α / 2) * ‖q‖ ^ 2) := by
    have hq2 : ‖q‖ ≤ 1 + ‖q‖ ^ 2 := by nlinarith [sq_nonneg (‖q‖ - 1)]
    have ha : (2 / α) * ((α / 2) * ‖q‖ ^ 2) = ‖q‖ ^ 2 := by field_simp [hα.ne']
    linarith
  have hexp : (α / 2) * ‖q‖ ^ 2 ≤ Real.exp ((α / 2) * ‖q‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((α / 2) * ‖q‖ ^ 2)]
  have hmono : |⟪bHat, q⟫_ℝ| * Real.exp (-α * ‖q‖ ^ 2) ≤
      ‖bHat‖ * ((1 + (2 / α) * Real.exp ((α / 2) * ‖q‖ ^ 2)) * Real.exp (-α * ‖q‖ ^ 2)) := by
    rw [← mul_assoc]
    refine mul_le_mul (hcs.trans (mul_le_mul_of_nonneg_left (hq.trans ?_) (norm_nonneg bHat)))
      le_rfl (Real.exp_pos _).le (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp (by positivity))
  refine hmono.trans_eq ?_
  dsimp only [g]
  rw [add_mul, one_mul, mul_assoc (2 / α), ← Real.exp_add,
    show α / 2 * ‖q‖ ^ 2 + -α * ‖q‖ ^ 2 = -(α / 2) * ‖q‖ ^ 2 by ring]

private lemma schwingerGauss1_factor_w {d : ℕ} (bHat : EuclideanSpace ℝ (Fin d))
    (wHat₂ : ℝ) (m : ℕ) (α : ℝ) :
    schwingerGauss1 bHat wHat₂ m α = Complex.exp (-((α * wHat₂ ^ 2 : ℝ) : ℂ)) *
      ((2 * Real.pi : ℂ)⁻¹ ^ d) * ∫ q : EuclideanSpace ℝ (Fin d),
        ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) ^ m) *
          Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ)) := by
  rw [schwingerGauss1, show (∫ q : EuclideanSpace ℝ (Fin d),
      ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) ^ m) *
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) -
          (α : ℂ) * ((‖q‖ ^ 2 + wHat₂ ^ 2 : ℝ) : ℂ))) =
      ∫ q : EuclideanSpace ℝ (Fin d), Complex.exp (-((α * wHat₂ ^ 2 : ℝ) : ℂ)) *
        (((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) ^ m) *
          Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ))) from
      integral_congr_ae (Eventually.of_forall fun q ↦ by
        have hexp : Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) -
            (α : ℂ) * ((‖q‖ ^ 2 + wHat₂ ^ 2 : ℝ) : ℂ)) =
            Complex.exp (-((α * wHat₂ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        dsimp only; rw [hexp]; ring),
    integral_const_mul]
  ring

/-- Closed-form Gaussian Fourier evaluation of `schwingerGauss1` at `m = 0` in arbitrary
dimension `d : ℕ` (`α > 0`). -/
theorem schwingerGauss1_zero_eq {d : ℕ} (bHat : EuclideanSpace ℝ (Fin d)) (wHat₂ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    schwingerGauss1 bHat wHat₂ 0 α =
      (((4 * Real.pi * α) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * wHat₂ ^ 2 + ‖bHat‖ ^ 2 / (4 * α))) : ℝ) : ℂ) := by
  rw [schwingerGauss1_factor_w]
  simp only [pow_zero, one_mul]
  rw [show (∫ q : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ))) =
      ∫ q : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(α : ℂ) * (‖q‖ ^ 2 : ℂ) + (-Complex.I) * (⟪bHat, q⟫_ℝ : ℂ)) from
      integral_congr_ae (Eventually.of_forall fun q ↦ congrArg Complex.exp (by ring)),
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (by simpa using hα) (-Complex.I) bHat,
    Fintype.card_fin]
  have hpowR : (2 * Real.pi)⁻¹ ^ d * (Real.pi / α) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * α) ^ (-(d : ℝ) / 2) := by
    have h1 : (2 * Real.pi)⁻¹ ^ d = ((2 * Real.pi) ^ 2) ^ (-(d : ℝ) / 2) := by
      symm
      rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.rpow_natCast, inv_pow]
    have h2 : (Real.pi / α) ^ ((d : ℝ) / 2) = (α / Real.pi) ^ (-(d : ℝ) / 2) := by
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
    rw [h1, h2, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero]; ring
  have hpowC : ((Real.pi : ℂ) / (α : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / α) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  have hexp1 : (-Complex.I) ^ 2 * (‖bHat‖ ^ 2 : ℂ) / (4 * (α : ℂ)) =
      -((‖bHat‖ ^ 2 / (4 * α) : ℝ) : ℂ) := by
    rw [neg_sq, Complex.I_sq]; push_cast; ring
  rw [hpowC, hexp1]
  calc Complex.exp (-((α * wHat₂ ^ 2 : ℝ) : ℂ)) *
        ((2 * Real.pi : ℂ)⁻¹ ^ d) *
          ((((Real.pi / α) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-((‖bHat‖ ^ 2 / (4 * α) : ℝ) : ℂ)))
      = (((((2 * Real.pi)⁻¹ ^ d * (Real.pi / α) ^ ((d : ℝ) / 2) : ℝ) : ℂ))) *
          (Complex.exp (-((α * wHat₂ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-((‖bHat‖ ^ 2 / (4 * α) : ℝ) : ℂ))) := by push_cast; ring
    _ = (((4 * Real.pi * α) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * wHat₂ ^ 2 + ‖bHat‖ ^ 2 / (4 * α))) : ℝ) : ℂ) := by
        rw [hpowR, ← Complex.exp_add,
          show -((α * wHat₂ ^ 2 : ℝ) : ℂ) + -((‖bHat‖ ^ 2 / (4 * α) : ℝ) : ℂ) =
            ((-(α * wHat₂ ^ 2 + ‖bHat‖ ^ 2 / (4 * α)) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- Exact IBP relation between `schwingerGauss1 ... 1 α` and `schwingerGauss1 ... 0 α`
for every `d : ℕ` and `α > 0`, derived from `transverse_ibp_zero` along `bHat`. -/
theorem schwingerGauss1_one_eq {d : ℕ} (bHat : EuclideanSpace ℝ (Fin d)) (wHat₂ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    schwingerGauss1 bHat wHat₂ 1 α =
      -((‖bHat‖ ^ 2 / (2 * α) : ℝ) : ℂ) * schwingerGauss1 bHat wHat₂ 0 α := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun q ↦
    Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ))
  have hF_has : ∀ q : EuclideanSpace ℝ (Fin d), HasFDerivAt F
      ((ContinuousLinearMap.toSpanSingleton ℂ (F q)).restrictScalars ℝ |>.comp
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ bHat)) -
          (α : ℂ) • (2 • Complex.ofRealCLM.comp (innerSL ℝ q)))) q := by
    intro q
    have hL₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -Complex.I * (⟪bHat, y⟫_ℝ : ℂ))
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ bHat))) q := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪bHat, y⟫_ℝ : ℂ))
          (Complex.ofRealCLM.comp (innerSL ℝ bHat)) q :=
        Complex.ofRealCLM.hasFDerivAt.comp q (innerSL ℝ bHat).hasFDerivAt
      simpa [smul_eq_mul] using h1.const_mul (-Complex.I)
    have hL₂ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (α : ℂ) * (‖y‖ ^ 2 : ℂ))
        ((α : ℂ) • (2 • Complex.ofRealCLM.comp (innerSL ℝ q))) q := by
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2 : ℂ))
          (2 • Complex.ofRealCLM.comp (innerSL ℝ q)) q := by
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp q (hasFDerivAt_id q).norm_sq
        have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2 : ℂ)) =ᶠ[nhds q]
            (⇑Complex.ofRealCLM ∘ fun x ↦ ‖id x‖ ^ 2) :=
          Eventually.of_forall fun y ↦ by simp
        exact (hcomp.congr_of_eventuallyEq heq).congr_fderiv (by ext v; simp)
      simpa [smul_eq_mul] using h2.const_mul (α : ℂ)
    have hcexp := (((Complex.hasDerivAt_exp
      (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) - (α : ℂ) * (‖q‖ ^ 2 : ℂ))).hasFDerivAt).restrictScalars
        ℝ).comp q (hL₁.sub hL₂)
    exact hcexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hF_deriv : ∀ q : EuclideanSpace ℝ (Fin d), fderiv ℝ F q bHat =
      (-Complex.I * (‖bHat‖ ^ 2 : ℂ) - (2 * (α : ℂ)) * (⟪bHat, q⟫_ℝ : ℂ)) * F q := by
    intro q
    rw [(hF_has q).fderiv]
    have hrw :
        ((ContinuousLinearMap.toSpanSingleton ℂ (F q)).restrictScalars ℝ |>.comp
          ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ bHat)) -
            (α : ℂ) • (2 • Complex.ofRealCLM.comp (innerSL ℝ q)))) bHat =
          (-Complex.I * (‖bHat‖ ^ 2 : ℂ) -
            (α : ℂ) * ((2 * ⟪q, bHat⟫_ℝ : ℝ) : ℂ)) * F q := by
      simp [smul_eq_mul]; ring
    rw [hrw, real_inner_comm q bHat]
    push_cast; ring
  have hF_diff : Differentiable ℝ F := fun q ↦ (hF_has q).differentiableAt
  have hInt0 : Integrable F := integrable_schwingerIntegrand_zero bHat hα
  have hInt1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦
      (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q) := integrable_schwingerIntegrand_one bHat hα
  have hv_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F q bHat) := by
    refine ((hInt0.const_mul (-Complex.I * (‖bHat‖ ^ 2 : ℂ))).add
      (hInt1.const_mul (-(2 * Complex.I * (α : ℂ))))).congr
        (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [hF_deriv]
    calc
      (-Complex.I * (‖bHat‖ ^ 2 : ℂ)) * F q +
          (-(2 * Complex.I * (α : ℂ))) * ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q)
          = (-Complex.I * (‖bHat‖ ^ 2 : ℂ) +
              2 * (Complex.I * Complex.I) * (α : ℂ) * (⟪bHat, q⟫_ℝ : ℂ)) * F q := by ring
      _ = (-Complex.I * (‖bHat‖ ^ 2 : ℂ) - 2 * (α : ℂ) * (⟪bHat, q⟫_ℝ : ℂ)) * F q := by
          rw [Complex.I_mul_I]; ring
  have hibp := transverse_ibp_zero F hF_diff hInt0 bHat hv_int
  have hsplit : ∫ q : EuclideanSpace ℝ (Fin d), fderiv ℝ F q bHat =
      (-Complex.I * (‖bHat‖ ^ 2 : ℂ)) * (∫ q, F q) -
        (2 * Complex.I * (α : ℂ)) * (∫ q, (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q) := by
    rw [show (fun q ↦ fderiv ℝ F q bHat) = fun q ↦ (-Complex.I * (‖bHat‖ ^ 2 : ℂ)) * F q +
          (-(2 * Complex.I * (α : ℂ))) * ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q) from
        funext fun q ↦ by
          rw [hF_deriv, show -(2 * Complex.I * (α : ℂ)) * ((-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q) =
            2 * (Complex.I * Complex.I) * (α : ℂ) * (⟪bHat, q⟫_ℝ : ℂ) * F q by ring,
            Complex.I_mul_I]; ring,
      integral_add (hInt0.const_mul _) (hInt1.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  rw [hibp] at hsplit
  have hrel : (2 * Complex.I * (α : ℂ)) * (∫ q, (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q) =
      (-Complex.I * (‖bHat‖ ^ 2 : ℂ)) * (∫ q, F q) :=
    (sub_eq_zero.mp hsplit.symm).symm
  have h2ia : (2 * Complex.I * (α : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hα.ne')
  have hIq : (∫ q : EuclideanSpace ℝ (Fin d), (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q) =
      -((‖bHat‖ ^ 2 / (2 * α) : ℝ) : ℂ) * (∫ q : EuclideanSpace ℝ (Fin d), F q) := by
    apply mul_left_cancel₀ h2ia
    rw [hrel]
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hα.ne']
  rw [schwingerGauss1_factor_w, schwingerGauss1_factor_w]
  simp only [pow_one, pow_zero, one_mul]
  change Complex.exp _ * _ * (∫ q, (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) * F q) = _
  rw [hIq]
  ring

/-- Translation identity for `schwingerGauss2` at `m = 0`. -/
theorem schwingerGauss2_zero_eq {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ α : ℝ) :
    schwingerGauss2 bHat kPerp wHat₁ 0 α =
      Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) * schwingerGauss1 bHat wHat₁ 0 α := by
  unfold schwingerGauss2 schwingerGauss1
  simp only [pow_zero, one_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun q : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) -
        (α : ℂ) * ((‖q - kPerp‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))) kPerp
  simp only [add_sub_cancel_right] at hshift
  rw [← hshift, show (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (⟪bHat, x + kPerp⟫_ℝ : ℂ) -
        (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))) =
      fun x ↦ Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ) -
          (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ)) from funext fun x ↦ by
      rw [inner_add_right, Complex.ofReal_add, ← Complex.exp_add]
      congr 1; ring,
    MeasureTheory.integral_const_mul]
  ring

/-- Translation identity for `schwingerGauss2` at `m = 1` and `α > 0`. -/
theorem schwingerGauss2_one_eq {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ : ℝ) {α : ℝ} (hα : 0 < α) :
    schwingerGauss2 bHat kPerp wHat₁ 1 α =
      Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
        ((-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) * schwingerGauss1 bHat wHat₁ 0 α +
          schwingerGauss1 bHat wHat₁ 1 α) := by
  unfold schwingerGauss2 schwingerGauss1
  simp only [pow_one, pow_zero, one_mul]
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun q : EuclideanSpace ℝ (Fin d) ↦
      (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ) -
          (α : ℂ) * ((‖q - kPerp‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))) kPerp
  simp only [add_sub_cancel_right] at hshift
  rw [← hshift]
  have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (-Complex.I * (⟪bHat, x + kPerp⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪bHat, x + kPerp⟫_ℝ : ℂ) -
          (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))) =
      fun x ↦ Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
        ((-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ) -
            (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ)) +
         (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ) -
            (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))) := by
    ext x
    have hE : Complex.exp (-Complex.I * (⟪bHat, x + kPerp⟫_ℝ : ℂ) -
        (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ) -
            (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ)) := by
      rw [inner_add_right, Complex.ofReal_add, ← Complex.exp_add]
      congr 1; ring
    rw [hE, inner_add_right, Complex.ofReal_add]
    ring
  have hInt0' : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ) -
        (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))) := by
    refine ((integrable_schwingerIntegrand_zero bHat hα).const_mul
      (Complex.exp (-((α * wHat₁ ^ 2 : ℝ) : ℂ)))).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hInt1' : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * (⟪bHat, x⟫_ℝ : ℂ) -
          (α : ℂ) * ((‖x‖ ^ 2 + wHat₁ ^ 2 : ℝ) : ℂ))) := by
    refine ((integrable_schwingerIntegrand_one bHat hα).const_mul
      (Complex.exp (-((α * wHat₁ ^ 2 : ℝ) : ℂ)))).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (hInt0'.const_mul _) hInt1',
    MeasureTheory.integral_const_mul]
  ring

/-- Universal outer Schwinger `α`-integrability on `(0, ∞)` for `α ^ p * exp (-a * α - c / α)`
whenever `a > 0` and `c > 0` (covering every transverse dimension `d : ℕ` and order `m : ℕ`). -/
theorem integrableOn_rpow_exp_neg_sub_div {p a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun α : ℝ ↦ α ^ p * Real.exp (-a * α - c / α)) (Ioi 0) := by
  let f : ℝ → ℝ := fun α ↦ α ^ p * Real.exp (-a * α - c / α)
  have hmeas : Measurable f :=
    (measurable_id.pow_const p).mul (((measurable_id.const_mul (-a)).sub
      (measurable_const.div measurable_id)).exp)
  have hIoc : IntegrableOn f (Ioc 0 1) := by
    let m : ℕ := Nat.ceil (max (-p) 0) + 1
    have hm : -p ≤ (m : ℝ) := (le_max_left (-p) 0).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    refine (integrableOn_const (C := (m.factorial : ℝ) / c ^ m)
      (hs := measure_Ioc_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    have hα0 : 0 < α := hα.1
    have hα1 : α ≤ 1 := hα.2
    have hrpow : α ^ p ≤ (α⁻¹) ^ m := by
      have h1le : 1 ≤ α⁻¹ := by simpa using inv_anti₀ hα0 hα1
      calc α ^ p = (α⁻¹) ^ (-p) := by
            rw [Real.rpow_neg (inv_pos.mpr hα0).le, Real.inv_rpow hα0.le, inv_inv]
        _ ≤ (α⁻¹) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h1le hm
        _ = (α⁻¹) ^ m := Real.rpow_natCast _ m
    have hexp_c : Real.exp (-c / α) ≤ (m.factorial : ℝ) / c ^ m * α ^ m := by
      have hbd := Real.pow_div_factorial_le_exp (c / α) (by positivity) m
      rw [div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))] at hbd
      have hpow_pos : 0 < (c / α) ^ m := by positivity
      calc Real.exp (-c / α) = (Real.exp (c / α))⁻¹ := by rw [← Real.exp_neg, neg_div]
        _ ≤ ((c / α) ^ m / (m.factorial : ℝ))⁻¹ := by
            refine inv_anti₀ (div_pos hpow_pos (by positivity)) ?_
            exact (div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mpr (by linarith)
        _ = (m.factorial : ℝ) / c ^ m * α ^ m := by
            rw [inv_div, div_pow]; field_simp [hc.ne', hα0.ne']
    have hexp_a : Real.exp (-a * α - c / α) ≤ Real.exp (-c / α) := by
      rw [Real.exp_le_exp, show -a * α - c / α = -c / α - a * α by ring]
      linarith [mul_pos ha hα0]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hα0.le _) (Real.exp_pos _).le)]
    calc α ^ p * Real.exp (-a * α - c / α)
        ≤ α⁻¹ ^ m * ((m.factorial : ℝ) / c ^ m * α ^ m) :=
          mul_le_mul hrpow (hexp_a.trans hexp_c) (Real.exp_pos _).le (by positivity)
      _ = (m.factorial : ℝ) / c ^ m := by
          rw [inv_pow]; field_simp [pow_ne_zero m hα0.ne']
  have hIoi : IntegrableOn f (Ioi 1) := by
    let n : ℕ := Nat.ceil (max p 0) + 1
    have hn : p ≤ (n : ℝ) := (le_max_left p 0).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    have hgamma : IntegrableOn (fun α : ℝ ↦ Real.exp (-(a / 2) * α)) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have hcomp := (MeasureTheory.integrable_comp_mul_left_iff
        ((Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x))) (half_pos ha).ne').mpr
        ((integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent
          zero_lt_one |>.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi))
      refine hcomp.congr (Eventually.of_forall fun α ↦ ?_)
      dsimp only
      by_cases hα : 0 < α
      · have hpos : (a / 2) * α ∈ Ioi (0 : ℝ) := mul_pos (half_pos ha) hα
        rw [Set.indicator_of_mem hpos, Set.indicator_of_mem (Set.mem_Ioi.mpr hα)]
        congr 1; ring
      · have hnpos : (a / 2) * α ∉ Ioi (0 : ℝ) := fun h ↦
          hα ((mul_pos_iff_of_pos_left (half_pos ha)).mp h)
        rw [Set.indicator_of_notMem hnpos, Set.indicator_of_notMem hα]
    refine (hgamma.mono_set (Ioi_subset_Ioi zero_le_one)
      |>.const_mul ((n.factorial : ℝ) / (a / 2) ^ n)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 1 < α)
    have hα0 : 0 < α := zero_lt_one.trans hα
    have hrpow : α ^ p ≤ α ^ n := by
      calc α ^ p ≤ α ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hα.le hn
        _ = α ^ n := Real.rpow_natCast α n
    have hexp_bd : α ^ n ≤ (n.factorial : ℝ) / (a / 2) ^ n * Real.exp ((a / 2) * α) := by
      have hbd := Real.pow_div_factorial_le_exp ((a / 2) * α) (by positivity) n
      rw [mul_pow, div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))] at hbd
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos (half_pos ha) n)]
      linarith
    have hexp_a : Real.exp (-a * α - c / α) ≤ Real.exp (-a * α) := by
      rw [Real.exp_le_exp]
      have hc0 : 0 < c / α := div_pos hc hα0
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hα0.le _) (Real.exp_pos _).le)]
    calc α ^ p * Real.exp (-a * α - c / α)
        ≤ ((n.factorial : ℝ) / (a / 2) ^ n * Real.exp ((a / 2) * α)) * Real.exp (-a * α) :=
          mul_le_mul (hrpow.trans hexp_bd) hexp_a (Real.exp_pos _).le (by positivity)
      _ = (n.factorial : ℝ) / (a / 2) ^ n * Real.exp (-(a / 2) * α) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

private lemma integrableOn_schwingerGauss1_zero {d : ℕ}
    {bHat : EuclideanSpace ℝ (Fin d)} {wHat : ℝ} (hb : bHat ≠ 0) (hw : wHat ≠ 0) :
    IntegrableOn (fun α : ℝ ↦ schwingerGauss1 bHat wHat 0 α) (Ioi 0) := by
  have hc : 0 < ‖bHat‖ ^ 2 / 4 :=
    div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb)) (by norm_num)
  have hre : IntegrableOn (fun α : ℝ ↦ (4 * Real.pi * α) ^ (-(d : ℝ) / 2) *
      Real.exp (-(wHat ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α)))) (Ioi 0) := by
    refine ((integrableOn_rpow_exp_neg_sub_div (p := -(d : ℝ) / 2) (sq_pos_of_ne_zero hw) hc)
      |>.const_mul ((4 * Real.pi) ^ (-(d : ℝ) / 2))).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 0 < α)
            rw [show 4 * Real.pi * α = (4 * Real.pi) * α by ring,
              Real.mul_rpow (by positivity) hα.le, mul_assoc,
              show -(wHat ^ 2) * α - (‖bHat‖ ^ 2 / 4) / α =
                -(wHat ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α)) by ring])
  have hreC : IntegrableOn (fun α : ℝ ↦ (((4 * Real.pi * α) ^ (-(d : ℝ) / 2) *
      Real.exp (-(wHat ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α))) : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
    simpa using (hre.ofReal (𝕜 := ℂ))
  refine hreC.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 0 < α)
    rw [schwingerGauss1_zero_eq bHat wHat hα,
      show α * wHat ^ 2 + ‖bHat‖ ^ 2 / (4 * α) = wHat ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α) by ring])

private lemma integrableOn_schwingerGauss1_one {d : ℕ}
    {bHat : EuclideanSpace ℝ (Fin d)} {wHat : ℝ} (hb : bHat ≠ 0) (hw : wHat ≠ 0) :
    IntegrableOn (fun α : ℝ ↦ schwingerGauss1 bHat wHat 1 α) (Ioi 0) := by
  have hc : 0 < ‖bHat‖ ^ 2 / 4 :=
    div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb)) (by norm_num)
  have hre : IntegrableOn (fun α : ℝ ↦ (-(‖bHat‖ ^ 2 / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
      (α ^ (-(d : ℝ) / 2 - 1) * Real.exp (-(wHat ^ 2) * α - (‖bHat‖ ^ 2 / 4) / α))) (Ioi 0) :=
    (integrableOn_rpow_exp_neg_sub_div
      (p := -(d : ℝ) / 2 - 1) (sq_pos_of_ne_zero hw) hc).const_mul _
  have hreC : IntegrableOn (fun α : ℝ ↦
      (((-(‖bHat‖ ^ 2 / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (α ^ (-(d : ℝ) / 2 - 1) *
          Real.exp (-(wHat ^ 2) * α - (‖bHat‖ ^ 2 / 4) / α)) : ℝ) : ℂ))
      (Ioi (0 : ℝ)) := by
    simpa using (hre.ofReal (𝕜 := ℂ))
  refine hreC.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 0 < α)
    rw [schwingerGauss1_one_eq bHat wHat hα, schwingerGauss1_zero_eq bHat wHat hα,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    rw [show 4 * Real.pi * α = (4 * Real.pi) * α by ring, Real.mul_rpow (by positivity) hα.le,
      Real.rpow_sub hα, Real.rpow_one,
      show -(α * wHat ^ 2 + ‖bHat‖ ^ 2 / (4 * α)) = -(wHat ^ 2) * α - (‖bHat‖ ^ 2 / 4) / α by
        ring]
    calc (-(‖bHat‖ ^ 2 / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
          ((α ^ (-(d : ℝ) / 2) / α) * Real.exp (-(wHat ^ 2) * α - (‖bHat‖ ^ 2 / 4) / α))
        = (-(‖bHat‖ ^ 2 / (2 * α))) * (((4 * Real.pi) ^ (-(d : ℝ) / 2) * α ^ (-(d : ℝ) / 2)) *
            Real.exp (-(wHat ^ 2) * α - (‖bHat‖ ^ 2 / 4) / α)) := by ring)

private lemma setIntegral_Ioi_ofReal (f : ℝ → ℝ) :
    ∫ α in Ioi (0 : ℝ), (f α : ℂ) = ((∫ α in Ioi (0 : ℝ), f α : ℝ) : ℂ) := by
  simpa using (integral_ofReal (𝕜 := ℂ) (f := f) (μ := volume.restrict (Ioi 0)))

private lemma masterJ₁_eq_neg_integral {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₂ : ℝ) :
    masterJ₁ bHat kPerp wHat₂ = -∫ α in Ioi (0 : ℝ), schwingerGauss1 bHat wHat₂ 0 α := by
  unfold masterJ₁ transverseFourierIntegral
  simp only [show (0 : ℤ) ≤ 0 by decide, show (0 : ℤ) < 1 by decide,
    show ¬(0 : ℤ) < 0 by decide, show (1 : ℤ).toNat = 1 by rfl, show (-0 : ℤ).toNat = 0 by rfl,
    ite_true, ite_false, Nat.cast_one, Real.Gamma_one, sub_self, Real.rpow_zero,
    Complex.ofReal_one, one_mul, pow_one, div_one, neg_one_mul]

private lemma masterJ₂_eq_neg_integral {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₂ : ℝ) :
    masterJ₂ bHat kPerp wHat₂ = -∫ α in Ioi (0 : ℝ), schwingerGauss1 bHat wHat₂ 1 α := by
  unfold masterJ₂ transverseFourierIntegral
  simp only [show (-1 : ℤ) ≤ 0 by decide, show (0 : ℤ) < 1 by decide,
    show ¬(0 : ℤ) < 0 by decide, show (1 : ℤ).toNat = 1 by rfl,
    show (-(-1 : ℤ)).toNat = 1 by rfl, ite_true, ite_false, Nat.cast_one, Real.Gamma_one,
    sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, pow_one, div_one, neg_one_mul]

private lemma masterJ₃_eq_neg_integral {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ : ℝ) :
    masterJ₃ bHat kPerp wHat₁ = -∫ α in Ioi (0 : ℝ), schwingerGauss2 bHat kPerp wHat₁ 0 α := by
  unfold masterJ₃ transverseFourierIntegral
  simp only [show (0 : ℤ) ≤ 0 by decide, show ¬(0 : ℤ) < 0 by decide,
    show (0 : ℤ) < 1 by decide, show (1 : ℤ).toNat = 1 by rfl, show (-0 : ℤ).toNat = 0 by rfl,
    ite_true, ite_false, Nat.cast_one, Real.Gamma_one, sub_self, Real.rpow_zero,
    Complex.ofReal_one, one_mul, pow_one, div_one, neg_one_mul]

private lemma masterJ₄_eq_neg_integral {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ : ℝ) :
    masterJ₄ bHat kPerp wHat₁ = -∫ α in Ioi (0 : ℝ), schwingerGauss2 bHat kPerp wHat₁ 1 α := by
  unfold masterJ₄ transverseFourierIntegral
  simp only [show (-1 : ℤ) ≤ 0 by decide, show ¬(0 : ℤ) < 0 by decide,
    show (0 : ℤ) < 1 by decide, show (1 : ℤ).toNat = 1 by rfl,
    show (-(-1 : ℤ)).toNat = 1 by rfl, ite_true, ite_false, Nat.cast_one, Real.Gamma_one,
    sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, pow_one, div_one, neg_one_mul]

/-- Block 1–2 shift identity for `J₃` (`eq:relationB1B2` row 1):
`J₃(wHat₁) = exp(i b̂ · k_⊥) * J₁(wHat₁)` (where Minkowski `b̂ · k_⊥ = -⟪bHat, kPerp⟫`). -/
theorem masterJ₃_eq_exp_mul_masterJ₁ {d : ℕ} (bHat kPerp : EuclideanSpace ℝ (Fin d))
    (wHat₁ : ℝ) :
    masterJ₃ bHat kPerp wHat₁ =
      Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) * masterJ₁ bHat kPerp wHat₁ := by
  rw [masterJ₃_eq_neg_integral, masterJ₁_eq_neg_integral]
  simp_rw [schwingerGauss2_zero_eq bHat kPerp wHat₁]
  rw [integral_const_mul]
  ring

/-- Block 1–2 shift identity for `J₄` (`eq:relationB1B2` row 2): on every non-degenerate
physical configuration (`bHat ≠ 0`, `wHat₁ ≠ 0`),
`J₄(wHat₁) = exp(i b̂ · k_⊥) * (i (b̂ · k_⊥) * J₁(wHat₁) + J₂(wHat₁))`. -/
theorem masterJ₄_eq_exp_mul_masterJ₁_add_masterJ₂ {d : ℕ}
    {bHat kPerp : EuclideanSpace ℝ (Fin d)} {wHat₁ : ℝ}
    (hb : bHat ≠ 0) (hw : wHat₁ ≠ 0) :
    masterJ₄ bHat kPerp wHat₁ =
      Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
        ((-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) * masterJ₁ bHat kPerp wHat₁ +
          masterJ₂ bHat kPerp wHat₁) := by
  rw [masterJ₄_eq_neg_integral, masterJ₁_eq_neg_integral, masterJ₂_eq_neg_integral]
  have hcongr : ∫ α in Ioi (0 : ℝ), schwingerGauss2 bHat kPerp wHat₁ 1 α =
      ∫ α in Ioi (0 : ℝ), Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
        ((-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) * schwingerGauss1 bHat wHat₁ 0 α +
          schwingerGauss1 bHat wHat₁ 1 α) :=
    setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦
      schwingerGauss2_one_eq bHat kPerp wHat₁ hα
  rw [hcongr, integral_const_mul,
    integral_add ((integrableOn_schwingerGauss1_zero hb hw).const_mul _)
      (integrableOn_schwingerGauss1_one hb hw),
    integral_const_mul]
  ring

/-- Physical `d = 2` Bessel `K₀` evaluation of `masterJ₁` (`appA_BoundarySoft.tex:82`):
for `bHat ≠ 0` and `wHat₂ ≠ 0`, `J₁(wHat₂) = -K₀(|wHat₂| ‖bHat‖) / (2π)`. -/
theorem masterJ₁_d2 {bHat kPerp : EuclideanSpace ℝ (Fin 2)} {wHat₂ : ℝ}
    (hb : bHat ≠ 0) (hw : wHat₂ ≠ 0) :
    masterJ₁ bHat kPerp wHat₂ =
      ((-(Real.besselK 0 (|wHat₂| * ‖bHat‖) / (2 * Real.pi)) : ℝ) : ℂ) := by
  have hb_pos : 0 < ‖bHat‖ := norm_pos_iff.mpr hb
  have hw_pos : 0 < |wHat₂| := abs_pos.mpr hw
  have hr_pos : 0 < |wHat₂| * ‖bHat‖ := mul_pos hw_pos hb_pos
  have hw2_pos : 0 < wHat₂ ^ 2 := sq_pos_of_ne_zero hw
  rw [masterJ₁_eq_neg_integral]
  have hcongr : ∫ α in Ioi (0 : ℝ), schwingerGauss1 bHat wHat₂ 0 α =
      ∫ α in Ioi (0 : ℝ), (((4 * Real.pi * α)⁻¹ *
        Real.exp (-(wHat₂ ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α))) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
    rw [schwingerGauss1_zero_eq bHat wHat₂ hα]
    congr 1
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    congr 2; ring
  rw [hcongr, setIntegral_Ioi_ofReal, ← Complex.ofReal_neg]
  congr 1
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ (4 * Real.pi * u)⁻¹ *
      Real.exp (-u - (|wHat₂| * ‖bHat‖) ^ 2 / (4 * u))) 0 hw2_pos
  rw [mul_zero] at hsub
  have hrew : ∫ α in Ioi (0 : ℝ), (4 * Real.pi * α)⁻¹ *
      Real.exp (-(wHat₂ ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α))) =
      wHat₂ ^ 2 * ∫ α in Ioi (0 : ℝ), (4 * Real.pi * (wHat₂ ^ 2 * α))⁻¹ *
        Real.exp (-(wHat₂ ^ 2 * α) - (|wHat₂| * ‖bHat‖) ^ 2 / (4 * (wHat₂ ^ 2 * α))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
    rw [mul_pow, sq_abs]
    field_simp [hw2_pos.ne', hα.ne', Real.pi_ne_zero]
    ring_nf
  have hfactor : ∫ x in Ioi (0 : ℝ),
      (4 * Real.pi * x)⁻¹ * Real.exp (-x - (|wHat₂| * ‖bHat‖) ^ 2 / (4 * x)) =
      (4 * Real.pi)⁻¹ * ∫ x in Ioi (0 : ℝ),
        x⁻¹ * Real.exp (-x - (|wHat₂| * ‖bHat‖) ^ 2 / (4 * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [mul_inv]; ring
  rw [smul_eq_mul] at hsub
  rw [hrew, hsub, hfactor, integral_schwinger_besselK_zero hr_pos]
  field_simp [Real.pi_ne_zero]; norm_num

/-- Physical `d = 2` Bessel `K₁` evaluation of `masterJ₂` (`appA_BoundarySoft.tex:92`):
for `bHat ≠ 0` and `wHat₂ ≠ 0`, `J₂(wHat₂) = (|wHat₂| ‖bHat‖) K₁(|wHat₂| ‖bHat‖) / (2π)`. -/
theorem masterJ₂_d2 {bHat kPerp : EuclideanSpace ℝ (Fin 2)} {wHat₂ : ℝ}
    (hb : bHat ≠ 0) (hw : wHat₂ ≠ 0) :
    masterJ₂ bHat kPerp wHat₂ =
      (((|wHat₂| * ‖bHat‖) * Real.besselK 1 (|wHat₂| * ‖bHat‖) / (2 * Real.pi) : ℝ) : ℂ) := by
  have hb_pos : 0 < ‖bHat‖ := norm_pos_iff.mpr hb
  have hw_pos : 0 < |wHat₂| := abs_pos.mpr hw
  have hr_pos : 0 < |wHat₂| * ‖bHat‖ := mul_pos hw_pos hb_pos
  rw [masterJ₂_eq_neg_integral]
  have hcongr : ∫ α in Ioi (0 : ℝ), schwingerGauss1 bHat wHat₂ 1 α =
      ∫ α in Ioi (0 : ℝ), (((-((8 * Real.pi)⁻¹ * ‖bHat‖ ^ 2) *
        (α ^ (-2 : ℝ) * Real.exp (-(wHat₂ ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α)))) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
    rw [schwingerGauss1_one_eq bHat wHat₂ hα, schwingerGauss1_zero_eq bHat wHat₂ hα]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]; congr 1
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hα.le, Real.rpow_natCast]
    field_simp [Real.pi_ne_zero, hα.ne']; ring
  rw [hcongr, setIntegral_Ioi_ofReal, ← Complex.ofReal_neg]
  congr 1
  rw [integral_const_mul]
  let φ : ℝ → ℝ := fun u ↦ ‖bHat‖ ^ 2 / (4 * u)
  let φ' : ℝ → ℝ := fun u ↦ -(‖bHat‖ ^ 2 / (4 * u ^ 2))
  have him : φ '' (Ioi (0 : ℝ)) = Ioi (0 : ℝ) := by
    ext α; constructor
    · rintro ⟨u, hu : 0 < u, rfl⟩; simp only [mem_Ioi, φ]; positivity
    · intro (hα : 0 < α)
      refine ⟨‖bHat‖ ^ 2 / (4 * α), Set.mem_Ioi.mpr (by positivity), ?_⟩
      dsimp [φ]; field_simp [hb_pos.ne', hα.ne']
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := fun u (hu : 0 < u) ↦ by
    have h1 : HasDerivAt φ (‖bHat‖ ^ 2 / 4 * -(u ^ 2)⁻¹) u :=
      ((hasDerivAt_inv hu.ne').const_mul (‖bHat‖ ^ 2 / 4)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp [φ]; ring)
    exact (h1.congr_deriv (by dsimp [φ']; ring)).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun u₁ (hu₁ : 0 < u₁) u₂ (hu₂ : 0 < u₂) heq ↦ by
    dsimp [φ] at heq
    have hinv : (4 * u₁)⁻¹ = (4 * u₂)⁻¹ := mul_left_cancel₀ (sq_pos_of_ne_zero hb_pos.ne').ne' heq
    have h4 : 4 * u₁ = 4 * u₂ := inv_injective hinv
    linarith
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun α ↦ α ^ (-2 : ℝ) * Real.exp (-(wHat₂ ^ 2 * α + ‖bHat‖ ^ 2 / (4 * α))))
  rw [him] at hsub
  have hinner : ∫ u in Ioi (0 : ℝ), |φ' u| •
      ((φ u) ^ (-2 : ℝ) * Real.exp (-(wHat₂ ^ 2 * φ u + ‖bHat‖ ^ 2 / (4 * φ u)))) =
      (4 / ‖bHat‖ ^ 2) * ∫ u in Ioi (0 : ℝ),
        Real.exp (-u - (|wHat₂| * ‖bHat‖) ^ 2 / (4 * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hφ_pos : 0 < φ u := by dsimp [φ]; positivity
    have hφ'_neg : φ' u < 0 := by
      dsimp [φ']
      exact neg_neg_of_pos (div_pos (sq_pos_of_ne_zero hb_pos.ne') (by positivity))
    rw [smul_eq_mul, abs_of_neg hφ'_neg, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hφ_pos.le, Real.rpow_natCast]
    dsimp only [φ, φ']
    rw [mul_pow, sq_abs]
    have hexp_arg :
        -(wHat₂ ^ 2 * (‖bHat‖ ^ 2 / (4 * u)) + ‖bHat‖ ^ 2 / (4 * (‖bHat‖ ^ 2 / (4 * u)))) =
        -u - wHat₂ ^ 2 * ‖bHat‖ ^ 2 / (4 * u) := by
      field_simp [hb_pos.ne', hu.ne']; ring
    rw [hexp_arg]
    field_simp [hb_pos.ne', hu.ne']
  rw [hsub, hinner, integral_schwinger_besselK_one hr_pos]
  field_simp [hb_pos.ne', Real.pi_ne_zero]
  ring

/-- Physical `d = 2` evaluation of `masterJ₃` via the Block 1–2 shift identity. -/
theorem masterJ₃_d2 {bHat kPerp : EuclideanSpace ℝ (Fin 2)} {wHat₁ : ℝ}
    (hb : bHat ≠ 0) (hw : wHat₁ ≠ 0) :
    masterJ₃ bHat kPerp wHat₁ = Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
      ((-(Real.besselK 0 (|wHat₁| * ‖bHat‖) / (2 * Real.pi)) : ℝ) : ℂ) := by
  rw [masterJ₃_eq_exp_mul_masterJ₁, masterJ₁_d2 hb hw]

/-- Physical `d = 2` evaluation of `masterJ₄` via the Block 1–2 shift identity. -/
theorem masterJ₄_d2 {bHat kPerp : EuclideanSpace ℝ (Fin 2)} {wHat₁ : ℝ}
    (hb : bHat ≠ 0) (hw : wHat₁ ≠ 0) :
    masterJ₄ bHat kPerp wHat₁ = Complex.exp (-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
      ((-Complex.I * (⟪bHat, kPerp⟫_ℝ : ℂ)) *
          ((-(Real.besselK 0 (|wHat₁| * ‖bHat‖) / (2 * Real.pi)) : ℝ) : ℂ) +
        (((|wHat₁| * ‖bHat‖) * Real.besselK 1 (|wHat₁| * ‖bHat‖) / (2 * Real.pi) : ℝ) : ℂ)) := by
  rw [masterJ₄_eq_exp_mul_masterJ₁_add_masterJ₂ hb hw, masterJ₁_d2 hb hw, masterJ₂_d2 hb hw]

/-- Consistency check: at `n₁ = 2, n₂ = 0, n₃ = 0, wHat₂ = 1` in `d = 2`, the Schwinger
representation `transverseFourierIntegral` equals the convergent raw 2D Bochner integral
`fourier_2d_inv_sq_add_one_sq` (`appA_BoundarySoft.tex:105-108`). -/
theorem transverseFourierIntegral_twoZero_d2 {bHat kPerp : EuclideanSpace ℝ (Fin 2)}
    (hb : bHat ≠ 0) (wHat₁ : ℝ) :
    transverseFourierIntegral bHat kPerp wHat₁ 1 2 0 0 =
      ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ q : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * (⟪bHat, q⟫_ℝ : ℂ)) / ((‖q‖ ^ 2 + 1 : ℂ) ^ 2) := by
  rw [fourier_2d_inv_sq_add_one_sq hb]
  unfold transverseFourierIntegral
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one]
  simp only [show (0 : ℤ) ≤ 0 by decide, show (0 : ℤ) < 2 by decide,
    show ¬(0 : ℤ) < 0 by decide, show (2 : ℤ).toNat = 2 by rfl,
    show (-0 : ℤ).toNat = 0 by rfl, ite_true, ite_false, Nat.cast_ofNat, hG2,
    Complex.ofReal_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, even_two,
    Even.neg_one_pow, div_one, one_mul]
  have hcongr : ∫ α in Ioi (0 : ℝ), (α : ℂ) * schwingerGauss1 bHat 1 0 α =
      ∫ α in Ioi (0 : ℝ), (((4 * Real.pi)⁻¹ *
        Real.exp (-α - ‖bHat‖ ^ 2 / (4 * α)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
    rw [schwingerGauss1_zero_eq bHat 1 hα, ← Complex.ofReal_mul]; congr 1
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, one_pow, mul_one]
    field_simp [Real.pi_ne_zero, hα.ne']
    congr 1; ring
  rw [hcongr, setIntegral_Ioi_ofReal, integral_const_mul,
    integral_schwinger_besselK_one (norm_pos_iff.mpr hb)]
  push_cast; ring

/-- Joint physical non-vacuity of `masterJ₁`–`masterJ₄` (`eq:startingBasis`, `eq:relationB1B2`):
at the concrete 2D point `bHat = ![1, 0]`, `kPerp = ![0, 1]`, `wHat₁ = 1`, `wHat₂ = 2`, all
standing hypotheses hold and every master integral `J₁, J₂, J₃, J₄` is strictly nonzero. -/
theorem masterJ_nonvacuous :
    let bV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let kV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    bV ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧
      masterJ₁ bV kV 2 ≠ 0 ∧ masterJ₂ bV kV 2 ≠ 0 ∧
      masterJ₃ bV kV 1 ≠ 0 ∧ masterJ₄ bV kV 1 ≠ 0 := by
  intro bV kV
  have hb : bV ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [bV] at h0
  have hbnorm_sq : ‖bV‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [bV, Fin.sum_univ_two]
  have hbnorm : ‖bV‖ = 1 := by nlinarith [norm_nonneg bV, hbnorm_sq]
  have hbk : ⟪bV, kV⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [bV, kV, RCLike.inner_apply]
  have hK0_2 : 0 < Real.besselK 0 2 := Real.besselK_pos 0 (by norm_num)
  have hK1_2 : 0 < Real.besselK 1 2 := Real.besselK_pos 1 (by norm_num)
  have hK0_1 : 0 < Real.besselK 0 1 := Real.besselK_pos 0 one_pos
  have hK1_1 : 0 < Real.besselK 1 1 := Real.besselK_pos 1 one_pos
  refine ⟨hb, one_ne_zero, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [masterJ₁_d2 hb (by norm_num), hbnorm]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one, ne_eq, Complex.ofReal_eq_zero,
      neg_eq_zero, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self,
      or_false]
    exact hK0_2.ne'
  · rw [masterJ₂_d2 hb (by norm_num), hbnorm]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one, ne_eq, Complex.ofReal_eq_zero,
      div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self, or_false,
      false_or]
    exact hK1_2.ne'
  · rw [masterJ₃_d2 hb one_ne_zero, hbnorm, hbk]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, abs_one, mul_one, ne_eq,
      Complex.ofReal_eq_zero, neg_eq_zero, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
      Real.pi_ne_zero, or_self, or_false]
    exact hK0_1.ne'
  · rw [masterJ₄_d2 hb one_ne_zero, hbnorm, hbk]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_mul, zero_add, one_mul,
      abs_one, mul_one, ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff, mul_eq_zero,
      OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self, or_false, one_mul]
    exact hK1_1.ne'

end

end Papers.arxiv_2510_26874
