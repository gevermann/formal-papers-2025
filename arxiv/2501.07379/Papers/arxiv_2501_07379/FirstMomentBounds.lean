module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.BootstrapFixedPoint
public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.MortalityInterpolations
public import Papers.arxiv_2501_07379.ShiftedMoments

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.MomentEquations
import Papers.arxiv_2501_07379.ReproductionMoments

/-!
# First Shifted Moment Remainder, ODE, and Envelope Estimates

This module formalizes the second-order Taylor remainder `firstMomentRem` (`F₁(t)`), the rescaled
ODE remainder `scaledFirstMomentRem` (`F̃₁(t)`), continuity, polynomial moment bounds, the
uniform `O(ε ^ (1 - δ))` lower bound on `rawBootstrapH1`, and the `O(K₁ H₁)` bootstrap bound on
`|F̃₁(t)|` for `arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually
reproducing interacting populations with time-dependent birth and mortality rates*, by Manh Hong
Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main definitions and results

* `firstMomentRem`, `scaledFirstMomentRem`: first-moment Taylor remainder `F₁` and rescaled
  remainder `F̃₁`.
* `firstMomentRem_eq_integral_cube`, `firstMomentRem_eq_sub`, `scaledFirstMomentRem_eq_sub`:
  equivalent integral and algebraic representations of `F₁` and `F̃₁`.
* `continuousOn_firstMomentRem_Icc`, `continuousOn_scaledFirstMomentRem_Icc`,
  `continuousOn_scaledFirstMomentRem`, `hasDerivWithinAt_meanTrait_shifted`: continuity and shifted
  first-moment ODE `(meanTrait (traitDist n))'(t) = -∂ₓm(M₁ t - X t, t) - F̃₁(t)`.
* `abs_firstMomentRem_le`, `rawBootstrapH1_minConst_pos`, `rawBootstrapH1_ge_min_const_rpow`,
  `firstMomentRawConst`, `firstMomentBoundConst`, `abs_scaledFirstMomentRem_le`,
  `abs_scaledFirstMomentRem_le_of_rawBootstrapH1`: moment bounds on `F₁`, uniform `ε^(1 - δ)`
  lower bound on `H₁`, and `|F̃₁(t)| ≤ firstMomentBoundConst * K₁ * H₁(t)`.
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Set
open scoped Topology

/-- Second-order Taylor remainder `F₁(t)` in the first shifted moment equation. -/
noncomputable def firstMomentRem (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let q := traitDist n
  let M₁tilde := shiftedMean q X t
  (∫ y, (y - M₁tilde) ^ 2 * (y * taylorRemainder2 (fun z ↦ m z t) M₁tilde y) *
      shiftedDist q X y t) -
    (∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
      shiftedDist q X y t) * M₁tilde

/-- Unapplied definitional equality for `firstMomentRem`. -/
theorem firstMomentRem_def :
    firstMomentRem = fun m X n t ↦
      let q := traitDist n
      let M₁tilde := shiftedMean q X t
      (∫ y, (y - M₁tilde) ^ 2 * (y * taylorRemainder2 (fun z ↦ m z t) M₁tilde y) *
          shiftedDist q X y t) -
        (∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t) * M₁tilde := by rfl

/-- Pointwise evaluation of `firstMomentRem`. -/
@[simp]
theorem firstMomentRem_apply (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (t : ℝ) :
    firstMomentRem m X n t =
      (∫ y, (y - shiftedMean (traitDist n) X t) ^ 2 *
          (y * taylorRemainder2 (fun z ↦ m z t) (shiftedMean (traitDist n) X t) y) *
          shiftedDist (traitDist n) X y t) -
        (∫ y, (y - shiftedMean (traitDist n) X t) ^ 2 *
          taylorRemainder2 (fun z ↦ m z t) (shiftedMean (traitDist n) X t) y *
          shiftedDist (traitDist n) X y t) * shiftedMean (traitDist n) X t := by rfl

/-- Rescaled remainder `F̃₁(t) = (F₁(t) + ∂ₓm(M̃₁(t), t)(M₂^c(t) - ε²)) / ε²` in the shifted mean
trait ODE. -/
noncomputable def scaledFirstMomentRem (ε : ℝ) (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (firstMomentRem m X n t +
    deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) *
      (centralMoment (traitDist n) 2 t - ε ^ 2)) / ε ^ 2

/-- Unapplied definitional equality for `scaledFirstMomentRem`. -/
theorem scaledFirstMomentRem_def :
    scaledFirstMomentRem = fun ε m X n t ↦
      (firstMomentRem m X n t +
        deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) *
          (centralMoment (traitDist n) 2 t - ε ^ 2)) / ε ^ 2 := by rfl

/-- Pointwise evaluation of `scaledFirstMomentRem`. -/
@[simp]
theorem scaledFirstMomentRem_apply (ε : ℝ) (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (t : ℝ) :
    scaledFirstMomentRem ε m X n t =
      (firstMomentRem m X n t +
        deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) *
          (centralMoment (traitDist n) 2 t - ε ^ 2)) / ε ^ 2 := by rfl

/-- Cubic-difference integral representation of `firstMomentRem`. -/
theorem firstMomentRem_eq_integral_cube
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    firstMomentRem m X n t =
      ∫ y, (y - shiftedMean (traitDist n) X t) ^ 3 *
        taylorRemainder2 (fun z ↦ m z t) (shiftedMean (traitDist n) X t) y *
        shiftedDist (traitDist n) X y t := by
  let q := traitDist n
  let M₁tilde := shiftedMean q X t
  have h1 : Integrable (fun y ↦ (y - M₁tilde) ^ 2 *
      (y * taylorRemainder2 (fun z ↦ m z t) M₁tilde y) * shiftedDist q X y t) := by
    have ha := integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
      hsol hreg hH0 hH1 hH2 hH3 ht 1
    have hb := integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
      hsol hreg hH0 hH1 hH2 hH3 ht 0
    refine (ha.add (hb.const_mul M₁tilde)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply, q, M₁tilde]
    rw [show (1 + 2 : ℕ) = 3 by rfl, show (0 + 2 : ℕ) = 2 by rfl]; ring
  have h0 : Integrable (fun y ↦ (y - M₁tilde) ^ 2 *
      taylorRemainder2 (fun z ↦ m z t) M₁tilde y * shiftedDist q X y t) := by
    simpa only [zero_add] using integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
      hsol hreg hH0 hH1 hH2 hH3 ht 0
  rw [firstMomentRem_apply, ← integral_mul_const, ← integral_sub h1 (h0.mul_const _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only [q, M₁tilde]; ring)

/-- Algebraic identity expressing `firstMomentRem` without second derivatives of `m`. -/
theorem firstMomentRem_eq_sub
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    firstMomentRem m X n t =
      ((∫ x, x * m (x - X t) t * traitDist n x t) -
        (∫ y, m (y - X t) t * traitDist n y t) * meanTrait (traitDist n) t) -
        deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) *
          centralMoment (traitDist n) 2 t := by
  let q := traitDist n
  let Q := fun y ↦ shiftedDist q X y t
  let M₁tilde := shiftedMean q X t
  let f : ℝ → ℝ := fun z ↦ m z t
  have hf2 : ContDiff ℝ 2 f := ((hasMortalityRegularity_iff.mp hreg).1 t ht).of_le (by norm_num)
  obtain ⟨hQ_sum, hQ_mean, hQ_c1, hQ_c2, _, hQ_yc⟩ := shiftedDist_moment_identities hsol X ht
  have hQ_int := integrable_shiftedDist hsol X ht
  have hQ1 : Integrable (fun y ↦ y * Q y) := by
    simpa only [sub_zero, pow_one] using integrable_sub_pow_mul_of_le hQ_int
      (integrable_pow_abs_mul_shiftedDist hsol X 1 ht) 0 (j := 1) le_rfl
  have hQ_sub1 : Integrable (fun y ↦ (y - M₁tilde) * Q y) := by
    simpa only [pow_one] using integrable_sub_pow_mul_of_le hQ_int
      (integrable_pow_abs_mul_shiftedDist hsol X 1 ht) M₁tilde (j := 1) le_rfl
  have hQ_sub2 := integrable_sub_pow_mul_of_le hQ_int
    (integrable_pow_abs_mul_shiftedDist hsol X 2 ht) M₁tilde (j := 2) le_rfl
  have hQ_y_sub1 : Integrable (fun y ↦ y * (y - M₁tilde) * Q y) := by
    have heq : (fun y ↦ y * (y - M₁tilde) * Q y) =
        fun y ↦ (y - M₁tilde) ^ 2 * Q y + M₁tilde * ((y - M₁tilde) * Q y) := by ext y; ring
    rw [heq]; exact hQ_sub2.add (hQ_sub1.const_mul _)
  have hQ_r1 : Integrable (fun y ↦ (y - M₁tilde) ^ 2 *
      (y * taylorRemainder2 f M₁tilde y) * Q y) := by
    have ha := integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
      hsol hreg hH0 hH1 hH2 hH3 ht 1
    have hb := integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
      hsol hreg hH0 hH1 hH2 hH3 ht 0
    refine (ha.add (hb.const_mul M₁tilde)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply, q, Q, M₁tilde, f]
    rw [show (1 + 2 : ℕ) = 3 by rfl, show (0 + 2 : ℕ) = 2 by rfl]; ring
  have h1 : (∫ y, y * m y t * Q y) =
      f M₁tilde * M₁tilde + deriv f M₁tilde * centralMoment q 2 t +
        ∫ y, (y - M₁tilde) ^ 2 * (y * taylorRemainder2 f M₁tilde y) * Q y := by
    have hrew : (fun y ↦ y * m y t * Q y) =
        fun y ↦ f M₁tilde * (y * Q y) + deriv f M₁tilde * (y * (y - M₁tilde) * Q y) +
          (y - M₁tilde) ^ 2 * (y * taylorRemainder2 f M₁tilde y) * Q y := by
      ext y; change y * f y * Q y = _
      rw [eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hf2 M₁tilde y]; ring
    have ha1 : Integrable (fun y ↦ f M₁tilde * (y * Q y)) := hQ1.const_mul _
    have ha2 : Integrable (fun y ↦ deriv f M₁tilde * (y * (y - M₁tilde) * Q y)) :=
      hQ_y_sub1.const_mul _
    have ha12 : Integrable
        (fun y ↦ f M₁tilde * (y * Q y) + deriv f M₁tilde * (y * (y - M₁tilde) * Q y)) :=
      ha1.add ha2
    rw [hrew, integral_add ha12 hQ_r1, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul, hQ_mean, hQ_yc]
  have h0 := integral_mortality_mul_shiftedDist_eq hsol hreg hH0 hH1 hH2 hH3 ht
  dsimp only at h0
  rw [integral_mul_mortality_shift_sub hsol hreg hH0 hH1 hH2 hH3 ht]
  dsimp only [q, Q, M₁tilde, f] at h1 h0 ⊢
  rw [h1, h0, firstMomentRem_apply]; ring

/-- Algebraic identity expressing `scaledFirstMomentRem` without second derivatives of `m`. -/
theorem scaledFirstMomentRem_eq_sub
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    scaledFirstMomentRem ε m X n t =
      ((∫ x, x * m (x - X t) t * traitDist n x t) -
        (∫ y, m (y - X t) t * traitDist n y t) * meanTrait (traitDist n) t) / ε ^ 2 -
        deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) := by
  have hε : 0 < ε := (isSingleSpeciesSolution_iff.mp hsol).1
  rw [scaledFirstMomentRem_apply, firstMomentRem_eq_sub hsol hreg hH0 hH1 hH2 hH3 ht]
  field_simp [hε.ne']; ring

/-- Continuity of `firstMomentRem m X n` on `[0, T]`. -/
theorem continuousOn_firstMomentRem_Icc
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (firstMomentRem m X n) (Icc 0 T) := by
  have h1 := continuousOn_integral_poly_mortality_traitDist_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
    (φ := fun x ↦ x) continuous_id (C_φ := 1) (d := 1) zero_le_one fun x ↦ by simp [pow_one]
  have h0' : ContinuousOn (fun t ↦ ∫ x, m (x - X t) t * traitDist n x t) (Icc 0 T) :=
    (continuousOn_integral_poly_mortality_traitDist_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
      (φ := fun _ ↦ (1 : ℝ)) continuous_const (C_φ := 1) (d := 0) zero_le_one
      fun _ ↦ by simp).congr fun _ _ ↦ by simp only [one_mul]
  have hm_mean : ContinuousOn (meanTrait (traitDist n)) (Icc 0 T) :=
    (continuousOn_meanTrait hsol).mono Icc_subset_Ici_self
  have hd_sh := continuousOn_deriv_shiftedMean_Icc hsol hreg hX
  have hm2 : ContinuousOn (centralMoment (traitDist n) 2) (Icc 0 T) :=
    (continuousOn_centralMoment hsol 2).mono Icc_subset_Ici_self
  refine ((h1.sub (h0'.mul hm_mean)).sub (hd_sh.mul hm2)).congr fun t ht ↦ ?_
  exact firstMomentRem_eq_sub hsol hreg hH0 hH1 hH2 hH3 ht.1

/-- Continuity of `scaledFirstMomentRem ε m X n` on `[0, T]`. -/
theorem continuousOn_scaledFirstMomentRem_Icc
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (scaledFirstMomentRem ε m X n) (Icc 0 T) := by
  have hc1 := continuousOn_firstMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
  have hd_sh := continuousOn_deriv_shiftedMean_Icc hsol hreg hX
  have hm2 : ContinuousOn (centralMoment (traitDist n) 2) (Icc 0 T) :=
    (continuousOn_centralMoment hsol 2).mono Icc_subset_Ici_self
  exact ((hc1.add (hd_sh.mul (hm2.sub continuousOn_const))).div_const (ε ^ 2)).congr
    fun _ _ ↦ rfl

/-- Continuity of `scaledFirstMomentRem ε m X n` on `[0, ∞)`. -/
theorem continuousOn_scaledFirstMomentRem
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Ici 0)) :
    ContinuousOn (scaledFirstMomentRem ε m X n) (Ici 0) :=
  continuousOn_Ici_of_Icc fun _ hT ↦
    continuousOn_scaledFirstMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3
      (hX.mono Icc_subset_Ici_self)

/-- Shifted first-moment ODE `(meanTrait (traitDist n))'(t) = -∂ₓm(M₁ t - X t, t) - F̃₁(t)` on
`[0, T)`. -/
theorem hasDerivWithinAt_meanTrait_shifted
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n) (hT : 0 ≤ T)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (meanTrait (traitDist n))
      (-deriv (fun x ↦ m x t) (meanTrait (traitDist n) t - X t) -
        scaledFirstMomentRem ε m X n t) (Ici 0) t := by
  have hε : 0 < ε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hr : ContinuousOn r (Icc 0 T) := (isBirthDominating_iff.mp hH2).2.1.mono Icc_subset_Ici_self
  refine (hasDerivWithinAt_meanTrait hsol hT hr (continuousOn_shiftedMortality hreg hX)
    (exists_poly_bound_shiftedMortality hT hreg hH0 hH1 hH2 hH3 hX) ht).congr_deriv ?_
  rw [scaledFirstMomentRem_eq_sub hsol hreg hH0 hH1 hH2 hH3 ht.1, shiftedMean_apply]
  field_simp [hε.ne']; ring

/-- Polynomial moment bound on `|firstMomentRem m X n t|`. -/
theorem abs_firstMomentRem_le
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    |firstMomentRem m X n t| ≤
      mortalityRem2Bound L r_L A_m p *
        ((1 + |shiftedMean (traitDist n) X t| ^ p) * absCentralMoment (traitDist n) 3 t +
          absCentralMoment (traitDist n) (3 + p) t) := by
  rw [firstMomentRem_eq_integral_cube hsol hreg hH0 hH1 hH2 hH3 ht]
  simpa using abs_integral_sub_pow_mul_taylorRemainder2_le hsol hreg hH0 hH1 hH2 hH3 ht 1

/-- Positivity of the uniform lower-bound coefficient for `rawBootstrapH1`. -/
theorem rawBootstrapH1_minConst_pos {η r_L : ℝ} (hη : 0 < η) (hrL : 0 < r_L) :
    0 < min (1 / 3 : ℝ) ((1 / 4) * (1 - Real.exp (-(r_L / (2 * η))))) := by
  have hexp_lt : Real.exp (-(r_L / (2 * η))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hrL (mul_pos two_pos hη)))
  exact lt_min (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hexp_lt))

/-- Uniform `O(ε ^ (1 - δ))` lower bound on `rawBootstrapH1` valid for all `t ≥ 0` whenever
`H₂ ≥ 1`. -/
theorem rawBootstrapH1_ge_min_const_rpow {ε η r_L δ t : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1) (hη : 0 < η) (hrL : 0 < r_L)
    (_hδ0 : 0 < δ) (hδ1 : δ < 1) (ht : 0 ≤ t) {H₂ : ℝ → ℝ}
    (hH₂_cont : ContinuousOn H₂ (Icc 0 t)) (hH₂_ge : ∀ s ∈ Icc 0 t, 1 ≤ H₂ s) :
    min (1 / 3 : ℝ) ((1 / 4) * (1 - Real.exp (-(r_L / (2 * η))))) * ε ^ (1 - δ) ≤
      rawBootstrapH1 ε η r_L δ H₂ t := by
  have hrpow_pos : 0 < ε ^ (1 - δ) := Real.rpow_pos_of_pos hε (1 - δ)
  have hrpow_le : ε ^ (1 - δ) ≤ 1 := Real.rpow_le_one hε.le hε_le (by linarith)
  have hexp_ge_third : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) h1
  rw [rawBootstrapH1_apply]
  by_cases hsmall : t ≤ ε ^ 2 / η
  · have harg : -1 ≤ -(η / ε ^ 2) * t := by
      have h1 : (η / ε ^ 2) * t ≤ (η / ε ^ 2) * (ε ^ 2 / η) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      have h2 : (η / ε ^ 2) * (ε ^ 2 / η) = 1 := by field_simp [hη.ne', hε.ne']
      linarith
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(η / ε ^ 2) * t) :=
      hexp_ge_third.trans (Real.exp_le_exp.mpr harg)
    have hint_nn : 0 ≤ ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
        ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg ht fun s hs ↦ by
          have := hH₂_ge s hs; positivity))
    calc min (1 / 3 : ℝ) ((1 / 4) * (1 - Real.exp (-(r_L / (2 * η))))) * ε ^ (1 - δ)
        ≤ (1 / 3 : ℝ) * 1 := mul_le_mul (min_le_left _ _) hrpow_le hrpow_pos.le (by norm_num)
      _ ≤ Real.exp (-(η / ε ^ 2) * t) + _ := by linarith
  · push Not at hsmall
    set a : ℝ := r_L / (2 * ε ^ 2)
    have ha_pos : 0 < a := by positivity
    have hint_ge : (∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s))) ≤
        ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-a * (t - s)) := by
      refine intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (((hH₂_cont.pow 2).mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc
          ht) fun s hs ↦ ?_
      have hsq : 1 ≤ H₂ s ^ 2 := by nlinarith [hH₂_ge s hs]
      simpa using mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-a * (t - s))).le
    have heval : (∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s))) = a⁻¹ * (1 - Real.exp (-a * t)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (f := fun s ↦ a⁻¹ * Real.exp (-a * (t - s))) (f' := fun s ↦ Real.exp (-a * (t - s)))
        (fun s _ ↦ by
          have hl : HasDerivAt (fun x ↦ -a * (t - x)) a s := by
            simpa using ((hasDerivAt_id s).const_sub t).const_mul (-a)
          exact (((Real.hasDerivAt_exp _).comp s hl).const_mul a⁻¹).congr_deriv
            (by field_simp [ha_pos.ne']))
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
      rw [hftc, sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]; ring
    have hat_ge : r_L / (2 * η) ≤ a * t := by
      have h1 : a * (ε ^ 2 / η) ≤ a * t := mul_le_mul_of_nonneg_left hsmall.le ha_pos.le
      have h2 : a * (ε ^ 2 / η) = r_L / (2 * η) := by dsimp [a]; field_simp [hε.ne', hη.ne']
      linarith
    have hexp_le : Real.exp (-a * t) ≤ Real.exp (-(r_L / (2 * η))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hprod_ge : 1 - Real.exp (-(r_L / (2 * η))) ≤
        a * ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-a * (t - s)) := by
      calc 1 - Real.exp (-(r_L / (2 * η))) ≤ 1 - Real.exp (-a * t) := by linarith
        _ = a * (a⁻¹ * (1 - Real.exp (-a * t))) := by field_simp [ha_pos.ne']
        _ = a * ∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s)) := by rw [heval]
        _ ≤ a * ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-a * (t - s)) :=
            mul_le_mul_of_nonneg_left hint_ge ha_pos.le
    calc min (1 / 3 : ℝ) ((1 / 4) * (1 - Real.exp (-(r_L / (2 * η))))) * ε ^ (1 - δ)
        ≤ (1 / 4) * (1 - Real.exp (-(r_L / (2 * η)))) * ε ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hrpow_pos.le
      _ ≤ Real.exp (-(η / ε ^ 2) * t) + _ := by
          nlinarith [hrpow_pos, Real.exp_pos (-(η / ε ^ 2) * t)]

/-- Raw constant in the `|F₁| / ε² ≤ firstMomentRawConst * K₂ * ε` estimate. -/
noncomputable def firstMomentRawConst (L r_L A_m : ℝ) (p : ℕ) : ℝ :=
  3 * mortalityRem2Bound L r_L A_m p * (2 + L ^ p)

/-- Unapplied definitional equality for `firstMomentRawConst`. -/
theorem firstMomentRawConst_def :
    firstMomentRawConst = fun L r_L A_m p ↦ 3 * mortalityRem2Bound L r_L A_m p * (2 + L ^ p) := by
  rfl

/-- Pointwise evaluation of `firstMomentRawConst`. -/
@[simp]
theorem firstMomentRawConst_apply (L r_L A_m : ℝ) (p : ℕ) :
    firstMomentRawConst L r_L A_m p = 3 * mortalityRem2Bound L r_L A_m p * (2 + L ^ p) := by rfl

/-- Positivity of `firstMomentRawConst` for positive parameters. -/
theorem firstMomentRawConst_pos {L r_L A_m : ℝ} {p : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < firstMomentRawConst L r_L A_m p := by
  rw [firstMomentRawConst_apply]
  have := mortalityRem2Bound_pos (p := p) hL hrL hAm; positivity

/-- Uniform `(ε, t, K₁, K₂)`-independent constant bounding `|F̃₁(t)| / (K₁ H₁(t))`. -/
noncomputable def firstMomentBoundConst (L r_L A_m : ℝ) (p : ℕ) : ℝ :=
  mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) + 1

/-- Unapplied definitional equality for `firstMomentBoundConst`. -/
theorem firstMomentBoundConst_def :
    firstMomentBoundConst =
      fun L r_L A_m p ↦ mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) + 1 := by rfl

/-- Pointwise evaluation of `firstMomentBoundConst`. -/
@[simp]
theorem firstMomentBoundConst_apply (L r_L A_m : ℝ) (p : ℕ) :
    firstMomentBoundConst L r_L A_m p =
      mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) + 1 := by rfl

/-- Positivity of `firstMomentBoundConst` for positive parameters. -/
theorem firstMomentBoundConst_pos {L r_L A_m : ℝ} {p : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < firstMomentBoundConst L r_L A_m p := by
  rw [firstMomentBoundConst_apply]
  have := mortalityD1Bound_pos (p := p) hL hrL hAm; positivity

private lemma centralMoment_two_le_of_abs_sub_sq {q : ℝ → ℝ → ℝ} {t ε K₁ H₁ H₂ : ℝ}
    (hK₁ : 1 ≤ K₁) (hH₁₂ : 1 + H₁ ≤ H₂)
    (hM2 : |centralMoment q 2 t - ε ^ 2| ≤ K₁ * ε ^ 2 * H₁) :
    centralMoment q 2 t ≤ K₁ * ε ^ 2 * H₂ := by
  have h1 := (abs_le.mp hM2).2
  have heps : ε ^ 2 ≤ K₁ * ε ^ 2 := le_mul_of_one_le_left (sq_nonneg ε) hK₁
  calc centralMoment q 2 t ≤ ε ^ 2 + K₁ * ε ^ 2 * H₁ := by linarith
    _ ≤ K₁ * ε ^ 2 + K₁ * ε ^ 2 * H₁ := by linarith
    _ = K₁ * ε ^ 2 * (1 + H₁) := by ring
    _ ≤ K₁ * ε ^ 2 * H₂ := mul_le_mul_of_nonneg_left hH₁₂ (by positivity)

/-- Uniform `|F̃₁(t)| ≤ firstMomentBoundConst * K₁ * H₁(t)` bound under bootstrap estimates. -/
theorem abs_scaledFirstMomentRem_le
    {ε κ L A₀ r_L A_m K₁ K₂ c₀ δ H₁ H₂ : ℝ} {p k₀ : ℕ}
    {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m)
    {t : ℝ} (ht : 0 ≤ t) (hε_le : ε ≤ 1)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂_ge : 1 ≤ H₂) (hH₂_le : H₂ ≤ 3)
    (hH₁_nn : 0 ≤ H₁) (hH₁₂ : 1 + H₁ ≤ H₂) (_hc₀ : 0 < c₀) (hH₁_ge : c₀ * ε ^ (1 - δ) ≤ H₁)
    (hε_small : firstMomentRawConst L r_L A_m p * K₂ * ε ^ δ ≤ c₀)
    (hk₀_ge : p + 4 ≤ 2 * k₀) (hlag : |shiftedMean (traitDist n) X t| ≤ L)
    (hM2 : |centralMoment (traitDist n) 2 t - ε ^ 2| ≤ K₁ * ε ^ 2 * H₁)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |scaledFirstMomentRem ε m X n t| ≤ firstMomentBoundConst L r_L A_m p * K₁ * H₁ := by
  have hε : 0 < ε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hp : 1 < p := (hasThirdDerivPolyGrowth_iff.mp hH3).1
  have hk₀_gt1 : 1 < k₀ := by omega
  have hq_int := integrable_traitDist hsol ht
  have hq_nn := traitDist_nonneg hsol ht
  have hq2k := integrable_pow_abs_mul_traitDist hsol (2 * k₀) ht
  have hM2_le := centralMoment_two_le_of_abs_sub_sq hK₁ hH₁₂ hM2
  have hM3 := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 3) (by omega) (by omega) hq2k hM2_le hM2k
  have hM3p := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 3 + p) (by omega) (by omega) hq2k hM2_le hM2k
  have hε_p : ε ^ (3 + p) ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hK₂_nn : 0 ≤ K₂ := by linarith
  have hL := (isMortalityLocallyConvex_iff.mp hH1).1
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hAm := (hasThirdDerivPolyGrowth_iff.mp hH3).2.1
  have hrem_nn : 0 ≤ mortalityRem2Bound L r_L A_m p := (mortalityRem2Bound_pos hL hrL hAm).le
  have hd1_nn : 0 ≤ mortalityD1Bound L r_L A_m p := (mortalityD1Bound_pos hL hrL hAm).le
  have hF1_raw : |firstMomentRem m X n t| ≤ firstMomentRawConst L r_L A_m p * K₂ * ε ^ 3 := by
    have hLp := pow_le_pow_left₀ (abs_nonneg _) hlag p
    have h3' := hM3.trans (mul_le_mul_of_nonneg_left hH₂_le (by positivity))
    have h3p' : absCentralMoment (traitDist n) (3 + p) t ≤ K₂ * ε ^ 3 * 3 :=
      hM3p.trans (mul_le_mul (mul_le_mul_of_nonneg_left hε_p hK₂_nn) hH₂_le
        (by linarith) (by positivity))
    have hsum : (1 + |shiftedMean (traitDist n) X t| ^ p) * absCentralMoment (traitDist n) 3 t +
          absCentralMoment (traitDist n) (3 + p) t ≤
        (1 + L ^ p) * (K₂ * ε ^ 3 * 3) + K₂ * ε ^ 3 * 3 :=
      add_le_add (mul_le_mul (by linarith) h3' (absCentralMoment_nonneg hq_nn 3)
        (by positivity)) h3p'
    rw [firstMomentRawConst_apply]
    calc |firstMomentRem m X n t|
        ≤ mortalityRem2Bound L r_L A_m p * ((1 + L ^ p) * (K₂ * ε ^ 3 * 3) + K₂ * ε ^ 3 * 3) :=
          (abs_firstMomentRem_le hsol hreg hH0 hH1 hH2 hH3 ht).trans
            (mul_le_mul_of_nonneg_left hsum hrem_nn)
      _ = _ := by ring
  have hF1_div : |firstMomentRem m X n t| / ε ^ 2 ≤ K₁ * H₁ := by
    have h1 : |firstMomentRem m X n t| / ε ^ 2 ≤ firstMomentRawConst L r_L A_m p * K₂ * ε :=
      (div_le_div_of_nonneg_right hF1_raw (sq_nonneg ε)).trans_eq (by field_simp [hε.ne'])
    have hε_eq : ε = ε ^ δ * ε ^ (1 - δ) := by
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ = ε ^ (δ + (1 - δ)) := by congr 1; ring
        _ = ε ^ δ * ε ^ (1 - δ) := Real.rpow_add hε δ (1 - δ)
    have h2 : firstMomentRawConst L r_L A_m p * K₂ * ε ≤ H₁ := by
      calc firstMomentRawConst L r_L A_m p * K₂ * ε
          = (firstMomentRawConst L r_L A_m p * K₂ * ε ^ δ) * ε ^ (1 - δ) := by
            conv_lhs => rw [hε_eq]
            ring
        _ ≤ c₀ * ε ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right hε_small (Real.rpow_pos_of_pos hε (1 - δ)).le
        _ ≤ H₁ := hH₁_ge
    calc |firstMomentRem m X n t| / ε ^ 2 ≤ H₁ := h1.trans h2
      _ = 1 * H₁ := (one_mul H₁).symm
      _ ≤ K₁ * H₁ := mul_le_mul_of_nonneg_right hK₁ hH₁_nn
  have hd1_term : |deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) *
      (centralMoment (traitDist n) 2 t - ε ^ 2)| / ε ^ 2 ≤
      mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) * K₁ * H₁ := by
    have hd1 := abs_deriv_mortality_le hreg hH0 hH1 hH2 hH3 ht (shiftedMean (traitDist n) X t)
    have hpow := add_le_add hlag (pow_le_pow_left₀ (abs_nonneg _) hlag (p + 1))
    have hprod := mul_le_mul (hd1.trans (mul_le_mul_of_nonneg_left hpow hd1_nn)) hM2
      (abs_nonneg _) (mul_nonneg hd1_nn (by positivity))
    rw [abs_mul]
    exact (div_le_div_of_nonneg_right hprod (sq_nonneg ε)).trans_eq (by field_simp [hε.ne'])
  rw [scaledFirstMomentRem_apply, abs_div, abs_of_pos (sq_pos_of_pos hε)]
  have htri : |firstMomentRem m X n t +
      deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) *
        (centralMoment (traitDist n) 2 t - ε ^ 2)| / ε ^ 2 ≤
      |firstMomentRem m X n t| / ε ^ 2 +
        |deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t) *
          (centralMoment (traitDist n) 2 t - ε ^ 2)| / ε ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) (sq_nonneg ε)
  rw [firstMomentBoundConst_apply]; linarith

/-- Specialization of `abs_scaledFirstMomentRem_le` to `H₁ = rawBootstrapH1 ε η r_L δ H₂`. -/
theorem abs_scaledFirstMomentRem_le_of_rawBootstrapH1
    {ε κ η L A₀ r_L A_m K₁ K₂ δ : ℝ} {p k₀ : ℕ}
    {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X H₂ : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m)
    {t : ℝ} (ht : 0 ≤ t) (hε_le : ε ≤ 1) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (hH₂_cont : ContinuousOn H₂ (Icc 0 t)) (hH₂_bd : ∀ s ∈ Icc 0 t, 1 ≤ H₂ s ∧ H₂ s ≤ 3)
    (hH₁₂ : 1 + rawBootstrapH1 ε η r_L δ H₂ t ≤ H₂ t)
    (hε_small : firstMomentRawConst L r_L A_m p * K₂ * ε ^ δ ≤
      min (1 / 3 : ℝ) ((1 / 4) * (1 - Real.exp (-(r_L / (2 * η))))))
    (hk₀_ge : p + 4 ≤ 2 * k₀) (hlag : |shiftedMean (traitDist n) X t| ≤ L)
    (hM2 : |centralMoment (traitDist n) 2 t - ε ^ 2| ≤
      K₁ * ε ^ 2 * rawBootstrapH1 ε η r_L δ H₂ t)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂ t) :
    |scaledFirstMomentRem ε m X n t| ≤
      firstMomentBoundConst L r_L A_m p * K₁ * rawBootstrapH1 ε η r_L δ H₂ t := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hrL := (isBirthDominating_iff.mp hH2).1
  exact abs_scaledFirstMomentRem_le hsol hreg hH0 hH1 hH2 hH3 ht hε_le hK₁ hK₁₂
    (hH₂_bd t ⟨ht, le_rfl⟩).1 (hH₂_bd t ⟨ht, le_rfl⟩).2
    (rawBootstrapH1_nonneg hε hrL.le ht H₂) hH₁₂ (rawBootstrapH1_minConst_pos hη hrL)
    (rawBootstrapH1_ge_min_const_rpow hε hε_le hη hrL hδ0 hδ1 ht hH₂_cont
      fun s hs ↦ (hH₂_bd s hs).1)
    hε_small hk₀_ge hlag hM2 hM2k

end Papers.arxiv_2501_07379
