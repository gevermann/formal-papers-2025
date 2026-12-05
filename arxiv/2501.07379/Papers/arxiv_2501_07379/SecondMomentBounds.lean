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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.MomentEquations
import Papers.arxiv_2501_07379.ReproductionMoments

/-!
# Second Central Moment Remainder, ODE, and Strict Bootstrap Estimate

This module formalizes the second central moment remainder `secondMomentRem` (`F₂(t)`), its
continuity, exact Duhamel ODE, second-order Taylor decomposition, polynomial moment bounds, initial
second-moment estimate from `(H4)`, and the strict finite-horizon Duhamel bootstrap inequality
`|M₂^c(t) - ε²| < K₁ ε² H₁(t)` on `[0, T]` for `arXiv:2501.07379` (*Eco-evolutionary dynamics
of trait-structured, sexually reproducing interacting populations with time-dependent birth and
mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold
under standard Lean axioms.

## Main definitions and results

* `secondMomentRem`, `secondMomentRemConst`: second central moment remainder `F₂` and uniform
  bootstrap constant.
* `continuousOn_secondMomentRem_Icc`, `continuousOn_secondMomentRem`,
  `hasDerivWithinAt_centralMoment_two_sub_sq`, `secondMomentRem_eq_taylor`: continuity, ODE for
  `M₂^c - ε²`, and Taylor representation.
* `abs_secondMomentRem_le`, `abs_secondMomentRem_le_of_bootstrap`,
  `centralMoment_two_le_of_even_moment`, `abs_centralMoment_two_sub_sq_lt_on_Icc`: moment bounds
  and strict finite-horizon estimate `|M_c 2 t - ε ^ 2| < K₁ * ε ^ 2 * H₁(t)`.
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Set
open scoped Topology

/-- Remainder `F₂(t)` in the second central moment equation. -/
noncomputable def secondMomentRem (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -((∫ x, m (x - X t) t * (x - meanTrait (traitDist n) t) ^ 2 * traitDist n x t) -
    (∫ y, m (y - X t) t * traitDist n y t) * centralMoment (traitDist n) 2 t)

/-- Unapplied definitional equality for `secondMomentRem`. -/
theorem secondMomentRem_def :
    secondMomentRem = fun m X n t ↦
      -((∫ x, m (x - X t) t * (x - meanTrait (traitDist n) t) ^ 2 * traitDist n x t) -
        (∫ y, m (y - X t) t * traitDist n y t) * centralMoment (traitDist n) 2 t) := by rfl

/-- Pointwise evaluation of `secondMomentRem`. -/
@[simp]
theorem secondMomentRem_apply (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (t : ℝ) :
    secondMomentRem m X n t =
      -((∫ x, m (x - X t) t * (x - meanTrait (traitDist n) t) ^ 2 * traitDist n x t) -
        (∫ y, m (y - X t) t * traitDist n y t) * centralMoment (traitDist n) 2 t) := by rfl

/-- Continuity of `secondMomentRem m X n` on `[0, T]`. -/
theorem continuousOn_secondMomentRem_Icc
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (secondMomentRem m X n) (Icc 0 T) := by
  have hm_mean : ContinuousOn (meanTrait (traitDist n)) (Icc 0 T) :=
    (continuousOn_meanTrait hsol).mono Icc_subset_Ici_self
  have hx2 := continuousOn_integral_poly_mortality_traitDist_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
    (φ := fun x ↦ x ^ 2) (continuous_id.pow 2) (C_φ := 1) (d := 2) zero_le_one
    fun x ↦ by simp [abs_pow]
  have hx1 := continuousOn_integral_poly_mortality_traitDist_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
    (φ := fun x ↦ x) continuous_id (C_φ := 1) (d := 1) zero_le_one fun x ↦ by simp [pow_one]
  have hx0' : ContinuousOn (fun t ↦ ∫ x, m (x - X t) t * traitDist n x t) (Icc 0 T) :=
    (continuousOn_integral_poly_mortality_traitDist_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
      (φ := fun _ ↦ (1 : ℝ)) continuous_const (C_φ := 1) (d := 0) zero_le_one
      fun _ ↦ by simp).congr fun _ _ ↦ by simp only [one_mul]
  have hm2 : ContinuousOn (centralMoment (traitDist n) 2) (Icc 0 T) :=
    (continuousOn_centralMoment hsol 2).mono Icc_subset_Ici_self
  have hterm1 : ContinuousOn
      (fun t ↦ ∫ x, m (x - X t) t * (x - meanTrait (traitDist n) t) ^ 2 * traitDist n x t)
      (Icc 0 T) := by
    refine ((hx2.sub (((continuousOn_const (c := (2 : ℝ))).mul hm_mean).mul hx1)).add
      ((hm_mean.pow 2).mul hx0')).congr fun t ht ↦ ?_
    have hs2 : Integrable (fun x ↦ x ^ 2 * m (x - X t) t * traitDist n x t) :=
      integrable_pow_mul_shiftedMortality_traitDist hsol hreg hH0 hH1 hH2 hH3 ht.1 2
    have hs1 : Integrable (fun x ↦ x * m (x - X t) t * traitDist n x t) := by
      simpa only [pow_one] using
        integrable_pow_mul_shiftedMortality_traitDist hsol hreg hH0 hH1 hH2 hH3 ht.1 1
    have hs0 : Integrable (fun x ↦ m (x - X t) t * traitDist n x t) := by
      simpa only [pow_zero, one_mul] using
        integrable_pow_mul_shiftedMortality_traitDist hsol hreg hH0 hH1 hH2 hH3 ht.1 0
    have hexp :
        (fun x ↦ m (x - X t) t * (x - meanTrait (traitDist n) t) ^ 2 * traitDist n x t) =
          fun x ↦ (x ^ 2 * m (x - X t) t * traitDist n x t -
            (2 * meanTrait (traitDist n) t) * (x * m (x - X t) t * traitDist n x t)) +
            (meanTrait (traitDist n) t) ^ 2 * (m (x - X t) t * traitDist n x t) := by
      ext x; ring
    have ha12 : Integrable (fun x ↦ x ^ 2 * m (x - X t) t * traitDist n x t -
        (2 * meanTrait (traitDist n) t) * (x * m (x - X t) t * traitDist n x t)) :=
      hs2.sub (hs1.const_mul _)
    have ha3 : Integrable
        (fun x ↦ (meanTrait (traitDist n) t) ^ 2 * (m (x - X t) t * traitDist n x t)) :=
      hs0.const_mul _
    rw [hexp, integral_add ha12 ha3, integral_sub hs2 (hs1.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  exact ((hterm1.sub (hx0'.mul hm2)).neg).congr fun _ _ ↦ rfl

/-- Continuity of `secondMomentRem m X n` on `[0, ∞)`. -/
theorem continuousOn_secondMomentRem
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Ici 0)) :
    ContinuousOn (secondMomentRem m X n) (Ici 0) :=
  continuousOn_Ici_of_Icc fun _ hT ↦
    continuousOn_secondMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 (hX.mono Icc_subset_Ici_self)

/-- Exact Duhamel-ready ODE for `centralMoment (traitDist n) 2 - ε ^ 2` on `[0, T)`. -/
theorem hasDerivWithinAt_centralMoment_two_sub_sq
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n) (hT : 0 ≤ T)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ centralMoment (traitDist n) 2 s - ε ^ 2)
      (-(r t / (2 * ε ^ 2)) * (centralMoment (traitDist n) 2 t - ε ^ 2) +
        secondMomentRem m X n t / ε ^ 2) (Ici 0) t := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hr : ContinuousOn r (Icc 0 T) :=
    (isBirthDominating_iff.mp hH2).2.1.mono Icc_subset_Ici_self
  have hd := (hasDerivWithinAt_centralMoment hsol hT hr (continuousOn_shiftedMortality hreg hX)
    (exists_poly_bound_shiftedMortality hT hreg hH0 hH1 hH2 hH3 hX)
    (m := 2) (by norm_num) ht).sub_const (ε ^ 2)
  refine hd.congr_deriv ?_
  have hq_int := integrable_traitDist hsol ht.1
  have hq1 := hsol.integral_traitDist_eq_one ht.1
  have hq_abs1 := integrable_pow_abs_mul_traitDist hsol 1 ht.1
  have hq_abs2 := integrable_pow_abs_mul_traitDist hsol 2 ht.1
  have hxq : Integrable (fun x ↦ x * traitDist n x t) := by
    simpa only [sub_zero, pow_one] using
      integrable_sub_pow_mul_of_le hq_int hq_abs1 0 (j := 1) le_rfl
  have hc1 : centralMoment (traitDist n) (2 - 1) t = 0 := centralMoment_one hq1 hxq
  have hrep := integral_sq_sub_mean_mul_reproductionOp hε hq_int hq1 hq_abs2
  rw [← meanTrait_apply, ← centralMoment_apply] at hrep
  rw [hc1, mul_zero, sub_zero, hrep, secondMomentRem_apply]
  field_simp [hε.ne']; ring

/-- Taylor-remainder decomposition of `secondMomentRem m X n t`. -/
theorem secondMomentRem_eq_taylor
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    let q := traitDist n
    let M₁tilde := shiftedMean q X t
    (-secondMomentRem m X n t) =
      deriv (fun z ↦ m z t) M₁tilde * centralMoment q 3 t +
        (∫ y, (y - M₁tilde) ^ 4 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t) -
        (∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t) * centralMoment q 2 t := by
  intro q M₁tilde
  let Q := fun y ↦ shiftedDist q X y t
  let f : ℝ → ℝ := fun z ↦ m z t
  have hf2 : ContDiff ℝ 2 f := ((hasMortalityRegularity_iff.mp hreg).1 t ht).of_le (by norm_num)
  obtain ⟨_, _, _, hQ_c2, hQ_c3, _⟩ := shiftedDist_moment_identities hsol X ht
  have hQ_int := integrable_shiftedDist hsol X ht
  have hQ_sub2 := integrable_sub_pow_mul_of_le hQ_int
    (integrable_pow_abs_mul_shiftedDist hsol X 2 ht) M₁tilde (j := 2) le_rfl
  have hQ_sub3 := integrable_sub_pow_mul_of_le hQ_int
    (integrable_pow_abs_mul_shiftedDist hsol X 3 ht) M₁tilde (j := 3) le_rfl
  have hQ_r2 := integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
    hsol hreg hH0 hH1 hH2 hH3 ht 2
  have h2 : (∫ y, m y t * (y - M₁tilde) ^ 2 * Q y) =
      f M₁tilde * centralMoment q 2 t + deriv f M₁tilde * centralMoment q 3 t +
        ∫ y, (y - M₁tilde) ^ 4 * taylorRemainder2 f M₁tilde y * Q y := by
    have hrew : (fun y ↦ m y t * (y - M₁tilde) ^ 2 * Q y) =
        fun y ↦ f M₁tilde * ((y - M₁tilde) ^ 2 * Q y) +
          deriv f M₁tilde * ((y - M₁tilde) ^ 3 * Q y) +
          (y - M₁tilde) ^ (2 + 2) * taylorRemainder2 f M₁tilde y * Q y := by
      ext y; change f y * (y - M₁tilde) ^ 2 * Q y = _
      rw [eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hf2 M₁tilde y,
        show (2 + 2 : ℕ) = 4 by rfl]; ring
    have ha1 : Integrable (fun y ↦ f M₁tilde * ((y - M₁tilde) ^ 2 * Q y)) := hQ_sub2.const_mul _
    have ha2 : Integrable (fun y ↦ deriv f M₁tilde * ((y - M₁tilde) ^ 3 * Q y)) :=
      hQ_sub3.const_mul _
    have ha12 : Integrable (fun y ↦ f M₁tilde * ((y - M₁tilde) ^ 2 * Q y) +
        deriv f M₁tilde * ((y - M₁tilde) ^ 3 * Q y)) := ha1.add ha2
    rw [hrew, integral_add ha12 hQ_r2, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul, hQ_c2, hQ_c3]
  have h0 := integral_mortality_mul_shiftedDist_eq hsol hreg hH0 hH1 hH2 hH3 ht
  dsimp only at h0
  have htr2 : (∫ x, m (x - X t) t * (x - meanTrait q t) ^ 2 * q x t) =
      ∫ y, m y t * (y - M₁tilde) ^ 2 * Q y := by
    have h1 : (fun x ↦ m (x - X t) t * (x - meanTrait q t) ^ 2 * q x t) =
        fun x ↦ (x - meanTrait q t) ^ 2 * m (x - X t) t * q x t := by ext x; ring
    have h2' : (fun y ↦ m y t * (y - M₁tilde) ^ 2 * Q y) =
        fun y ↦ (y - M₁tilde) ^ 2 * m y t * Q y := by ext y; ring
    rw [h1, h2']; exact integral_sub_mean_pow_mul_mortality_shift m X q 2 t
  rw [secondMomentRem_apply, neg_neg]
  change (∫ x, m (x - X t) t * (x - meanTrait q t) ^ 2 * q x t) -
      (∫ y, m (y - X t) t * q y t) * centralMoment q 2 t = _
  rw [htr2, integral_mortality_shift_mul m X q t, h2, h0]; ring

/-- Moment bound on `|secondMomentRem m X n t|`. -/
theorem abs_secondMomentRem_le
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    let q := traitDist n
    let M₁tilde := shiftedMean q X t
    |secondMomentRem m X n t| ≤
      mortalityD1Bound L r_L A_m p * (|M₁tilde| + |M₁tilde| ^ (p + 1)) * absCentralMoment q 3 t +
        mortalityRem2Bound L r_L A_m p *
          ((1 + |M₁tilde| ^ p) * absCentralMoment q 4 t + absCentralMoment q (4 + p) t) +
        mortalityRem2Bound L r_L A_m p *
          ((1 + |M₁tilde| ^ p) * centralMoment q 2 t + absCentralMoment q (2 + p) t) *
          centralMoment q 2 t := by
  intro q M₁tilde
  have hq_nn := traitDist_nonneg hsol ht
  have hm2_nn := centralMoment_even_nonneg hq_nn 1
  have htay := secondMomentRem_eq_taylor hsol hreg hH0 hH1 hH2 hH3 ht
  have hd1 := abs_deriv_mortality_le hreg hH0 hH1 hH2 hH3 ht M₁tilde
  have hm3 := abs_centralMoment_le_absCentralMoment q 3 t hq_nn
  have hr4 := abs_integral_sub_pow_mul_taylorRemainder2_le hsol hreg hH0 hH1 hH2 hH3 ht 2
  have hr2 := abs_integral_sub_pow_mul_taylorRemainder2_le hsol hreg hH0 hH1 hH2 hH3 ht 0
  rw [show (2 + 2 : ℕ) = 4 by rfl, show (2 + 2 + p : ℕ) = 4 + p by omega] at hr4
  simp only [zero_add] at hr2
  have hcm2 : absCentralMoment q 2 t = centralMoment q 2 t := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, centralMoment_even_eq_absCentralMoment q 1 t]
  rw [hcm2] at hr2
  rw [← abs_neg (secondMomentRem m X n t), htay]
  have hd1_nn : 0 ≤ mortalityD1Bound L r_L A_m p :=
    (mortalityD1Bound_pos (isMortalityLocallyConvex_iff.mp hH1).1
      (isBirthDominating_iff.mp hH2).1 (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
  have htri : |deriv (fun z ↦ m z t) M₁tilde * centralMoment q 3 t +
        (∫ y, (y - M₁tilde) ^ 4 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t) -
        (∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t) * centralMoment q 2 t| ≤
      |deriv (fun z ↦ m z t) M₁tilde| * |centralMoment q 3 t| +
        |∫ y, (y - M₁tilde) ^ 4 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t| +
        |∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t| * centralMoment q 2 t := by
    calc _ ≤ |deriv (fun z ↦ m z t) M₁tilde * centralMoment q 3 t +
              (∫ y, (y - M₁tilde) ^ 4 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
                shiftedDist q X y t)| +
            |(∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
                shiftedDist q X y t) * centralMoment q 2 t| := abs_sub _ _
      _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hm2_nn]
          have h1 := abs_add_le (deriv (fun z ↦ m z t) M₁tilde * centralMoment q 3 t)
            (∫ y, (y - M₁tilde) ^ 4 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
              shiftedDist q X y t)
          rw [abs_mul] at h1; linarith
  have ht1 := mul_le_mul hd1 hm3 (abs_nonneg _) (by positivity)
  have ht3 := mul_le_mul_of_nonneg_right hr2 hm2_nn
  linarith

/-- Explicit constant bounding `|secondMomentRem| / (K₂ ^ 2 * ε ^ 3 * H₂ ^ 2)`. -/
noncomputable def secondMomentRemConst (L r_L A_m : ℝ) (p : ℕ) : ℝ :=
  mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) +
    2 * mortalityRem2Bound L r_L A_m p * (2 + L ^ p)

/-- Unapplied definitional equality for `secondMomentRemConst`. -/
theorem secondMomentRemConst_def :
    secondMomentRemConst = fun L r_L A_m p ↦
      mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) +
        2 * mortalityRem2Bound L r_L A_m p * (2 + L ^ p) := by rfl

/-- Pointwise evaluation of `secondMomentRemConst`. -/
@[simp]
theorem secondMomentRemConst_apply (L r_L A_m : ℝ) (p : ℕ) :
    secondMomentRemConst L r_L A_m p =
      mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) +
        2 * mortalityRem2Bound L r_L A_m p * (2 + L ^ p) := by rfl

/-- Positivity of `secondMomentRemConst` for positive parameters. -/
theorem secondMomentRemConst_pos {L r_L A_m : ℝ} {p : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < secondMomentRemConst L r_L A_m p := by
  rw [secondMomentRemConst_apply]
  have := mortalityD1Bound_pos (p := p) hL hrL hAm
  have := mortalityRem2Bound_pos (p := p) hL hrL hAm; positivity

/-- Bootstrap bound `|secondMomentRem m X n t| ≤ secondMomentRemConst * K₂ ^ 2 * ε ^ 3 * H₂ ^ 2`. -/
theorem abs_secondMomentRem_le_of_bootstrap
    {ε κ L A₀ r_L A_m K₁ K₂ H₂ : ℝ} {p k₀ : ℕ}
    {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m)
    {t : ℝ} (ht : 0 ≤ t) (hε_le : ε ≤ 1)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂_ge : 1 ≤ H₂)
    (hk₀_ge : p + 4 ≤ 2 * k₀) (hlag : |shiftedMean (traitDist n) X t| ≤ L)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |secondMomentRem m X n t| ≤ secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε ^ 3 * H₂ ^ 2 := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hp := (hasThirdDerivPolyGrowth_iff.mp hH3).1
  have hk₀_gt1 : 1 < k₀ := by omega
  have hq_int := integrable_traitDist hsol ht
  have hq_nn := traitDist_nonneg hsol ht
  have hq2k := integrable_pow_abs_mul_traitDist hsol (2 * k₀) ht
  have hL_nn : 0 ≤ L := (isMortalityLocallyConvex_iff.mp hH1).1.le
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK₁₂
  have hK₂_nn : 0 ≤ K₂ := by linarith
  have hH₂_nn : 0 ≤ H₂ := by linarith
  have hK₂_sq : K₂ ≤ K₂ ^ 2 := by nlinarith
  have hH₂_sq : H₂ ≤ H₂ ^ 2 := by nlinarith
  have hM3 := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 3) (by omega) (by omega) hq2k hM2 hM2k
  have hM4 := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 4) (by omega) (by omega) hq2k hM2 hM2k
  have hM4p := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 4 + p) (by omega) (by omega) hq2k hM2 hM2k
  have hM2p := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 2 + p) (by omega) (by omega) hq2k hM2 hM2k
  have hM2' : centralMoment (traitDist n) 2 t ≤ K₂ * ε ^ 2 * H₂ :=
    hM2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁₂ (sq_nonneg ε))
      (by linarith))
  have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hε4p : ε ^ (4 + p) ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hε2p : ε ^ (2 + p) ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hd1_nn : 0 ≤ mortalityD1Bound L r_L A_m p :=
    (mortalityD1Bound_pos (isMortalityLocallyConvex_iff.mp hH1).1
      (isBirthDominating_iff.mp hH2).1 (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
  have hrem_nn : 0 ≤ mortalityRem2Bound L r_L A_m p :=
    (mortalityRem2Bound_pos (isMortalityLocallyConvex_iff.mp hH1).1
      (isBirthDominating_iff.mp hH2).1 (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
  have hLp := pow_le_pow_left₀ (abs_nonneg _) hlag p
  have hLp1 := pow_le_pow_left₀ (abs_nonneg _) hlag (p + 1)
  have h1 := abs_secondMomentRem_le hsol hreg hH0 hH1 hH2 hH3 ht
  have h3' : absCentralMoment (traitDist n) 3 t ≤ K₂ ^ 2 * ε ^ 3 * H₂ ^ 2 :=
    hM3.trans (mul_le_mul (mul_le_mul_of_nonneg_right hK₂_sq (by positivity)) hH₂_sq
      (by linarith) (by positivity))
  have ht1 : mortalityD1Bound L r_L A_m p *
        (|shiftedMean (traitDist n) X t| + |shiftedMean (traitDist n) X t| ^ (p + 1)) *
        absCentralMoment (traitDist n) 3 t ≤
      mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) * K₂ ^ 2 * ε ^ 3 * H₂ ^ 2 := by
    calc _ ≤ mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) * (K₂ ^ 2 * ε ^ 3 * H₂ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hlag hLp1) hd1_nn) h3'
            (absCentralMoment_nonneg hq_nn 3) (mul_nonneg hd1_nn (by positivity))
      _ = _ := by ring
  have ht2 : mortalityRem2Bound L r_L A_m p *
        ((1 + |shiftedMean (traitDist n) X t| ^ p) * absCentralMoment (traitDist n) 4 t +
          absCentralMoment (traitDist n) (4 + p) t) ≤
      mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ ^ 2 * ε ^ 3 * H₂ ^ 2 := by
    have h4' := hM4.trans (mul_le_mul (mul_le_mul hK₂_sq hε4 (by positivity) (by positivity))
      hH₂_sq (by linarith) (by positivity))
    have h4p' := hM4p.trans (mul_le_mul (mul_le_mul hK₂_sq hε4p (by positivity) (by positivity))
      hH₂_sq (by linarith) (by positivity))
    have hsum : (1 + |shiftedMean (traitDist n) X t| ^ p) * absCentralMoment (traitDist n) 4 t +
          absCentralMoment (traitDist n) (4 + p) t ≤ (2 + L ^ p) * (K₂ ^ 2 * ε ^ 3 * H₂ ^ 2) := by
      have hm1 := mul_le_mul (by linarith : 1 + |shiftedMean (traitDist n) X t| ^ p ≤ 1 + L ^ p)
        h4' (absCentralMoment_nonneg hq_nn 4) (by positivity)
      linarith
    calc _ ≤ mortalityRem2Bound L r_L A_m p * ((2 + L ^ p) * (K₂ ^ 2 * ε ^ 3 * H₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hrem_nn
      _ = _ := by ring
  have ht3 : mortalityRem2Bound L r_L A_m p *
        ((1 + |shiftedMean (traitDist n) X t| ^ p) * centralMoment (traitDist n) 2 t +
          absCentralMoment (traitDist n) (2 + p) t) * centralMoment (traitDist n) 2 t ≤
      mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ ^ 2 * ε ^ 3 * H₂ ^ 2 := by
    have h2p' := hM2p.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hε2p (by linarith)) (by linarith))
    have hfac1 : (1 + |shiftedMean (traitDist n) X t| ^ p) * centralMoment (traitDist n) 2 t +
          absCentralMoment (traitDist n) (2 + p) t ≤ (2 + L ^ p) * (K₂ * ε ^ 2 * H₂) := by
      have hm1 := mul_le_mul (by linarith : 1 + |shiftedMean (traitDist n) X t| ^ p ≤ 1 + L ^ p)
        hM2' (centralMoment_even_nonneg hq_nn 1) (by positivity)
      linarith
    have hprod := mul_le_mul hfac1 hM2' (centralMoment_even_nonneg hq_nn 1) (by positivity)
    have hmul_rem : mortalityRem2Bound L r_L A_m p *
          ((1 + |shiftedMean (traitDist n) X t| ^ p) * centralMoment (traitDist n) 2 t +
            absCentralMoment (traitDist n) (2 + p) t) * centralMoment (traitDist n) 2 t ≤
        mortalityRem2Bound L r_L A_m p * ((2 + L ^ p) * K₂ ^ 2 * ε ^ 4 * H₂ ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hprod.trans_eq (by ring)) hrem_nn
    have h4_3 : (2 + L ^ p) * K₂ ^ 2 * ε ^ 4 * H₂ ^ 2 ≤ (2 + L ^ p) * K₂ ^ 2 * ε ^ 3 * H₂ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hε4 (mul_nonneg (by positivity) (sq_nonneg K₂)))
        (sq_nonneg H₂)
    exact hmul_rem.trans (by linarith [mul_le_mul_of_nonneg_left h4_3 hrem_nn])
  rw [secondMomentRemConst_apply]; linarith

/-- Initial second-moment bound `centralMoment q 2 0 ≤ (C₁ + 1) * ε ^ 2` under
`IsInitiallyConcentrated`. -/
theorem centralMoment_two_le_of_even_moment {ε C₁ : ℝ} {k₀ : ℕ} {q : ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hk₀ : 1 ≤ k₀) (hq : Integrable (fun x ↦ q x 0))
    (hq_nn : ∀ x, 0 ≤ q x 0) (hq1 : ∫ x, q x 0 = 1)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x 0))
    (hC₁ : centralMoment q (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀)) :
    centralMoment q 2 0 ≤ (C₁ + 1) * ε ^ 2 := by
  let M₁ := meanTrait q 0
  have h2_int := integrable_sub_pow_mul_of_le hq hq2k M₁ (j := 2) (by omega)
  have h2k_int := integrable_sub_pow_mul_of_le hq hq2k M₁ le_rfl
  have hpt : ∀ x : ℝ, (x - M₁) ^ 2 * q x 0 ≤
      ε ^ 2 * q x 0 + (ε ^ 2 / ε ^ (2 * k₀)) * ((x - M₁) ^ (2 * k₀) * q x 0) := by
    intro x
    set y : ℝ := ((x - M₁) / ε) ^ 2
    have hy_le : y ≤ 1 + y ^ k₀ := by
      rcases le_or_gt y 1 with hy1 | hy1
      · linarith [pow_nonneg (sq_nonneg ((x - M₁) / ε)) k₀]
      · linarith [show y ≤ y ^ k₀ by simpa using pow_le_pow_right₀ hy1.le hk₀]
    have hy_rew : y * ε ^ 2 = (x - M₁) ^ 2 := by dsimp [y]; field_simp [hε.ne']
    have hyk_rew : y ^ k₀ * ε ^ 2 = (ε ^ 2 / ε ^ (2 * k₀)) * (x - M₁) ^ (2 * k₀) := by
      dsimp [y]; rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 k₀]
      field_simp [hε.ne']
    have hmul := mul_le_mul_of_nonneg_right hy_le (sq_nonneg ε)
    rw [hy_rew, add_mul, one_mul, hyk_rew] at hmul
    linarith [mul_le_mul_of_nonneg_right hmul (hq_nn x)]
  have hmono := integral_mono h2_int ((hq.const_mul (ε ^ 2)).add (h2k_int.const_mul _)) hpt
  change (∫ x, (x - M₁) ^ 2 * q x 0) ≤
      ∫ x, ε ^ 2 * q x 0 + (ε ^ 2 / ε ^ (2 * k₀)) * ((x - M₁) ^ (2 * k₀) * q x 0) at hmono
  rw [integral_add (hq.const_mul _) (h2k_int.const_mul _), integral_const_mul,
    integral_const_mul, hq1, mul_one, ← centralMoment_apply, ← centralMoment_apply] at hmono
  have hbound : (ε ^ 2 / ε ^ (2 * k₀)) * centralMoment q (2 * k₀) 0 ≤ C₁ * ε ^ 2 :=
    (mul_le_mul_of_nonneg_left hC₁ (by positivity)).trans_eq (by field_simp [hε.ne'])
  linarith

/-- Strict finite-horizon second-moment Duhamel bootstrap estimate:
`|centralMoment (traitDist n) 2 t - ε ^ 2| < K₁ * ε ^ 2 * rawBootstrapH1 ε η r_L δ H₂ t`
on `[0, T]`. -/
theorem abs_centralMoment_two_sub_sq_lt_on_Icc
    {T ε κ η L A₀ r_L A_m C₁ C₂ β₀ K₁ K₂ δ : ℝ} {p k₀ : ℕ}
    {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X H₂ : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m)
    (hH4 : IsInitiallyConcentrated ε L r_L η C₁ C₂ β₀ p k₀ m (traitDist n))
    (hX : ContinuousOn X (Icc 0 T))
    (hε_le : ε ≤ 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1) (hη_le : η ≤ r_L / 2)
    (hK₁ : C₁ + 2 < K₁) (hK₁₂ : K₁ ≤ K₂)
    (hH₂_cont : ContinuousOn H₂ (Icc 0 T)) (hH₂_bd : ∀ s ∈ Icc 0 T, 1 ≤ H₂ s ∧ H₂ s ≤ 3)
    (hε_small : secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε ^ δ ≤ r_L / 8)
    (hlag : ∀ s ∈ Icc 0 T, |shiftedMean (traitDist n) X s| ≤ L)
    (hM2_le : ∀ s ∈ Icc 0 T, centralMoment (traitDist n) 2 s ≤ K₁ * ε ^ 2 * H₂ s)
    (hM2k_le : ∀ s ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * H₂ s) :
    ∀ t ∈ Icc 0 T,
      |centralMoment (traitDist n) 2 t - ε ^ 2| <
        K₁ * ε ^ 2 * rawBootstrapH1 ε η r_L δ H₂ t := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hr_cont := (isBirthDominating_iff.mp hH2).2.1
  have hr_gt := (isBirthDominating_iff.mp hH2).2.2.2
  rcases isInitiallyConcentrated_iff.mp hH4 with ⟨hk₀_ge, _, hC₁_nn, _, _, _, hM2k0, _, _⟩
  have hk₀_1 : 1 ≤ k₀ := by have := (hasThirdDerivPolyGrowth_iff.mp hH3).1; omega
  have hK₁_ge1 : 1 ≤ K₁ := by linarith
  have hM2_0 : centralMoment (traitDist n) 2 0 ≤ (C₁ + 1) * ε ^ 2 :=
    centralMoment_two_le_of_even_moment hε hk₀_1 (integrable_traitDist hsol le_rfl)
      (traitDist_nonneg hsol le_rfl) (hsol.integral_traitDist_eq_one le_rfl)
      (integrable_pow_abs_mul_traitDist hsol (2 * k₀) le_rfl) hM2k0
  have hM2_0_nn : 0 ≤ centralMoment (traitDist n) 2 0 :=
    centralMoment_even_nonneg (traitDist_nonneg hsol le_rfl) 1
  have hu0_abs : |centralMoment (traitDist n) 2 0 - ε ^ 2| ≤ (C₁ + 1) * ε ^ 2 :=
    abs_le.mpr ⟨by nlinarith [hC₁_nn, sq_nonneg ε, hM2_0_nn], by linarith [sq_nonneg ε]⟩
  have hF2_cont := continuousOn_secondMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
  intro t ht
  have hduh := eq_duhamel_of_hasDerivWithinAt_Ici hT
    (u := fun s ↦ centralMoment (traitDist n) 2 s - ε ^ 2)
    (u' := fun s ↦ -(r s / (2 * ε ^ 2)) * (centralMoment (traitDist n) 2 s - ε ^ 2) +
      secondMomentRem m X n s / ε ^ 2)
    (a := fun s ↦ r s / (2 * ε ^ 2)) (b := fun s ↦ secondMomentRem m X n s / ε ^ 2)
    (((continuousOn_centralMoment hsol 2).mono Icc_subset_Ici_self).sub continuousOn_const)
    ((hr_cont.mono Icc_subset_Ici_self).div_const _) (hF2_cont.div_const _)
    (fun s hs ↦ hasDerivWithinAt_centralMoment_two_sub_sq hsol hT hreg hH0 hH1 hH2 hH3 hX hs)
    (fun s _ ↦ by ring) ht
  have hexp_le : ∀ s ∈ Icc 0 t,
      Real.exp (-∫ τ in s..t, r τ / (2 * ε ^ 2)) ≤ Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)) := by
    intro s hs
    have hr_sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
    have hmono := intervalIntegral.integral_mono_on hs.2
      (intervalIntegrable_const (c := r_L / (2 * ε ^ 2)) (μ := volume))
      (((hr_cont.mono Icc_subset_Ici_self).mono hr_sub).div_const
        (2 * ε ^ 2) |>.intervalIntegrable_of_Icc hs.2)
      fun τ hτ ↦ div_le_div_of_nonneg_right (hr_gt τ (hs.1.trans hτ.1)).le (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h0_lt : |centralMoment (traitDist n) 2 0 - ε ^ 2| *
      Real.exp (-∫ τ in (0 : ℝ)..t, r τ / (2 * ε ^ 2)) <
      K₁ * ε ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * t) := by
    have hexp0 := hexp_le 0 ⟨le_rfl, ht.1⟩
    rw [sub_zero] at hexp0
    have hstrict : |centralMoment (traitDist n) 2 0 - ε ^ 2| < K₁ * ε ^ 2 :=
      hu0_abs.trans_lt (mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hε))
    exact (mul_lt_mul_of_pos_right hstrict (Real.exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left hexp0 (by positivity))
  have hint_abs : |∫ s in (0 : ℝ)..t, (secondMomentRem m X n s / ε ^ 2) *
      Real.exp (-∫ τ in s..t, r τ / (2 * ε ^ 2))| ≤
      K₁ * ε ^ 2 * (ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
        ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)))) := by
    have hF2_mono : ∀ s ∈ Icc 0 t,
        |(secondMomentRem m X n s / ε ^ 2) * Real.exp (-∫ τ in s..t, r τ / (2 * ε ^ 2))| ≤
          (secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε) *
            (H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hF2_s := abs_secondMomentRem_le_of_bootstrap hsol hreg hH0 hH1 hH2 hH3 hs.1 hε_le
        hK₁_ge1 hK₁₂ (hH₂_bd s hsT).1 hk₀_ge (hlag s hsT) (hM2_le s hsT) (hM2k_le s hsT)
      have hdiv : |secondMomentRem m X n s / ε ^ 2| ≤
          secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε * H₂ s ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hε)]
        exact (div_le_div_of_nonneg_right hF2_s (sq_nonneg ε)).trans_eq (by field_simp [hε.ne'])
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |secondMomentRem m X n s / ε ^ 2| * Real.exp (-∫ τ in s..t, r τ / (2 * ε ^ 2))
          ≤ (secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε * H₂ s ^ 2) *
              Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)) :=
            mul_le_mul hdiv (hexp_le s hs) (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg (mul_nonneg (secondMomentRemConst_pos
                (isMortalityLocallyConvex_iff.mp hH1).1 hrL
                (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le (sq_nonneg K₂)) hε.le)
                (sq_nonneg (H₂ s)))
        _ = _ := by ring
    have ha_cont : ContinuousOn (fun s ↦ ∫ τ in s..t, r τ / (2 * ε ^ 2)) (Icc 0 t) :=
      continuousOn_integral_Icc_right ht.1
        (((hr_cont.mono Icc_subset_Ici_self).mono (Icc_subset_Icc_right ht.2)).div_const _)
    have hi_lhs : IntervalIntegrable (fun s ↦ |(secondMomentRem m X n s / ε ^ 2) *
        Real.exp (-∫ τ in s..t, r τ / (2 * ε ^ 2))|) volume 0 t :=
      ((continuous_abs.comp_continuousOn (((hF2_cont.mono (Icc_subset_Icc_right ht.2)).div_const
        _).mul (Real.continuous_exp.comp_continuousOn ha_cont.neg))).intervalIntegrable_of_Icc
        ht.1)
    have hi_rhs : IntervalIntegrable (fun s ↦ (secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε) *
        (H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)))) volume 0 t :=
      ((((hH₂_cont.mono (Icc_subset_Icc_right ht.2)).pow 2).mul
        (Continuous.continuousOn (by fun_prop))).const_mul _).intervalIntegrable_of_Icc ht.1
    have hnorm := (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 hi_lhs hi_rhs hF2_mono)
    rw [intervalIntegral.integral_const_mul] at hnorm
    have hε_eq : ε = ε ^ δ * ε ^ (1 - δ) := by
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ = ε ^ (δ + (1 - δ)) := by congr 1; ring
        _ = ε ^ δ * ε ^ (1 - δ) := Real.rpow_add hε δ (1 - δ)
    have hcoeff_le : secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε ≤
        K₁ * ε ^ 2 * (ε ^ (1 - δ) * (1 / 4) * (r_L / (2 * ε ^ 2))) := by
      have hrhs_eq : K₁ * ε ^ 2 * (ε ^ (1 - δ) * (1 / 4) * (r_L / (2 * ε ^ 2))) =
          (K₁ * (r_L / 8)) * ε ^ (1 - δ) := by field_simp [hε.ne']; ring
      have hlhs_eq : secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε =
          (secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε ^ δ) * ε ^ (1 - δ) := by
        conv_lhs => rw [hε_eq]
        ring
      rw [hrhs_eq, hlhs_eq]
      have h1 : secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε ^ δ ≤ K₁ * (r_L / 8) :=
        hε_small.trans (le_mul_of_one_le_left (by positivity) hK₁_ge1)
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hε (1 - δ)).le
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)) :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity
    calc |∫ s in (0 : ℝ)..t, (secondMomentRem m X n s / ε ^ 2) *
            Real.exp (-∫ τ in s..t, r τ / (2 * ε ^ 2))|
        ≤ (secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε) *
            ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)) := hnorm
      _ ≤ (K₁ * ε ^ 2 * (ε ^ (1 - δ) * (1 / 4) * (r_L / (2 * ε ^ 2)))) *
            ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)) :=
          mul_le_mul_of_nonneg_right hcoeff_le hint_nn
      _ = _ := by ring
  have htri : |centralMoment (traitDist n) 2 t - ε ^ 2| ≤
      |centralMoment (traitDist n) 2 0 - ε ^ 2| *
          Real.exp (-∫ τ in (0 : ℝ)..t, r τ / (2 * ε ^ 2)) +
        |∫ s in (0 : ℝ)..t, (secondMomentRem m X n s / ε ^ 2) *
          Real.exp (-∫ τ in s..t, r τ / (2 * ε ^ 2))| := by
    rw [hduh]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hboot := exp_add_integral_le_rawBootstrapH1 (ε := ε) (δ := δ) hη_le ht.1 H₂
  have hK1_pos : 0 < K₁ * ε ^ 2 := by positivity
  calc |centralMoment (traitDist n) 2 t - ε ^ 2|
      < K₁ * ε ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * t) +
          K₁ * ε ^ 2 * (ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
            ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)))) := by
        linarith
    _ = K₁ * ε ^ 2 * (Real.exp (-(r_L / (2 * ε ^ 2)) * t) +
          ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
            ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)))) := by ring
    _ ≤ K₁ * ε ^ 2 * rawBootstrapH1 ε η r_L δ H₂ t :=
        mul_le_mul_of_nonneg_left hboot hK1_pos.le

end Papers.arxiv_2501_07379
