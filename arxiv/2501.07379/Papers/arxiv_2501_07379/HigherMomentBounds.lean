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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2501_07379.BootstrapFixedPoint
public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.FirstMomentBounds
public import Papers.arxiv_2501_07379.MortalityInterpolations
public import Papers.arxiv_2501_07379.ReproductionMoments
public import Papers.arxiv_2501_07379.SecondMomentBounds
public import Papers.arxiv_2501_07379.ShiftedMoments

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Finset.Nat
import Papers.arxiv_2501_07379.MomentEquations

/-!
# Higher Even Central Moment Estimates, Lemma 1, and Proposition 1

This module formalizes the higher-order even central moment (`2 * k`) ODE remainder
`higherMomentRem` (`F_{2k}`), its continuity and bootstrap bounds, the strict finite-horizon
Duhamel bootstrap estimates `\label{eqn:M2kcloseT}` and `\label{eqn:M1closeT}`, Lemma 1, and
Proposition 1 for
`arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually reproducing
interacting populations with time-dependent birth and mortality rates*, by Manh Hong Duong, Fabian
Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main definitions and results

* `reproductionHigherMomentRem`, `mortalityHigherMomentRem`, `higherMomentRem`: decomposition of
  the higher-order even central moment remainder.
* `higherMomentRepConst`, `higherMomentMortConst`: explicit `(ε, t)`-independent constants
  controlling the reproduction and mortality parts of `higherMomentRem`.
* `hasDerivWithinAt_centralMoment_even`, `abs_reproductionHigherMomentRem_le_of_bootstrap`,
  `abs_mortalityHigherMomentRem_le_of_bootstrap`: exact `2 * k` central moment ODE and bootstrap
  remainder bounds.
* `abs_higherMoment_lt_on_Icc`, `abs_meanTrait_sub_approxMeanTrait_lt_on_Icc`: strict
  finite-horizon Duhamel bootstrap inequalities.
* `lemma_finite_exit_time_strict_bootstrap` (Lemma 1) and
  `proposition_moment_estimates` (Proposition 1).
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Higher-Order Even Moment Remainder `higherMomentRem` and Continuity -/

/-- Lower-order sexual reproduction remainder sum appearing in the `2 * k`-th central moment
evolution equation. -/
noncomputable def reproductionHigherMomentRem (ε : ℝ) (k : ℕ) (q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
    gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
      (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
      centralMoment q (2 * l - j) t * centralMoment q j t) +
  ∑ j ∈ Finset.Ico 2 (2 * k - 1),
    (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) *
      centralMoment q (2 * k - j) t * centralMoment q j t

/-- Unapplied definitional equality for `reproductionHigherMomentRem`. -/
theorem reproductionHigherMomentRem_def :
    reproductionHigherMomentRem = fun ε k q t ↦
      (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
          centralMoment q (2 * l - j) t * centralMoment q j t) +
      ∑ j ∈ Finset.Ico 2 (2 * k - 1),
        (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) *
          centralMoment q (2 * k - j) t * centralMoment q j t := by rfl

/-- Pointwise evaluation of `reproductionHigherMomentRem`. -/
@[simp]
theorem reproductionHigherMomentRem_apply (ε : ℝ) (k : ℕ) (q : ℝ → ℝ → ℝ) (t : ℝ) :
    reproductionHigherMomentRem ε k q t =
      (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
          centralMoment q (2 * l - j) t * centralMoment q j t) +
      ∑ j ∈ Finset.Ico 2 (2 * k - 1),
        (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) *
          centralMoment q (2 * k - j) t * centralMoment q j t := by rfl

/-- Mortality and first-moment drift remainder term in the `2 * k`-th central moment equation. -/
noncomputable def mortalityHigherMomentRem (k : ℕ) (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let q := traitDist n
  let M₁tilde := shiftedMean q X t
  (∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
      shiftedDist q X y t) * centralMoment q (2 * k) t +
    (2 * k : ℝ) * (firstMomentRem m X n t +
      deriv (fun z ↦ m z t) M₁tilde * centralMoment q 2 t) * centralMoment q (2 * k - 1) t

/-- Unapplied definitional equality for `mortalityHigherMomentRem`. -/
theorem mortalityHigherMomentRem_def :
    mortalityHigherMomentRem = fun k m X n t ↦
      let q := traitDist n
      let M₁tilde := shiftedMean q X t
      (∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
          shiftedDist q X y t) * centralMoment q (2 * k) t +
        (2 * k : ℝ) * (firstMomentRem m X n t +
          deriv (fun z ↦ m z t) M₁tilde * centralMoment q 2 t) *
          centralMoment q (2 * k - 1) t := by rfl

/-- Pointwise evaluation of `mortalityHigherMomentRem`. -/
@[simp]
theorem mortalityHigherMomentRem_apply (k : ℕ) (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (t : ℝ) :
    mortalityHigherMomentRem k m X n t =
      (∫ y, (y - shiftedMean (traitDist n) X t) ^ 2 *
          taylorRemainder2 (fun z ↦ m z t) (shiftedMean (traitDist n) X t) y *
          shiftedDist (traitDist n) X y t) * centralMoment (traitDist n) (2 * k) t +
        (2 * k : ℝ) * (firstMomentRem m X n t +
          deriv (fun z ↦ m z t) (shiftedMean (traitDist n) X t) *
            centralMoment (traitDist n) 2 t) * centralMoment (traitDist n) (2 * k - 1) t := by rfl

/-- Full `2 * k`-th central moment remainder `F_{2k}(t)`. -/
noncomputable def higherMomentRem (ε : ℝ) (k : ℕ) (r : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  r t * reproductionHigherMomentRem ε k (traitDist n) t +
    mortalityHigherMomentRem k m X n t

/-- Unapplied definitional equality for `higherMomentRem`. -/
theorem higherMomentRem_def :
    higherMomentRem = fun ε k r m X n t ↦
      r t * reproductionHigherMomentRem ε k (traitDist n) t +
        mortalityHigherMomentRem k m X n t := by rfl

/-- Pointwise evaluation of `higherMomentRem`. -/
@[simp]
theorem higherMomentRem_apply (ε : ℝ) (k : ℕ) (r : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (t : ℝ) :
    higherMomentRem ε k r m X n t =
      r t * reproductionHigherMomentRem ε k (traitDist n) t +
        mortalityHigherMomentRem k m X n t := by rfl

/-- Continuity of `reproductionHigherMomentRem ε k (traitDist n)` on `[0, ∞)`. -/
theorem continuousOn_reproductionHigherMomentRem
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (k : ℕ) :
    ContinuousOn (reproductionHigherMomentRem ε k (traitDist n)) (Ici 0) := by
  have hm : ∀ j : ℕ, ContinuousOn (centralMoment (traitDist n) j) (Ici 0) :=
    continuousOn_centralMoment hsol
  have h1 : ContinuousOn (fun t ↦ ∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
      gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
        (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
        centralMoment (traitDist n) (2 * l - j) t * centralMoment (traitDist n) j t) (Ici 0) :=
    continuousOn_finsetSum _ fun l _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (continuousOn_const.mul (hm (2 * l - j))).mul (hm j)
  have h2 : ContinuousOn (fun t ↦ ∑ j ∈ Finset.Ico 2 (2 * k - 1),
      (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) *
        centralMoment (traitDist n) (2 * k - j) t * centralMoment (traitDist n) j t) (Ici 0) :=
    continuousOn_finsetSum _ fun j _ ↦ (continuousOn_const.mul (hm (2 * k - j))).mul (hm j)
  exact (h1.add h2).congr fun _ _ ↦ rfl

/-- Continuity of `mortalityHigherMomentRem k m X n` on `[0, T]`. -/
theorem continuousOn_mortalityHigherMomentRem_Icc
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T)) (k : ℕ) :
    ContinuousOn (mortalityHigherMomentRem k m X n) (Icc 0 T) := by
  have hx0' : ContinuousOn (fun t ↦ ∫ x, m (x - X t) t * traitDist n x t) (Icc 0 T) :=
    (continuousOn_integral_poly_mortality_traitDist_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
      (φ := fun _ ↦ (1 : ℝ)) continuous_const (C_φ := 1) (d := 0) zero_le_one
      fun _ ↦ by simp).congr fun _ _ ↦ by simp only [one_mul]
  have hm_sh : ContinuousOn (fun t ↦ shiftedMean (traitDist n) X t) (Icc 0 T) :=
    (((continuousOn_meanTrait hsol).mono Icc_subset_Ici_self).sub hX).congr fun _ _ ↦ by
      dsimp only [Pi.sub_apply]; rw [shiftedMean_apply]
  have hm_eval : ContinuousOn (fun t ↦ m (shiftedMean (traitDist n) X t) t) (Icc 0 T) :=
    (hasMortalityRegularity_iff.mp hreg).2.1.comp (hm_sh.prodMk continuousOn_id)
      fun _ ht ↦ ⟨trivial, ht.1⟩
  have hrem_int : ContinuousOn (fun t ↦
      ∫ y, (y - shiftedMean (traitDist n) X t) ^ 2 *
        taylorRemainder2 (fun z ↦ m z t) (shiftedMean (traitDist n) X t) y *
        shiftedDist (traitDist n) X y t) (Icc 0 T) := by
    refine (hx0'.sub hm_eval).congr fun t ht ↦ ?_
    dsimp only [Pi.sub_apply]
    have h0 := integral_mortality_mul_shiftedDist_eq hsol hreg hH0 hH1 hH2 hH3 ht.1
    rw [integral_mortality_shift_mul m X (traitDist n) t, h0]; ring
  have hmc2k : ContinuousOn (centralMoment (traitDist n) (2 * k)) (Icc 0 T) :=
    (continuousOn_centralMoment hsol (2 * k)).mono Icc_subset_Ici_self
  have hmc2 : ContinuousOn (centralMoment (traitDist n) 2) (Icc 0 T) :=
    (continuousOn_centralMoment hsol 2).mono Icc_subset_Ici_self
  have hmc2k1 : ContinuousOn (centralMoment (traitDist n) (2 * k - 1)) (Icc 0 T) :=
    (continuousOn_centralMoment hsol (2 * k - 1)).mono Icc_subset_Ici_self
  have hF1 := continuousOn_firstMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
  have hd_sh := continuousOn_deriv_shiftedMean_Icc hsol hreg hX
  exact ((hrem_int.mul hmc2k).add
    ((continuousOn_const.mul (hF1.add (hd_sh.mul hmc2))).mul hmc2k1)).congr fun _ _ ↦ rfl

/-- Continuity of `higherMomentRem ε k r m X n` on `[0, T]`. -/
theorem continuousOn_higherMomentRem_Icc
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T)) (k : ℕ) :
    ContinuousOn (higherMomentRem ε k r m X n) (Icc 0 T) := by
  have hr : ContinuousOn r (Icc 0 T) :=
    (isBirthDominating_iff.mp hH2).2.1.mono Icc_subset_Ici_self
  have hrep : ContinuousOn (reproductionHigherMomentRem ε k (traitDist n)) (Icc 0 T) :=
    (continuousOn_reproductionHigherMomentRem hsol k).mono Icc_subset_Ici_self
  have hmort := continuousOn_mortalityHigherMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX k
  exact ((hr.mul hrep).add hmort).congr fun _ _ ↦ rfl

/-- Exact `2 * k`-th central moment ODE on `[0, T)`. -/
theorem hasDerivWithinAt_centralMoment_even
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n) (hT : 0 ≤ T)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ico 0 T) :
    let q := traitDist n
    let M₁tilde := shiftedMean q X t
    HasDerivWithinAt (centralMoment q (2 * k))
      (-((r t * (1 - 2 / (4 : ℝ) ^ k) - m M₁tilde t) / ε ^ 2) * centralMoment q (2 * k) t +
        (higherMomentRem ε k r m X n t -
          ∫ x, m (x - X t) t * (x - meanTrait q t) ^ (2 * k) * q x t) / ε ^ 2)
      (Ici 0) t := by
  intro q M₁tilde
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hr : ContinuousOn r (Icc 0 T) :=
    (isBirthDominating_iff.mp hH2).2.1.mono Icc_subset_Ici_self
  have hd := hasDerivWithinAt_centralMoment hsol hT hr (continuousOn_shiftedMortality hreg hX)
    (exists_poly_bound_shiftedMortality hT hreg hH0 hH1 hH2 hH3 hX)
    (m := 2 * k) (by omega) ht
  refine hd.congr_deriv ?_
  have hq_int := integrable_traitDist hsol ht.1
  have hq1 := hsol.integral_traitDist_eq_one ht.1
  have hq2k := integrable_pow_abs_mul_traitDist hsol (2 * k) ht.1
  have hrep := integral_even_pow_sub_mean_mul_reproductionOp hε hq_int hq1 hk hq2k
  dsimp only at hrep
  have hrep' : (∫ x, (x - meanTrait q t) ^ (2 * k) * reproductionOp ε (fun y ↦ q y t) x) =
      (2 / (4 : ℝ) ^ k) * centralMoment q (2 * k) t +
        reproductionHigherMomentRem ε k q t := by
    rw [reproductionHigherMomentRem_apply]
    simpa only [← meanTrait_apply, ← centralMoment_apply, add_assoc] using hrep
  have h0 := integral_mortality_mul_shiftedDist_eq hsol hreg hH0 hH1 hH2 hH3 ht.1
  dsimp only at h0
  rw [← integral_mortality_shift_mul m X q t] at h0
  have hF1 := firstMomentRem_eq_sub hsol hreg hH0 hH1 hH2 hH3 ht.1
  have hM1' : -((∫ x, x * m (x - X t) t * q x t) -
        (∫ y, m (y - X t) t * q y t) * meanTrait q t) =
      -(firstMomentRem m X n t +
        deriv (fun x ↦ m x t) M₁tilde * centralMoment q 2 t) := by
    rw [hF1]; ring
  rw [hrep', hM1', h0, higherMomentRem_apply, mortalityHigherMomentRem_apply]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  dsimp only [q, M₁tilde]
  field_simp [hε.ne']; ring

/-- Differential inequality for `centralMoment (traitDist n) (2 * k)` with integrating factor
`a(s) = (r s * (η / r_L)) / ε ^ 2` (independent of any upper bound on `r`). -/
theorem higherMoment_deriv_ineq_on_Ico
    {ε κ T η L A₀ r_L A_m : ℝ} {p k : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n) (hT : 0 ≤ T)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T))
    (hk : 2 ≤ k) (hη : 0 < η)
    (hm_bd : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc (-L) L, m x s ≤ r_L * (1 - 2 / (4 : ℝ) ^ k) - η)
    (hlag : ∀ s ∈ Icc 0 T, |shiftedMean (traitDist n) X s| ≤ L)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    let q := traitDist n
    HasDerivWithinAt (centralMoment q (2 * k))
      (-((r t * (1 - 2 / (4 : ℝ) ^ k) - m (shiftedMean q X t) t) / ε ^ 2) *
          centralMoment q (2 * k) t +
        (higherMomentRem ε k r m X n t -
          ∫ x, m (x - X t) t * (x - meanTrait q t) ^ (2 * k) * q x t) / ε ^ 2)
      (Ici 0) t ∧
    (-((r t * (1 - 2 / (4 : ℝ) ^ k) - m (shiftedMean q X t) t) / ε ^ 2) *
        centralMoment q (2 * k) t +
      (higherMomentRem ε k r m X n t -
        ∫ x, m (x - X t) t * (x - meanTrait q t) ^ (2 * k) * q x t) / ε ^ 2) +
      (r t * (η / r_L) / ε ^ 2) * centralMoment q (2 * k) t ≤
      higherMomentRem ε k r m X n t / ε ^ 2 := by
  have hd := hasDerivWithinAt_centralMoment_even hsol hT hreg hH0 hH1 hH2 hH3 hX
    (le_trans one_le_two hk) ht
  refine ⟨hd, ?_⟩
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hr_gt := (isBirthDominating_iff.mp hH2).2.2.2 t ht.1
  have hL_pos : 0 < L := (isMortalityLocallyConvex_iff.mp hH1).1
  have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  have hm0_nn : 0 ≤ m 0 t := (isMortalityNonneg_iff.mp hH0).1 0 t ht.1
  have hm0_bd := hm_bd t ht_Icc 0 ⟨by linarith, hL_pos.le⟩
  have hη_div_le : η / r_L ≤ 1 - 2 / (4 : ℝ) ^ k :=
    (div_le_iff₀ hrL).mpr (by linarith : η ≤ (1 - 2 / (4 : ℝ) ^ k) * r_L)
  have hm_shift := hm_bd t ht_Icc (shiftedMean (traitDist n) X t) (abs_le.mp (hlag t ht_Icc))
  have hr_damp : r t * (η / r_L) ≤
      r t * (1 - 2 / (4 : ℝ) ^ k) - m (shiftedMean (traitDist n) X t) t := by
    have h1 : (r t - r_L) * (η / r_L) ≤ (r t - r_L) * (1 - 2 / (4 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hη_div_le (by linarith)
    have h2 : r t * (η / r_L) = η + (r t - r_L) * (η / r_L) := by field_simp [hrL.ne']; ring
    linarith
  have hm2k_nn : 0 ≤ centralMoment (traitDist n) (2 * k) t :=
    centralMoment_even_nonneg (traitDist_nonneg hsol ht.1) k
  have hint_nn : 0 ≤ ∫ x, m (x - X t) t * (x - meanTrait (traitDist n) t) ^ (2 * k) *
      traitDist n x t := by
    refine integral_nonneg fun x ↦ mul_nonneg (mul_nonneg ?_ ?_) (traitDist_nonneg hsol ht.1 x)
    · exact (isMortalityNonneg_iff.mp hH0).1 (x - X t) t ht.1
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hrate_le : (r t * (η / r_L) / ε ^ 2) * centralMoment (traitDist n) (2 * k) t ≤
      ((r t * (1 - 2 / (4 : ℝ) ^ k) - m (shiftedMean (traitDist n) X t) t) / ε ^ 2) *
        centralMoment (traitDist n) (2 * k) t :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr_damp (sq_nonneg ε)) hm2k_nn
  have hint_div_nn : 0 ≤ (∫ x, m (x - X t) t * (x - meanTrait (traitDist n) t) ^ (2 * k) *
      traitDist n x t) / ε ^ 2 := div_nonneg hint_nn (sq_nonneg ε)
  rw [sub_div (higherMomentRem ε k r m X n t)]
  linarith

/-! ### 2. Explicit Bootstrap Constants and Bounds for `higherMomentRem` -/

/-- Explicit `k₀`-dependent constant bounding `|reproductionHigherMomentRem|`. -/
noncomputable def higherMomentRepConst (k₀ : ℕ) : ℝ :=
  (∑ l ∈ Finset.range k₀, ∑ j ∈ Finset.range (2 * l + 1),
    gaussianEvenMoment (k₀ - l) * (1 / (4 : ℝ) ^ l) *
      (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ)) +
  (∑ j ∈ Finset.Ico 2 (2 * k₀ - 1), (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ)) + 1

/-- Unapplied definitional equality for `higherMomentRepConst`. -/
theorem higherMomentRepConst_def :
    higherMomentRepConst = fun k₀ ↦
      (∑ l ∈ Finset.range k₀, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k₀ - l) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ)) +
      (∑ j ∈ Finset.Ico 2 (2 * k₀ - 1),
        (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ)) + 1 := by rfl

/-- Pointwise evaluation of `higherMomentRepConst`. -/
@[simp]
theorem higherMomentRepConst_apply (k₀ : ℕ) :
    higherMomentRepConst k₀ =
      (∑ l ∈ Finset.range k₀, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k₀ - l) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ)) +
      (∑ j ∈ Finset.Ico 2 (2 * k₀ - 1),
        (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ)) + 1 := by rfl

/-- Positivity of `higherMomentRepConst`. -/
theorem higherMomentRepConst_pos (k₀ : ℕ) : 0 < higherMomentRepConst k₀ := by
  rw [higherMomentRepConst_apply]
  have h1 : 0 ≤ ∑ l ∈ Finset.range k₀, ∑ j ∈ Finset.range (2 * l + 1),
      gaussianEvenMoment (k₀ - l) * (1 / (4 : ℝ) ^ l) *
        (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ by
      have := gaussianEvenMoment_nonneg (k₀ - l); positivity
  have h2 : 0 ≤ ∑ j ∈ Finset.Ico 2 (2 * k₀ - 1),
      (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)
  linarith

/-- Explicit `(ε, t)`-independent constant bounding
`|mortalityHigherMomentRem| / (K₂ ^ 2 * ε ^ (2 * k₀ + 1) * H₂ ^ 2)`. -/
noncomputable def higherMomentMortConst (L r_L A_m : ℝ) (p k₀ : ℕ) : ℝ :=
  mortalityRem2Bound L r_L A_m p * (2 + L ^ p) +
    (2 * k₀ : ℝ) * secondMomentRemConst L r_L A_m p

/-- Unapplied definitional equality for `higherMomentMortConst`. -/
theorem higherMomentMortConst_def :
    higherMomentMortConst = fun (L r_L A_m : ℝ) (p k₀ : ℕ) ↦
      mortalityRem2Bound L r_L A_m p * (2 + L ^ p) +
        (2 * k₀ : ℝ) * secondMomentRemConst L r_L A_m p := by rfl

/-- Pointwise evaluation of `higherMomentMortConst`. -/
@[simp]
theorem higherMomentMortConst_apply (L r_L A_m : ℝ) (p k₀ : ℕ) :
    higherMomentMortConst L r_L A_m p k₀ =
      mortalityRem2Bound L r_L A_m p * (2 + L ^ p) +
        (2 * k₀ : ℝ) * secondMomentRemConst L r_L A_m p := by rfl

/-- Positivity of `higherMomentMortConst` for positive parameters. -/
theorem higherMomentMortConst_pos {L r_L A_m : ℝ} {p k₀ : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < higherMomentMortConst L r_L A_m p k₀ := by
  rw [higherMomentMortConst_apply]
  have := mortalityRem2Bound_pos (p := p) hL hrL hAm
  have := secondMomentRemConst_pos (p := p) hL hrL hAm
  positivity

private lemma absCentralMoment_mul_absCentralMoment_sublinear_of_le
    {q : ℝ → ℝ → ℝ} {t ε K₁ K₂ H₂ : ℝ}
    (hε : 0 < ε) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hq : Integrable (fun x ↦ q x t)) (hq_nn : ∀ x, 0 ≤ q x t) (hq1 : ∫ x, q x t = 1)
    {k₀ l j : ℕ} (hk₀ : 2 ≤ k₀) (hl : l < k₀) (hj : j ≤ 2 * l)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x t))
    (hM2 : centralMoment q 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment q (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |centralMoment q (2 * l - j) t * centralMoment q j t| * ε ^ (2 * (k₀ - l)) ≤
      K₁ ^ 2 * K₂ ^ (((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) *
        ε ^ (2 * k₀) * H₂ ^ 2 := by
  set pK : ℝ := ((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  have hk₁ : 1 < k₀ := by omega
  have hK1_pos : 0 < K₁ := by linarith
  have hK2 : 1 ≤ K₂ := hK₁.trans hK₁₂
  have hK2_pos : 0 < K₂ := by linarith
  have hxq : Integrable (fun x ↦ x * q x t) := by
    simpa only [sub_zero, pow_one] using
      integrable_sub_pow_mul_of_le hq hq2k 0 (j := 1) (by omega)
  have hMc0 : centralMoment q 0 t = 1 := centralMoment_zero hq1
  have hMc1 : centralMoment q 1 t = 0 := centralMoment_one hq1 hxq
  rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl_pos
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [mul_zero, Nat.sub_zero, hMc0, mul_one, abs_one, one_mul]
    have hK2_pK : 1 ≤ K₂ ^ pK := Real.one_le_rpow hK2 (by dsimp [pK]; positivity)
    have hcoeff : 1 ≤ K₁ ^ 2 * K₂ ^ pK := by nlinarith [show (1 : ℝ) ≤ K₁ ^ 2 by nlinarith]
    have hpow := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hε.le (2 * k₀))
    simpa using mul_le_mul hpow (by nlinarith : 1 ≤ H₂ ^ 2) (by positivity) (by positivity)
  · by_cases h1 : j = 1 ∨ 2 * l - j = 1
    · rcases h1 with rfl | heq
      · rw [hMc1, mul_zero, abs_zero, zero_mul]; positivity
      · rw [heq, hMc1, zero_mul, abs_zero, zero_mul]; positivity
    · push Not at h1
      by_cases h0 : j = 0 ∨ 2 * l - j = 0
      · have h2l : 2 ≤ 2 * l := by omega
        have heps : ε ^ (2 * l) * ε ^ (2 * (k₀ - l)) = ε ^ (2 * k₀) := by
          rw [← pow_add, show 2 * l + 2 * (k₀ - l) = 2 * k₀ by omega]
        have hsub : absCentralMoment q (2 * l) t ≤
            K₁ ^ (1 / ((2 * k₀ - 2 : ℕ) : ℝ)) * K₂ ^ pK * ε ^ (2 * l) * H₂ :=
          absCentralMoment_le_sublinear_K2 hε hK₁ hK₁₂ hH₂ hq hq_nn hk₁ h2l
            (by omega) hq2k hM2 hM2k
        have hK1_exp : K₁ ^ (1 / ((2 * k₀ - 2 : ℕ) : ℝ)) ≤ K₁ ^ 2 := by
          have hden : (2 : ℝ) ≤ ((2 * k₀ - 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ 2 * k₀ - 2)
          have hpow_le : 1 / ((2 * k₀ - 2 : ℕ) : ℝ) ≤ (2 : ℝ) := by
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden]
          exact (Real.rpow_le_rpow_of_exponent_le hK₁ hpow_le).trans_eq (by norm_cast)
        have hmul_eq : |centralMoment q (2 * l - j) t * centralMoment q j t| ≤
            absCentralMoment q (2 * l) t := by
          rcases h0 with rfl | heq0
          · simp only [Nat.sub_zero, hMc0, mul_one]
            exact abs_centralMoment_le_absCentralMoment q (2 * l) t hq_nn
          · rw [heq0, show j = 2 * l by omega, hMc0, one_mul]
            exact abs_centralMoment_le_absCentralMoment q (2 * l) t hq_nn
        have hbd : |centralMoment q (2 * l - j) t * centralMoment q j t| ≤
            K₁ ^ 2 * K₂ ^ pK * ε ^ (2 * l) * H₂ := by
          refine hmul_eq.trans (hsub.trans ?_)
          have := mul_le_mul_of_nonneg_right hK1_exp (Real.rpow_nonneg hK2_pos.le pK)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right this (pow_nonneg hε.le _)) (by linarith)
        calc |centralMoment q (2 * l - j) t * centralMoment q j t| * ε ^ (2 * (k₀ - l))
            ≤ (K₁ ^ 2 * K₂ ^ pK * ε ^ (2 * l) * H₂) * ε ^ (2 * (k₀ - l)) :=
              mul_le_mul_of_nonneg_right hbd (pow_nonneg hε.le _)
          _ = K₁ ^ 2 * K₂ ^ pK * ε ^ (2 * k₀) * H₂ := by rw [← heps]; ring
          _ ≤ K₁ ^ 2 * K₂ ^ pK * ε ^ (2 * k₀) * H₂ ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      · push Not at h0
        have hu1_2 : 2 ≤ 2 * l - j := by omega
        have hu2_2 : 2 ≤ j := by omega
        have hu1_k : 2 * l - j ≤ 2 * k₀ := by omega
        have hu2_k : j ≤ 2 * k₀ := by omega
        have hM2_nn : 0 ≤ centralMoment q 2 t := centralMoment_even_nonneg hq_nn 1
        have hM2k_nn : 0 ≤ centralMoment q (2 * k₀) t := centralMoment_even_nonneg hq_nn k₀
        have hi1 := absCentralMoment_le_rpow_mul_rpow hq hq_nn hk₁ hu1_2 hu1_k hq2k
        have hi2 := absCentralMoment_le_rpow_mul_rpow hq hq_nn hk₁ hu2_2 hu2_k hq2k
        set d : ℝ := ((2 * k₀ - 2 : ℕ) : ℝ)
        have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
        set a₁ : ℝ := ((2 * k₀ - (2 * l - j) : ℕ) : ℝ) / d
        set b₁ : ℝ := (((2 * l - j) - 2 : ℕ) : ℝ) / d
        set a₂ : ℝ := ((2 * k₀ - j : ℕ) : ℝ) / d
        set b₂ : ℝ := ((j - 2 : ℕ) : ℝ) / d
        have hden : ∀ (u : ℕ) (hu2 : 2 ≤ u) (huk : u ≤ 2 * k₀),
            let a := ((2 * k₀ - u : ℕ) : ℝ) / d
            let b := ((u - 2 : ℕ) : ℝ) / d
            (centralMoment q 2 t) ^ a * (centralMoment q (2 * k₀) t) ^ b ≤
              K₁ ^ a * K₂ ^ b * (ε ^ u * H₂) := by
          intro u hu2 huk a b
          have ha_nn : 0 ≤ a := by dsimp [a]; positivity
          have hb_nn : 0 ≤ b := by dsimp [b]; positivity
          have hab : a + b = 1 := by
            dsimp [a, b, d]; rw [← add_div]
            have hn : ((2 * k₀ - u : ℕ) : ℝ) + ((u - 2 : ℕ) : ℝ) = ((2 * k₀ - 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : (2 * k₀ - u) + (u - 2) = 2 * k₀ - 2)
            rw [hn, div_self hd_pos.ne']
          have heps_u : (ε ^ 2) ^ a * (ε ^ (2 * k₀)) ^ b = ε ^ u := by
            rw [← Real.rpow_natCast ε 2, ← Real.rpow_natCast ε (2 * k₀),
              ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
            have hexp : ((2 : ℕ) : ℝ) * a + ((2 * k₀ : ℕ) : ℝ) * b = (u : ℝ) := by
              dsimp [a, b]
              rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd_pos.ne']
              have h1 : ((2 * k₀ - u : ℕ) : ℝ) = 2 * (k₀ : ℝ) - (u : ℝ) := by
                rw [Nat.cast_sub huk, Nat.cast_mul, Nat.cast_ofNat]
              have h2 : ((u - 2 : ℕ) : ℝ) = (u : ℝ) - 2 := by
                rw [Nat.cast_sub hu2, Nat.cast_ofNat]
              have hd_eq : d = 2 * (k₀ : ℝ) - 2 := by
                dsimp [d]; rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
              rw [h1, h2, hd_eq]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
            rw [hexp, Real.rpow_natCast]
          have hH_u : H₂ ^ a * H₂ ^ b = H₂ := by
            rw [← Real.rpow_add (by linarith), hab, Real.rpow_one]
          calc (centralMoment q 2 t) ^ a * (centralMoment q (2 * k₀) t) ^ b
              ≤ (K₁ * (ε ^ 2 * H₂)) ^ a * (K₂ * (ε ^ (2 * k₀) * H₂)) ^ b :=
                mul_le_mul (Real.rpow_le_rpow hM2_nn (by linarith) ha_nn)
                  (Real.rpow_le_rpow hM2k_nn (by linarith) hb_nn)
                  (Real.rpow_nonneg hM2k_nn b) (Real.rpow_nonneg (by positivity) a)
            _ = (K₁ ^ a * K₂ ^ b) * ((ε ^ 2) ^ a * (ε ^ (2 * k₀)) ^ b) * (H₂ ^ a * H₂ ^ b) := by
                rw [Real.mul_rpow hK1_pos.le (by positivity),
                  Real.mul_rpow hK2_pos.le (by positivity),
                  Real.mul_rpow (pow_nonneg hε.le 2) (by linarith),
                  Real.mul_rpow (pow_nonneg hε.le (2 * k₀)) (by linarith)]; ring
            _ = K₁ ^ a * K₂ ^ b * (ε ^ u * H₂) := by rw [heps_u, hH_u]; ring
        have hb1 := (abs_centralMoment_le_absCentralMoment q (2 * l - j) t hq_nn).trans
          (hi1.trans (hden (2 * l - j) hu1_2 hu1_k))
        have hb2 := (abs_centralMoment_le_absCentralMoment q j t hq_nn).trans
          (hi2.trans (hden j hu2_2 hu2_k))
        have hprod := mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
        have ha_sum : a₁ + a₂ ≤ 2 := by
          dsimp [a₁, a₂, d]; rw [← add_div, div_le_iff₀ hd_pos]
          have hnum : ((2 * k₀ - (2 * l - j) : ℕ) : ℝ) + ((2 * k₀ - j : ℕ) : ℝ) =
              ((4 * k₀ - 2 * l : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (2 * k₀ - (2 * l - j)) + (2 * k₀ - j) = 4 * k₀ - 2 * l)
          have hle_real : ((4 * k₀ - 2 * l : ℕ) : ℝ) ≤ 2 * ((2 * k₀ - 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 4 * k₀ - 2 * l ≤ 2 * (2 * k₀ - 2))
          linarith
        have hb_sum : b₁ + b₂ ≤ pK := by
          dsimp [b₁, b₂, pK, d]; rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hd_pos.le
          exact_mod_cast (by omega : ((2 * l - j) - 2) + (j - 2) ≤ 2 * k₀ - 3)
        have hK1_le : K₁ ^ (a₁ + a₂) ≤ K₁ ^ 2 :=
          (Real.rpow_le_rpow_of_exponent_le hK₁ ha_sum).trans_eq (by norm_cast)
        have hK2_le : K₂ ^ (b₁ + b₂) ≤ K₂ ^ pK :=
          Real.rpow_le_rpow_of_exponent_le hK2 hb_sum
        have heps : ε ^ (2 * l - j) * ε ^ j * ε ^ (2 * (k₀ - l)) = ε ^ (2 * k₀) := by
          rw [← pow_add, ← pow_add, show 2 * l - j + j + 2 * (k₀ - l) = 2 * k₀ by omega]
        calc |centralMoment q (2 * l - j) t * centralMoment q j t| * ε ^ (2 * (k₀ - l))
            = (|centralMoment q (2 * l - j) t| * |centralMoment q j t|) * ε ^ (2 * (k₀ - l)) := by
              rw [abs_mul]
          _ ≤ ((K₁ ^ a₁ * K₂ ^ b₁ * (ε ^ (2 * l - j) * H₂)) *
                (K₁ ^ a₂ * K₂ ^ b₂ * (ε ^ j * H₂))) * ε ^ (2 * (k₀ - l)) :=
              mul_le_mul_of_nonneg_right hprod (pow_nonneg hε.le _)
          _ = (K₁ ^ a₁ * K₁ ^ a₂) * (K₂ ^ b₁ * K₂ ^ b₂) *
                (ε ^ (2 * l - j) * ε ^ j * ε ^ (2 * (k₀ - l))) * H₂ ^ 2 := by ring
          _ = K₁ ^ (a₁ + a₂) * K₂ ^ (b₁ + b₂) * ε ^ (2 * k₀) * H₂ ^ 2 := by
              rw [← Real.rpow_add hK1_pos, ← Real.rpow_add hK2_pos, heps]
          _ ≤ K₁ ^ 2 * K₂ ^ pK * ε ^ (2 * k₀) * H₂ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hK1_le hK2_le (Real.rpow_nonneg hK2_pos.le _) (by positivity))
                (pow_nonneg hε.le _)) (sq_nonneg H₂)

/-- Bootstrap estimate on `|reproductionHigherMomentRem ε k₀ (traitDist n) t|` with strictly
sublinear exponent `(2 * k₀ - 3) / (2 * k₀ - 2)` on `K₂`. -/
theorem abs_reproductionHigherMomentRem_le_of_bootstrap
    {ε κ K₁ K₂ H₂ : ℝ} {k₀ : ℕ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    {t : ℝ} (ht : 0 ≤ t) (hk₀ : 2 ≤ k₀)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hM2 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |reproductionHigherMomentRem ε k₀ (traitDist n) t| ≤
      higherMomentRepConst k₀ * K₁ ^ 2 *
        K₂ ^ (((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) * ε ^ (2 * k₀) * H₂ ^ 2 := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hq_int := integrable_traitDist hsol ht
  have hq_nn := traitDist_nonneg hsol ht
  have hq1 := hsol.integral_traitDist_eq_one ht
  have hq2k := integrable_pow_abs_mul_traitDist hsol (2 * k₀) ht
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK₁₂
  set pK : ℝ := ((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set B : ℝ := K₁ ^ 2 * K₂ ^ pK * ε ^ (2 * k₀) * H₂ ^ 2
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hs1 : |∑ l ∈ Finset.range k₀, ∑ j ∈ Finset.range (2 * l + 1),
      gaussianEvenMoment (k₀ - l) * ε ^ (2 * (k₀ - l)) * (1 / (4 : ℝ) ^ l) *
        (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
        centralMoment (traitDist n) (2 * l - j) t *
        centralMoment (traitDist n) j t| ≤
      (∑ l ∈ Finset.range k₀, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k₀ - l) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ)) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    set c : ℝ := gaussianEvenMoment (k₀ - l) * (1 / (4 : ℝ) ^ l) *
      (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ)
    have hc_nn : 0 ≤ c := by have := gaussianEvenMoment_nonneg (k₀ - l); positivity
    have heq : gaussianEvenMoment (k₀ - l) * ε ^ (2 * (k₀ - l)) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k₀) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
          centralMoment (traitDist n) (2 * l - j) t * centralMoment (traitDist n) j t =
        c * (centralMoment (traitDist n) (2 * l - j) t * centralMoment (traitDist n) j t *
          ε ^ (2 * (k₀ - l))) := by dsimp [c]; ring
    rw [heq, abs_mul, abs_of_nonneg hc_nn, abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
    exact mul_le_mul_of_nonneg_left
      (absCentralMoment_mul_absCentralMoment_sublinear_of_le hε hK₁ hK₁₂ hH₂ hq_int hq_nn hq1 hk₀
        (Finset.mem_range.mp hl) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hq2k hM2 hM2k)
      hc_nn
  have hs2 : |∑ j ∈ Finset.Ico 2 (2 * k₀ - 1),
      (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ) *
        centralMoment (traitDist n) (2 * k₀ - j) t * centralMoment (traitDist n) j t| ≤
      (∑ j ∈ Finset.Ico 2 (2 * k₀ - 1),
        (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ)) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have hsub := abs_centralMoment_mul_centralMoment_sub_le hε hK₁ hK₂ hH₂ hq_int hq_nn hk₀
      hj_mem.1 (by omega) hq2k hM2 hM2k
    have hK1_le : K₁ ^ ((k₀ : ℝ) / ((k₀ - 1 : ℕ) : ℝ)) ≤ K₁ ^ 2 := by
      have hk1_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp : (k₀ : ℝ) / ((k₀ - 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hk1_pos]; exact_mod_cast (by omega : k₀ ≤ 2 * (k₀ - 1))
      exact (Real.rpow_le_rpow_of_exponent_le hK₁ hexp).trans_eq (by norm_cast)
    have hK2_le : K₂ ^ (((k₀ - 2 : ℕ) : ℝ) / ((k₀ - 1 : ℕ) : ℝ)) ≤ K₂ ^ pK := by
      have hk1_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : (0 : ℝ) < ((2 * k₀ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp : ((k₀ - 2 : ℕ) : ℝ) / ((k₀ - 1 : ℕ) : ℝ) ≤ pK := by
        dsimp [pK]; rw [div_le_div_iff₀ hk1_pos hden_pos]
        norm_cast
        zify [show 2 ≤ k₀ by omega, show 2 ≤ 2 * k₀ by omega,
          show 3 ≤ 2 * k₀ by omega, show 1 ≤ k₀ by omega]
        nlinarith
      exact Real.rpow_le_rpow_of_exponent_le hK₂ hexp
    have hbd : |centralMoment (traitDist n) (2 * k₀ - j) t * centralMoment (traitDist n) j t| ≤
        B :=
      hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hK1_le hK2_le (by positivity) (by positivity)) (pow_nonneg hε.le _))
        (sq_nonneg H₂))
    set c : ℝ := (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ)
    have hc_nn : 0 ≤ c := mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have heq : (1 / (4 : ℝ) ^ k₀) * (Nat.choose (2 * k₀) j : ℝ) *
          centralMoment (traitDist n) (2 * k₀ - j) t * centralMoment (traitDist n) j t =
        c * (centralMoment (traitDist n) (2 * k₀ - j) t * centralMoment (traitDist n) j t) := by
      dsimp [c]; ring
    rw [heq, abs_mul, abs_of_nonneg hc_nn]
    exact mul_le_mul_of_nonneg_left hbd hc_nn
  rw [reproductionHigherMomentRem_apply, higherMomentRepConst_apply]
  have hsum := (abs_add_le _ _).trans (add_le_add hs1 hs2)
  have h1 : ∀ a b : ℝ, a * B + b * B ≤ (a + b + 1) * B := fun a b ↦ by nlinarith [hB_nn]
  exact (hsum.trans (h1 _ _)).trans_eq (by dsimp [B]; ring)

/-- Bootstrap estimate on `|mortalityHigherMomentRem k₀ m X n t|` under `H₂ ≥ 1` and `ε ≤ 1`. -/
theorem abs_mortalityHigherMomentRem_le_of_bootstrap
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
    |mortalityHigherMomentRem k₀ m X n t| ≤
      higherMomentMortConst L r_L A_m p k₀ * K₂ ^ 2 * ε ^ (2 * k₀ + 1) * H₂ ^ 2 := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hp := (hasThirdDerivPolyGrowth_iff.mp hH3).1
  have hk₀_gt1 : 1 < k₀ := by omega
  have hq_int := integrable_traitDist hsol ht
  have hq_nn := traitDist_nonneg hsol ht
  have hq2k := integrable_pow_abs_mul_traitDist hsol (2 * k₀) ht
  have hL := (isMortalityLocallyConvex_iff.mp hH1).1
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hAm := (hasThirdDerivPolyGrowth_iff.mp hH3).2.1
  have hd1_nn : 0 ≤ mortalityD1Bound L r_L A_m p := (mortalityD1Bound_pos hL hrL hAm).le
  have hrem_nn : 0 ≤ mortalityRem2Bound L r_L A_m p := (mortalityRem2Bound_pos hL hrL hAm).le
  have hsec_nn : 0 ≤ secondMomentRemConst L r_L A_m p :=
    (secondMomentRemConst_pos hL hrL hAm).le
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK₁₂
  have hH₂_nn : 0 ≤ H₂ := by linarith
  have hM2' : centralMoment (traitDist n) 2 t ≤ K₂ * ε ^ 2 * H₂ :=
    hM2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁₂ (sq_nonneg ε)) hH₂_nn)
  have hM2p := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 2 + p) (by omega) (by omega) hq2k hM2 hM2k
  have hM3 := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 3) (by omega) (by omega) hq2k hM2 hM2k
  have hM3p := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 3 + p) (by omega) (by omega) hq2k hM2 hM2k
  have hM2k1 := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ hH₂_ge hq_int hq_nn hk₀_gt1
    (l := 2 * k₀ - 1) (by omega) (by omega) hq2k hM2 hM2k
  have hε2p : ε ^ (2 + p) ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hε3p : ε ^ (3 + p) ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hε3_2 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hε2k2_1 : ε ^ (2 * k₀ + 2) ≤ ε ^ (2 * k₀ + 1) :=
    pow_le_pow_of_le_one hε.le hε_le (by omega)
  have hLp := pow_le_pow_left₀ (abs_nonneg _) hlag p
  have hLp1 := pow_le_pow_left₀ (abs_nonneg _) hlag (p + 1)
  have htay_int : |∫ y, (y - shiftedMean (traitDist n) X t) ^ 2 *
        taylorRemainder2 (fun z ↦ m z t) (shiftedMean (traitDist n) X t) y *
        shiftedDist (traitDist n) X y t| ≤
      mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ * ε ^ 2 * H₂ := by
    have hr2 := abs_integral_sub_pow_mul_taylorRemainder2_le hsol hreg hH0 hH1 hH2 hH3 ht 0
    simp only [zero_add] at hr2
    rw [show absCentralMoment (traitDist n) 2 t = centralMoment (traitDist n) 2 t from by
      rw [show (2 : ℕ) = 2 * 1 by rfl, centralMoment_even_eq_absCentralMoment]] at hr2
    have h2p' : absCentralMoment (traitDist n) (2 + p) t ≤ K₂ * ε ^ 2 * H₂ :=
      hM2p.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε2p (by linarith)) hH₂_nn)
    have hfac := mul_le_mul
      (by linarith : 1 + |shiftedMean (traitDist n) X t| ^ p ≤ 1 + L ^ p)
      hM2' (centralMoment_even_nonneg hq_nn 1) (by positivity)
    calc _ ≤ mortalityRem2Bound L r_L A_m p *
            ((1 + L ^ p) * (K₂ * ε ^ 2 * H₂) + K₂ * ε ^ 2 * H₂) :=
          hr2.trans (mul_le_mul_of_nonneg_left (by linarith) hrem_nn)
      _ = _ := by ring
  have hterm1 : |(∫ y, (y - shiftedMean (traitDist n) X t) ^ 2 *
        taylorRemainder2 (fun z ↦ m z t) (shiftedMean (traitDist n) X t) y *
        shiftedDist (traitDist n) X y t) * centralMoment (traitDist n) (2 * k₀) t| ≤
      mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ ^ 2 * ε ^ (2 * k₀ + 1) * H₂ ^ 2 := by
    have hm2k_abs : |centralMoment (traitDist n) (2 * k₀) t| ≤ K₂ * ε ^ (2 * k₀) * H₂ := by
      rwa [abs_of_nonneg (centralMoment_even_nonneg hq_nn k₀)]
    rw [abs_mul]
    calc _ ≤ (mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ * ε ^ 2 * H₂) *
            (K₂ * ε ^ (2 * k₀) * H₂) :=
          mul_le_mul htay_int hm2k_abs (abs_nonneg _) (by positivity)
      _ = mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ ^ 2 * ε ^ (2 * k₀ + 2) * H₂ ^ 2 := by
          rw [show 2 * k₀ + 2 = 2 + 2 * k₀ by omega, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε2k2_1 (by positivity)) (sq_nonneg H₂)
  have hF1 : |firstMomentRem m X n t| ≤
      mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ * ε ^ 2 * H₂ := by
    have h3' : absCentralMoment (traitDist n) 3 t ≤ K₂ * ε ^ 2 * H₂ :=
      hM3.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε3_2 (by linarith)) hH₂_nn)
    have h3p' : absCentralMoment (traitDist n) (3 + p) t ≤ K₂ * ε ^ 2 * H₂ :=
      hM3p.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hε3p.trans hε3_2) (by linarith)) hH₂_nn)
    have hfac := mul_le_mul
      (by linarith : 1 + |shiftedMean (traitDist n) X t| ^ p ≤ 1 + L ^ p)
      h3' (absCentralMoment_nonneg hq_nn 3) (by positivity)
    calc |firstMomentRem m X n t|
        ≤ mortalityRem2Bound L r_L A_m p * ((1 + L ^ p) * (K₂ * ε ^ 2 * H₂) + K₂ * ε ^ 2 * H₂) :=
          (abs_firstMomentRem_le hsol hreg hH0 hH1 hH2 hH3 ht).trans
            (mul_le_mul_of_nonneg_left (by linarith) hrem_nn)
      _ = _ := by ring
  have hd1_term : |deriv (fun z ↦ m z t) (shiftedMean (traitDist n) X t) *
        centralMoment (traitDist n) 2 t| ≤
      mortalityD1Bound L r_L A_m p * (L + L ^ (p + 1)) * K₂ * ε ^ 2 * H₂ := by
    have hd1 := abs_deriv_mortality_le hreg hH0 hH1 hH2 hH3 ht (shiftedMean (traitDist n) X t)
    have hm2_abs : |centralMoment (traitDist n) 2 t| ≤ K₂ * ε ^ 2 * H₂ := by
      rwa [abs_of_nonneg (centralMoment_even_nonneg hq_nn 1)]
    rw [abs_mul]
    exact (mul_le_mul (hd1.trans (mul_le_mul_of_nonneg_left (add_le_add hlag hLp1) hd1_nn))
      hm2_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hm2k1_abs : |centralMoment (traitDist n) (2 * k₀ - 1) t| ≤ K₂ * ε ^ (2 * k₀ - 1) * H₂ :=
    (abs_centralMoment_le_absCentralMoment (traitDist n) (2 * k₀ - 1) t hq_nn).trans hM2k1
  have hterm2 : |(2 * k₀ : ℝ) * (firstMomentRem m X n t +
        deriv (fun z ↦ m z t) (shiftedMean (traitDist n) X t) * centralMoment (traitDist n) 2 t) *
        centralMoment (traitDist n) (2 * k₀ - 1) t| ≤
      (2 * k₀ : ℝ) * secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε ^ (2 * k₀ + 1) * H₂ ^ 2 := by
    have hsum_le : |firstMomentRem m X n t +
          deriv (fun z ↦ m z t) (shiftedMean (traitDist n) X t) *
            centralMoment (traitDist n) 2 t| ≤
        secondMomentRemConst L r_L A_m p * K₂ * ε ^ 2 * H₂ := by
      refine (abs_add_le _ _).trans ?_
      rw [secondMomentRemConst_apply]
      have : 0 ≤ mortalityRem2Bound L r_L A_m p * (2 + L ^ p) * K₂ * ε ^ 2 * H₂ := by positivity
      linarith
    have h2k_nn : (0 : ℝ) ≤ (2 * k₀ : ℝ) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg h2k_nn]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsum_le h2k_nn) hm2k1_abs
      (abs_nonneg _) (by positivity)).trans_eq (by
        rw [show 2 * k₀ + 1 = 2 + (2 * k₀ - 1) by omega, pow_add]; ring)
  rw [mortalityHigherMomentRem_apply, higherMomentMortConst_apply]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-! ### 3. Finite-Horizon Bootstrap Estimates -/

private lemma rpow_lt_of_lt_rpow_one_div {ε a α : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hα : 0 < α) (h : ε < a ^ (1 / α)) : ε ^ α < a := by
  have h1 := Real.rpow_lt_rpow hε.le h hα
  rwa [← Real.rpow_mul ha.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h1

private lemma mul_rpow_sublinear_le {C K₂ : ℝ} {k₀ : ℕ}
    (hC : 0 ≤ C) (hK₂ : 0 < K₂) (hk₀ : 2 ≤ k₀) (hpow : C ^ (2 * k₀ - 2) ≤ K₂) :
    C * K₂ ^ (((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) ≤ K₂ := by
  set d : ℝ := ((2 * k₀ - 2 : ℕ) : ℝ)
  set pK : ℝ := ((2 * k₀ - 3 : ℕ) : ℝ) / d
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have h1 : C = (C ^ (2 * k₀ - 2)) ^ (1 / d) := by
    rw [← Real.rpow_natCast C (2 * k₀ - 2), ← Real.rpow_mul hC]
    change C = C ^ (d * (1 / d))
    rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hC_le : C ≤ K₂ ^ (1 / d) := by
    rw [h1]; exact Real.rpow_le_rpow (pow_nonneg hC _) hpow (by positivity)
  have hprod : K₂ ^ (1 / d) * K₂ ^ pK = K₂ := by
    rw [← Real.rpow_add hK₂]
    have hexp : 1 / d + pK = 1 := by
      dsimp [pK]; rw [← add_div, div_eq_iff hd_pos.ne', one_mul]; dsimp [d]
      exact_mod_cast (by omega : 1 + (2 * k₀ - 3) = 2 * k₀ - 2)
    rw [hexp, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hK₂.le _)).trans_eq hprod

private lemma integral_div_sq_mul_exp_neg_le {T ε η r_L : ℝ} {r : ℝ → ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) (hrL : 0 < r_L)
    (hr : ContinuousOn r (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t,
      (r s / ε ^ 2) * Real.exp (-∫ τ in s..t, r τ * (η / r_L) / ε ^ 2)) ≤ r_L / η := by
  let a : ℝ → ℝ := fun τ ↦ r τ * (η / r_L) / ε ^ 2
  have ha_cont : ContinuousOn a (Icc 0 T) := (hr.mul continuousOn_const).div_const _
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min t x)
  have hclamp_eq : ∀ x ∈ Icc 0 t, clamp x = x := fun x hx ↦
    (max_eq_right (by simpa [min_eq_right hx.2] using hx.1)).trans (min_eq_right hx.2)
  let aExt : ℝ → ℝ := fun x ↦ a (clamp x)
  have haExt_cont : Continuous aExt :=
    ha_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun x ↦ ⟨le_max_left 0 _, max_le hT ((min_le_left t x).trans ht.2)⟩
  let A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, aExt τ
  have hA_eq : ∀ s ∈ Icc 0 t, A s = ∫ τ in (0 : ℝ)..s, a τ := fun s hs ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hs.1] at hτ
      exact congrArg a (hclamp_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩)
  let F : ℝ → ℝ := fun s ↦ (r_L / η) * Real.exp (A s - A t)
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt F ((r s / ε ^ 2) * Real.exp (-∫ τ in s..t, a τ)) s := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hd := ((Real.hasDerivAt_exp (A s - A t)).comp s
      (((haExt_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).sub_const (A t))).const_mul
        (r_L / η)
    refine hd.congr_deriv ?_
    have hadj : (∫ τ in (0 : ℝ)..s, a τ) + (∫ τ in s..t, a τ) = ∫ τ in (0 : ℝ)..t, a τ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((ha_cont.mono (Icc_subset_Icc_right (hs.2.trans ht.2))).intervalIntegrable_of_Icc hs.1)
        ((ha_cont.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hs.2)
    have hsub_A : A s - A t = -∫ τ in s..t, a τ := by
      rw [hA_eq s hs, hA_eq t ⟨ht.1, le_rfl⟩]; linarith
    rw [show aExt s = r s * (η / r_L) / ε ^ 2 from congrArg a (hclamp_eq s hs), hsub_A]
    field_simp [hrL.ne', hη.ne', hε.ne']
  have ha_int_cont : ContinuousOn (fun s ↦ ∫ τ in s..t, a τ) (Icc 0 t) :=
    continuousOn_integral_Icc_right ht.1 (ha_cont.mono (Icc_subset_Icc_right ht.2))
  have hint : IntervalIntegrable
      (fun s ↦ (r s / ε ^ 2) * Real.exp (-∫ τ in s..t, a τ)) volume 0 t :=
    (((hr.mono (Icc_subset_Icc_right ht.2)).div_const _).mul
      (Real.continuous_exp.comp_continuousOn ha_int_cont.neg)).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hF0_nn : 0 ≤ F 0 := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hFt : F t = r_L / η := by dsimp [F]; simp
  change (∫ s in (0 : ℝ)..t, (r s / ε ^ 2) * Real.exp (-∫ τ in s..t, a τ)) ≤ r_L / η
  rw [hftc, hFt]; linarith

private lemma continuousOn_rawBootstrapH1_Icc {T : ℝ} (hT : 0 ≤ T)
    (ε η r_L δ : ℝ) {H₂ : ℝ → ℝ} (hH₂_cont : ContinuousOn H₂ (Icc 0 T)) :
    ContinuousOn (rawBootstrapH1 ε η r_L δ H₂) (Icc 0 T) := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_eq : ∀ s ∈ Icc 0 T, clamp s = s := fun s hs ↦
    (max_eq_right (by simpa [min_eq_right hs.2] using hs.1)).trans (min_eq_right hs.2)
  have hH₂ext_cont : ContinuousOn (fun s ↦ H₂ (clamp s)) (Ici 0) :=
    (hH₂_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩).continuousOn
  refine ((continuousOn_rawBootstrapH1 ε η r_L δ hH₂ext_cont).mono
    Icc_subset_Ici_self).congr fun t ht ↦ ?_
  rw [rawBootstrapH1_apply, rawBootstrapH1_apply]
  congr 3
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩]

/-- Strict finite-horizon higher-order even central moment Duhamel bootstrap estimate:
`centralMoment (traitDist n) (2 * k₀) t < K₂ * ε ^ (2 * k₀) * H₂ t` on `[0, T]`. -/
theorem abs_higherMoment_lt_on_Icc
    {T ε κ η L A₀ r_L A_m C₁ C₂ β₀ K₁ K₂ η₂ : ℝ} {p k₀ : ℕ}
    {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X H₂ : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m)
    (hH4 : IsInitiallyConcentrated ε L r_L η C₁ C₂ β₀ p k₀ m (traitDist n))
    (hX : ContinuousOn X (Icc 0 T))
    (hε_le : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hC₁ : C₁ ≤ K₂)
    (hK₂_rep : (36 * higherMomentRepConst k₀ * (r_L / η) * K₁ ^ 2) ^ (2 * k₀ - 2) ≤ K₂)
    (hε_mort : higherMomentMortConst L r_L A_m p k₀ * K₂ * ε ≤ η₂)
    (hH₂_cont : ContinuousOn H₂ (Icc 0 T)) (hH₂_bd : ∀ s ∈ Icc 0 T, 1 ≤ H₂ s ∧ H₂ s ≤ 3)
    (hH₂_volterra : ∀ t ∈ Icc 0 T,
      1 + Real.exp (-(η / ε ^ 2) * t) +
        (ε ^ 2)⁻¹ * η₂ *
          (∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) ≤ H₂ t)
    (hlag : ∀ s ∈ Icc 0 T, |shiftedMean (traitDist n) X s| ≤ L)
    (hM2_le : ∀ s ∈ Icc 0 T, centralMoment (traitDist n) 2 s ≤ K₁ * ε ^ 2 * H₂ s)
    (hM2k_le : ∀ s ∈ Icc 0 T,
      centralMoment (traitDist n) (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * H₂ s) :
    ∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t < K₂ * ε ^ (2 * k₀) * H₂ t := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hr_cont := (isBirthDominating_iff.mp hH2).2.1
  have hr_gt := (isBirthDominating_iff.mp hH2).2.2.2
  have hp := (hasThirdDerivPolyGrowth_iff.mp hH3).1
  rcases isInitiallyConcentrated_iff.mp hH4 with ⟨hk₀_ge, hη, _, _, _, _, hM2k0, hm_bd, _⟩
  have hk₀ : 2 ≤ k₀ := by omega
  have hK₂_pos : 0 < K₂ := by linarith
  have hL := (isMortalityLocallyConvex_iff.mp hH1).1
  have hAm := (hasThirdDerivPolyGrowth_iff.mp hH3).2.1
  have hη₂_nn : 0 ≤ η₂ := by
    have := higherMomentMortConst_pos (p := p) (k₀ := k₀) hL hrL hAm
    have : 0 < higherMomentMortConst L r_L A_m p k₀ * K₂ * ε := by positivity
    linarith
  let a : ℝ → ℝ := fun s ↦ r s * (η / r_L) / ε ^ 2
  have ha_cont : ContinuousOn a (Icc 0 T) :=
    ((hr_cont.mono Icc_subset_Ici_self).mul continuousOn_const).div_const _
  have hF_cont := continuousOn_higherMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX k₀
  have hrep_cont : ContinuousOn (reproductionHigherMomentRem ε k₀ (traitDist n)) (Icc 0 T) :=
    (continuousOn_reproductionHigherMomentRem hsol k₀).mono Icc_subset_Ici_self
  have hmort_cont := continuousOn_mortalityHigherMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX k₀
  intro t ht
  have hduh := le_duhamel_of_hasDerivWithinAt_Ici hT
    (u := centralMoment (traitDist n) (2 * k₀))
    (u' := fun s ↦ -((r s * (1 - 2 / (4 : ℝ) ^ k₀) - m (shiftedMean (traitDist n) X s) s) /
        ε ^ 2) * centralMoment (traitDist n) (2 * k₀) s +
      (higherMomentRem ε k₀ r m X n s -
        ∫ x, m (x - X s) s * (x - meanTrait (traitDist n) s) ^ (2 * k₀) * traitDist n x s) /
        ε ^ 2)
    (a := a) (b := fun s ↦ higherMomentRem ε k₀ r m X n s / ε ^ 2)
    ((continuousOn_centralMoment hsol (2 * k₀)).mono Icc_subset_Ici_self)
    ha_cont (hF_cont.div_const _)
    (fun s hs ↦ (higherMoment_deriv_ineq_on_Ico hsol hT hreg hH0 hH1 hH2 hH3 hX hk₀ hη
      (fun τ hτ ↦ hm_bd τ hτ.1) hlag hs).1)
    (fun s hs ↦ (higherMoment_deriv_ineq_on_Ico hsol hT hreg hH0 hH1 hH2 hH3 hX hk₀ hη
      (fun τ hτ ↦ hm_bd τ hτ.1) hlag hs).2) ht
  have hexp_le : ∀ s ∈ Icc 0 t,
      Real.exp (-∫ τ in s..t, a τ) ≤ Real.exp (-(η / ε ^ 2) * (t - s)) := by
    intro s hs
    have hmono := intervalIntegral.integral_mono_on hs.2
      (intervalIntegrable_const (c := η / ε ^ 2) (μ := volume))
      ((ha_cont.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hs.2) fun τ hτ ↦ by
        rw [show η / ε ^ 2 = r_L * (η / r_L) / ε ^ 2 by field_simp [hrL.ne']]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hr_gt τ (hs.1.trans hτ.1)).le (by positivity))
          (sq_nonneg ε)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h0_le : centralMoment (traitDist n) (2 * k₀) 0 * Real.exp (-∫ τ in (0 : ℝ)..t, a τ) ≤
      K₂ * ε ^ (2 * k₀) * Real.exp (-(η / ε ^ 2) * t) := by
    have hexp0 := hexp_le 0 ⟨le_rfl, ht.1⟩; rw [sub_zero] at hexp0
    exact mul_le_mul (hM2k0.trans (mul_le_mul_of_nonneg_right hC₁ (pow_nonneg hε.le _)))
      hexp0 (Real.exp_pos _).le (by positivity)
  have hexp_a_cont : ContinuousOn (fun s ↦ Real.exp (-∫ τ in s..t, a τ)) (Icc 0 t) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_integral_Icc_right ht.1 (ha_cont.mono (Icc_subset_Icc_right ht.2))).neg
  let f₁ : ℝ → ℝ := fun s ↦
    (r s / ε ^ 2) * reproductionHigherMomentRem ε k₀ (traitDist n) s *
      Real.exp (-∫ τ in s..t, a τ)
  let f₂ : ℝ → ℝ := fun s ↦
    (mortalityHigherMomentRem k₀ m X n s / ε ^ 2) * Real.exp (-∫ τ in s..t, a τ)
  have hf₁_int : IntervalIntegrable f₁ volume 0 t :=
    ((((hr_cont.mono Icc_subset_Ici_self).mono (Icc_subset_Icc_right ht.2)).div_const _).mul
      (hrep_cont.mono (Icc_subset_Icc_right ht.2)) |>.mul hexp_a_cont).intervalIntegrable_of_Icc
        ht.1
  have hf₂_int : IntervalIntegrable f₂ volume 0 t :=
    (((hmort_cont.mono (Icc_subset_Icc_right ht.2)).div_const _).mul
      hexp_a_cont).intervalIntegrable_of_Icc ht.1
  have hsplit : (∫ s in (0 : ℝ)..t,
        (higherMomentRem ε k₀ r m X n s / ε ^ 2) * Real.exp (-∫ τ in s..t, a τ)) =
      (∫ s in (0 : ℝ)..t, f₁ s) + (∫ s in (0 : ℝ)..t, f₂ s) := by
    rw [← intervalIntegral.integral_add hf₁_int hf₂_int]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp [f₁, f₂]; rw [higherMomentRem_apply]; ring
  set pK : ℝ := ((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set C_rep : ℝ := 9 * higherMomentRepConst k₀ * K₁ ^ 2 * K₂ ^ pK * ε ^ (2 * k₀)
  have hf₁_le : (∫ s in (0 : ℝ)..t, f₁ s) ≤ (1 / 4) * K₂ * ε ^ (2 * k₀) := by
    have hker_cont : ContinuousOn
        (fun s ↦ (r s / ε ^ 2) * Real.exp (-∫ τ in s..t, a τ)) (Icc 0 t) :=
      (((hr_cont.mono Icc_subset_Ici_self).mono (Icc_subset_Icc_right ht.2)).div_const _).mul
        hexp_a_cont
    have hmono := intervalIntegral.integral_mono_on ht.1 hf₁_int
      ((hker_cont.const_mul C_rep).intervalIntegrable_of_Icc ht.1) fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hrep_s := abs_reproductionHigherMomentRem_le_of_bootstrap hsol hs.1 hk₀ hK₁ hK₁₂
          (hH₂_bd s hsT).1 (hM2_le s hsT) (hM2k_le s hsT)
        have hH_sq : H₂ s ^ 2 ≤ 9 := by have := hH₂_bd s hsT; nlinarith
        have hrep_le : reproductionHigherMomentRem ε k₀ (traitDist n) s ≤ C_rep := by
          refine (le_abs_self _).trans (hrep_s.trans ?_)
          have := higherMomentRepConst_pos k₀
          exact (mul_le_mul_of_nonneg_left hH_sq (by positivity)).trans_eq
            (by dsimp [C_rep, pK]; ring)
        have hr_pos : 0 ≤ r s / ε ^ 2 := div_nonneg (by linarith [hr_gt s hs.1]) (sq_nonneg ε)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrep_le hr_pos)
          (Real.exp_pos _).le).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hker_le :=
      integral_div_sq_mul_exp_neg_le hT hε hη hrL (hr_cont.mono Icc_subset_Ici_self) ht
    have hsub := mul_rpow_sublinear_le (C := 36 * higherMomentRepConst k₀ * (r_L / η) * K₁ ^ 2)
      (by have := higherMomentRepConst_pos k₀; positivity) hK₂_pos hk₀ hK₂_rep
    have hC_nn : 0 ≤ C_rep := by have := higherMomentRepConst_pos k₀; dsimp [C_rep]; positivity
    calc (∫ s in (0 : ℝ)..t, f₁ s)
        ≤ C_rep * (∫ s in (0 : ℝ)..t, (r s / ε ^ 2) * Real.exp (-∫ τ in s..t, a τ)) := hmono
      _ ≤ C_rep * (r_L / η) := mul_le_mul_of_nonneg_left hker_le hC_nn
      _ = (1 / 4) * ((36 * higherMomentRepConst k₀ * (r_L / η) * K₁ ^ 2) * K₂ ^ pK) *
            ε ^ (2 * k₀) := by dsimp [C_rep]; ring
      _ ≤ (1 / 4) * K₂ * ε ^ (2 * k₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (by norm_num))
            (pow_nonneg hε.le _)
  have hf₂_le : (∫ s in (0 : ℝ)..t, f₂ s) ≤
      K₂ * ε ^ (2 * k₀) *
        ((ε ^ 2)⁻¹ * η₂ * ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) := by
    have hker_cont : ContinuousOn
        (fun s ↦ H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) (Icc 0 t) :=
      ((hH₂_cont.mono (Icc_subset_Icc_right ht.2)).pow 2).mul
        (Continuous.continuousOn (by fun_prop))
    have hmono := intervalIntegral.integral_mono_on ht.1 hf₂_int
      ((hker_cont.const_mul
        (K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ * η₂))).intervalIntegrable_of_Icc ht.1)
      fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hmort_s := abs_mortalityHigherMomentRem_le_of_bootstrap hsol hreg hH0 hH1 hH2 hH3
          hs.1 hε_le hK₁ hK₁₂ (hH₂_bd s hsT).1 hk₀_ge (hlag s hsT) (hM2_le s hsT) (hM2k_le s hsT)
        have hmort_div : mortalityHigherMomentRem k₀ m X n s / ε ^ 2 ≤
            K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ * η₂) * H₂ s ^ 2 := by
          have h1 := div_le_div_of_nonneg_right ((le_abs_self _).trans hmort_s) (sq_nonneg ε)
          have h2 : (higherMomentMortConst L r_L A_m p k₀ * K₂ ^ 2 * ε ^ (2 * k₀ + 1) *
                H₂ s ^ 2) / ε ^ 2 =
              K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ *
                (higherMomentMortConst L r_L A_m p k₀ * K₂ * ε)) * H₂ s ^ 2 := by
            field_simp [hε.ne']; ring
          have h3 : K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ *
                (higherMomentMortConst L r_L A_m p k₀ * K₂ * ε)) * H₂ s ^ 2 ≤
              K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ * η₂) * H₂ s ^ 2 := by gcongr
          exact (h1.trans_eq h2).trans h3
        calc f₂ s ≤ (K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ * η₂) * H₂ s ^ 2) *
                Real.exp (-∫ τ in s..t, a τ) :=
              mul_le_mul_of_nonneg_right hmort_div (Real.exp_pos _).le
          _ ≤ (K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ * η₂) * H₂ s ^ 2) *
                Real.exp (-(η / ε ^ 2) * (t - s)) :=
              mul_le_mul_of_nonneg_left (hexp_le s hs) (by positivity)
          _ = (K₂ * ε ^ (2 * k₀) * ((ε ^ 2)⁻¹ * η₂)) *
                (H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) := by ring
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans_eq (by ring)
  have hK₂ε_pos : 0 < K₂ * ε ^ (2 * k₀) := by positivity
  rw [hsplit] at hduh
  calc centralMoment (traitDist n) (2 * k₀) t
      < K₂ * ε ^ (2 * k₀) * (1 + Real.exp (-(η / ε ^ 2) * t) + (ε ^ 2)⁻¹ * η₂ *
          ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) := by
        have hlt := mul_lt_mul_of_pos_left (by linarith :
          Real.exp (-(η / ε ^ 2) * t) + 1 / 4 + (ε ^ 2)⁻¹ * η₂ *
            ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s)) <
          1 + Real.exp (-(η / ε ^ 2) * t) + (ε ^ 2)⁻¹ * η₂ *
            ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) hK₂ε_pos
        linarith
    _ ≤ K₂ * ε ^ (2 * k₀) * H₂ t := mul_le_mul_of_nonneg_left (hH₂_volterra t ht) hK₂ε_pos.le

/-- Strict finite-horizon mean-trait tracking Duhamel bootstrap estimate:
`|meanTrait (traitDist n) t - Z t| < K₀ * ε ^ (1 - δ)` on `[0, T]`. -/
theorem abs_meanTrait_sub_approxMeanTrait_lt_on_Icc
    {T ε κ η L A₀ r_L A_m K₀ K₁ K₂ δ γ : ℝ} {p k₀ : ℕ}
    {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X H₂ Z : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m)
    (hZ : IsApproxMeanTrait m X (meanTrait (traitDist n) 0) Z)
    (hX : ContinuousOn X (Icc 0 T))
    (hε_le : ε ≤ 1) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (hK₀ : firstMomentBoundConst L r_L A_m p * K₁ * (5 / (2 * A₀)) < K₀)
    (hk₀_ge : p + 4 ≤ 2 * k₀)
    (hγ : 0 < γ) (hlag_Z : ∀ s ∈ Icc 0 T, |Z s - X s| ≤ L - γ)
    (hε_lag : K₀ * ε ^ (1 - δ) < γ)
    (hε_A₀ : ε ≤ η / (4 * A₀))
    (hε_F1 : firstMomentRawConst L r_L A_m p * K₂ * ε ^ δ ≤
      min (1 / 3 : ℝ) ((1 / 4) * (1 - Real.exp (-(r_L / (2 * η))))))
    (hH₂_cont : ContinuousOn H₂ (Icc 0 T)) (hH₂_bd : ∀ s ∈ Icc 0 T, 1 ≤ H₂ s ∧ H₂ s ≤ 3)
    (hH₁₂ : ∀ s ∈ Icc 0 T, 1 + rawBootstrapH1 ε η r_L δ H₂ s ≤ H₂ s)
    (hM1_le : ∀ s ∈ Icc 0 T, |meanTrait (traitDist n) s - Z s| ≤ K₀ * ε ^ (1 - δ))
    (hM2_le : ∀ s ∈ Icc 0 T,
      |centralMoment (traitDist n) 2 s - ε ^ 2| ≤
        K₁ * ε ^ 2 * rawBootstrapH1 ε η r_L δ H₂ s)
    (hM2k_le : ∀ s ∈ Icc 0 T,
      centralMoment (traitDist n) (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * H₂ s) :
    ∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - Z t| < K₀ * ε ^ (1 - δ) := by
  have hε := (isSingleSpeciesSolution_iff.mp hsol).1
  have hL := (isMortalityLocallyConvex_iff.mp hH1).1
  have hA₀ := (isMortalityLocallyConvex_iff.mp hH1).2.1
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hAm := (hasThirdDerivPolyGrowth_iff.mp hH3).2.1
  have hlag_Z' : ∀ s ∈ Icc 0 T, |Z s - X s| < L := fun s hs ↦
    (hlag_Z s hs).trans_lt (by linarith)
  have hlag_M : ∀ s ∈ Icc 0 T, |meanTrait (traitDist n) s - X s| < L := fun s hs ↦ by
    have htri := abs_add_le (meanTrait (traitDist n) s - Z s) (Z s - X s)
    rw [show (meanTrait (traitDist n) s - Z s) + (Z s - X s) =
      meanTrait (traitDist n) s - X s by ring] at htri
    linarith [hM1_le s hs, hlag_Z s hs]
  have hlag_sh : ∀ s ∈ Icc 0 T, |shiftedMean (traitDist n) X s| ≤ L := fun s hs ↦ by
    rw [shiftedMean_apply]; exact (hlag_M s hs).le
  have hF_cont := continuousOn_scaledFirstMomentRem_Icc hT hsol hreg hH0 hH1 hH2 hH3 hX
  have hH1_cont := continuousOn_rawBootstrapH1_Icc hT ε η r_L δ hH₂_cont
  intro t ht
  have htrack := mean_sub_approxMeanTrait_le_on_Icc hT hreg hH1 hZ
    ((continuousOn_meanTrait hsol).mono Icc_subset_Ici_self) hlag_Z' hlag_M hF_cont
    (fun s hs ↦ hasDerivWithinAt_meanTrait_shifted hsol hT hreg hH0 hH1 hH2 hH3 hX hs) ht
  have hint_lhs : IntervalIntegrable
      (fun s ↦ |scaledFirstMomentRem ε m X n s| * Real.exp (-A₀ * (t - s))) volume 0 t :=
    ((continuous_abs.comp_continuousOn (hF_cont.mono (Icc_subset_Icc_right ht.2))).mul
      (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc ht.1
  have hint_rhs : IntervalIntegrable
      (fun s ↦ (firstMomentBoundConst L r_L A_m p * K₁) *
        (rawBootstrapH1 ε η r_L δ H₂ s * Real.exp (-A₀ * (t - s)))) volume 0 t :=
    (((hH1_cont.mono (Icc_subset_Icc_right ht.2)).mul
      (Continuous.continuousOn (by fun_prop))).const_mul _).intervalIntegrable_of_Icc ht.1
  have hmono := intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hF_s := abs_scaledFirstMomentRem_le_of_rawBootstrapH1 hsol hreg hH0 hH1 hH2 hH3
      hs.1 hε_le hη hδ0 hδ1 hK₁ hK₁₂ (hH₂_cont.mono (Icc_subset_Icc_right hsT.2))
      (fun u hu ↦ hH₂_bd u ⟨hu.1, hu.2.trans hsT.2⟩) (hH₁₂ s hsT) hε_F1 hk₀_ge
      (hlag_sh s hsT) (hM2_le s hsT) (hM2k_le s hsT)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF_s (Real.exp_pos _).le
  rw [intervalIntegral.integral_const_mul] at hmono
  have hconv := integral_rawBootstrapH1_mul_exp_le (δ := δ) hε hη hrL hA₀ ht.1
    (hH₂_cont.mono (Icc_subset_Icc_right ht.2)) fun u hu ↦
      ⟨by linarith [(hH₂_bd u ⟨hu.1, hu.2.trans ht.2⟩).1], (hH₂_bd u ⟨hu.1, hu.2.trans ht.2⟩).2⟩
  have hε_sq_le : ε ^ 2 / η ≤ (1 / (4 * A₀)) * ε ^ (1 - δ) := by
    have hε_1δ : ε ^ (1 + δ) ≤ ε := by
      have := Real.rpow_le_one hε.le hε_le hδ0.le
      calc ε ^ (1 + δ) = ε * ε ^ δ := by rw [Real.rpow_add hε, Real.rpow_one]
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left this hε.le
        _ = ε := mul_one ε
    have hε2_eq : ε ^ 2 = ε ^ (1 + δ) * ε ^ (1 - δ) := by
      rw [← Real.rpow_add hε, show (1 + δ) + (1 - δ) = (2 : ℝ) by ring, Real.rpow_two]
    calc ε ^ 2 / η = (ε ^ (1 + δ) / η) * ε ^ (1 - δ) := by rw [hε2_eq]; ring
      _ ≤ ((η / (4 * A₀)) / η) * ε ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hε_1δ.trans hε_A₀) hη.le)
            (Real.rpow_pos_of_pos hε (1 - δ)).le
      _ = (1 / (4 * A₀)) * ε ^ (1 - δ) := by field_simp [hη.ne']
  have hc_pos : 0 < firstMomentBoundConst L r_L A_m p * K₁ :=
    mul_pos (firstMomentBoundConst_pos hL hrL hAm) (by linarith)
  have hsum : ε ^ 2 / η + (9 / (4 * A₀)) * ε ^ (1 - δ) ≤ (5 / (2 * A₀)) * ε ^ (1 - δ) := by
    have hadd : (1 / (4 * A₀)) * ε ^ (1 - δ) + (9 / (4 * A₀)) * ε ^ (1 - δ) =
        (5 / (2 * A₀)) * ε ^ (1 - δ) := by field_simp [hA₀.ne']; ring
    linarith
  calc |meanTrait (traitDist n) t - Z t|
      ≤ (firstMomentBoundConst L r_L A_m p * K₁) * ((5 / (2 * A₀)) * ε ^ (1 - δ)) :=
        htrack.trans (hmono.trans ((mul_le_mul_of_nonneg_left hconv hc_pos.le).trans
          (mul_le_mul_of_nonneg_left hsum hc_pos.le)))
    _ < K₀ * ε ^ (1 - δ) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hK₀ (Real.rpow_pos_of_pos hε (1 - δ))

/-! ### 4. Lemma 1 and Proposition 1 -/

private lemma continuousOn_bootstrapFunctional
    {ε κ K₀ K₁ K₂ δ : ℝ} {k₀ : ℕ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} {Z H₁ H₂ : ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    (hZ : ContinuousOn Z (Ici 0)) (hH₁ : ContinuousOn H₁ (Ici 0))
    (hH₂ : ContinuousOn H₂ (Ici 0)) :
    ContinuousOn (fun t ↦
      max (max (centralMoment (traitDist n) (2 * k₀) t - K₂ * ε ^ (2 * k₀) * H₂ t)
          (|centralMoment (traitDist n) 2 t - ε ^ 2| - K₁ * ε ^ 2 * H₁ t))
        (|meanTrait (traitDist n) t - Z t| - K₀ * ε ^ (1 - δ))) (Ici 0) :=
  (((continuousOn_centralMoment hsol (2 * k₀)).sub (continuousOn_const.mul hH₂)).sup
    ((continuous_abs.comp_continuousOn ((continuousOn_centralMoment hsol 2).sub
      continuousOn_const)).sub (continuousOn_const.mul hH₁))).sup
    ((continuous_abs.comp_continuousOn ((continuousOn_meanTrait hsol).sub hZ)).sub
      continuousOn_const)

/-- Existence of `(ε, t)`-independent constants `ε₀, K₀, K₁, K₂ > 0` such that for all
`ε ∈ (0, ε₀)` and all data satisfying `HasMortalityRegularity`, `IsMortalityNonneg`,
`IsMortalityLocallyConvex`, `IsBirthDominating`, `HasThirdDerivPolyGrowth`,
`IsInitiallyConcentrated`, `HasControlledOptimumDrift`, and `HasUniformLagMargin`, the
envelopes `H₂ = rawBootstrapH2 ε η η₂ X` and `H₁ = rawBootstrapH1 ε η r_L δ H₂` satisfy
`1 ≤ H₂ ≤ 3`, `0 ≤ H₁`, `1 + H₁ ≤ H₂`, eventual decay `H₁(t) ≤ 3 * ε ^ (1 - δ)`, strict
bootstrap inequalities on a nonempty initial interval `[0, t₀]`, and the finite-horizon bootstrap
implication on `[0, T]` for every `T ≥ 0`. -/
theorem lemma_finite_exit_time_strict_bootstrap
    (L A₀ r_L A_m C₁ η L_X γ : ℝ) (p k₀ : ℕ) (δ : ℝ)
    (hL : 0 < L) (hA₀ : 0 < A₀) (hrL : 0 < r_L) (hAm : 0 < A_m) (hC₁ : 0 ≤ C₁)
    (hη : 0 < η) (hη_le : η ≤ r_L / 2) (hLX : 0 < L_X) (hγ : 0 < γ)
    (hp : 1 < p) (hk₀ : p + 4 ≤ 2 * k₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ε₀ > 0, ∃ K₀ > 0, ∃ K₁ > 0, ∃ K₂ > 0,
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∀ {κ : ℝ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
          {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {C₂ β₀ : ℝ},
          IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n →
          HasMortalityRegularity m →
          IsMortalityNonneg m →
          IsMortalityLocallyConvex L A₀ m →
          IsBirthDominating L r_L r m →
          HasThirdDerivPolyGrowth p A_m m →
          IsInitiallyConcentrated ε L r_L η C₁ C₂ β₀ p k₀ m (traitDist n) →
          HasControlledOptimumDrift ε η L_X X →
          HasUniformLagMargin L γ Z X →
          IsApproxMeanTrait m X (meanTrait (traitDist n) 0) Z →
          let η₂ := η / (9 + 3 * L_X * η)
          let H₂ := rawBootstrapH2 ε η η₂ X
          let H₁ := rawBootstrapH1 ε η r_L δ H₂
          (∀ t ≥ 0, 1 ≤ H₂ t ∧ H₂ t ≤ 3) ∧
          (∀ t ≥ 0, 0 ≤ H₁ t) ∧
          (∀ t ≥ 0, 1 + H₁ t ≤ H₂ t) ∧
          (∀ t ≥ max 0 ((ε ^ 2 / η) * Real.log (4 / (3 * ε ^ (1 - δ)))),
            H₁ t ≤ 3 * ε ^ (1 - δ)) ∧
          (∃ t₀ > 0, ∀ t ∈ Icc 0 t₀,
            centralMoment (traitDist n) (2 * k₀) t < K₂ * ε ^ (2 * k₀) * H₂ t ∧
            |centralMoment (traitDist n) 2 t - ε ^ 2| < K₁ * ε ^ 2 * H₁ t ∧
            |meanTrait (traitDist n) t - Z t| < K₀ * ε ^ (1 - δ)) ∧
          (∀ {T : ℝ}, 0 ≤ T →
            (∀ t ∈ Icc 0 T,
              centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂ t ∧
              |centralMoment (traitDist n) 2 t - ε ^ 2| ≤ K₁ * ε ^ 2 * H₁ t ∧
              |meanTrait (traitDist n) t - Z t| ≤ K₀ * ε ^ (1 - δ)) →
            ∀ t ∈ Icc 0 T,
              centralMoment (traitDist n) (2 * k₀) t < K₂ * ε ^ (2 * k₀) * H₂ t ∧
              |centralMoment (traitDist n) 2 t - ε ^ 2| < K₁ * ε ^ 2 * H₁ t ∧
              |meanTrait (traitDist n) t - Z t| < K₀ * ε ^ (1 - δ)) := by
  let η₂ : ℝ := η / (9 + 3 * L_X * η)
  have hη₂_pos : 0 < η₂ := div_pos hη (by positivity)
  let K₁ : ℝ := C₁ + 3
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; linarith
  have hK₁_ge1 : 1 ≤ K₁ := by dsimp [K₁]; linarith
  have hK₁_gt : C₁ + 2 < K₁ := by dsimp [K₁]; linarith
  let K₂ : ℝ := max K₁ ((36 * higherMomentRepConst k₀ * (r_L / η) * K₁ ^ 2) ^ (2 * k₀ - 2) + 1)
  have hK₁₂ : K₁ ≤ K₂ := le_max_left _ _
  have hK₂_pos : 0 < K₂ := hK₁_pos.trans_le hK₁₂
  have hC₁_le : C₁ ≤ K₂ := (by dsimp [K₁]; linarith : C₁ ≤ K₁).trans hK₁₂
  have hK₂_rep : (36 * higherMomentRepConst k₀ * (r_L / η) * K₁ ^ 2) ^ (2 * k₀ - 2) ≤ K₂ :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  let K₀ : ℝ := firstMomentBoundConst L r_L A_m p * K₁ * (3 / A₀) + 1
  have hFB_pos := firstMomentBoundConst_pos (p := p) hL hrL hAm
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hK₀_gt : firstMomentBoundConst L r_L A_m p * K₁ * (5 / (2 * A₀)) < K₀ := by
    have h1 : (5 : ℝ) / (2 * A₀) ≤ 3 / A₀ := by rw [div_le_div_iff₀ (by positivity) hA₀]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hFB_pos hK₁_pos).le
    dsimp [K₀]; linarith
  let c₀ : ℝ := min (1 / 3 : ℝ) ((1 / 4) * (1 - Real.exp (-(r_L / (2 * η)))))
  have hc₀_pos : 0 < c₀ := rawBootstrapH1_minConst_pos hη hrL
  have h2_pos := secondMomentRemConst_pos (p := p) hL hrL hAm
  have hF1_pos := firstMomentRawConst_pos (p := p) hL hrL hAm
  have hM_pos := higherMomentMortConst_pos (p := p) (k₀ := k₀) hL hrL hAm
  let ε₁ : ℝ := (γ / K₀) ^ (1 / (1 - δ))
  let ε₂ : ℝ := (8 * η₂ / r_L) ^ (1 / (1 - δ))
  let ε₃ : ℝ := ((r_L / 8) / (secondMomentRemConst L r_L A_m p * K₂ ^ 2)) ^ (1 / δ)
  let ε₄ : ℝ := (c₀ / (firstMomentRawConst L r_L A_m p * K₂)) ^ (1 / δ)
  let ε₅ : ℝ := η₂ / (higherMomentMortConst L r_L A_m p k₀ * K₂)
  let ε₆ : ℝ := η / (4 * A₀)
  let ε₀ : ℝ := min (min (min 1 ε₁) (min ε₂ ε₃)) (min (min ε₄ ε₅) ε₆)
  have hε₀_pos : 0 < ε₀ := by
    simp only [ε₀, lt_min_iff]
    exact ⟨⟨⟨zero_lt_one, Real.rpow_pos_of_pos (div_pos hγ hK₀_pos) _⟩,
        ⟨Real.rpow_pos_of_pos (by positivity) _, Real.rpow_pos_of_pos (by positivity) _⟩⟩,
      ⟨⟨Real.rpow_pos_of_pos (by positivity) _, by dsimp [ε₅]; positivity⟩,
        by dsimp [ε₆]; positivity⟩⟩
  refine ⟨ε₀, hε₀_pos, K₀, hK₀_pos, K₁, hK₁_pos, K₂, hK₂_pos, ?_⟩
  intro ε hε hε_lt κ r m X n₀ n Z C₂ β₀ hsol hreg hH0 hH1 hH2 hH3 hH4 hH7 hH9 hZ
  simp only [ε₀, lt_min_iff] at hε_lt
  rcases hε_lt with ⟨⟨⟨hε_le', hε_lt1⟩, ⟨hε_lt2, hε_lt3⟩⟩, ⟨⟨hε_lt4, hε_lt5⟩, hε_lt6⟩⟩
  have hε_le : ε ≤ 1 := hε_le'.le
  have hε_lag : K₀ * ε ^ (1 - δ) < γ :=
    (lt_div_iff₀' hK₀_pos).mp (rpow_lt_of_lt_rpow_one_div hε (div_pos hγ hK₀_pos)
      (sub_pos.mpr hδ1) hε_lt1)
  have hε_coeff : (r_L / 8) * ε ^ (1 - δ) ≤ η₂ := by
    have hpow := (rpow_lt_of_lt_rpow_one_div hε (by positivity) (sub_pos.mpr hδ1) hε_lt2).le
    rw [le_div_iff₀ hrL] at hpow; linarith
  have hε_F2 : secondMomentRemConst L r_L A_m p * K₂ ^ 2 * ε ^ δ ≤ r_L / 8 := by
    have hpow := (rpow_lt_of_lt_rpow_one_div hε (by positivity) hδ0 hε_lt3).le
    rwa [le_div_iff₀' (by positivity)] at hpow
  have hε_F1 : firstMomentRawConst L r_L A_m p * K₂ * ε ^ δ ≤ c₀ := by
    have hpow := (rpow_lt_of_lt_rpow_one_div hε (by positivity) hδ0 hε_lt4).le
    rwa [le_div_iff₀' (by positivity)] at hpow
  have hε_mort : higherMomentMortConst L r_L A_m p k₀ * K₂ * ε ≤ η₂ := by
    have h1 := hε_lt5.le; dsimp [ε₅] at h1; rwa [le_div_iff₀' (by positivity)] at h1
  have hε_A₀ : ε ≤ η / (4 * A₀) := hε_lt6.le
  dsimp only
  let H₂ := rawBootstrapH2 ε η η₂ X
  let H₁ := rawBootstrapH1 ε η r_L δ H₂
  have hH₂_cont : ContinuousOn H₂ (Ici 0) :=
    continuousOn_rawBootstrapH2 hε hη hη₂_pos.le hH7 le_rfl
  have hH₂_bd : ∀ t ≥ 0, 1 ≤ H₂ t ∧ H₂ t ≤ 3 := fun t ht ↦
    rawBootstrapH2_mem_Icc hε hη hη₂_pos.le hH7 le_rfl ht
  have hH₁_nn : ∀ t ≥ 0, 0 ≤ H₁ t := fun t ht ↦ rawBootstrapH1_nonneg hε hrL.le ht H₂
  have hH₁₂ : ∀ t ≥ 0, 1 + H₁ t ≤ H₂ t := fun t ht ↦
    one_add_rawBootstrapH1_le_rawBootstrapH2 hε hη hrL hη_le hε_coeff hH7 le_rfl ht
  have hH₁_large : ∀ t ≥ max 0 ((ε ^ 2 / η) * Real.log (4 / (3 * ε ^ (1 - δ)))),
      H₁ t ≤ 3 * ε ^ (1 - δ) := by
    intro t ht
    have harg_le : -(η / ε ^ 2) * t ≤ Real.log ((3 / 4 : ℝ) * ε ^ (1 - δ)) := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht)
        (by positivity : 0 ≤ η / ε ^ 2)
      have hrew : (η / ε ^ 2) * ((ε ^ 2 / η) * Real.log (4 / (3 * ε ^ (1 - δ)))) =
          Real.log (4 / (3 * ε ^ (1 - δ))) := by field_simp [hη.ne', hε.ne']
      have hlog_neg :
          -Real.log (4 / (3 * ε ^ (1 - δ))) = Real.log ((3 / 4 : ℝ) * ε ^ (1 - δ)) := by
        rw [← Real.log_inv (4 / (3 * ε ^ (1 - δ))), inv_div]; congr 1; ring
      linarith
    have hexp_le : Real.exp (-(η / ε ^ 2) * t) ≤ (3 / 4 : ℝ) * ε ^ (1 - δ) :=
      (Real.exp_le_exp.mpr harg_le).trans_eq (Real.exp_log (by positivity))
    exact rawBootstrapH1_le_three_mul_rpow_of_exp_le hε hrL ((le_max_left _ _).trans ht)
      (hH₂_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ ⟨by linarith [(hH₂_bd s hs.1).1], (hH₂_bd s hs.1).2⟩) hexp_le
  have hboot_Icc : ∀ {T : ℝ}, 0 ≤ T →
      (∀ t ∈ Icc 0 T,
        centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂ t ∧
        |centralMoment (traitDist n) 2 t - ε ^ 2| ≤ K₁ * ε ^ 2 * H₁ t ∧
        |meanTrait (traitDist n) t - Z t| ≤ K₀ * ε ^ (1 - δ)) →
      ∀ t ∈ Icc 0 T,
        centralMoment (traitDist n) (2 * k₀) t < K₂ * ε ^ (2 * k₀) * H₂ t ∧
        |centralMoment (traitDist n) 2 t - ε ^ 2| < K₁ * ε ^ 2 * H₁ t ∧
        |meanTrait (traitDist n) t - Z t| < K₀ * ε ^ (1 - δ) := by
    intro T hT hle
    have hX_cont : ContinuousOn X (Icc 0 T) :=
      (hasControlledOptimumDrift_iff.mp hH7).2.2.1.continuous.continuousOn
    have hlag_Z : ∀ s ∈ Icc 0 T, |Z s - X s| ≤ L - γ := fun s hs ↦
      (hasUniformLagMargin_iff.mp hH9).2.2 s hs.1
    have hlag_sh : ∀ s ∈ Icc 0 T, |shiftedMean (traitDist n) X s| ≤ L := fun s hs ↦ by
      rw [shiftedMean_apply]
      have htri := abs_add_le (meanTrait (traitDist n) s - Z s) (Z s - X s)
      rw [show (meanTrait (traitDist n) s - Z s) + (Z s - X s) =
        meanTrait (traitDist n) s - X s by ring] at htri
      linarith [(hle s hs).2.2, hlag_Z s hs]
    have hM2_le : ∀ s ∈ Icc 0 T, centralMoment (traitDist n) 2 s ≤ K₁ * ε ^ 2 * H₂ s :=
      fun s hs ↦ by
        have h1 := (abs_le.mp (hle s hs).2.1).2
        have hK_sq : ε ^ 2 ≤ K₁ * ε ^ 2 := le_mul_of_one_le_left (sq_nonneg ε) hK₁_ge1
        calc centralMoment (traitDist n) 2 s ≤ K₁ * ε ^ 2 * (1 + H₁ s) := by linarith
          _ ≤ K₁ * ε ^ 2 * H₂ s := mul_le_mul_of_nonneg_left (hH₁₂ s hs.1) (by positivity)
    have hH₂_volterra : ∀ t ∈ Icc 0 T,
        1 + Real.exp (-(η / ε ^ 2) * t) +
          (ε ^ 2)⁻¹ * η₂ *
            (∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) ≤ H₂ t := by
      intro t ht
      have hfp := rawBootstrapH2_eq_bootstrapOp hε hη hη₂_pos.le hH7 le_rfl ht.1
      change H₂ t = bootstrapOp ε η η₂ X H₂ t at hfp
      rw [hfp, bootstrapOp_apply]
      have hI2_nn : 0 ≤ ε⁻¹ * η₂ *
          (∫ s in (0 : ℝ)..t, H₂ s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          mul_nonneg (mul_nonneg (by linarith [(hH₂_bd s hs.1).1]) (abs_nonneg _))
            (Real.exp_pos _).le)
      linarith
    have h2k_lt := abs_higherMoment_lt_on_Icc hT hsol hreg hH0 hH1 hH2 hH3 hH4 hX_cont
      hε_le hK₁_ge1 hK₁₂ hC₁_le hK₂_rep hε_mort (hH₂_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hH₂_bd s hs.1) hH₂_volterra hlag_sh hM2_le fun s hs ↦ (hle s hs).1
    have h2_lt := abs_centralMoment_two_sub_sq_lt_on_Icc hT hsol hreg hH0 hH1 hH2 hH3 hH4 hX_cont
      hε_le hδ0 hδ1 hη_le hK₁_gt hK₁₂ (hH₂_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hH₂_bd s hs.1) hε_F2 hlag_sh hM2_le fun s hs ↦ (hle s hs).1
    have h1_lt := abs_meanTrait_sub_approxMeanTrait_lt_on_Icc hT hsol hreg hH0 hH1 hH2 hH3 hZ
      hX_cont hε_le hη hδ0 hδ1 hK₁_ge1 hK₁₂ hK₀_gt hk₀ hγ hlag_Z hε_lag hε_A₀ hε_F1
      (hH₂_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hH₂_bd s hs.1)
      (fun s hs ↦ hH₁₂ s hs.1) (fun s hs ↦ (hle s hs).2.2) (fun s hs ↦ (hle s hs).2.1)
      fun s hs ↦ (hle s hs).1
    exact fun t ht ↦ ⟨h2k_lt t ht, h2_lt t ht, h1_lt t ht⟩
  have h0_strict : centralMoment (traitDist n) (2 * k₀) 0 < K₂ * ε ^ (2 * k₀) * H₂ 0 ∧
      |centralMoment (traitDist n) 2 0 - ε ^ 2| < K₁ * ε ^ 2 * H₁ 0 ∧
      |meanTrait (traitDist n) 0 - Z 0| < K₀ * ε ^ (1 - δ) := by
    have hM2k0 := (isInitiallyConcentrated_iff.mp hH4).2.2.2.2.2.2.1
    have hM2_0 : centralMoment (traitDist n) 2 0 ≤ (C₁ + 1) * ε ^ 2 :=
      centralMoment_two_le_of_even_moment hε (by omega) (integrable_traitDist hsol le_rfl)
        (traitDist_nonneg hsol le_rfl) (hsol.integral_traitDist_eq_one le_rfl)
        (integrable_pow_abs_mul_traitDist hsol (2 * k₀) le_rfl) hM2k0
    have hM2_0_nn := centralMoment_even_nonneg (traitDist_nonneg hsol le_rfl) 1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [H₂]; rw [rawBootstrapH2_zero]
      have h1 : C₁ * ε ^ (2 * k₀) ≤ K₂ * ε ^ (2 * k₀) :=
        mul_le_mul_of_nonneg_right hC₁_le (pow_nonneg hε.le _)
      linarith [show 0 < K₂ * ε ^ (2 * k₀) by positivity]
    · dsimp only [H₁]; rw [rawBootstrapH1_zero, mul_one]
      have habs : |centralMoment (traitDist n) 2 0 - ε ^ 2| ≤ (C₁ + 1) * ε ^ 2 :=
        abs_le.mpr ⟨by nlinarith [hC₁, sq_nonneg ε, hM2_0_nn], by linarith [sq_nonneg ε]⟩
      exact habs.trans_lt (mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hε))
    · rw [(isApproxMeanTrait_iff.mp hZ).1, sub_self, abs_zero]
      exact mul_pos hK₀_pos (Real.rpow_pos_of_pos hε (1 - δ))
  have hinit_interval : ∃ t₀ > 0, ∀ t ∈ Icc 0 t₀,
      centralMoment (traitDist n) (2 * k₀) t < K₂ * ε ^ (2 * k₀) * H₂ t ∧
      |centralMoment (traitDist n) 2 t - ε ^ 2| < K₁ * ε ^ 2 * H₁ t ∧
      |meanTrait (traitDist n) t - Z t| < K₀ * ε ^ (1 - δ) := by
    let Φ : ℝ → ℝ := fun t ↦
      max (max (centralMoment (traitDist n) (2 * k₀) t - K₂ * ε ^ (2 * k₀) * H₂ t)
          (|centralMoment (traitDist n) 2 t - ε ^ 2| - K₁ * ε ^ 2 * H₁ t))
        (|meanTrait (traitDist n) t - Z t| - K₀ * ε ^ (1 - δ))
    have hΦ_cont := continuousOn_bootstrapFunctional (K₀ := K₀) (K₁ := K₁) (K₂ := K₂) (δ := δ)
      (k₀ := k₀) hsol (isApproxMeanTrait_iff.mp hZ).2.1
      (continuousOn_rawBootstrapH1 ε η r_L δ hH₂_cont) hH₂_cont
    have hΦ0 : Φ 0 < 0 := max_lt (max_lt (sub_neg.mpr h0_strict.1) (sub_neg.mpr h0_strict.2.1))
      (sub_neg.mpr h0_strict.2.2)
    obtain ⟨δt, hδt_pos, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hΦ_cont 0 le_rfl) (-Φ 0) (neg_pos.mpr hΦ0)
    refine ⟨δt / 2, half_pos hδt_pos, fun t ht ↦ ?_⟩
    have hdist : dist t 0 < δt := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    have hΦt_lt : Φ t < 0 := by
      have hd := hball ht.1 hdist; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have h1 := max_lt_iff.mp hΦt_lt
    have h2 := max_lt_iff.mp h1.1
    exact ⟨sub_neg.mp h2.1, sub_neg.mp h2.2, sub_neg.mp h1.2⟩
  exact ⟨hH₂_bd, hH₁_nn, hH₁₂, hH₁_large, hinit_interval, hboot_Icc⟩

/-- Global-in-time (`∀ t ≥ 0`) central moment and mean-trait bootstrap estimates for
`centralMoment (traitDist n) (2 * k₀)`, `centralMoment (traitDist n) 2 - ε ^ 2`, and
`meanTrait (traitDist n) - Z`, with uniform `ε`-independent constants `K₀, K₁, K₂ > 0` and
threshold `ε₀ > 0`, together with `1 ≤ H₂(t) ≤ 3` and eventual decay
`H₁(t) ≤ 3 * ε ^ (1 - δ)`. -/
theorem proposition_moment_estimates
    (L A₀ r_L A_m C₁ η L_X γ : ℝ) (p k₀ : ℕ) (δ : ℝ)
    (hL : 0 < L) (hA₀ : 0 < A₀) (hrL : 0 < r_L) (hAm : 0 < A_m) (hC₁ : 0 ≤ C₁)
    (hη : 0 < η) (hη_le : η ≤ r_L / 2) (hLX : 0 < L_X) (hγ : 0 < γ)
    (hp : 1 < p) (hk₀ : p + 4 ≤ 2 * k₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ε₀ > 0, ∃ K₀ > 0, ∃ K₁ > 0, ∃ K₂ > 0,
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∀ {κ : ℝ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
          {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {C₂ β₀ : ℝ},
          IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n →
          HasMortalityRegularity m →
          IsMortalityNonneg m →
          IsMortalityLocallyConvex L A₀ m →
          IsBirthDominating L r_L r m →
          HasThirdDerivPolyGrowth p A_m m →
          IsInitiallyConcentrated ε L r_L η C₁ C₂ β₀ p k₀ m (traitDist n) →
          HasControlledOptimumDrift ε η L_X X →
          HasUniformLagMargin L γ Z X →
          IsApproxMeanTrait m X (meanTrait (traitDist n) 0) Z →
          let η₂ := η / (9 + 3 * L_X * η)
          let H₂ := rawBootstrapH2 ε η η₂ X
          let H₁ := rawBootstrapH1 ε η r_L δ H₂
          (∀ t ≥ 0, 1 ≤ H₂ t ∧ H₂ t ≤ 3) ∧
          (∀ t ≥ 0, 0 ≤ H₁ t) ∧
          (∀ t ≥ 0, 1 + H₁ t ≤ H₂ t) ∧
          (∀ t ≥ max 0 ((ε ^ 2 / η) * Real.log (4 / (3 * ε ^ (1 - δ)))),
            H₁ t ≤ 3 * ε ^ (1 - δ)) ∧
          (∀ t ≥ 0,
            centralMoment (traitDist n) (2 * k₀) t < K₂ * ε ^ (2 * k₀) * H₂ t ∧
            |centralMoment (traitDist n) 2 t - ε ^ 2| < K₁ * ε ^ 2 * H₁ t ∧
            |meanTrait (traitDist n) t - Z t| < K₀ * ε ^ (1 - δ)) := by
  obtain ⟨ε₀, hε₀, K₀, hK₀, K₁, hK₁, K₂, hK₂, hlem⟩ :=
    lemma_finite_exit_time_strict_bootstrap L A₀ r_L A_m C₁ η L_X γ p k₀ δ
      hL hA₀ hrL hAm hC₁ hη hη_le hLX hγ hp hk₀ hδ0 hδ1
  refine ⟨ε₀, hε₀, K₀, hK₀, K₁, hK₁, K₂, hK₂, ?_⟩
  intro ε hε hε_lt κ r m X n₀ n Z C₂ β₀ hsol hreg hH0 hH1 hH2 hH3 hH4 hH7 hH9 hZ
  obtain ⟨hH2_bd, hH1_nn, hH12, hH1_large, ⟨t₀, ht₀_pos, hinit⟩, hboot⟩ :=
    hlem hε hε_lt hsol hreg hH0 hH1 hH2 hH3 hH4 hH7 hH9 hZ
  dsimp only at hH2_bd hH1_nn hH12 hH1_large hinit hboot ⊢
  let η₂ := η / (9 + 3 * L_X * η)
  let H₂ := rawBootstrapH2 ε η η₂ X
  let H₁ := rawBootstrapH1 ε η r_L δ H₂
  have hH₂_cont : ContinuousOn H₂ (Ici 0) :=
    continuousOn_rawBootstrapH2 hε hη (div_nonneg hη.le (by positivity)) hH7 le_rfl
  let Φ : ℝ → ℝ := fun t ↦
    max (max (centralMoment (traitDist n) (2 * k₀) t - K₂ * ε ^ (2 * k₀) * H₂ t)
        (|centralMoment (traitDist n) 2 t - ε ^ 2| - K₁ * ε ^ 2 * H₁ t))
      (|meanTrait (traitDist n) t - Z t| - K₀ * ε ^ (1 - δ))
  have hΦ_cont := continuousOn_bootstrapFunctional (K₀ := K₀) (K₁ := K₁) (K₂ := K₂) (δ := δ)
    (k₀ := k₀) hsol (isApproxMeanTrait_iff.mp hZ).2.1
    (continuousOn_rawBootstrapH1 ε η r_L δ hH₂_cont) hH₂_cont
  have h0 := hinit 0 ⟨le_rfl, ht₀_pos.le⟩
  have hΦ0 : Φ 0 < 0 := max_lt (max_lt (sub_neg.mpr h0.1) (sub_neg.mpr h0.2.1))
    (sub_neg.mpr h0.2.2)
  have hΦ_glob : ∀ t ≥ 0, Φ t < 0 := by
    refine global_of_continuousOn_strict_bootstrap hΦ_cont hΦ0 fun T hT hle ↦ ?_
    have hstrict := hboot hT.le fun s hs ↦ by
      have h1 := max_le_iff.mp (hle s hs)
      have h2 := max_le_iff.mp h1.1
      exact ⟨sub_nonpos.mp h2.1, sub_nonpos.mp h2.2, sub_nonpos.mp h1.2⟩
    intro t ht
    have ht_lt := hstrict t ht
    exact max_lt (max_lt (sub_neg.mpr ht_lt.1) (sub_neg.mpr ht_lt.2.1)) (sub_neg.mpr ht_lt.2.2)
  refine ⟨hH2_bd, hH1_nn, hH12, hH1_large, fun t ht ↦ ?_⟩
  have h1 := max_lt_iff.mp (hΦ_glob t ht)
  have h2 := max_lt_iff.mp h1.1
  exact ⟨sub_neg.mp h2.1, sub_neg.mp h2.2, sub_neg.mp h1.2⟩

end Papers.arxiv_2501_07379
