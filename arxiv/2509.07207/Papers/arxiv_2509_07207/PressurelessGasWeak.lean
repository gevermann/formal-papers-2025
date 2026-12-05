module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mack Dowell Komba Moudoumou, Fulgence Eyi
   Obiang, Octave Moutsinga, "Generalized variational principle for an accelerated pressureless
   gas model", arXiv:2509.07207, https://arxiv.org/abs/2509.07207. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Weak Solutions and Probabilistic Resolution for Pressureless Accelerated Gas

Formalization of the Section 5 weak-solution framework for the forced and unforced pressureless
accelerated gas systems on `ℝ` (`arXiv:2509.07207`, Section 5 preamble and Subsection 5.1):
weak one-sided limits and weakly càdlàg measure fields, the product `SignedMeasure (ℝ × ℝ)`
jump measure `Δ(m)` and its pairing on `Ioc t₁ t₂`, Definition 5.1 of weak solutions to the
discontinuous forced system and the continuous pressureless system, conversion from continuous
solutions to forced solutions, and Lemma 5.2 (probabilistic resolution via generalized Dermoune
equations).

## Main declarations
- `IsWeakRightLimit`, `IsWeakLeftLimit`, `IsWeaklyCadlagMeasureFieldOn`,
  `IsWeaklyCadlagMeasureField`: weak one-sided convergence and weakly càdlàg `FiniteMeasure ℝ`
  fields.
- `tendsto_integral_of_isWeakRightLimit`, `tendsto_integral_of_isWeakLeftLimit`: weak
  convergence of integrals against `C_c(ℝ, ℝ)` test functions.
- `jumpSignedMeasure`, `integral_jumpSignedMeasure_Ioc`, `jumpMeasureIntegral`,
  `SummableJumpMeasureIntegral`, `jumpMeasureIntegral_eq_sum`: product jump signed measure `Δ(m)`
  on `ℝ × ℝ`, summability guard, and evaluation against test functions on `(t₁, t₂]`.
- `SpaceTestFn`, `IsWeaklyCadlagWeightedFieldOn`, `IsWeaklyCadlagSignedMeasureFieldOn`,
  `IsWeakSolutionForcedGasOn`, `IsWeakSolutionForcedGas`, `IsWeakSolutionContinuousGasOn`,
  `IsWeakSolutionContinuousGas`, `IsWeakSolutionContinuousGasOn.toForcedGasOn`: Definition 5.1
  weak-solution predicates and the canonical embedding of continuous solutions into forced
  solutions with `a = 0`, `ν = γ ρ`.
- `probabilistic_resolution`, `probabilistic_resolution_forced`: Lemma 5.2 constructing a weak
  solution from a continuous stochastic process solving the generalized Dermoune equations.
-/

public section

namespace Papers.arxiv_2509_07207

open MeasureTheory Filter Topology
open scoped Distributions BoundedContinuousFunction CompactlySupported ENNReal NNReal Interval

/-! ### Weak Limits, Weakly Càdlàg Measure Fields, and Jump Signed Measure -/

/-- Weak right limit of a `FiniteMeasure ℝ` field `m` at `t`: `m s → mPlus` weakly as
`s → t⁺`. -/
def IsWeakRightLimit (m : ℝ → FiniteMeasure ℝ) (t : ℝ) (mPlus : FiniteMeasure ℝ) : Prop :=
  Filter.Tendsto m (nhdsWithin t (Set.Ioi t)) (nhds mPlus)

/-- Unfolding characterization of `IsWeakRightLimit`. -/
theorem isWeakRightLimit_iff (m : ℝ → FiniteMeasure ℝ) (t : ℝ) (mPlus : FiniteMeasure ℝ) :
    IsWeakRightLimit m t mPlus ↔
      Filter.Tendsto m (nhdsWithin t (Set.Ioi t)) (nhds mPlus) :=
  Iff.rfl

/-- Weak left limit of a `FiniteMeasure ℝ` field `m` at `t`: `m s → mMinus` weakly as
`s → t⁻`. -/
def IsWeakLeftLimit (m : ℝ → FiniteMeasure ℝ) (t : ℝ) (mMinus : FiniteMeasure ℝ) : Prop :=
  Filter.Tendsto m (nhdsWithin t (Set.Iio t)) (nhds mMinus)

/-- Unfolding characterization of `IsWeakLeftLimit`. -/
theorem isWeakLeftLimit_iff (m : ℝ → FiniteMeasure ℝ) (t : ℝ) (mMinus : FiniteMeasure ℝ) :
    IsWeakLeftLimit m t mMinus ↔
      Filter.Tendsto m (nhdsWithin t (Set.Iio t)) (nhds mMinus) :=
  Iff.rfl

/-- Weakly càdlàg `FiniteMeasure ℝ` field on a time set `I` with left-limit field `mMinus`: at
every `t ∈ I`, `m` is weakly right-continuous and admits weak left limit `mMinus t`. -/
def IsWeaklyCadlagMeasureFieldOn (I : Set ℝ) (m mMinus : ℝ → FiniteMeasure ℝ) : Prop :=
  ∀ t ∈ I, Filter.Tendsto m (nhdsWithin t (Set.Ici t)) (nhds (m t)) ∧
    IsWeakLeftLimit m t (mMinus t)

/-- Unfolding characterization of `IsWeaklyCadlagMeasureFieldOn`. -/
theorem isWeaklyCadlagMeasureFieldOn_iff (I : Set ℝ) (m mMinus : ℝ → FiniteMeasure ℝ) :
    IsWeaklyCadlagMeasureFieldOn I m mMinus ↔
      ∀ t ∈ I, Filter.Tendsto m (nhdsWithin t (Set.Ici t)) (nhds (m t)) ∧
        IsWeakLeftLimit m t (mMinus t) :=
  Iff.rfl

/-- Weakly càdlàg `FiniteMeasure ℝ` field on `(0, ∞)` with left-limit field `mMinus`. -/
def IsWeaklyCadlagMeasureField (m mMinus : ℝ → FiniteMeasure ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Filter.Tendsto m (nhdsWithin t (Set.Ici t)) (nhds (m t)) ∧
    IsWeakLeftLimit m t (mMinus t)

/-- Unfolding characterization of `IsWeaklyCadlagMeasureField`. -/
theorem isWeaklyCadlagMeasureField_iff (m mMinus : ℝ → FiniteMeasure ℝ) :
    IsWeaklyCadlagMeasureField m mMinus ↔
      ∀ t : ℝ, 0 < t → Filter.Tendsto m (nhdsWithin t (Set.Ici t)) (nhds (m t)) ∧
        IsWeakLeftLimit m t (mMinus t) :=
  Iff.rfl

/-- Equivalence between `IsWeaklyCadlagMeasureFieldOn (Set.Ioi 0)` and
`IsWeaklyCadlagMeasureField`. -/
theorem isWeaklyCadlagMeasureFieldOn_Ioi_zero_iff (m mMinus : ℝ → FiniteMeasure ℝ) :
    IsWeaklyCadlagMeasureFieldOn (Set.Ioi 0) m mMinus ↔ IsWeaklyCadlagMeasureField m mMinus :=
  Iff.rfl

/-- Weak right-continuity at `t` (`nhdsWithin t (Set.Ici t)`) is equivalent to having weak right
limit `m t` along `nhdsWithin t (Set.Ioi t)`. -/
theorem isWeakRightLimit_self_iff (m : ℝ → FiniteMeasure ℝ) (t : ℝ) :
    Filter.Tendsto m (nhdsWithin t (Set.Ici t)) (nhds (m t)) ↔ IsWeakRightLimit m t (m t) := by
  rw [isWeakRightLimit_iff, ← Set.insert_Ioi, nhdsWithin_insert, tendsto_sup]
  exact and_iff_right (tendsto_pure_nhds m t)

/-- Weak convergence of integrals against bounded continuous functions from a weak right
limit. -/
theorem tendsto_integral_bcf_of_isWeakRightLimit {m : ℝ → FiniteMeasure ℝ} {t : ℝ}
    {mPlus : FiniteMeasure ℝ} (hm : IsWeakRightLimit m t mPlus) (f : ℝ →ᵇ ℝ) :
    Filter.Tendsto (fun s ↦ ∫ x, f x ∂(m s : Measure ℝ)) (nhdsWithin t (Set.Ioi t))
      (nhds (∫ x, f x ∂(mPlus : Measure ℝ))) :=
  (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm) f

/-- Weak convergence of integrals against bounded continuous functions from a weak left limit. -/
theorem tendsto_integral_bcf_of_isWeakLeftLimit {m : ℝ → FiniteMeasure ℝ} {t : ℝ}
    {mMinus : FiniteMeasure ℝ} (hm : IsWeakLeftLimit m t mMinus) (f : ℝ →ᵇ ℝ) :
    Filter.Tendsto (fun s ↦ ∫ x, f x ∂(m s : Measure ℝ)) (nhdsWithin t (Set.Iio t))
      (nhds (∫ x, f x ∂(mMinus : Measure ℝ))) :=
  (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm) f

/-- Weak convergence of integrals against compactly supported continuous functions from a weak
right limit. -/
theorem tendsto_integral_of_isWeakRightLimit {m : ℝ → FiniteMeasure ℝ} {t : ℝ}
    {mPlus : FiniteMeasure ℝ} (hm : IsWeakRightLimit m t mPlus) (f : C_c(ℝ, ℝ)) :
    Filter.Tendsto (fun s ↦ ∫ x, f x ∂(m s : Measure ℝ)) (nhdsWithin t (Set.Ioi t))
      (nhds (∫ x, f x ∂(mPlus : Measure ℝ))) :=
  tendsto_integral_bcf_of_isWeakRightLimit hm f.toBoundedContinuousFunction

/-- Weak convergence of integrals against compactly supported continuous functions from a weak
left limit. -/
theorem tendsto_integral_of_isWeakLeftLimit {m : ℝ → FiniteMeasure ℝ} {t : ℝ}
    {mMinus : FiniteMeasure ℝ} (hm : IsWeakLeftLimit m t mMinus) (f : C_c(ℝ, ℝ)) :
    Filter.Tendsto (fun s ↦ ∫ x, f x ∂(m s : Measure ℝ)) (nhdsWithin t (Set.Iio t))
      (nhds (∫ x, f x ∂(mMinus : Measure ℝ))) :=
  tendsto_integral_bcf_of_isWeakLeftLimit hm f.toBoundedContinuousFunction

/-- Right-continuity of `s ↦ ∫ x, f x ∂(m s)` for a weakly càdlàg measure field. -/
theorem tendsto_integral_Ici_of_isWeaklyCadlag {I : Set ℝ} {m mMinus : ℝ → FiniteMeasure ℝ}
    (hm : IsWeaklyCadlagMeasureFieldOn I m mMinus) {t : ℝ} (ht : t ∈ I) (f : C_c(ℝ, ℝ)) :
    Filter.Tendsto (fun s ↦ ∫ x, f x ∂(m s : Measure ℝ)) (nhdsWithin t (Set.Ici t))
      (nhds (∫ x, f x ∂(m t : Measure ℝ))) :=
  (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hm t ht).1) f.toBoundedContinuousFunction

/-- Left-limit convergence of `s ↦ ∫ x, f x ∂(m s)` for a weakly càdlàg measure field. -/
theorem tendsto_integral_Iio_of_isWeaklyCadlag {I : Set ℝ} {m mMinus : ℝ → FiniteMeasure ℝ}
    (hm : IsWeaklyCadlagMeasureFieldOn I m mMinus) {t : ℝ} (ht : t ∈ I) (f : C_c(ℝ, ℝ)) :
    Filter.Tendsto (fun s ↦ ∫ x, f x ∂(m s : Measure ℝ)) (nhdsWithin t (Set.Iio t))
      (nhds (∫ x, f x ∂(mMinus t : Measure ℝ))) :=
  tendsto_integral_of_isWeakLeftLimit (hm t ht).2 f

/-- Product jump signed measure `Δ(m) = ∑_{t ∈ J} (m(t) - m⁻(t)) ⊗ δ_t` on `ℝ × ℝ` for a
finitely-jumping measure field with jump set `J : Finset ℝ`. -/
noncomputable def jumpSignedMeasure
    (m mMinus : ℝ → FiniteMeasure ℝ) (J : Finset ℝ) : SignedMeasure (ℝ × ℝ) :=
  ∑ t ∈ J, (((m t : Measure ℝ).prod (Measure.dirac t)).toSignedMeasure -
    ((mMinus t : Measure ℝ).prod (Measure.dirac t)).toSignedMeasure)

/-- Definitional unfolding of `jumpSignedMeasure`. -/
theorem jumpSignedMeasure_def (m mMinus : ℝ → FiniteMeasure ℝ) (J : Finset ℝ) :
    jumpSignedMeasure m mMinus J =
      ∑ t ∈ J, (((m t : Measure ℝ).prod (Measure.dirac t)).toSignedMeasure -
        ((mMinus t : Measure ℝ).prod (Measure.dirac t)).toSignedMeasure) := by
  unfold jumpSignedMeasure
  rfl

private lemma signedMeasure_integrable_of_bounded {X : Type*} [MeasurableSpace X]
    (μ : SignedMeasure X) {g : X → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    μ.Integrable g :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)

private lemma integral_finset_sum_signedMeasure {X : Type*} [MeasurableSpace X]
    {ι : Type*} (s : Finset ι) (σ : ι → SignedMeasure X) {g : X → ℝ}
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ∑ i ∈ s, σ i] =
      ∑ i ∈ s, ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; σ i] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, ← Measure.toSignedMeasure_zero,
        VectorMeasure.integral_mul_toSignedMeasure, integral_zero_measure, Finset.sum_empty]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        VectorMeasure.integral_add_vectorMeasure
          (signedMeasure_integrable_of_bounded (σ a) hg C hC)
          (signedMeasure_integrable_of_bounded (∑ i ∈ s, σ i) hg C hC),
        ih, Finset.sum_insert ha]

private lemma integral_prod_dirac_Ioc_mul (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (t₁ t₂ t : ℝ) :
    ∫ p : ℝ × ℝ, (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2 * f p.1
        ∂(μ.prod (Measure.dirac t)) =
      (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) t * ∫ x, f x ∂μ := by
  have hcomm : (fun p : ℝ × ℝ ↦ (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2 * f p.1) =
      fun p : ℝ × ℝ ↦ f p.1 * (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
    ext p
    exact mul_comm _ _
  rw [hcomm, integral_prod_mul, integral_dirac, mul_comm]

/-- Pairing of the product jump signed measure `jumpSignedMeasure m mMinus J` against
`(x, s) ↦ 1_{(t₁, t₂]}(s) * f(x)` evaluates to the sum of jump integrals over `J ∩ (t₁, t₂]`. -/
theorem integral_jumpSignedMeasure_Ioc (m mMinus : ℝ → FiniteMeasure ℝ) (J : Finset ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) (t₁ t₂ : ℝ) :
    ∫ᵛ p, (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2 * f p.1
        ∂[ContinuousLinearMap.mul ℝ ℝ; jumpSignedMeasure m mMinus J] =
      ∑ t ∈ J.filter (fun t ↦ t₁ < t ∧ t ≤ t₂),
        (∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ)) := by
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦ (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2 * f p.1
  have hg_meas : Measurable g :=
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd).mul
      (hf_meas.comp measurable_fst)
  have hg_bdd : ∀ p : ℝ × ℝ, |g p| ≤ max C 0 := fun p ↦ by
    dsimp [g]; rw [abs_mul]
    have hind : |(Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2| ≤ 1 := by
      by_cases hp : p.2 ∈ Set.Ioc t₁ t₂ <;> simp [hp]
    simpa only [one_mul] using
      mul_le_mul hind ((hf_bdd p.1).trans (le_max_left C 0)) (abs_nonneg _) zero_le_one
  rw [jumpSignedMeasure_def, integral_finset_sum_signedMeasure J _ hg_meas (max C 0) hg_bdd]
  have hterm : ∀ t ∈ J,
      ∫ᵛ p, g p ∂[ContinuousLinearMap.mul ℝ ℝ;
        ((m t : Measure ℝ).prod (Measure.dirac t)).toSignedMeasure -
          ((mMinus t : Measure ℝ).prod (Measure.dirac t)).toSignedMeasure] =
      if t₁ < t ∧ t ≤ t₂ then
        ∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ)
      else 0 := by
    intro t _
    have h1 : Integrable g ((m t : Measure ℝ).prod (Measure.dirac t)) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0) (Eventually.of_forall hg_bdd)
    have h2 : Integrable g ((mMinus t : Measure ℝ).prod (Measure.dirac t)) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0) (Eventually.of_forall hg_bdd)
    rw [VectorMeasure.integral_mul_toSignedMeasure_sub h1 h2,
      integral_prod_dirac_Ioc_mul (m t : Measure ℝ) t₁ t₂ t,
      integral_prod_dirac_Ioc_mul (mMinus t : Measure ℝ) t₁ t₂ t]
    by_cases ht : t ∈ Set.Ioc t₁ t₂
    · have ht' : t₁ < t ∧ t ≤ t₂ := ht; simp [ht, ht']
    · have ht' : ¬ (t₁ < t ∧ t ≤ t₂) := ht; simp [ht, ht']
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter]

/-- Specialization of `integral_jumpSignedMeasure_Ioc` to `f : C_c(ℝ, ℝ)`. -/
theorem integral_jumpSignedMeasure_Ioc_cc (m mMinus : ℝ → FiniteMeasure ℝ) (J : Finset ℝ)
    (f : C_c(ℝ, ℝ)) (t₁ t₂ : ℝ) :
    ∫ᵛ p, (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2 * f p.1
        ∂[ContinuousLinearMap.mul ℝ ℝ; jumpSignedMeasure m mMinus J] =
      ∑ t ∈ J.filter (fun t ↦ t₁ < t ∧ t ≤ t₂),
        (∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ)) :=
  integral_jumpSignedMeasure_Ioc m mMinus J f.continuous.measurable
    (fun x ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x) t₁ t₂

/-- Jump integral `∫_{(t₁, t₂]} ∫_ℝ f(x) Δ(m)(dx, dt)` defined as the `tsum` over `t ∈ (t₁, t₂]`
of `∫ f dm(t) - ∫ f dm⁻(t)`. -/
noncomputable def jumpMeasureIntegral
    (m mMinus : ℝ → FiniteMeasure ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∑' t : Set.Ioc t₁ t₂, (∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ))

/-- Definitional unfolding of `jumpMeasureIntegral`. -/
theorem jumpMeasureIntegral_def (m mMinus : ℝ → FiniteMeasure ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    jumpMeasureIntegral m mMinus f t₁ t₂ =
      ∑' t : Set.Ioc t₁ t₂, (∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ)) := by
  unfold jumpMeasureIntegral
  rfl

/-- Regularity predicate ensuring that every term in `jumpMeasureIntegral m mMinus f t₁ t₂` is
integrable on `(t₁, t₂]` and the jump series is summable. -/
def SummableJumpMeasureIntegral
    (m mMinus : ℝ → FiniteMeasure ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) : Prop :=
  (∀ t ∈ Set.Ioc t₁ t₂,
    Integrable f (m t : Measure ℝ) ∧ Integrable f (mMinus t : Measure ℝ)) ∧
  Summable fun t : Set.Ioc t₁ t₂ ↦
    (∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ))

/-- Unfolding characterization of `SummableJumpMeasureIntegral`. -/
theorem summableJumpMeasureIntegral_iff
    (m mMinus : ℝ → FiniteMeasure ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    SummableJumpMeasureIntegral m mMinus f t₁ t₂ ↔
      (∀ t ∈ Set.Ioc t₁ t₂,
        Integrable f (m t : Measure ℝ) ∧ Integrable f (mMinus t : Measure ℝ)) ∧
      Summable fun t : Set.Ioc t₁ t₂ ↦
        (∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ)) :=
  Iff.rfl

/-- A measure field with `m = mMinus` on `Set.Ioc t₁ t₂` satisfies `SummableJumpMeasureIntegral`
whenever `f` is integrable against `m t` on `(t₁, t₂]`. -/
theorem summableJumpMeasureIntegral_of_eqOn {m mMinus : ℝ → FiniteMeasure ℝ}
    {t₁ t₂ : ℝ} (h : Set.EqOn m mMinus (Set.Ioc t₁ t₂)) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Ioc t₁ t₂, Integrable f (m t : Measure ℝ)) :
    SummableJumpMeasureIntegral m mMinus f t₁ t₂ := by
  refine ⟨fun t ht ↦ ⟨hf t ht, (h ht) ▸ hf t ht⟩, ?_⟩
  have hzero : (fun t : Set.Ioc t₁ t₂ ↦
      ∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ)) = 0 := by
    ext t; simp [h t.2]
  rw [hzero]; exact summable_zero

/-- A continuous measure field (`mMinus = m`) satisfies `SummableJumpMeasureIntegral` whenever
`f` is integrable against `m t` on `(t₁, t₂]`. -/
theorem summableJumpMeasureIntegral_self (m : ℝ → FiniteMeasure ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ)
    (hf : ∀ t ∈ Set.Ioc t₁ t₂, Integrable f (m t : Measure ℝ)) :
    SummableJumpMeasureIntegral m m f t₁ t₂ :=
  summableJumpMeasureIntegral_of_eqOn (fun _ _ ↦ rfl) f hf

/-- When all jumps of `m` in `(t₁, t₂]` belong to a finite set `J : Finset ℝ` and `f` is
integrable on `(t₁, t₂]`, `SummableJumpMeasureIntegral` holds. -/
theorem summableJumpMeasureIntegral_of_finite (m mMinus : ℝ → FiniteMeasure ℝ) (J : Finset ℝ)
    {t₁ t₂ : ℝ} (hJ : ∀ t ∈ Set.Ioc t₁ t₂, t ∉ J → m t = mMinus t) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Ioc t₁ t₂,
      Integrable f (m t : Measure ℝ) ∧ Integrable f (mMinus t : Measure ℝ)) :
    SummableJumpMeasureIntegral m mMinus f t₁ t₂ := by
  classical
  refine ⟨hf, summable_of_ne_finset_zero (s := J.subtype (· ∈ Set.Ioc t₁ t₂)) fun t ht ↦ ?_⟩
  rw [hJ t.1 t.2 fun hmem ↦ ht (Finset.mem_subtype.mpr hmem), sub_self]

/-- A measure field with `m = mMinus` on `Set.Ioc t₁ t₂` has vanishing `jumpMeasureIntegral`. -/
theorem jumpMeasureIntegral_eq_zero_of_eqOn {m mMinus : ℝ → FiniteMeasure ℝ}
    {t₁ t₂ : ℝ} (h : Set.EqOn m mMinus (Set.Ioc t₁ t₂)) (f : ℝ → ℝ) :
    jumpMeasureIntegral m mMinus f t₁ t₂ = 0 := by
  rw [jumpMeasureIntegral_def]
  have hzero : ∀ t : Set.Ioc t₁ t₂,
      ∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ) = 0 := fun t ↦ by
    simp [h t.2]
  simp_rw [hzero, tsum_zero]

/-- A continuous measure field (`mMinus = m`) has zero jump integral. -/
@[simp]
theorem jumpMeasureIntegral_self (m : ℝ → FiniteMeasure ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    jumpMeasureIntegral m m f t₁ t₂ = 0 :=
  jumpMeasureIntegral_eq_zero_of_eqOn (fun _ _ ↦ rfl) f

/-- When all jumps of `m` in `(t₁, t₂]` belong to a finite set `J : Finset ℝ`,
`jumpMeasureIntegral m mMinus f t₁ t₂` reduces to the finite sum over `J.filter (t₁ < · ≤ t₂)`. -/
theorem jumpMeasureIntegral_eq_sum (m mMinus : ℝ → FiniteMeasure ℝ) (J : Finset ℝ)
    {t₁ t₂ : ℝ} (hJ : ∀ t ∈ Set.Ioc t₁ t₂, t ∉ J → m t = mMinus t) (f : ℝ → ℝ) :
    jumpMeasureIntegral m mMinus f t₁ t₂ =
      ∑ t ∈ J.filter (fun t ↦ t₁ < t ∧ t ≤ t₂),
        (∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ)) := by
  classical
  rw [jumpMeasureIntegral_def]
  let S : Finset (Set.Ioc t₁ t₂) := J.subtype (· ∈ Set.Ioc t₁ t₂)
  have hsupp : ∀ t : Set.Ioc t₁ t₂, t ∉ S →
      ∫ x, f x ∂(m t : Measure ℝ) - ∫ x, f x ∂(mMinus t : Measure ℝ) = 0 := by
    intro t ht
    rw [hJ t.1 t.2 fun hmem ↦ ht (Finset.mem_subtype.mpr hmem), sub_self]
  refine (tsum_eq_sum hsupp).trans (Finset.sum_bij (fun t _ ↦ (t : ℝ)) ?_ ?_ ?_ fun _ _ ↦ rfl)
  · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp ht, t.2.1, t.2.2⟩
  · intro _ _ _ _ hab; exact Subtype.ext hab
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htJ, ht1, ht2⟩
    exact ⟨⟨t, ht1, ht2⟩, Finset.mem_subtype.mpr htJ, rfl⟩

/-- Equivalence between the product `SignedMeasure` integral against `jumpSignedMeasure` and
`jumpMeasureIntegral` when all jumps in `(t₁, t₂]` lie in `J`. -/
theorem integral_jumpSignedMeasure_Ioc_eq_jumpMeasureIntegral
    (m mMinus : ℝ → FiniteMeasure ℝ) (J : Finset ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {t₁ t₂ : ℝ}
    (hJ : ∀ t ∈ Set.Ioc t₁ t₂, t ∉ J → m t = mMinus t) :
    ∫ᵛ p, (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) p.2 * f p.1
        ∂[ContinuousLinearMap.mul ℝ ℝ; jumpSignedMeasure m mMinus J] =
      jumpMeasureIntegral m mMinus f t₁ t₂ :=
  (integral_jumpSignedMeasure_Ioc m mMinus J hf_meas hf_bdd t₁ t₂).trans
    (jumpMeasureIntegral_eq_sum m mMinus J hJ f).symm

/-! ### Definition 5.1: Weak Solutions of Forced and Continuous Pressureless Gas -/

/-- Space `C_0^1(ℝ)` of compactly supported `C^1` test functions on `ℝ`. -/
abbrev SpaceTestFn : Type := 𝓓^{(1 : ℕ∞)}((⊤ : TopologicalSpace.Opens ℝ), ℝ)

/-- Convert a `C_0^1(ℝ)` test function to a `C_c(ℝ, ℝ)` compactly supported continuous map. -/
noncomputable def SpaceTestFn.toCompactlySupportedContinuousMap (f : SpaceTestFn) :
    C_c(ℝ, ℝ) where
  toFun := f
  continuous_toFun := f.continuous
  hasCompactSupport' := f.hasCompactSupport

/-- Coercion of `f.toCompactlySupportedContinuousMap` back to `ℝ → ℝ` equals `f`. -/
@[simp]
theorem SpaceTestFn.coe_toCompactlySupportedContinuousMap (f : SpaceTestFn) :
    (f.toCompactlySupportedContinuousMap : ℝ → ℝ) = f := by
  unfold SpaceTestFn.toCompactlySupportedContinuousMap
  rfl

/-- Weakly càdlàg condition on `I` for a weighted measure field `w * m` with left-limit field
`wMinus * mMinus`, including spatial integrability of `w` and `wMinus` on `I`. -/
def IsWeaklyCadlagWeightedFieldOn (I : Set ℝ)
    (m mMinus : ℝ → FiniteMeasure ℝ) (w wMinus : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, Integrable (fun x ↦ w x t) (m t : Measure ℝ) ∧
    Integrable (fun x ↦ wMinus x t) (mMinus t : Measure ℝ)) ∧
  ∀ (g : C_c(ℝ, ℝ)) (t : ℝ), t ∈ I →
    Filter.Tendsto (fun s ↦ ∫ x, g x * w x s ∂(m s : Measure ℝ))
      (nhdsWithin t (Set.Ici t)) (nhds (∫ x, g x * w x t ∂(m t : Measure ℝ))) ∧
    Filter.Tendsto (fun s ↦ ∫ x, g x * w x s ∂(m s : Measure ℝ))
      (nhdsWithin t (Set.Iio t)) (nhds (∫ x, g x * wMinus x t ∂(mMinus t : Measure ℝ)))

/-- Unfolding characterization of `IsWeaklyCadlagWeightedFieldOn`. -/
theorem isWeaklyCadlagWeightedFieldOn_iff (I : Set ℝ)
    (m mMinus : ℝ → FiniteMeasure ℝ) (w wMinus : ℝ → ℝ → ℝ) :
    IsWeaklyCadlagWeightedFieldOn I m mMinus w wMinus ↔
      (∀ t ∈ I, Integrable (fun x ↦ w x t) (m t : Measure ℝ) ∧
        Integrable (fun x ↦ wMinus x t) (mMinus t : Measure ℝ)) ∧
      ∀ (g : C_c(ℝ, ℝ)) (t : ℝ), t ∈ I →
        Filter.Tendsto (fun s ↦ ∫ x, g x * w x s ∂(m s : Measure ℝ))
          (nhdsWithin t (Set.Ici t)) (nhds (∫ x, g x * w x t ∂(m t : Measure ℝ))) ∧
        Filter.Tendsto (fun s ↦ ∫ x, g x * w x s ∂(m s : Measure ℝ))
          (nhdsWithin t (Set.Iio t)) (nhds (∫ x, g x * wMinus x t ∂(mMinus t : Measure ℝ))) :=
  Iff.rfl

/-- Weakly càdlàg condition on `I` for a `SignedMeasure ℝ` field `ν`: there exists a left-limit
field `νMinus : ℝ → SignedMeasure ℝ` such that `s ↦ ∫ᵛ x, g x ∂[mul; ν s]` is right-continuous
and converges to `∫ᵛ x, g x ∂[mul; νMinus t]` as `s → t⁻` for every `g : C_c(ℝ, ℝ)` and
`t ∈ I`. -/
def IsWeaklyCadlagSignedMeasureFieldOn (I : Set ℝ) (ν : ℝ → SignedMeasure ℝ) : Prop :=
  ∃ νMinus : ℝ → SignedMeasure ℝ, ∀ (g : C_c(ℝ, ℝ)) (t : ℝ), t ∈ I →
    Filter.Tendsto (fun s ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν s])
      (nhdsWithin t (Set.Ici t))
      (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t])) ∧
    Filter.Tendsto (fun s ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν s])
      (nhdsWithin t (Set.Iio t))
      (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; νMinus t]))

/-- Unfolding characterization of `IsWeaklyCadlagSignedMeasureFieldOn`. -/
theorem isWeaklyCadlagSignedMeasureFieldOn_iff (I : Set ℝ) (ν : ℝ → SignedMeasure ℝ) :
    IsWeaklyCadlagSignedMeasureFieldOn I ν ↔
      ∃ νMinus : ℝ → SignedMeasure ℝ, ∀ (g : C_c(ℝ, ℝ)) (t : ℝ), t ∈ I →
        Filter.Tendsto (fun s ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν s])
          (nhdsWithin t (Set.Ici t))
          (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t])) ∧
        Filter.Tendsto (fun s ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν s])
          (nhdsWithin t (Set.Iio t))
          (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; νMinus t])) :=
  Iff.rfl

/-- Definition 5.1 (on a time domain `I ⊆ (0, ∞)`): weak solution `(μ, u μ, a μ, ν)` with
left-limit fields `(μMinus, uMinus μMinus)` to the forced pressureless gas system with jumps
`(E1)`–`(E6)`, guarded by spatial integrability, time interval-integrability, jump summability,
and weak càdlàg regularity of `ν`. -/
def IsWeakSolutionForcedGasOn (I : Set ℝ)
    (μ μMinus : ℝ → FiniteMeasure ℝ) (u uMinus a : ℝ → ℝ → ℝ)
    (ν : ℝ → SignedMeasure ℝ) (μ₀ : FiniteMeasure ℝ) (u₀ a₀ : ℝ → ℝ)
    (ν₀ : SignedMeasure ℝ) : Prop :=
  IsWeaklyCadlagMeasureFieldOn I μ μMinus ∧
  IsWeaklyCadlagWeightedFieldOn I μ μMinus u uMinus ∧
  IsWeaklyCadlagSignedMeasureFieldOn I ν ∧
  (∀ t ∈ I, Integrable (fun x ↦ u x t ^ 2) (μ t : Measure ℝ) ∧
    Integrable (fun x ↦ a x t) (μ t : Measure ℝ)) ∧
  ((0 : ℝ) ∈ closure I → Integrable u₀ (μ₀ : Measure ℝ) ∧ Integrable a₀ (μ₀ : Measure ℝ)) ∧
  (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
    SummableJumpMeasureIntegral μ μMinus f t₁ t₂ ∧
    IntervalIntegrable (fun t ↦ ∫ x, deriv f x * u x t ∂(μ t : Measure ℝ)) volume t₁ t₂ ∧
    ∫ x, f x ∂(μ t₂ : Measure ℝ) - ∫ x, f x ∂(μ t₁ : Measure ℝ) =
      (∫ t in t₁..t₂, ∫ x, deriv f x * u x t ∂(μ t : Measure ℝ)) +
        jumpMeasureIntegral μ μMinus f t₁ t₂) ∧
  (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
    IntervalIntegrable
      (fun t ↦ ∫ x, deriv f x * (u x t ^ 2 + a x t) ∂(μ t : Measure ℝ)) volume t₁ t₂ ∧
    IntervalIntegrable
      (fun t ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t]) volume t₁ t₂ ∧
    Summable (fun t : Set.Ioc t₁ t₂ ↦
      ∫ x, f x * u x t ∂(μ t : Measure ℝ) - ∫ x, f x * uMinus x t ∂(μMinus t : Measure ℝ)) ∧
    ∫ x, f x * u x t₂ ∂(μ t₂ : Measure ℝ) - ∫ x, f x * u x t₁ ∂(μ t₁ : Measure ℝ) =
      (∫ t in t₁..t₂, ∫ x, deriv f x * (u x t ^ 2 + a x t) ∂(μ t : Measure ℝ)) +
      (∫ t in t₁..t₂, ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t]) +
      ∑' t : Set.Ioc t₁ t₂,
        (∫ x, f x * u x t ∂(μ t : Measure ℝ) - ∫ x, f x * uMinus x t ∂(μMinus t : Measure ℝ))) ∧
  ((0 : ℝ) ∈ closure I → ∀ g : C_c(ℝ, ℝ),
    Filter.Tendsto (fun t ↦ ∫ x, g x ∂(μ t : Measure ℝ))
      (nhdsWithin 0 I) (nhds (∫ x, g x ∂(μ₀ : Measure ℝ))) ∧
    Filter.Tendsto (fun t ↦ ∫ x, g x * a x t ∂(μ t : Measure ℝ))
      (nhdsWithin 0 I) (nhds (∫ x, g x * a₀ x ∂(μ₀ : Measure ℝ))) ∧
    Filter.Tendsto (fun t ↦ ∫ x, g x * u x t ∂(μ t : Measure ℝ))
      (nhdsWithin 0 I) (nhds (∫ x, g x * u₀ x ∂(μ₀ : Measure ℝ))) ∧
    Filter.Tendsto (fun t ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t])
      (nhdsWithin 0 I) (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν₀])))

/-- Unfolding characterization of `IsWeakSolutionForcedGasOn`. -/
theorem isWeakSolutionForcedGasOn_iff (I : Set ℝ)
    (μ μMinus : ℝ → FiniteMeasure ℝ) (u uMinus a : ℝ → ℝ → ℝ)
    (ν : ℝ → SignedMeasure ℝ) (μ₀ : FiniteMeasure ℝ) (u₀ a₀ : ℝ → ℝ)
    (ν₀ : SignedMeasure ℝ) :
    IsWeakSolutionForcedGasOn I μ μMinus u uMinus a ν μ₀ u₀ a₀ ν₀ ↔
      IsWeaklyCadlagMeasureFieldOn I μ μMinus ∧
      IsWeaklyCadlagWeightedFieldOn I μ μMinus u uMinus ∧
      IsWeaklyCadlagSignedMeasureFieldOn I ν ∧
      (∀ t ∈ I, Integrable (fun x ↦ u x t ^ 2) (μ t : Measure ℝ) ∧
        Integrable (fun x ↦ a x t) (μ t : Measure ℝ)) ∧
      ((0 : ℝ) ∈ closure I → Integrable u₀ (μ₀ : Measure ℝ) ∧ Integrable a₀ (μ₀ : Measure ℝ)) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
        SummableJumpMeasureIntegral μ μMinus f t₁ t₂ ∧
        IntervalIntegrable (fun t ↦ ∫ x, deriv f x * u x t ∂(μ t : Measure ℝ)) volume t₁ t₂ ∧
        ∫ x, f x ∂(μ t₂ : Measure ℝ) - ∫ x, f x ∂(μ t₁ : Measure ℝ) =
          (∫ t in t₁..t₂, ∫ x, deriv f x * u x t ∂(μ t : Measure ℝ)) +
            jumpMeasureIntegral μ μMinus f t₁ t₂) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
        IntervalIntegrable
          (fun t ↦ ∫ x, deriv f x * (u x t ^ 2 + a x t) ∂(μ t : Measure ℝ)) volume t₁ t₂ ∧
        IntervalIntegrable
          (fun t ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t]) volume t₁ t₂ ∧
        Summable (fun t : Set.Ioc t₁ t₂ ↦
          ∫ x, f x * u x t ∂(μ t : Measure ℝ) -
            ∫ x, f x * uMinus x t ∂(μMinus t : Measure ℝ)) ∧
        ∫ x, f x * u x t₂ ∂(μ t₂ : Measure ℝ) - ∫ x, f x * u x t₁ ∂(μ t₁ : Measure ℝ) =
          (∫ t in t₁..t₂, ∫ x, deriv f x * (u x t ^ 2 + a x t) ∂(μ t : Measure ℝ)) +
          (∫ t in t₁..t₂, ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t]) +
          ∑' t : Set.Ioc t₁ t₂,
            (∫ x, f x * u x t ∂(μ t : Measure ℝ) -
              ∫ x, f x * uMinus x t ∂(μMinus t : Measure ℝ))) ∧
      ((0 : ℝ) ∈ closure I → ∀ g : C_c(ℝ, ℝ),
        Filter.Tendsto (fun t ↦ ∫ x, g x ∂(μ t : Measure ℝ))
          (nhdsWithin 0 I) (nhds (∫ x, g x ∂(μ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * a x t ∂(μ t : Measure ℝ))
          (nhdsWithin 0 I) (nhds (∫ x, g x * a₀ x ∂(μ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * u x t ∂(μ t : Measure ℝ))
          (nhdsWithin 0 I) (nhds (∫ x, g x * u₀ x ∂(μ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t])
          (nhdsWithin 0 I) (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν₀]))) :=
  Iff.rfl

/-- Definition 5.1 on `ℝ × (0, ∞)`: weak solution `(μ, u μ, a μ, ν)` of the forced pressureless
gas system with jumps. -/
def IsWeakSolutionForcedGas
    (μ μMinus : ℝ → FiniteMeasure ℝ) (u uMinus a : ℝ → ℝ → ℝ)
    (ν : ℝ → SignedMeasure ℝ) (μ₀ : FiniteMeasure ℝ) (u₀ a₀ : ℝ → ℝ)
    (ν₀ : SignedMeasure ℝ) : Prop :=
  IsWeakSolutionForcedGasOn (Set.Ioi 0) μ μMinus u uMinus a ν μ₀ u₀ a₀ ν₀

/-- Explicit characterization of `IsWeakSolutionForcedGas` on `(0, ∞)`. -/
theorem isWeakSolutionForcedGas_iff
    (μ μMinus : ℝ → FiniteMeasure ℝ) (u uMinus a : ℝ → ℝ → ℝ)
    (ν : ℝ → SignedMeasure ℝ) (μ₀ : FiniteMeasure ℝ) (u₀ a₀ : ℝ → ℝ)
    (ν₀ : SignedMeasure ℝ) :
    IsWeakSolutionForcedGas μ μMinus u uMinus a ν μ₀ u₀ a₀ ν₀ ↔
      IsWeaklyCadlagMeasureField μ μMinus ∧
      IsWeaklyCadlagWeightedFieldOn (Set.Ioi 0) μ μMinus u uMinus ∧
      IsWeaklyCadlagSignedMeasureFieldOn (Set.Ioi 0) ν ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x ↦ u x t ^ 2) (μ t : Measure ℝ) ∧
        Integrable (fun x ↦ a x t) (μ t : Measure ℝ)) ∧
      (Integrable u₀ (μ₀ : Measure ℝ) ∧ Integrable a₀ (μ₀ : Measure ℝ)) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), 0 < t₁ → t₁ < t₂ →
        SummableJumpMeasureIntegral μ μMinus f t₁ t₂ ∧
        IntervalIntegrable (fun t ↦ ∫ x, deriv f x * u x t ∂(μ t : Measure ℝ)) volume t₁ t₂ ∧
        ∫ x, f x ∂(μ t₂ : Measure ℝ) - ∫ x, f x ∂(μ t₁ : Measure ℝ) =
          (∫ t in t₁..t₂, ∫ x, deriv f x * u x t ∂(μ t : Measure ℝ)) +
            jumpMeasureIntegral μ μMinus f t₁ t₂) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), 0 < t₁ → t₁ < t₂ →
        IntervalIntegrable
          (fun t ↦ ∫ x, deriv f x * (u x t ^ 2 + a x t) ∂(μ t : Measure ℝ)) volume t₁ t₂ ∧
        IntervalIntegrable
          (fun t ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t]) volume t₁ t₂ ∧
        Summable (fun t : Set.Ioc t₁ t₂ ↦
          ∫ x, f x * u x t ∂(μ t : Measure ℝ) -
            ∫ x, f x * uMinus x t ∂(μMinus t : Measure ℝ)) ∧
        ∫ x, f x * u x t₂ ∂(μ t₂ : Measure ℝ) - ∫ x, f x * u x t₁ ∂(μ t₁ : Measure ℝ) =
          (∫ t in t₁..t₂, ∫ x, deriv f x * (u x t ^ 2 + a x t) ∂(μ t : Measure ℝ)) +
          (∫ t in t₁..t₂, ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t]) +
          ∑' t : Set.Ioc t₁ t₂,
            (∫ x, f x * u x t ∂(μ t : Measure ℝ) -
              ∫ x, f x * uMinus x t ∂(μMinus t : Measure ℝ))) ∧
      (∀ g : C_c(ℝ, ℝ),
        Filter.Tendsto (fun t ↦ ∫ x, g x ∂(μ t : Measure ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, g x ∂(μ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * a x t ∂(μ t : Measure ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, g x * a₀ x ∂(μ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * u x t ∂(μ t : Measure ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, g x * u₀ x ∂(μ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν t])
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; ν₀]))) := by
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp
  have hIcc : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → (Set.Icc t₁ t₂ ⊆ Set.Ioi (0 : ℝ) ↔ 0 < t₁) := fun ht₁₂ ↦
    ⟨fun h ↦ h ⟨le_rfl, ht₁₂.le⟩, fun ht₁ _ ht ↦ ht₁.trans_le ht.1⟩
  simp only [IsWeakSolutionForcedGas, isWeakSolutionForcedGasOn_iff,
    isWeaklyCadlagMeasureFieldOn_Ioi_zero_iff, h0, forall_true_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hE1, hE2, hinit⟩
    exact ⟨fun f t₁ t₂ ht₁ ht₁₂ ↦ hE1 f t₁ t₂ ht₁₂ ((hIcc ht₁₂).mpr ht₁),
      fun f t₁ t₂ ht₁ ht₁₂ ↦ hE2 f t₁ t₂ ht₁₂ ((hIcc ht₁₂).mpr ht₁), hinit⟩
  · rintro ⟨hE1, hE2, hinit⟩
    exact ⟨fun f t₁ t₂ ht₁₂ hsub ↦ hE1 f t₁ t₂ ((hIcc ht₁₂).mp hsub) ht₁₂,
      fun f t₁ t₂ ht₁₂ hsub ↦ hE2 f t₁ t₂ ((hIcc ht₁₂).mp hsub) ht₁₂, hinit⟩

/-- Weak solution `(ρ, u ρ, γ ρ)` on a time domain `I ⊆ (0, ∞)` to the continuous forced
pressureless gas system without congestion (`a = 0`, `ν = γ ρ`, zero jumps), guarded by spatial
integrability and time interval-integrability. -/
def IsWeakSolutionContinuousGasOn (I : Set ℝ)
    (ρ : ℝ → FiniteMeasure ℝ) (u γ : ℝ → ℝ → ℝ)
    (ρ₀ : FiniteMeasure ℝ) (u₀ γ₀ : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ContinuousAt ρ t) ∧
  (∀ (g : C_c(ℝ, ℝ)) (t : ℝ), t ∈ I →
    ContinuousAt (fun s ↦ ∫ x, g x * u x s ∂(ρ s : Measure ℝ)) t ∧
    ContinuousAt (fun s ↦ ∫ x, g x * γ x s ∂(ρ s : Measure ℝ)) t) ∧
  (∀ t ∈ I, Integrable (fun x ↦ u x t) (ρ t : Measure ℝ) ∧
    Integrable (fun x ↦ u x t ^ 2) (ρ t : Measure ℝ) ∧
    Integrable (fun x ↦ γ x t) (ρ t : Measure ℝ)) ∧
  ((0 : ℝ) ∈ closure I → Integrable u₀ (ρ₀ : Measure ℝ) ∧ Integrable γ₀ (ρ₀ : Measure ℝ)) ∧
  (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
    IntervalIntegrable (fun t ↦ ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
    ∫ x, f x ∂(ρ t₂ : Measure ℝ) - ∫ x, f x ∂(ρ t₁ : Measure ℝ) =
      ∫ t in t₁..t₂, ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ)) ∧
  (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
    IntervalIntegrable (fun t ↦ ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
    IntervalIntegrable (fun t ↦ ∫ x, f x * γ x t ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
    ∫ x, f x * u x t₂ ∂(ρ t₂ : Measure ℝ) - ∫ x, f x * u x t₁ ∂(ρ t₁ : Measure ℝ) =
      (∫ t in t₁..t₂, ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ)) +
      (∫ t in t₁..t₂, ∫ x, f x * γ x t ∂(ρ t : Measure ℝ))) ∧
  ((0 : ℝ) ∈ closure I → ∀ g : C_c(ℝ, ℝ),
    Filter.Tendsto (fun t ↦ ∫ x, g x ∂(ρ t : Measure ℝ))
      (nhdsWithin 0 I) (nhds (∫ x, g x ∂(ρ₀ : Measure ℝ))) ∧
    Filter.Tendsto (fun t ↦ ∫ x, g x * u x t ∂(ρ t : Measure ℝ))
      (nhdsWithin 0 I) (nhds (∫ x, g x * u₀ x ∂(ρ₀ : Measure ℝ))) ∧
    Filter.Tendsto (fun t ↦ ∫ x, g x * γ x t ∂(ρ t : Measure ℝ))
      (nhdsWithin 0 I) (nhds (∫ x, g x * γ₀ x ∂(ρ₀ : Measure ℝ))))

/-- Unfolding characterization of `IsWeakSolutionContinuousGasOn`. -/
theorem isWeakSolutionContinuousGasOn_iff (I : Set ℝ)
    (ρ : ℝ → FiniteMeasure ℝ) (u γ : ℝ → ℝ → ℝ)
    (ρ₀ : FiniteMeasure ℝ) (u₀ γ₀ : ℝ → ℝ) :
    IsWeakSolutionContinuousGasOn I ρ u γ ρ₀ u₀ γ₀ ↔
      (∀ t ∈ I, ContinuousAt ρ t) ∧
      (∀ (g : C_c(ℝ, ℝ)) (t : ℝ), t ∈ I →
        ContinuousAt (fun s ↦ ∫ x, g x * u x s ∂(ρ s : Measure ℝ)) t ∧
        ContinuousAt (fun s ↦ ∫ x, g x * γ x s ∂(ρ s : Measure ℝ)) t) ∧
      (∀ t ∈ I, Integrable (fun x ↦ u x t) (ρ t : Measure ℝ) ∧
        Integrable (fun x ↦ u x t ^ 2) (ρ t : Measure ℝ) ∧
        Integrable (fun x ↦ γ x t) (ρ t : Measure ℝ)) ∧
      ((0 : ℝ) ∈ closure I → Integrable u₀ (ρ₀ : Measure ℝ) ∧ Integrable γ₀ (ρ₀ : Measure ℝ)) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
        IntervalIntegrable (fun t ↦ ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
        ∫ x, f x ∂(ρ t₂ : Measure ℝ) - ∫ x, f x ∂(ρ t₁ : Measure ℝ) =
          ∫ t in t₁..t₂, ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ)) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), t₁ < t₂ → Set.Icc t₁ t₂ ⊆ I →
        IntervalIntegrable
          (fun t ↦ ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
        IntervalIntegrable (fun t ↦ ∫ x, f x * γ x t ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
        ∫ x, f x * u x t₂ ∂(ρ t₂ : Measure ℝ) - ∫ x, f x * u x t₁ ∂(ρ t₁ : Measure ℝ) =
          (∫ t in t₁..t₂, ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ)) +
          (∫ t in t₁..t₂, ∫ x, f x * γ x t ∂(ρ t : Measure ℝ))) ∧
      ((0 : ℝ) ∈ closure I → ∀ g : C_c(ℝ, ℝ),
        Filter.Tendsto (fun t ↦ ∫ x, g x ∂(ρ t : Measure ℝ))
          (nhdsWithin 0 I) (nhds (∫ x, g x ∂(ρ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * u x t ∂(ρ t : Measure ℝ))
          (nhdsWithin 0 I) (nhds (∫ x, g x * u₀ x ∂(ρ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * γ x t ∂(ρ t : Measure ℝ))
          (nhdsWithin 0 I) (nhds (∫ x, g x * γ₀ x ∂(ρ₀ : Measure ℝ)))) :=
  Iff.rfl

/-- Weak solution `(ρ, u ρ, γ ρ)` on `ℝ × (0, ∞)` of the continuous forced pressureless gas
system without congestion. -/
def IsWeakSolutionContinuousGas
    (ρ : ℝ → FiniteMeasure ℝ) (u γ : ℝ → ℝ → ℝ)
    (ρ₀ : FiniteMeasure ℝ) (u₀ γ₀ : ℝ → ℝ) : Prop :=
  IsWeakSolutionContinuousGasOn (Set.Ioi 0) ρ u γ ρ₀ u₀ γ₀

/-- Explicit characterization of `IsWeakSolutionContinuousGas` on `(0, ∞)`. -/
theorem isWeakSolutionContinuousGas_iff
    (ρ : ℝ → FiniteMeasure ℝ) (u γ : ℝ → ℝ → ℝ)
    (ρ₀ : FiniteMeasure ℝ) (u₀ γ₀ : ℝ → ℝ) :
    IsWeakSolutionContinuousGas ρ u γ ρ₀ u₀ γ₀ ↔
      (∀ t : ℝ, 0 < t → ContinuousAt ρ t) ∧
      (∀ (g : C_c(ℝ, ℝ)) (t : ℝ), 0 < t →
        ContinuousAt (fun s ↦ ∫ x, g x * u x s ∂(ρ s : Measure ℝ)) t ∧
        ContinuousAt (fun s ↦ ∫ x, g x * γ x s ∂(ρ s : Measure ℝ)) t) ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x ↦ u x t) (ρ t : Measure ℝ) ∧
        Integrable (fun x ↦ u x t ^ 2) (ρ t : Measure ℝ) ∧
        Integrable (fun x ↦ γ x t) (ρ t : Measure ℝ)) ∧
      (Integrable u₀ (ρ₀ : Measure ℝ) ∧ Integrable γ₀ (ρ₀ : Measure ℝ)) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), 0 < t₁ → t₁ < t₂ →
        IntervalIntegrable (fun t ↦ ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
        ∫ x, f x ∂(ρ t₂ : Measure ℝ) - ∫ x, f x ∂(ρ t₁ : Measure ℝ) =
          ∫ t in t₁..t₂, ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ)) ∧
      (∀ (f : SpaceTestFn) (t₁ t₂ : ℝ), 0 < t₁ → t₁ < t₂ →
        IntervalIntegrable
          (fun t ↦ ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
        IntervalIntegrable (fun t ↦ ∫ x, f x * γ x t ∂(ρ t : Measure ℝ)) volume t₁ t₂ ∧
        ∫ x, f x * u x t₂ ∂(ρ t₂ : Measure ℝ) - ∫ x, f x * u x t₁ ∂(ρ t₁ : Measure ℝ) =
          (∫ t in t₁..t₂, ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ)) +
          (∫ t in t₁..t₂, ∫ x, f x * γ x t ∂(ρ t : Measure ℝ))) ∧
      (∀ g : C_c(ℝ, ℝ),
        Filter.Tendsto (fun t ↦ ∫ x, g x ∂(ρ t : Measure ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, g x ∂(ρ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * u x t ∂(ρ t : Measure ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, g x * u₀ x ∂(ρ₀ : Measure ℝ))) ∧
        Filter.Tendsto (fun t ↦ ∫ x, g x * γ x t ∂(ρ t : Measure ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, g x * γ₀ x ∂(ρ₀ : Measure ℝ)))) := by
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp
  have hIcc : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → (Set.Icc t₁ t₂ ⊆ Set.Ioi (0 : ℝ) ↔ 0 < t₁) := fun ht₁₂ ↦
    ⟨fun h ↦ h ⟨le_rfl, ht₁₂.le⟩, fun ht₁ _ ht ↦ ht₁.trans_le ht.1⟩
  simp only [IsWeakSolutionContinuousGas, isWeakSolutionContinuousGasOn_iff, h0, forall_true_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hE1, hE2, hinit⟩
    exact ⟨fun f t₁ t₂ ht₁ ht₁₂ ↦ hE1 f t₁ t₂ ht₁₂ ((hIcc ht₁₂).mpr ht₁),
      fun f t₁ t₂ ht₁ ht₁₂ ↦ hE2 f t₁ t₂ ht₁₂ ((hIcc ht₁₂).mpr ht₁), hinit⟩
  · rintro ⟨hE1, hE2, hinit⟩
    exact ⟨fun f t₁ t₂ ht₁₂ hsub ↦ hE1 f t₁ t₂ ((hIcc ht₁₂).mp hsub) ht₁₂,
      fun f t₁ t₂ ht₁₂ hsub ↦ hE2 f t₁ t₂ ((hIcc ht₁₂).mp hsub) ht₁₂, hinit⟩

/-- Every weak solution `(ρ, u ρ, γ ρ)` of the continuous system on an open set `I` is a weak
solution `(ρ, ρ, u, u, 0, γ ρ)` of the general forced system on `I` with zero congestion and force
`ν t = (ρ t).withDensityᵥ (γ · t)`. -/
theorem IsWeakSolutionContinuousGasOn.toForcedGasOn {I : Set ℝ} (hI : IsOpen I)
    {ρ : ℝ → FiniteMeasure ℝ} {u γ : ℝ → ℝ → ℝ}
    {ρ₀ : FiniteMeasure ℝ} {u₀ γ₀ : ℝ → ℝ}
    (h : IsWeakSolutionContinuousGasOn I ρ u γ ρ₀ u₀ γ₀) :
    IsWeakSolutionForcedGasOn I ρ ρ u u (fun _ _ ↦ 0)
      (fun t ↦ (ρ t : Measure ℝ).withDensityᵥ (fun x ↦ γ x t))
      ρ₀ u₀ (fun _ ↦ 0) ((ρ₀ : Measure ℝ).withDensityᵥ γ₀) := by
  rcases (isWeakSolutionContinuousGasOn_iff I ρ u γ ρ₀ u₀ γ₀).mp h with
    ⟨hρ_cont, huγ_cont, huγ_int, huγ₀_int, hE1, hE2, hinit⟩
  rw [isWeakSolutionForcedGasOn_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨(hρ_cont t ht).continuousWithinAt, (hρ_cont t ht).continuousWithinAt⟩
  · refine ⟨fun t ht ↦ ⟨(huγ_int t ht).1, (huγ_int t ht).1⟩, fun g t ht ↦ ?_⟩
    exact ⟨(huγ_cont g t ht).1.continuousWithinAt, (huγ_cont g t ht).1.continuousWithinAt⟩
  · refine ⟨fun t ↦ (ρ t : Measure ℝ).withDensityᵥ (fun x ↦ γ x t), fun g t ht ↦ ?_⟩
    have hmem_Ici : I ∈ nhdsWithin t (Set.Ici t) := mem_nhdsWithin_of_mem_nhds (hI.mem_nhds ht)
    have hmem_Iio : I ∈ nhdsWithin t (Set.Iio t) := mem_nhdsWithin_of_mem_nhds (hI.mem_nhds ht)
    have heq_t : ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
        (ρ t : Measure ℝ).withDensityᵥ (fun x ↦ γ x t)] =
        ∫ x, g x * γ x t ∂(ρ t : Measure ℝ) :=
      VectorMeasure.integral_mul_withDensityᵥ (huγ_int t ht).2.2
    rw [heq_t]
    refine ⟨((huγ_cont g t ht).2.continuousWithinAt).congr' ?_,
      ((huγ_cont g t ht).2.continuousWithinAt).congr' ?_⟩
    · filter_upwards [hmem_Ici] with s hs
      exact (VectorMeasure.integral_mul_withDensityᵥ (huγ_int s hs).2.2).symm
    · filter_upwards [hmem_Iio] with s hs
      exact (VectorMeasure.integral_mul_withDensityᵥ (huγ_int s hs).2.2).symm
  · exact fun t ht ↦ ⟨(huγ_int t ht).2.1, integrable_zero _ _ _⟩
  · exact fun h0 ↦ ⟨(huγ₀_int h0).1, integrable_zero _ _ _⟩
  · intro f t₁ t₂ ht₁₂ hsub
    have hf_int : ∀ t ∈ Set.Ioc t₁ t₂, Integrable f (ρ t : Measure ℝ) := fun t _ ↦
      Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖(f : ℝ →ᵇ ℝ)‖
        (Eventually.of_forall fun x ↦ (f : ℝ →ᵇ ℝ).norm_coe_le_norm x)
    obtain ⟨hE1_int, hE1_eq⟩ := hE1 f t₁ t₂ ht₁₂ hsub
    refine ⟨summableJumpMeasureIntegral_self ρ f t₁ t₂ hf_int, hE1_int, ?_⟩
    rw [hE1_eq, jumpMeasureIntegral_self, add_zero]
  · intro f t₁ t₂ ht₁₂ hsub
    obtain ⟨hE2_u, hE2_γ, hE2_eq⟩ := hE2 f t₁ t₂ ht₁₂ hsub
    have h_ae : (fun t ↦ ∫ x, f x * γ x t ∂(ρ t : Measure ℝ)) =ᵐ[volume.restrict (Set.uIoc t₁ t₂)]
        fun t ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (ρ t : Measure ℝ).withDensityᵥ (fun x ↦ γ x t)] := by
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le ht₁₂.le] at ht
      exact (VectorMeasure.integral_mul_withDensityᵥ (huγ_int t (hsub ⟨ht.1.le, ht.2⟩)).2.2).symm
    have hcongr : ∫ t in t₁..t₂, ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (ρ t : Measure ℝ).withDensityᵥ (fun x ↦ γ x t)] =
        ∫ t in t₁..t₂, ∫ x, f x * γ x t ∂(ρ t : Measure ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ht₁₂.le] at ht
      exact VectorMeasure.integral_mul_withDensityᵥ (huγ_int t (hsub ht)).2.2
    refine ⟨by simpa only [add_zero] using hE2_u, hE2_γ.congr_ae h_ae,
      by simp_rw [sub_self]; exact summable_zero, ?_⟩
    have hjump : (∑' t : Set.Ioc t₁ t₂,
        (∫ x, f x * u x t ∂(ρ t : Measure ℝ) - ∫ x, f x * u x t ∂(ρ t : Measure ℝ))) = 0 := by
      simp
    simp_rw [add_zero, hcongr, hjump, add_zero]
    exact hE2_eq
  · intro h0 g
    rcases hinit h0 g with ⟨hE3, hE5, hE6⟩
    refine ⟨hE3, ?_, hE5, ?_⟩
    · simp only [mul_zero, integral_zero]; exact tendsto_const_nhds
    · have h6' : Filter.Tendsto
          (fun t ↦ ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ;
            (ρ t : Measure ℝ).withDensityᵥ (fun x ↦ γ x t)])
          (nhdsWithin 0 I) (nhds (∫ x, g x * γ₀ x ∂(ρ₀ : Measure ℝ))) := by
        refine Filter.Tendsto.congr' ?_ hE6
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (VectorMeasure.integral_mul_withDensityᵥ (huγ_int t ht).2.2).symm
      rwa [VectorMeasure.integral_mul_withDensityᵥ (huγ₀_int h0).2]

/-- Specialization of `IsWeakSolutionContinuousGasOn.toForcedGasOn` to `I = Set.Ioi 0`. -/
theorem IsWeakSolutionContinuousGas.toForcedGas
    {ρ : ℝ → FiniteMeasure ℝ} {u γ : ℝ → ℝ → ℝ}
    {ρ₀ : FiniteMeasure ℝ} {u₀ γ₀ : ℝ → ℝ}
    (h : IsWeakSolutionContinuousGas ρ u γ ρ₀ u₀ γ₀) :
    IsWeakSolutionForcedGas ρ ρ u u (fun _ _ ↦ 0)
      (fun t ↦ (ρ t : Measure ℝ).withDensityᵥ (fun x ↦ γ x t))
      ρ₀ u₀ (fun _ ↦ 0) ((ρ₀ : Measure ℝ).withDensityᵥ γ₀) :=
  IsWeakSolutionContinuousGasOn.toForcedGasOn isOpen_Ioi h

/-! ### Probabilistic Resolution (Lemma 5.2) -/

private noncomputable def rightDyadicApprox (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  min b (a + (Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) : ℝ) * ((b - a) / 2 ^ n))

private lemma rightDyadicApprox_mem_Ici {a b : ℝ} (hab : a < b) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc a b) : rightDyadicApprox a b n t ∈ Set.Ici t := by
  have hδ : 0 < (b - a) / 2 ^ n := by positivity
  have hle : (t - a) / ((b - a) / 2 ^ n) ≤ Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) :=
    Nat.le_ceil _
  have h1 : t ≤ a + (Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) : ℝ) * ((b - a) / 2 ^ n) := by
    have hmul : t - a ≤ (Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) : ℝ) * ((b - a) / 2 ^ n) :=
      (div_le_iff₀ hδ).mp hle
    linarith
  exact le_min ht.2 h1

private lemma rightDyadicApprox_tendsto {a b : ℝ} (hab : a < b) {t : ℝ}
    (ht : t ∈ Set.Ioc a b) :
    Filter.Tendsto (fun n ↦ rightDyadicApprox a b n t) atTop (nhdsWithin t (Set.Ici t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun n ↦ rightDyadicApprox_mem_Ici hab n ht)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n : ℕ, ‖rightDyadicApprox a b n t - t‖ ≤ (b - a) / 2 ^ n := by
    intro n
    have hδ : 0 < (b - a) / 2 ^ n := by positivity
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (rightDyadicApprox_mem_Ici hab n ht))]
    have hlt : (Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) : ℝ) <
        (t - a) / ((b - a) / 2 ^ n) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ht.1.le) hδ.le)
    have h2 : rightDyadicApprox a b n t ≤
        a + (Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) : ℝ) * ((b - a) / 2 ^ n) := min_le_right _ _
    have h3 : (Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) : ℝ) * ((b - a) / 2 ^ n) <
        ((t - a) / ((b - a) / 2 ^ n) + 1) * ((b - a) / 2 ^ n) := mul_lt_mul_of_pos_right hlt hδ
    have h4 : ((t - a) / ((b - a) / 2 ^ n) + 1) * ((b - a) / 2 ^ n) =
        t - a + (b - a) / 2 ^ n := by field_simp
    linarith
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))

private lemma aestronglyMeasurable_prod_of_rightContinuous
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY_meas : ∀ t ≥ 0, Measurable (Y t))
    (hY_rc : ∀ᵐ ω ∂ℙ, ∀ t > 0, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Ici t) t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    AEStronglyMeasurable (Function.uncurry Y) ((volume.restrict (Set.Ioc a b)).prod ℙ) := by
  let μprod : Measure (ℝ × Ω) := (volume.restrict (Set.Ioc a b)).prod ℙ
  let approx : ℕ → ℝ × Ω → ℝ := fun n p ↦ ∑ k ∈ Finset.range (2 ^ n + 1),
    ((fun t : ℝ ↦ Nat.ceil ((t - a) / ((b - a) / 2 ^ n))) ⁻¹' {k}).indicator
      (fun _ ↦ (1 : ℝ)) p.1 * Y (min b (a + (k : ℝ) * ((b - a) / 2 ^ n))) p.2
  have happrox_meas : ∀ n : ℕ, StronglyMeasurable (approx n) := by
    intro n
    have hterm : ∀ k ∈ Finset.range (2 ^ n + 1), StronglyMeasurable (fun p : ℝ × Ω ↦
        ((fun t : ℝ ↦ Nat.ceil ((t - a) / ((b - a) / 2 ^ n))) ⁻¹' {k}).indicator
          (fun _ ↦ (1 : ℝ)) p.1 * Y (min b (a + (k : ℝ) * ((b - a) / 2 ^ n))) p.2) := by
      intro k _
      have hk_meas : Measurable fun t : ℝ ↦ Nat.ceil ((t - a) / ((b - a) / 2 ^ n)) :=
        Nat.measurable_ceil.comp ((measurable_id.sub_const a).div_const _)
      have h1 : StronglyMeasurable fun p : ℝ × Ω ↦
          ((fun t : ℝ ↦ Nat.ceil ((t - a) / ((b - a) / 2 ^ n))) ⁻¹' {k}).indicator
            (fun _ ↦ (1 : ℝ)) p.1 :=
        ((measurable_const.indicator (hk_meas (measurableSet_singleton k))).comp
          measurable_fst).stronglyMeasurable
      have ht_nonneg : 0 ≤ min b (a + (k : ℝ) * ((b - a) / 2 ^ n)) :=
        le_min (ha.trans hab).le (add_nonneg ha.le (by positivity))
      exact h1.mul ((hY_meas _ ht_nonneg).comp measurable_snd).stronglyMeasurable
    convert Finset.stronglyMeasurable_sum (Finset.range (2 ^ n + 1)) hterm using 1
    ext p; simp [approx]
  have hae_t : ∀ᵐ p : ℝ × Ω ∂μprod, p.1 ∈ Set.Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hae_ω : ∀ᵐ p : ℝ × Ω ∂μprod,
      ∀ t > 0, ContinuousWithinAt (fun s ↦ Y s p.2) (Set.Ici t) t :=
    Measure.quasiMeasurePreserving_snd.ae hY_rc
  have hlim : ∀ᵐ p : ℝ × Ω ∂μprod,
      Filter.Tendsto (fun n ↦ approx n p) atTop (nhds (Function.uncurry Y p)) := by
    filter_upwards [hae_t, hae_ω] with p hp_t hp_rc
    have heq : ∀ n : ℕ, approx n p = Y (rightDyadicApprox a b n p.1) p.2 := by
      intro n; dsimp [approx, rightDyadicApprox]
      have hδ : 0 < (b - a) / 2 ^ n := by positivity
      have hk_le : Nat.ceil ((p.1 - a) / ((b - a) / 2 ^ n)) ≤ 2 ^ n := by
        rw [Nat.ceil_le]
        have hdiv : (p.1 - a) / ((b - a) / 2 ^ n) ≤ (b - a) / ((b - a) / 2 ^ n) :=
          div_le_div_of_nonneg_right (sub_le_sub_right hp_t.2 a) hδ.le
        exact hdiv.trans_eq (by push_cast; field_simp)
      rw [Finset.sum_eq_single (Nat.ceil ((p.1 - a) / ((b - a) / 2 ^ n)))]
      · simp
      · intro k _ hk_ne
        have hnot : p.1 ∉ (fun t : ℝ ↦ Nat.ceil ((t - a) / ((b - a) / 2 ^ n))) ⁻¹' {k} := by
          simpa [Set.mem_preimage, Set.mem_singleton_iff] using hk_ne.symm
        simp [hnot]
      · intro hnot_mem; exact False.elim (hnot_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)))
    simp_rw [heq]
    exact (hp_rc p.1 (ha.trans hp_t.1)).tendsto.comp (rightDyadicApprox_tendsto hab hp_t)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (happrox_meas n).aestronglyMeasurable) hlim

private lemma integral_mul_condExp {Ω : Type*} [m₀ : MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] (X : Ω → ℝ) (hX : Measurable X) {h : ℝ → ℝ} (hh : Measurable h)
    {Z : Ω → ℝ} (hZ : Integrable Z ℙ)
    (hhZ : Integrable (fun ω ↦ h (X ω) * Z ω) ℙ) :
    ∫ ω, h (X ω) * Z ω ∂ℙ =
      ∫ ω, h (X ω) * (ℙ[Z | MeasurableSpace.comap X inferInstance] ω) ∂ℙ := by
  let m : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  have hm : m ≤ m₀ := hX.comap_le
  have h_sm : StronglyMeasurable[m] (fun ω ↦ h (X ω)) :=
    (hh.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have h_pull : ℙ[fun ω ↦ h (X ω) * Z ω | m] =ᵐ[ℙ]
      fun ω ↦ h (X ω) * ℙ[Z | m] ω :=
    condExp_mul_of_stronglyMeasurable_left h_sm hhZ hZ
  rw [← integral_condExp hm]
  exact integral_congr_ae h_pull

private lemma integral_mul_condExp_of_bdd {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsFiniteMeasure ℙ] (X : Ω → ℝ) (hX : Measurable X) {h : ℝ → ℝ} (hh : Measurable h)
    (C : ℝ) (hh_bdd : ∀ x, |h x| ≤ C) {Z : Ω → ℝ} (hZ : Integrable Z ℙ) :
    ∫ ω, h (X ω) * Z ω ∂ℙ =
      ∫ ω, h (X ω) * (ℙ[Z | MeasurableSpace.comap X inferInstance] ω) ∂ℙ := by
  have hhZ : Integrable (fun ω ↦ h (X ω) * Z ω) ℙ :=
    hZ.bdd_mul (hh.comp hX).aestronglyMeasurable (Eventually.of_forall fun ω ↦ hh_bdd (X ω))
  exact integral_mul_condExp ℙ X hX hh hZ hhZ

private lemma tendsto_integral_comp_mul {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (Cg : ℝ) (hg_bdd : ∀ x, |g x| ≤ Cg)
    {X : ℝ → Ω → ℝ} (hX_meas : ∀ t ≥ 0, Measurable (X t))
    (hX_cont : ∀ᵐ ω ∂ℙ, ContinuousOn (fun t ↦ X t ω) (Set.Ici 0))
    {Z : ℝ → Ω → ℝ} (hZ_meas : ∀ t ≥ 0, Measurable (Z t))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_le : l ≤ nhdsWithin t₀ (Set.Ici 0))
    {S : Set ℝ} (hS_mem : S ∈ l) (hS_nonneg : ∀ s ∈ S, 0 ≤ s)
    {B : Ω → ℝ} (hB_int : Integrable B ℙ)
    (hZ_bdd : ∀ s ∈ S, ∀ᵐ ω ∂ℙ, ‖Z s ω‖ ≤ B ω)
    (hZ_lim : ∀ᵐ ω ∂ℙ, Filter.Tendsto (fun s ↦ Z s ω) l (nhds (Z t₀ ω))) :
    Filter.Tendsto (fun s ↦ ∫ ω, g (X s ω) * Z s ω ∂ℙ) l
      (nhds (∫ ω, g (X t₀ ω) * Z t₀ ω ∂ℙ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ Cg * B ω) ?_ ?_
    (hB_int.const_mul Cg) ?_
  · refine eventually_of_mem hS_mem fun s hs ↦ ?_
    exact ((hg_cont.measurable.comp (hX_meas s (hS_nonneg s hs))).mul
      (hZ_meas s (hS_nonneg s hs))).aestronglyMeasurable
  · refine eventually_of_mem hS_mem fun s hs ↦ ?_
    filter_upwards [hZ_bdd s hs] with ω hω
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hg_bdd (X s ω)) hω (norm_nonneg _)
      ((abs_nonneg _).trans (hg_bdd (X s ω)))
  · filter_upwards [hX_cont, hZ_lim] with ω hω_X hω_Z
    have hX_lim : Filter.Tendsto (fun s ↦ X s ω) l (nhds (X t₀ ω)) :=
      (hω_X.continuousWithinAt ht₀).tendsto.mono_left hl_le
    exact (hg_cont.tendsto (X t₀ ω) |>.comp hX_lim).mul hω_Z

/-- **Lemma 5.2 (Probabilistic resolution).** Let `X` be a continuous stochastic process on
`[0, ∞)` with `Law(X₀) = ρ₀` solving `dX_t = u(X_t, t) dt` on `(0, ∞)` where `u` and `γ` satisfy
the generalized Dermoune conditional-expectation identities
`u(X_t, t) = E[u₀(X₀) + t γ₀(X₀) | X_t]` and `γ(X_t, t) = E[γ₀(X₀) | X_t]`. Then
`(Law(X_t), u, γ)` is a weak solution of the continuous forced pressureless gas system
`(\ref{Eq2})`. -/
theorem probabilistic_resolution
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ρ₀ : FiniteMeasure ℝ) (u₀ γ₀ : ℝ → ℝ) (u γ : ℝ → ℝ → ℝ) (X : ℝ → Ω → ℝ)
    (hu₀_meas : Measurable u₀) (hγ₀_meas : Measurable γ₀)
    (hu_meas : ∀ t ≥ 0, Measurable (fun x ↦ u x t))
    (hγ_meas : ∀ t ≥ 0, Measurable (fun x ↦ γ x t))
    (hX_meas : ∀ t ≥ 0, Measurable (X t))
    (hX₀_law : ℙ.map (X 0) = (ρ₀ : Measure ℝ))
    (hX_cont : ∀ᵐ ω ∂ℙ, ContinuousOn (fun t ↦ X t ω) (Set.Ici 0))
    (hX_deriv : ∀ᵐ ω ∂ℙ, ∀ t > 0,
      HasDerivWithinAt (fun s ↦ X s ω) (u (X t ω) t) (Set.Ioi t) t)
    (hu_rc : ∀ᵐ ω ∂ℙ, ∀ t > 0,
      ContinuousWithinAt (fun s ↦ u (X s ω) s) (Set.Ici t) t)
    (hu_bdd : ∀ T ≥ 0, ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |u x t| ≤ C)
    (hu_condExp : ∀ t ≥ 0, (fun ω ↦ u (X t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ u₀ (X 0 ω) + t * γ₀ (X 0 ω) | MeasurableSpace.comap (X t) inferInstance])
    (hγ_condExp : ∀ t ≥ 0, (fun ω ↦ γ (X t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ γ₀ (X 0 ω) | MeasurableSpace.comap (X t) inferInstance])
    (h_int_u₀ : Integrable (fun ω ↦ u₀ (X 0 ω)) ℙ)
    (h_int_γ₀ : Integrable (fun ω ↦ γ₀ (X 0 ω)) ℙ) :
    IsWeakSolutionContinuousGas (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ))
      u γ ρ₀ u₀ γ₀ := by
  let ρ : ℝ → FiniteMeasure ℝ := fun t ↦ ⟨ℙ.map (X t), inferInstance⟩
  have hρ_toMeasure : ∀ t : ℝ, (ρ t : Measure ℝ) = ℙ.map (X t) := fun _ ↦ rfl
  have hρ₀_eq : ρ 0 = ρ₀ := FiniteMeasure.toMeasure_injective hX₀_law
  have hZu_int : ∀ t : ℝ, Integrable (fun ω ↦ u₀ (X 0 ω) + t * γ₀ (X 0 ω)) ℙ :=
    fun t ↦ h_int_u₀.add (h_int_γ₀.const_mul t)
  have hu_pair_eq : ∀ {t : ℝ} (ht : 0 ≤ t) {h : ℝ → ℝ} (hh : Measurable h)
      (C : ℝ) (hh_bdd : ∀ x, |h x| ≤ C),
      ∫ x, h x * u x t ∂(ρ t : Measure ℝ) =
        ∫ ω, h (X t ω) * (u₀ (X 0 ω) + t * γ₀ (X 0 ω)) ∂ℙ := by
    intro t ht h hh C hh_bdd
    rw [hρ_toMeasure t,
      integral_map (hX_meas t ht).aemeasurable (hh.mul (hu_meas t ht)).aestronglyMeasurable
        (f := fun x ↦ h x * u x t),
      integral_mul_condExp_of_bdd ℙ (X t) (hX_meas t ht) hh C hh_bdd (hZu_int t)]
    refine integral_congr_ae ?_
    filter_upwards [hu_condExp t ht] with ω hω
    rw [hω]
  have hγ_pair_eq : ∀ {t : ℝ} (ht : 0 ≤ t) {h : ℝ → ℝ} (hh : Measurable h)
      (C : ℝ) (hh_bdd : ∀ x, |h x| ≤ C),
      ∫ x, h x * γ x t ∂(ρ t : Measure ℝ) = ∫ ω, h (X t ω) * γ₀ (X 0 ω) ∂ℙ := by
    intro t ht h hh C hh_bdd
    rw [hρ_toMeasure t,
      integral_map (hX_meas t ht).aemeasurable (hh.mul (hγ_meas t ht)).aestronglyMeasurable
        (f := fun x ↦ h x * γ x t),
      integral_mul_condExp_of_bdd ℙ (X t) (hX_meas t ht) hh C hh_bdd h_int_γ₀]
    refine integral_congr_ae ?_
    filter_upwards [hγ_condExp t ht] with ω hω
    rw [hω]
  have h_lim_ρ : ∀ (g : ℝ →ᵇ ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (l : Filter ℝ)
      [l.IsCountablyGenerated] (hl : l ≤ nhdsWithin t₀ (Set.Ici 0))
      {S : Set ℝ} (hS : S ∈ l) (hSn : ∀ s ∈ S, 0 ≤ s),
      Filter.Tendsto (fun s ↦ ∫ x, g x ∂(ρ s : Measure ℝ)) l
        (nhds (∫ ω, g (X t₀ ω) ∂ℙ)) := by
    intro g t₀ ht₀ l _ hl S hS hSn
    have hlim := tendsto_integral_comp_mul ℙ (Z := fun _ _ ↦ (1 : ℝ)) g.continuous ‖g‖
      g.norm_coe_le_norm hX_meas hX_cont (fun _ _ ↦ measurable_const) ht₀ hl hS hSn
      (integrable_const (1 : ℝ)) (fun _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    simp only [mul_one] at hlim
    refine hlim.congr' (eventually_of_mem hS fun s hs ↦ ?_)
    dsimp only; rw [hρ_toMeasure s]
    exact (integral_map (hX_meas s (hSn s hs)).aemeasurable
      g.continuous.measurable.aestronglyMeasurable (f := fun x ↦ g x)).symm
  have h_lim_u : ∀ (g : C_c(ℝ, ℝ)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (l : Filter ℝ)
      [l.IsCountablyGenerated] (hl : l ≤ nhdsWithin t₀ (Set.Ici 0))
      {M : ℝ} {S : Set ℝ} (hS : S ∈ l) (hSbdd : ∀ s ∈ S, 0 < s ∧ s ≤ M)
      (htend : Filter.Tendsto (fun s : ℝ ↦ s) l (nhds t₀)),
      Filter.Tendsto (fun s ↦ ∫ x, g x * u x s ∂(ρ s : Measure ℝ)) l
        (nhds (∫ ω, g (X t₀ ω) * (u₀ (X 0 ω) + t₀ * γ₀ (X 0 ω)) ∂ℙ)) := by
    intro g t₀ ht₀ l _ hl M S hS hSbdd htend
    have hlim : Filter.Tendsto
        (fun s ↦ ∫ ω, g (X s ω) * (u₀ (X 0 ω) + s * γ₀ (X 0 ω)) ∂ℙ) l
        (nhds (∫ ω, g (X t₀ ω) * (u₀ (X 0 ω) + t₀ * γ₀ (X 0 ω)) ∂ℙ)) := by
      refine tendsto_integral_comp_mul ℙ g.continuous ‖g.toBoundedContinuousFunction‖
        (fun x ↦ g.toBoundedContinuousFunction.norm_coe_le_norm x) hX_meas hX_cont
        (fun _ _ ↦ (hu₀_meas.comp (hX_meas 0 le_rfl)).add
          (measurable_const.mul (hγ₀_meas.comp (hX_meas 0 le_rfl))))
        ht₀ hl hS (fun s hs ↦ (hSbdd s hs).1.le)
        (h_int_u₀.norm.add (h_int_γ₀.norm.const_mul M)) (fun s hs ↦ Eventually.of_forall fun ω ↦
          (norm_add_le _ _).trans (by
            dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
            rw [norm_mul s, Real.norm_eq_abs s, abs_of_pos (hSbdd s hs).1]
            gcongr; exact (hSbdd s hs).2))
        (Eventually.of_forall fun _ ↦ tendsto_const_nhds.add (htend.mul_const _))
    refine hlim.congr' (eventually_of_mem hS fun s hs ↦ ?_)
    exact (hu_pair_eq (hSbdd s hs).1.le g.continuous.measurable _
      (fun x ↦ g.toBoundedContinuousFunction.norm_coe_le_norm x)).symm
  have h_lim_γ : ∀ (g : C_c(ℝ, ℝ)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (l : Filter ℝ)
      [l.IsCountablyGenerated] (hl : l ≤ nhdsWithin t₀ (Set.Ici 0))
      {S : Set ℝ} (hS : S ∈ l) (hSn : ∀ s ∈ S, 0 ≤ s),
      Filter.Tendsto (fun s ↦ ∫ x, g x * γ x s ∂(ρ s : Measure ℝ)) l
        (nhds (∫ ω, g (X t₀ ω) * γ₀ (X 0 ω) ∂ℙ)) := by
    intro g t₀ ht₀ l _ hl S hS hSn
    have hlim := tendsto_integral_comp_mul ℙ g.continuous ‖g.toBoundedContinuousFunction‖
      (fun x ↦ g.toBoundedContinuousFunction.norm_coe_le_norm x) hX_meas hX_cont
      (fun _ _ ↦ hγ₀_meas.comp (hX_meas 0 le_rfl)) ht₀ hl hS hSn
      h_int_γ₀.norm (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    refine hlim.congr' (eventually_of_mem hS fun s hs ↦ ?_)
    exact (hγ_pair_eq (hSn s hs) g.continuous.measurable _
      (fun x ↦ g.toBoundedContinuousFunction.norm_coe_le_norm x)).symm
  have hX_rc : ∀ᵐ ω ∂ℙ, ∀ t > 0, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t := by
    filter_upwards [hX_cont] with ω hω t ht
    exact (hω.continuousAt (Ici_mem_nhds ht)).continuousWithinAt
  have huX_meas : ∀ t ≥ 0, Measurable (fun ω ↦ u (X t ω) t) :=
    fun t ht ↦ (hu_meas t ht).comp (hX_meas t ht)
  change IsWeakSolutionContinuousGas ρ u γ ρ₀ u₀ γ₀
  rw [isWeakSolutionContinuousGas_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Weak continuity of `ρ` on `(0, ∞)`
    intro t ht
    rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hl_le : nhds t ≤ nhdsWithin t (Set.Ici (0 : ℝ)) :=
      (nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)).symm.le
    have hlim := h_lim_ρ g ht.le (nhds t) hl_le (Ioi_mem_nhds ht) (fun _ hs ↦ le_of_lt hs)
    have hmap_t : ∫ x, g x ∂(ρ t : Measure ℝ) = ∫ ω, g (X t ω) ∂ℙ := by
      rw [hρ_toMeasure t]
      exact integral_map (hX_meas t ht.le).aemeasurable
        g.continuous.measurable.aestronglyMeasurable (f := fun x ↦ g x)
    simpa [hmap_t] using hlim
  · -- 2. Weak continuity of `u * ρ` and `γ * ρ` on `(0, ∞)`
    intro g t ht
    have hl_le : nhds t ≤ nhdsWithin t (Set.Ici (0 : ℝ)) :=
      (nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)).symm.le
    refine ⟨?_, ?_⟩
    · have hu_t : ∫ ω, g (X t ω) * (u₀ (X 0 ω) + t * γ₀ (X 0 ω)) ∂ℙ =
          ∫ x, g x * u x t ∂(ρ t : Measure ℝ) :=
        (hu_pair_eq (h := fun x ↦ g x) ht.le g.continuous.measurable _
          (fun x ↦ g.toBoundedContinuousFunction.norm_coe_le_norm x)).symm
      rw [ContinuousAt, ← hu_t]
      exact h_lim_u g ht.le (nhds t) hl_le (Ioo_mem_nhds ht (lt_add_one t))
        (fun _ hs ↦ ⟨hs.1, hs.2.le⟩) tendsto_id
    · have hγ_t : ∫ ω, g (X t ω) * γ₀ (X 0 ω) ∂ℙ = ∫ x, g x * γ x t ∂(ρ t : Measure ℝ) :=
        (hγ_pair_eq (h := fun x ↦ g x) ht.le g.continuous.measurable _
          (fun x ↦ g.toBoundedContinuousFunction.norm_coe_le_norm x)).symm
      rw [ContinuousAt, ← hγ_t]
      exact h_lim_γ g ht.le (nhds t) hl_le (Ioi_mem_nhds ht) (fun _ hs ↦ le_of_lt hs)
  · -- 3. Integrability of `u(·, t)`, `u(·, t)^2`, and `γ(·, t)` wrt `ρ t` for `t > 0`
    intro t ht
    obtain ⟨Cu, hCu⟩ := hu_bdd t ht.le
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ_toMeasure t, integrable_map_measure (hu_meas t ht.le).aestronglyMeasurable
        (hX_meas t ht.le).aemeasurable]
      exact Integrable.of_bound ((hu_meas t ht.le).comp (hX_meas t ht.le)).aestronglyMeasurable
        Cu (Eventually.of_forall fun ω ↦ by
          rw [Function.comp_apply, Real.norm_eq_abs]; exact hCu t ⟨ht.le, le_rfl⟩ (X t ω))
    · rw [hρ_toMeasure t, integrable_map_measure
        ((hu_meas t ht.le).pow_const 2).aestronglyMeasurable (hX_meas t ht.le).aemeasurable]
      exact Integrable.of_bound
        (((hu_meas t ht.le).pow_const 2).comp (hX_meas t ht.le)).aestronglyMeasurable
        (Cu ^ 2) (Eventually.of_forall fun ω ↦ by
          rw [Function.comp_apply, Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hCu t ⟨ht.le, le_rfl⟩ (X t ω)) 2)
    · rw [hρ_toMeasure t, integrable_map_measure (hγ_meas t ht.le).aestronglyMeasurable
        (hX_meas t ht.le).aemeasurable]
      exact integrable_condExp.congr (hγ_condExp t ht.le).symm
  · -- 4. Integrability of `u₀` and `γ₀` with respect to `ρ₀`
    refine ⟨?_, ?_⟩
    · rw [← hρ₀_eq, hρ_toMeasure 0, integrable_map_measure hu₀_meas.aestronglyMeasurable
        (hX_meas 0 le_rfl).aemeasurable]
      exact h_int_u₀
    · rw [← hρ₀_eq, hρ_toMeasure 0, integrable_map_measure hγ₀_meas.aestronglyMeasurable
        (hX_meas 0 le_rfl).aemeasurable]
      exact h_int_γ₀
  · -- 5. Equation (E1): mass conservation and time interval-integrability
    intro f t₁ t₂ ht₁ ht₁₂
    have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
    obtain ⟨Cu, hCu⟩ := hu_bdd t₂ ht₂.le
    obtain ⟨Cf', hCf'⟩ := f.contDiff.continuous_deriv_one.bounded_above_of_compact_support
      f.hasCompactSupport.deriv
    let F₁ : ℝ → Ω → ℝ := fun t ω ↦ deriv f (X t ω) * u (X t ω) t
    have hF₁_meas : AEStronglyMeasurable (Function.uncurry F₁)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) :=
      (f.contDiff.continuous_deriv_one.comp_aestronglyMeasurable
        (aestronglyMeasurable_prod_of_rightContinuous hX_meas hX_rc ht₁ ht₁₂)).mul
        (aestronglyMeasurable_prod_of_rightContinuous huX_meas hu_rc ht₁ ht₁₂)
    have hF₁_int : Integrable (Function.uncurry F₁)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) := by
      refine Integrable.of_bound hF₁_meas (Cf' * Cu) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      simp only [Function.uncurry, F₁, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCf' (X p.1 p.2))
        (hCu p.1 ⟨(ht₁.trans hp.1).le, hp.2⟩ (X p.1 p.2)) (abs_nonneg _)
        ((abs_nonneg _).trans (hCf' (X p.1 p.2)))
    have hF₁_ae_int : ∀ᵐ ω ∂ℙ, IntervalIntegrable (fun t ↦ F₁ t ω) volume t₁ t₂ := by
      filter_upwards [hF₁_int.prod_left_ae] with ω hω
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂.le).mpr hω
    have hftc : ∀ᵐ ω ∂ℙ, f (X t₂ ω) - f (X t₁ ω) = ∫ t in t₁..t₂, F₁ t ω := by
      filter_upwards [hX_cont, hX_deriv, hF₁_ae_int] with ω hω_cont hω_deriv hω_int
      refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁₂.le
        (f.continuous.comp_continuousOn (hω_cont.mono fun t ht ↦ (ht₁.trans_le ht.1).le))
        (fun t ht ↦ ((f.contDiff.differentiable (by decide) (X t ω)).hasDerivAt
          |>.comp_hasDerivWithinAt t (hω_deriv t (ht₁.trans ht.1)))) hω_int).symm
    have hf_int : ∀ s ≥ 0, Integrable (fun ω ↦ f (X s ω)) ℙ := fun s hs ↦
      Integrable.of_bound (f.continuous.measurable.comp (hX_meas s hs)).aestronglyMeasurable
        ‖(f : ℝ →ᵇ ℝ)‖ (Eventually.of_forall fun ω ↦ (f : ℝ →ᵇ ℝ).norm_coe_le_norm (X s ω))
    have h_lhs : ∫ x, f x ∂(ρ t₂ : Measure ℝ) - ∫ x, f x ∂(ρ t₁ : Measure ℝ) =
        ∫ ω, (f (X t₂ ω) - f (X t₁ ω)) ∂ℙ := by
      rw [hρ_toMeasure t₂, hρ_toMeasure t₁,
        integral_map (hX_meas t₂ ht₂.le).aemeasurable f.continuous.measurable.aestronglyMeasurable
          (f := fun x ↦ f x),
        integral_map (hX_meas t₁ ht₁.le).aemeasurable f.continuous.measurable.aestronglyMeasurable
          (f := fun x ↦ f x),
        integral_sub (hf_int t₂ ht₂.le) (hf_int t₁ ht₁.le)]
    have h_swap : ∫ ω, (∫ t in t₁..t₂, F₁ t ω) ∂ℙ = ∫ t in t₁..t₂, ∫ ω, F₁ t ω ∂ℙ := by
      rw [← intervalIntegral_integral_swap]
      simpa [Set.uIoc_of_le ht₁₂.le] using hF₁_int
    have h_rhs_pt : ∀ t ∈ Set.Icc t₁ t₂,
        ∫ ω, F₁ t ω ∂ℙ = ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ) := by
      intro t ht; have ht_pos : 0 ≤ t := (ht₁.trans_le ht.1).le
      rw [hρ_toMeasure t, integral_map (hX_meas t ht_pos).aemeasurable
        (f.contDiff.continuous_deriv_one.measurable.mul (hu_meas t ht_pos)).aestronglyMeasurable
        (f := fun x ↦ deriv f x * u x t)]
    have h_rhs : ∫ t in t₁..t₂, ∫ ω, F₁ t ω ∂ℙ =
        ∫ t in t₁..t₂, ∫ x, deriv f x * u x t ∂(ρ t : Measure ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ h_rhs_pt t (Set.uIcc_of_le ht₁₂.le ▸ ht)
    have hI₁ : IntervalIntegrable (fun t ↦ ∫ ω, F₁ t ω ∂ℙ) volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂.le).mpr hF₁_int.integral_prod_left
    refine ⟨hI₁.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦
      by rw [Set.uIoc_of_le ht₁₂.le] at ht; exact h_rhs_pt t ⟨ht.1.le, ht.2⟩)), ?_⟩
    rw [h_lhs, integral_congr_ae hftc, h_swap, h_rhs]
  · -- 6. Equation (E2): momentum balance and time interval-integrability
    intro f t₁ t₂ ht₁ ht₁₂
    have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
    obtain ⟨Cu, hCu⟩ := hu_bdd t₂ ht₂.le
    obtain ⟨Cf', hCf'⟩ := f.contDiff.continuous_deriv_one.bounded_above_of_compact_support
      f.hasCompactSupport.deriv
    let Cf : ℝ := ‖(f : ℝ →ᵇ ℝ)‖
    have hCf : ∀ x : ℝ, |f x| ≤ Cf := fun x ↦ (f : ℝ →ᵇ ℝ).norm_coe_le_norm x
    let G₁ : ℝ → Ω → ℝ := fun t ω ↦
      deriv f (X t ω) * u (X t ω) t * (u₀ (X 0 ω) + t * γ₀ (X 0 ω))
    let G₂ : ℝ → Ω → ℝ := fun t ω ↦ f (X t ω) * γ₀ (X 0 ω)
    have hX_prod : AEStronglyMeasurable (Function.uncurry X)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) :=
      aestronglyMeasurable_prod_of_rightContinuous hX_meas hX_rc ht₁ ht₁₂
    have hu_prod : AEStronglyMeasurable (fun p : ℝ × Ω ↦ u (X p.1 p.2) p.1)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) :=
      aestronglyMeasurable_prod_of_rightContinuous huX_meas hu_rc ht₁ ht₁₂
    have hγ₀_prod : AEStronglyMeasurable (fun p : ℝ × Ω ↦ γ₀ (X 0 p.2))
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) :=
      ((hγ₀_meas.comp (hX_meas 0 le_rfl)).comp measurable_snd).aestronglyMeasurable
    have hG₁_meas : AEStronglyMeasurable (Function.uncurry G₁)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) :=
      ((f.contDiff.continuous_deriv_one.comp_aestronglyMeasurable hX_prod).mul hu_prod).mul
        ((((hu₀_meas.comp (hX_meas 0 le_rfl)).comp measurable_snd).aestronglyMeasurable).add
          (measurable_fst.aestronglyMeasurable.mul hγ₀_prod))
    have hG₂_meas : AEStronglyMeasurable (Function.uncurry G₂)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) :=
      (f.continuous.comp_aestronglyMeasurable hX_prod).mul hγ₀_prod
    have hG₁_int : Integrable (Function.uncurry G₁)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) := by
      refine ((h_int_u₀.norm.add (h_int_γ₀.norm.const_mul t₂)).const_mul (Cf' * Cu)
        |>.comp_snd (volume.restrict (Set.Ioc t₁ t₂))).mono' hG₁_meas ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      simp only [Function.uncurry, G₁, Real.norm_eq_abs, abs_mul]
      have h1 : |deriv f (X p.1 p.2)| * |u (X p.1 p.2) p.1| ≤ Cf' * Cu :=
        mul_le_mul (hCf' (X p.1 p.2))
          (hCu p.1 ⟨(ht₁.trans hp.1).le, hp.2⟩ (X p.1 p.2)) (abs_nonneg _)
          ((abs_nonneg _).trans (hCf' (X p.1 p.2)))
      have h2 : |u₀ (X 0 p.2) + p.1 * γ₀ (X 0 p.2)| ≤ |u₀ (X 0 p.2)| + t₂ * |γ₀ (X 0 p.2)| :=
        (abs_add_le _ _).trans (by
          rw [abs_mul]; gcongr; rw [abs_of_pos (ht₁.trans hp.1)]; exact hp.2)
      exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hCf' (X p.1 p.2)))
        ((abs_nonneg _).trans (hCu p.1 ⟨(ht₁.trans hp.1).le, hp.2⟩ (X p.1 p.2))))
    have hG₂_int : Integrable (Function.uncurry G₂)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) := by
      refine ((h_int_γ₀.norm.const_mul Cf).comp_snd (volume.restrict (Set.Ioc t₁ t₂))).mono'
        hG₂_meas (Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, G₂, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCf (X p.1 p.2)) (abs_nonneg _)
    have hG_int : Integrable (Function.uncurry fun t ω ↦ G₁ t ω + G₂ t ω)
        ((volume.restrict (Set.Ioc t₁ t₂)).prod ℙ) := hG₁_int.add hG₂_int
    have hG_ae_int : ∀ᵐ ω ∂ℙ, IntervalIntegrable (fun t ↦ G₁ t ω + G₂ t ω) volume t₁ t₂ := by
      filter_upwards [hG_int.prod_left_ae] with ω hω
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂.le).mpr hω
    let gproc : Ω → ℝ → ℝ := fun ω t ↦ f (X t ω) * (u₀ (X 0 ω) + t * γ₀ (X 0 ω))
    have hftc : ∀ᵐ ω ∂ℙ, gproc ω t₂ - gproc ω t₁ = ∫ t in t₁..t₂, (G₁ t ω + G₂ t ω) := by
      filter_upwards [hX_cont, hX_deriv, hG_ae_int] with ω hω_cont hω_deriv hω_int
      have hc₁ : ContinuousOn (fun s ↦ f (X s ω)) (Set.Icc t₁ t₂) :=
        f.continuous.comp_continuousOn (hω_cont.mono fun _ hs ↦ (ht₁.trans_le hs.1).le)
      have hc₂ : ContinuousOn (fun s ↦ u₀ (X 0 ω) + s * γ₀ (X 0 ω)) (Set.Icc t₁ t₂) :=
        continuousOn_const.add (continuousOn_id.mul continuousOn_const)
      refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁₂.le (hc₁.mul hc₂)
        (fun t ht ↦ ?_) hω_int).symm
      have h1 : HasDerivWithinAt (fun s ↦ f (X s ω))
          (deriv f (X t ω) * u (X t ω) t) (Set.Ioi t) t :=
        ((f.contDiff.differentiable (by decide) (X t ω)).hasDerivAt).comp_hasDerivWithinAt t
          (hω_deriv t (ht₁.trans ht.1))
      have h2 : HasDerivWithinAt (fun s ↦ u₀ (X 0 ω) + s * γ₀ (X 0 ω))
          (γ₀ (X 0 ω)) (Set.Ioi t) t := by
        simpa using ((hasDerivAt_id t).mul_const (γ₀ (X 0 ω))).const_add (u₀ (X 0 ω))
          |>.hasDerivWithinAt
      exact h1.mul h2
    have h_lhs : ∫ x, f x * u x t₂ ∂(ρ t₂ : Measure ℝ) -
        ∫ x, f x * u x t₁ ∂(ρ t₁ : Measure ℝ) = ∫ ω, (gproc ω t₂ - gproc ω t₁) ∂ℙ := by
      have hint_g : ∀ s ≥ 0, Integrable (fun ω ↦ f (X s ω) * (u₀ (X 0 ω) + s * γ₀ (X 0 ω))) ℙ :=
        fun s hs ↦ (hZu_int s).bdd_mul
          (f.continuous.measurable.comp (hX_meas s hs)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ hCf (X s ω))
      rw [hu_pair_eq ht₂.le f.continuous.measurable Cf hCf,
        hu_pair_eq ht₁.le f.continuous.measurable Cf hCf,
        integral_sub (hint_g t₂ ht₂.le) (hint_g t₁ ht₁.le)]
    have hI₁ : IntervalIntegrable (fun t ↦ ∫ ω, G₁ t ω ∂ℙ) volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂.le).mpr hG₁_int.integral_prod_left
    have hI₂ : IntervalIntegrable (fun t ↦ ∫ ω, G₂ t ω ∂ℙ) volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂.le).mpr hG₂_int.integral_prod_left
    have h_swap : ∫ ω, (∫ t in t₁..t₂, (G₁ t ω + G₂ t ω)) ∂ℙ =
        (∫ t in t₁..t₂, ∫ ω, G₁ t ω ∂ℙ) + (∫ t in t₁..t₂, ∫ ω, G₂ t ω ∂ℙ) := by
      have h1 : ∫ ω, (∫ t in t₁..t₂, (G₁ t ω + G₂ t ω)) ∂ℙ =
          ∫ t in t₁..t₂, ∫ ω, (G₁ t ω + G₂ t ω) ∂ℙ := by
        rw [← intervalIntegral_integral_swap]; simpa [Set.uIoc_of_le ht₁₂.le] using hG_int
      have h2 : ∫ t in t₁..t₂, ∫ ω, (G₁ t ω + G₂ t ω) ∂ℙ =
          ∫ t in t₁..t₂, ((∫ ω, G₁ t ω ∂ℙ) + (∫ ω, G₂ t ω ∂ℙ)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le ht₁₂.le] at ht; have ht_pos : 0 ≤ t := (ht₁.trans_le ht.1).le
        refine integral_add ((hZu_int t).bdd_mul ((f.contDiff.continuous_deriv_one.measurable.mul
            (hu_meas t ht_pos)).comp (hX_meas t ht_pos)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hCf' (X t ω)) (hCu t ⟨ht_pos, ht.2⟩ (X t ω))
              (abs_nonneg _) ((abs_nonneg _).trans (hCf' (X t ω)))))
          (h_int_γ₀.bdd_mul (f.continuous.measurable.comp
            (hX_meas t ht_pos)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ hCf (X t ω)))
      rw [h1, h2, intervalIntegral.integral_add hI₁ hI₂]
    have h_rhs₁_pt : ∀ t ∈ Set.Icc t₁ t₂,
        ∫ ω, G₁ t ω ∂ℙ = ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ) := by
      intro t ht; have ht_pos : 0 ≤ t := (ht₁.trans_le ht.1).le
      let h : ℝ → ℝ := fun x ↦ deriv f x * u x t
      have hh_meas : Measurable h :=
        f.contDiff.continuous_deriv_one.measurable.mul (hu_meas t ht_pos)
      have hh_bdd : ∀ x, |h x| ≤ Cf' * Cu := fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (hCf' x) (hCu t ⟨ht_pos, ht.2⟩ x) (abs_nonneg _)
          ((abs_nonneg _).trans (hCf' x))
      calc
        ∫ ω, G₁ t ω ∂ℙ = ∫ ω, h (X t ω) * (u₀ (X 0 ω) + t * γ₀ (X 0 ω)) ∂ℙ := rfl
        _ = ∫ ω, h (X t ω) * (ℙ[fun ω' ↦ u₀ (X 0 ω') + t * γ₀ (X 0 ω') |
              MeasurableSpace.comap (X t) inferInstance] ω) ∂ℙ :=
            integral_mul_condExp_of_bdd ℙ (X t) (hX_meas t ht_pos) hh_meas _ hh_bdd (hZu_int t)
        _ = ∫ ω, h (X t ω) * u (X t ω) t ∂ℙ :=
            integral_congr_ae (by filter_upwards [hu_condExp t ht_pos] with ω hω; rw [hω])
        _ = ∫ ω, deriv f (X t ω) * (u (X t ω) t ^ 2) ∂ℙ := by congr 1 with ω; dsimp [h]; ring
        _ = ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ) := by
            rw [hρ_toMeasure t]; exact (integral_map (hX_meas t ht_pos).aemeasurable
              (f.contDiff.continuous_deriv_one.measurable.mul
                ((hu_meas t ht_pos).pow_const 2)).aestronglyMeasurable
              (f := fun x ↦ deriv f x * u x t ^ 2)).symm
    have h_rhs₂_pt : ∀ t ∈ Set.Icc t₁ t₂,
        ∫ ω, G₂ t ω ∂ℙ = ∫ x, f x * γ x t ∂(ρ t : Measure ℝ) := fun t ht ↦
      (hγ_pair_eq (ht₁.trans_le ht.1).le f.continuous.measurable Cf hCf).symm
    have h_rhs₁ : ∫ t in t₁..t₂, ∫ ω, G₁ t ω ∂ℙ =
        ∫ t in t₁..t₂, ∫ x, deriv f x * (u x t ^ 2) ∂(ρ t : Measure ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ h_rhs₁_pt t (Set.uIcc_of_le ht₁₂.le ▸ ht)
    have h_rhs₂ : ∫ t in t₁..t₂, ∫ ω, G₂ t ω ∂ℙ =
        ∫ t in t₁..t₂, ∫ x, f x * γ x t ∂(ρ t : Measure ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ h_rhs₂_pt t (Set.uIcc_of_le ht₁₂.le ▸ ht)
    refine ⟨hI₁.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦
      by rw [Set.uIoc_of_le ht₁₂.le] at ht; exact h_rhs₁_pt t ⟨ht.1.le, ht.2⟩)),
      hI₂.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦
        by rw [Set.uIoc_of_le ht₁₂.le] at ht; exact h_rhs₂_pt t ⟨ht.1.le, ht.2⟩)), ?_⟩
    rw [h_lhs, integral_congr_ae hftc, h_swap, h_rhs₁, h_rhs₂]
  · -- 7. Initial conditions (E3), (E5), (E6) as `t → 0⁺`
    intro g
    have hl : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
    have hmap0 : ∀ (φ : ℝ → ℝ) (hφ : Measurable φ),
        ∫ x, φ x ∂(ρ₀ : Measure ℝ) = ∫ ω, φ (X 0 ω) ∂ℙ := fun φ hφ ↦ by
      rw [← hX₀_law]
      exact integral_map (hX_meas 0 le_rfl).aemeasurable hφ.aestronglyMeasurable (f := φ)
    refine ⟨?_, ?_, ?_⟩
    · rw [hmap0 g g.continuous.measurable]
      exact h_lim_ρ g.toBoundedContinuousFunction le_rfl (nhdsWithin 0 (Set.Ioi 0)) hl
        self_mem_nhdsWithin fun _ hs ↦ le_of_lt hs
    · have h0_eq : ∫ x, g x * u₀ x ∂(ρ₀ : Measure ℝ) =
          ∫ ω, g (X 0 ω) * (u₀ (X 0 ω) + (0 : ℝ) * γ₀ (X 0 ω)) ∂ℙ := by
        simp only [zero_mul, add_zero]
        exact hmap0 _ (g.continuous.measurable.mul hu₀_meas)
      rw [h0_eq]
      exact h_lim_u g le_rfl (nhdsWithin 0 (Set.Ioi 0)) hl (Ioc_mem_nhdsGT zero_lt_one)
        (fun _ hs ↦ hs) (tendsto_id.mono_left nhdsWithin_le_nhds)
    · rw [hmap0 (fun x ↦ g x * γ₀ x) (g.continuous.measurable.mul hγ₀_meas)]
      exact h_lim_γ g le_rfl (nhdsWithin 0 (Set.Ioi 0)) hl self_mem_nhdsWithin
        fun _ hs ↦ le_of_lt hs

/-- Corollary of Lemma 5.2: the probabilistic resolution `(Law(X_t), u, γ)` is also a weak
solution of the forced pressureless gas system `(\ref{equation gas disc})` with `a = 0` and
`ν t = (Law(X_t)).withDensityᵥ (γ · t)`. -/
theorem probabilistic_resolution_forced
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ρ₀ : FiniteMeasure ℝ) (u₀ γ₀ : ℝ → ℝ) (u γ : ℝ → ℝ → ℝ) (X : ℝ → Ω → ℝ)
    (hu₀_meas : Measurable u₀) (hγ₀_meas : Measurable γ₀)
    (hu_meas : ∀ t ≥ 0, Measurable (fun x ↦ u x t))
    (hγ_meas : ∀ t ≥ 0, Measurable (fun x ↦ γ x t))
    (hX_meas : ∀ t ≥ 0, Measurable (X t))
    (hX₀_law : ℙ.map (X 0) = (ρ₀ : Measure ℝ))
    (hX_cont : ∀ᵐ ω ∂ℙ, ContinuousOn (fun t ↦ X t ω) (Set.Ici 0))
    (hX_deriv : ∀ᵐ ω ∂ℙ, ∀ t > 0,
      HasDerivWithinAt (fun s ↦ X s ω) (u (X t ω) t) (Set.Ioi t) t)
    (hu_rc : ∀ᵐ ω ∂ℙ, ∀ t > 0,
      ContinuousWithinAt (fun s ↦ u (X s ω) s) (Set.Ici t) t)
    (hu_bdd : ∀ T ≥ 0, ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |u x t| ≤ C)
    (hu_condExp : ∀ t ≥ 0, (fun ω ↦ u (X t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ u₀ (X 0 ω) + t * γ₀ (X 0 ω) | MeasurableSpace.comap (X t) inferInstance])
    (hγ_condExp : ∀ t ≥ 0, (fun ω ↦ γ (X t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ γ₀ (X 0 ω) | MeasurableSpace.comap (X t) inferInstance])
    (h_int_u₀ : Integrable (fun ω ↦ u₀ (X 0 ω)) ℙ)
    (h_int_γ₀ : Integrable (fun ω ↦ γ₀ (X 0 ω)) ℙ) :
    IsWeakSolutionForcedGas
      (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ))
      (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ))
      u u (fun _ _ ↦ 0)
      (fun t ↦ (ℙ.map (X t)).withDensityᵥ (fun x ↦ γ x t))
      ρ₀ u₀ (fun _ ↦ 0) ((ρ₀ : Measure ℝ).withDensityᵥ γ₀) :=
  (probabilistic_resolution ℙ ρ₀ u₀ γ₀ u γ X hu₀_meas hγ₀_meas hu_meas hγ_meas hX_meas hX₀_law
    hX_cont hX_deriv hu_rc hu_bdd hu_condExp hγ_condExp h_int_u₀ h_int_γ₀).toForcedGas

/-! ### Non-Vacuity Sanity Check on a Two-Particle Accelerated Ensemble -/

/-- Non-vacuity check for `probabilistic_resolution` and `probabilistic_resolution_forced` on a
two-particle ensemble over `Fin 2` with distinct positions, non-zero velocities, and non-zero
opposite accelerations `γ₀(0) = -2`, `γ₀(1) = 2`. -/
theorem probabilistic_resolution_twoParticle_nonvacuity :
    ∃ (ℙ : Measure (Fin 2)) (_ : IsProbabilityMeasure ℙ)
      (ρ₀ : FiniteMeasure ℝ) (u₀ γ₀ : ℝ → ℝ) (u γ : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ),
      u₀ 0 ≠ u₀ 1 ∧ γ₀ 0 ≠ 0 ∧ γ₀ 1 ≠ 0 ∧
      IsWeakSolutionContinuousGas
        (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ)) u γ ρ₀ u₀ γ₀ ∧
      IsWeakSolutionForcedGas
        (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ))
        (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ))
        u u (fun _ _ ↦ 0)
        (fun t ↦ (ℙ.map (X t)).withDensityᵥ (fun x ↦ γ x t))
        ρ₀ u₀ (fun _ ↦ 0) ((ρ₀ : Measure ℝ).withDensityᵥ γ₀) := by
  let ℙ : Measure (Fin 2) :=
    (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
  have hP : IsProbabilityMeasure ℙ := ⟨by
    simp only [ℙ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let X : ℝ → Fin 2 → ℝ := fun t ω ↦ if ω = 0 then -t - t * t else 1 + t + t * t
  let ρ₀ : FiniteMeasure ℝ := ⟨ℙ.map (X 0), inferInstance⟩
  let u₀ : ℝ → ℝ := fun x ↦ if x ≤ 0 then -1 else 1
  let γ₀ : ℝ → ℝ := fun x ↦ if x ≤ 0 then -2 else 2
  let u : ℝ → ℝ → ℝ := fun x t ↦ if x ≤ 0 then -(1 + 2 * t) else 1 + 2 * t
  let γ : ℝ → ℝ → ℝ := fun x _ ↦ if x ≤ 0 then -2 else 2
  have hle : ∀ t ≥ 0, -t - t * t ≤ (0 : ℝ) := fun t ht ↦ by nlinarith
  have hgt : ∀ t ≥ 0, ¬ (1 + t + t * t ≤ (0 : ℝ)) := fun t ht ↦ by nlinarith
  have hu₀_meas : Measurable u₀ := measurable_const.ite measurableSet_Iic measurable_const
  have hγ₀_meas : Measurable γ₀ := measurable_const.ite measurableSet_Iic measurable_const
  have hu_meas : ∀ t ≥ 0, Measurable (fun x ↦ u x t) :=
    fun _ _ ↦ measurable_const.ite measurableSet_Iic measurable_const
  have hγ_meas : ∀ t ≥ 0, Measurable (fun x ↦ γ x t) :=
    fun _ _ ↦ measurable_const.ite measurableSet_Iic measurable_const
  have hX_meas : ∀ t ≥ 0, Measurable (X t) := fun _ _ ↦ measurable_from_top
  have hX_cont : ∀ᵐ ω ∂ℙ, ContinuousOn (fun t ↦ X t ω) (Set.Ici 0) :=
    Eventually.of_forall fun ω ↦ Continuous.continuousOn (by
      by_cases hω : ω = 0
      · simp only [X, hω, ↓reduceIte]; exact continuous_id.neg.sub (continuous_id.mul continuous_id)
      · simp only [X, hω, ↓reduceIte]
        exact (continuous_const.add continuous_id).add (continuous_id.mul continuous_id))
  have hX_deriv : ∀ᵐ ω ∂ℙ, ∀ t > 0,
      HasDerivWithinAt (fun s ↦ X s ω) (u (X t ω) t) (Set.Ioi t) t :=
    Eventually.of_forall fun ω t ht ↦ by
      by_cases hω : ω = 0
      · simp only [hω, X, u, ↓reduceIte, hle t ht.le]
        exact ((((hasDerivAt_id t).neg).sub ((hasDerivAt_id t).mul (hasDerivAt_id t))).congr_deriv
          (by dsimp; ring)).hasDerivWithinAt
      · simp only [hω, X, u, ↓reduceIte, hgt t ht.le]
        exact (((((hasDerivAt_id t).const_add 1).add
          ((hasDerivAt_id t).mul (hasDerivAt_id t)))).congr_deriv
            (by dsimp; ring)).hasDerivWithinAt
  have hu_rc : ∀ᵐ ω ∂ℙ, ∀ t > 0,
      ContinuousWithinAt (fun s ↦ u (X s ω) s) (Set.Ici t) t :=
    Eventually.of_forall fun ω t ht ↦ by
      by_cases hω : ω = 0
      · have hc : Continuous (fun s : ℝ ↦ -(1 + 2 * s)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).neg
        exact hc.continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ by
            simp [X, u, hω, hle s (ht.le.trans hs)]) (by simp [X, u, hω, hle t ht.le])
      · have hc : Continuous (fun s : ℝ ↦ 1 + 2 * s) :=
          continuous_const.add (continuous_const.mul continuous_id)
        exact hc.continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ by
            simp [X, u, hω, hgt s (ht.le.trans hs)]) (by simp [X, u, hω, hgt t ht.le])
  have hu_bdd : ∀ T ≥ 0, ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |u x t| ≤ C := fun T _ ↦
    ⟨1 + 2 * T, fun t ht _ ↦ by
      dsimp [u]; split_ifs
      · rw [abs_neg, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]⟩
  have h_int_u₀ : Integrable (fun ω ↦ u₀ (X 0 ω)) ℙ := Integrable.of_bound
    (hu₀_meas.comp (hX_meas 0 le_rfl)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [u₀]; split_ifs <;> norm_num)
  have h_int_γ₀ : Integrable (fun ω ↦ γ₀ (X 0 ω)) ℙ := Integrable.of_bound
    (hγ₀_meas.comp (hX_meas 0 le_rfl)).aestronglyMeasurable 2
    (Eventually.of_forall fun ω ↦ by dsimp [γ₀]; split_ifs <;> norm_num)
  have hu_condExp : ∀ t ≥ 0, (fun ω ↦ u (X t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ u₀ (X 0 ω) + t * γ₀ (X 0 ω) | MeasurableSpace.comap (X t) inferInstance] := by
    intro t ht
    have heq : (fun ω ↦ u₀ (X 0 ω) + t * γ₀ (X 0 ω)) = fun ω ↦ u (X t ω) t := by
      ext ω; fin_cases ω
      · simp [X, u₀, γ₀, u, hle t ht]; ring
      · simp [X, u₀, γ₀, u, hgt t ht]; norm_num; ring
    have hsm : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance]
        (fun ω ↦ u (X t ω) t) :=
      ((hu_meas t ht).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hint : Integrable (fun ω ↦ u (X t ω) t) ℙ :=
      (h_int_u₀.add (h_int_γ₀.const_mul t)).congr (Eventually.of_forall fun ω ↦ congrFun heq ω)
    rw [heq, condExp_of_stronglyMeasurable (hX_meas t ht).comap_le hsm hint]
  have hγ_condExp : ∀ t ≥ 0, (fun ω ↦ γ (X t ω) t) =ᵐ[ℙ]
      ℙ[fun ω ↦ γ₀ (X 0 ω) | MeasurableSpace.comap (X t) inferInstance] := by
    intro t ht
    have heq : (fun ω ↦ γ₀ (X 0 ω)) = fun ω ↦ γ (X t ω) t := by
      ext ω; fin_cases ω <;> simp [X, γ₀, γ, hle t ht, hgt t ht]
    have hsm : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance]
        (fun ω ↦ γ (X t ω) t) :=
      ((hγ_meas t ht).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hint : Integrable (fun ω ↦ γ (X t ω) t) ℙ :=
      h_int_γ₀.congr (Eventually.of_forall fun ω ↦ congrFun heq ω)
    rw [heq, condExp_of_stronglyMeasurable (hX_meas t ht).comap_le hsm hint]
  have hsol : IsWeakSolutionContinuousGas
      (fun t ↦ (⟨ℙ.map (X t), inferInstance⟩ : FiniteMeasure ℝ)) u γ ρ₀ u₀ γ₀ :=
    probabilistic_resolution ℙ ρ₀ u₀ γ₀ u γ X hu₀_meas hγ₀_meas hu_meas hγ_meas hX_meas rfl
      hX_cont hX_deriv hu_rc hu_bdd hu_condExp hγ_condExp h_int_u₀ h_int_γ₀
  exact ⟨ℙ, hP, ρ₀, u₀, γ₀, u, γ, X, by norm_num [u₀], by norm_num [γ₀], by norm_num [γ₀],
    hsol, hsol.toForcedGas⟩

end Papers.arxiv_2509_07207
