module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Core Definitions for Higher-Order Differential Inequality Systems

This module defines the mathematical objects, weak-solution formulation, Carathéodory coefficient
bounds, nonlinearity assumptions, and asymptotic integral conditions from A. A. Kon'kov and
A. E. Shishkov (`arXiv:2507.10495`, Sections 1–3).

## Main declarations

- **Multi-indices and partial derivatives**: `Papers.arxiv_2507_10495.MultiIndex`,
  `Papers.arxiv_2507_10495.multiIndexOrder`, `Papers.arxiv_2507_10495.multiIndices`,
  `Papers.arxiv_2507_10495.multiIndexVec`, `Papers.arxiv_2507_10495.partialMultiIndex`.
- **Coefficients and nonlinearities**: `Papers.arxiv_2507_10495.IsCaratheodory`,
  `Papers.arxiv_2507_10495.HasLinearCaratheodoryBound`,
  `Papers.arxiv_2507_10495.IsConvexNonlinearity`,
  `Papers.arxiv_2507_10495.HasAsymptoticBounds`.
- **Weak and trivial solutions**: `Papers.arxiv_2507_10495.IsWeakSolution`,
  `Papers.arxiv_2507_10495.IsTrivialSolution`.
- **Blow-up integral conditions and radial functionals**:
  `Papers.arxiv_2507_10495.largeScaleIntegralFinite`,
  `Papers.arxiv_2507_10495.smallScaleIntegralInfinite`,
  `Papers.arxiv_2507_10495.criticalLargeScaleIntegralFinite`,
  `Papers.arxiv_2507_10495.ballMeanNorm`,
  `Papers.arxiv_2507_10495.ballNonlinIntegral`.

## Source correspondence

- Equations `(1.1)`–`(1.3)`: `IsWeakSolution`, `HasLinearCaratheodoryBound`,
  `IsConvexNonlinearity`.
- Equations `(1.4)`–`(1.7)`: `HasAsymptoticBounds`.
- Equations `(2.1)`–`(2.2)` and `(2.7)`: `largeScaleIntegralFinite`,
  `smallScaleIntegralInfinite`, `criticalLargeScaleIntegralFinite`.
- Equations `(3.10)` and `(3.16)`: `ballMeanNorm`, `ballNonlinIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

/-- A multi-index `α = (α₁, …, αₙ)` in `n` variables. -/
abbrev MultiIndex (n : ℕ) := Fin n → ℕ

/-- The total order `|α| = α₁ + ⋯ + αₙ` of a multi-index `α`. -/
def multiIndexOrder {n : ℕ} (α : MultiIndex n) : ℕ :=
  ∑ i : Fin n, α i

@[simp]
lemma multiIndexOrder_def {n : ℕ} (α : MultiIndex n) :
    multiIndexOrder α = ∑ i : Fin n, α i := rfl

/-- The finite set of all multi-indices `α` in `n` variables with `|α| = m`. -/
def multiIndices (n m : ℕ) : Finset (MultiIndex n) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter
    (fun α ↦ multiIndexOrder α = m)

@[simp]
lemma mem_multiIndices {n m : ℕ} {α : MultiIndex n} :
    α ∈ multiIndices n m ↔ multiIndexOrder α = m := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  rw [Nat.lt_succ_iff, ← h, multiIndexOrder_def]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)

/-- Canonical tuple of standard basis vectors in `ℝⁿ` corresponding to a multi-index `α`,
repeating the `i`-th coordinate basis vector `α i` times. -/
noncomputable def multiIndexVec {n : ℕ} (α : MultiIndex n) :
    Fin (multiIndexOrder α) → EuclideanSpace ℝ (Fin n) :=
  let hcard : Fintype.card ((i : Fin n) × Fin (α i)) = multiIndexOrder α :=
    (Fintype.card_sigma (α := fun i : Fin n ↦ Fin (α i))).trans
      (by simp [multiIndexOrder_def])
  let e : ((i : Fin n) × Fin (α i)) ≃ Fin (multiIndexOrder α) :=
    Fintype.equivFinOfCardEq hcard
  fun k ↦ EuclideanSpace.single (e.symm k).1 (1 : ℝ)

lemma norm_multiIndexVec_apply {n : ℕ} (α : MultiIndex n) (k : Fin (multiIndexOrder α)) :
    ‖multiIndexVec α k‖ = 1 := by
  simp [multiIndexVec]

lemma exists_multiIndexVec_eq_single {n : ℕ} (α : MultiIndex n) (k : Fin (multiIndexOrder α)) :
    ∃ i : Fin n, multiIndexVec α k = EuclideanSpace.single i (1 : ℝ) :=
  ⟨_, rfl⟩

/-- The partial derivative `∂^α φ(x) = ∂^{|α|} φ / (∂x₁^{α₁} ⋯ ∂xₙ^{αₙ})(x)` of a function
`φ : ℝⁿ → ℝ`, evaluated via the iterated Fréchet derivative along `multiIndexVec α`. -/
noncomputable def partialMultiIndex {n : ℕ} (α : MultiIndex n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iteratedFDeriv ℝ (multiIndexOrder α) φ x (multiIndexVec α)

lemma partialMultiIndex_def {n : ℕ} (α : MultiIndex n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    partialMultiIndex α φ x = iteratedFDeriv ℝ (multiIndexOrder α) φ x (multiIndexVec α) := rfl

lemma abs_partialMultiIndex_le_norm_iteratedFDeriv {n : ℕ} (α : MultiIndex n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |partialMultiIndex α φ x| ≤ ‖iteratedFDeriv ℝ (multiIndexOrder α) φ x‖ := by
  rw [partialMultiIndex_def, ← Real.norm_eq_abs]
  calc
    ‖iteratedFDeriv ℝ (multiIndexOrder α) φ x (multiIndexVec α)‖
      ≤ ‖iteratedFDeriv ℝ (multiIndexOrder α) φ x‖ * ∏ k, ‖multiIndexVec α k‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ (multiIndexOrder α) φ x‖ := by
        simp only [norm_multiIndexVec_apply, Finset.prod_const_one, mul_one]

/-- A function `a : ℝⁿ × ℝ → ℝ` is Carathéodory if `x ↦ a x ζ` is Lebesgue measurable for every
`ζ ∈ ℝ` and `ζ ↦ a x ζ` is continuous for almost every `x ∈ ℝⁿ`. -/
def IsCaratheodory (n : ℕ) (a : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ ζ : ℝ, Measurable (fun x ↦ a x ζ)) ∧ (∀ᵐ x ∂volume, Continuous (fun ζ ↦ a x ζ))

lemma IsCaratheodory.aestronglyMeasurable_comp {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (ha : IsCaratheodory n a)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (fun x ↦ a x (u x)) volume := by
  obtain ⟨hmeas, hcont⟩ := ha
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := hu.mk u
  have hu'_meas : Measurable u' := hu.stronglyMeasurable_mk.measurable
  have hu'_ae : u =ᵐ[volume] u' := hu.ae_eq_mk
  let approx : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ ((⌊(2 : ℝ) ^ k * u' x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k
  have hfloor_meas : ∀ k : ℕ, Measurable (fun x ↦ ⌊(2 : ℝ) ^ k * u' x⌋) := by
    intro k s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun z _ ↦ ?_
    have hpre : (fun x ↦ ⌊(2 : ℝ) ^ k * u' x⌋) ⁻¹' {z} =
        {x | (z : ℝ) ≤ (2 : ℝ) ^ k * u' x} ∩ {x | (2 : ℝ) ^ k * u' x < (z : ℝ) + 1} := by
      ext x
      simp [Int.floor_eq_iff]
    rw [hpre]
    have hg : Measurable (fun x ↦ (2 : ℝ) ^ k * u' x) := measurable_const.mul hu'_meas
    exact (measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const)
  have happrox_meas : ∀ k : ℕ, Measurable (approx k) := fun k ↦
    ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (hfloor_meas k)).div measurable_const
  have happrox_countable : ∀ k : ℕ, Countable (Set.range (approx k)) := by
    intro k
    have hsub : Set.range (approx k) ⊆
        Set.range (fun z : ℤ ↦ (z : ℝ) / (2 : ℝ) ^ k) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⌊(2 : ℝ) ^ k * u' x⌋, rfl⟩
    exact Set.Countable.mono hsub (Set.countable_range _)
  have hcomp_meas : ∀ k : ℕ, Measurable (fun x ↦ a x (approx k x)) := by
    intro k s hs
    have hpre : (fun x ↦ a x (approx k x)) ⁻¹' s =
        ⋃ y ∈ Set.range (approx k), (approx k ⁻¹' {y}) ∩ ((fun x ↦ a x y) ⁻¹' s) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_range, mem_inter_iff, mem_singleton_iff,
        exists_prop, exists_exists_eq_and]
      constructor
      · intro hx
        exact ⟨x, rfl, hx⟩
      · rintro ⟨w, hwx, hx⟩
        rw [hwx]
        exact hx
    rw [hpre]
    have : Countable (Set.range (approx k)) := happrox_countable k
    exact MeasurableSet.biUnion (Set.to_countable _) fun y _ ↦
      (happrox_meas k (measurableSet_singleton y)).inter (hmeas y hs)
  have happrox_tendsto : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ approx k x) atTop (nhds (u' x)) := by
    intro x
    have hbound : ∀ k : ℕ, |approx k x - u' x| ≤ ((1 / 2 : ℝ)) ^ k := by
      intro k
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have hfl1 : ((⌊(2 : ℝ) ^ k * u' x⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ k * u' x :=
        Int.floor_le _
      have hfl2 : (2 : ℝ) ^ k * u' x - 1 < ((⌊(2 : ℝ) ^ k * u' x⌋ : ℤ) : ℝ) :=
        Int.sub_one_lt_floor _
      rw [abs_le]
      constructor
      · have h1 : -1 ≤ ((⌊(2 : ℝ) ^ k * u' x⌋ : ℤ) : ℝ) - (2 : ℝ) ^ k * u' x := by linarith
        calc
          -((1 / 2 : ℝ) ^ k) = (-1) / (2 : ℝ) ^ k := by rw [one_div, inv_pow]; ring
          _ ≤ (((⌊(2 : ℝ) ^ k * u' x⌋ : ℤ) : ℝ) - (2 : ℝ) ^ k * u' x) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right h1 hpos.le
          _ = approx k x - u' x := by
            dsimp [approx]
            rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']
      · have h2 : ((⌊(2 : ℝ) ^ k * u' x⌋ : ℤ) : ℝ) - (2 : ℝ) ^ k * u' x ≤ 0 := by linarith
        calc
          approx k x - u' x
            = (((⌊(2 : ℝ) ^ k * u' x⌋ : ℤ) : ℝ) - (2 : ℝ) ^ k * u' x) / (2 : ℝ) ^ k := by
              dsimp [approx]
              rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']
          _ ≤ 0 / (2 : ℝ) ^ k := div_le_div_of_nonneg_right h2 hpos.le
          _ ≤ (1 / 2 : ℝ) ^ k := by rw [zero_div]; positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Real.norm_eq_abs]
    exact hbound k
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hcomp_meas k).aestronglyMeasurable) ?_
  filter_upwards [hcont, hu'_ae] with x hcx hux
  rw [hux]
  exact (hcx.tendsto (u' x)).comp (happrox_tendsto x)

/-- Carathéodory measurability and linear growth bound
`|a_α(x, ζ)| ≤ A |ζ|` (`|α| = m₁`) and `|b_β(x, ζ)| ≤ A |ζ|` (`|β| = m₂`) with `A > 0`
for almost all `x ∈ ℝⁿ` and all `ζ ∈ ℝ` (Section 1, equation before `(1.1)`). -/
def HasLinearCaratheodoryBound (n m₁ m₂ : ℕ)
    (a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (A : ℝ) : Prop :=
  0 < A ∧
  (∀ α : MultiIndex n, multiIndexOrder α = m₁ → IsCaratheodory n (a α)) ∧
  (∀ β : MultiIndex n, multiIndexOrder β = m₂ → IsCaratheodory n (b β)) ∧
  (∀ᵐ x ∂volume, ∀ ζ : ℝ,
    (∀ α : MultiIndex n, multiIndexOrder α = m₁ → |a α x ζ| ≤ A * |ζ|) ∧
    (∀ β : MultiIndex n, multiIndexOrder β = m₂ → |b β x ζ| ≤ A * |ζ|))

/-- A nonlinearity `f : ℝ → ℝ` is non-negative, non-decreasing, and convex on `[0, ∞)`
(Section 1, paragraph following `(1.1)`). -/
def IsConvexNonlinearity (f : ℝ → ℝ) : Prop :=
  (∀ ζ : ℝ, 0 ≤ ζ → 0 ≤ f ζ) ∧
  MonotoneOn f (Set.Ici 0) ∧
  ConvexOn ℝ (Set.Ici 0) f

lemma IsConvexNonlinearity.nonneg {f : ℝ → ℝ} (hf : IsConvexNonlinearity f)
    {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 ≤ f ζ :=
  hf.1 ζ hζ

lemma IsConvexNonlinearity.monotoneOn {f : ℝ → ℝ} (hf : IsConvexNonlinearity f) :
    MonotoneOn f (Set.Ici 0) :=
  hf.2.1

lemma IsConvexNonlinearity.convexOn {f : ℝ → ℝ} (hf : IsConvexNonlinearity f) :
    ConvexOn ℝ (Set.Ici 0) f :=
  hf.2.2

/-- Every non-decreasing convex function on `[0, ∞)` is automatically continuous on `[0, ∞)`. -/
lemma IsConvexNonlinearity.continuousOn {f : ℝ → ℝ} (hf : IsConvexNonlinearity f) :
    ContinuousOn f (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let M : ℝ := max 1 (f 1 - f 0)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun y hy hdist ↦ ?_⟩
    have hy0 : 0 ≤ y := mem_Ici.mp hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hdist
    have hy1 : y ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    have hyε : y < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
    have hlow : f 0 ≤ f y := hf.monotoneOn self_mem_Ici hy hy0
    have hconv := hf.convexOn.2 self_mem_Ici (mem_Ici.mpr zero_le_one)
      (sub_nonneg.mpr hy1) hy0 (sub_add_cancel 1 y)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
    have hhigh : f y - f 0 ≤ y * M := by
      have : f y - f 0 ≤ y * (f 1 - f 0) := by linarith
      exact this.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hy0)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
    calc
      f y - f 0 ≤ y * M := hhigh
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hyε hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  · have hopen : ContinuousOn f (Set.Ioi 0) :=
      (hf.convexOn.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).continuousOn isOpen_Ioi
    exact (hopen.continuousAt (Ioi_mem_nhds hx_pos)).continuousWithinAt

/-- Weak solution `(u₁, u₂)` in `L¹_loc(ℝⁿ)` of the system of differential inequalities `(1.1)`
defined by integral inequalities `(1.2)`–`(1.3)` for all non-negative `φ ∈ C₀^∞(ℝⁿ)`. -/
def IsWeakSolution (n m₁ m₂ : ℕ)
    (a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable u₁ volume ∧
  LocallyIntegrable u₂ volume ∧
  LocallyIntegrable (fun x ↦ f₁ |u₂ x|) volume ∧
  LocallyIntegrable (fun x ↦ f₂ |u₁ x|) volume ∧
  (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    ∫ x, f₁ |u₂ x| * φ x ≤
      (-1 : ℝ) ^ m₁ * ∫ x, ∑ α ∈ multiIndices n m₁, a α x (u₁ x) * partialMultiIndex α φ x) ∧
  (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    ∫ x, f₂ |u₁ x| * φ x ≤
      (-1 : ℝ) ^ m₂ * ∫ x, ∑ β ∈ multiIndices n m₂, b β x (u₂ x) * partialMultiIndex β φ x)

/-- A solution pair `(u₁, u₂)` is trivial if both components vanish almost everywhere in `ℝⁿ`
(Section 1, paragraph following `(1.3)`). -/
def IsTrivialSolution {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (u₁ =ᵐ[volume] 0) ∧ (u₂ =ᵐ[volume] 0)

/-- Standing asymptotic lower bounds `(1.4)`–`(1.7)` on `f₁, f₂` in terms of exponents
`λᵢ, μᵢ ∈ [1, ∞)` and slowly varying factors `gᵢ : [1, ∞) → (0, ∞)`, `hᵢ : (0, 1] → (0, ∞)`. -/
def HasAsymptoticBounds (f₁ f₂ : ℝ → ℝ) (lam₁ lam₂ mu₁ mu₂ : ℝ)
    (g₁ g₂ h₁ h₂ : ℝ → ℝ) : Prop :=
  1 ≤ lam₁ ∧ 1 ≤ lam₂ ∧ 1 ≤ mu₁ ∧ 1 ≤ mu₂ ∧
  (∀ ζ : ℝ, 1 ≤ ζ → 0 < g₁ ζ) ∧
  (∀ ζ : ℝ, 1 ≤ ζ → 0 < g₂ ζ) ∧
  MonotoneOn g₁ (Set.Ici 1) ∧
  MonotoneOn g₂ (Set.Ici 1) ∧
  ContinuousOn g₁ (Set.Ici 1) ∧
  ContinuousOn g₂ (Set.Ici 1) ∧
  (∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h₁ ζ) ∧
  (∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h₂ ζ) ∧
  MonotoneOn h₁ (Set.Ioc 0 1) ∧
  MonotoneOn h₂ (Set.Ioc 0 1) ∧
  ContinuousOn h₁ (Set.Ioc 0 1) ∧
  ContinuousOn h₂ (Set.Ioc 0 1) ∧
  (∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam₁ * g₁ ζ ≤ f₁ ζ) ∧
  (∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam₂ * g₂ ζ ≤ f₂ ζ) ∧
  (∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ζ ^ mu₁ * h₁ ζ ≤ f₁ ζ) ∧
  (∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ζ ^ mu₂ * h₂ ζ ≤ f₂ ζ) ∧
  (∀ κ ∈ Set.Ioo (0 : ℝ) 1,
    0 < Filter.liminf (fun ζ ↦ ((g₁ (ζ ^ κ) / g₁ ζ : ℝ) : EReal)) atTop) ∧
  (∀ κ ∈ Set.Ioo (0 : ℝ) 1,
    0 < Filter.liminf (fun ζ ↦ ((g₂ (ζ ^ κ) / g₂ ζ : ℝ) : EReal)) atTop) ∧
  (∀ κ ∈ Set.Ioo (0 : ℝ) 1,
    0 < Filter.liminf (fun ζ ↦ ((h₁ ζ / h₁ (ζ ^ κ) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))) ∧
  (∀ κ ∈ Set.Ioo (0 : ℝ) 1,
    0 < Filter.liminf (fun ζ ↦ ((h₂ ζ / h₂ (ζ ^ κ) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)))

/-- Large-scale integrability condition `(2.1)` (`T2.1.1`):
`∫_1^∞ (ζ^{λ₁ λ₂} g₁(ζ) g₂(ζ)^{λ₁})^{-1/(m₁ + λ₁ m₂)} ζ^{1/(m₁ + λ₁ m₂) - 1} dζ < ∞`. -/
def largeScaleIntegralFinite (m₁ m₂ : ℕ) (lam₁ lam₂ : ℝ) (g₁ g₂ : ℝ → ℝ) : Prop :=
  IntegrableOn
    (fun ζ : ℝ ↦
      (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ))) *
        ζ ^ (1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) - 1))
    (Set.Ioi 1) volume

lemma largeScaleIntegralFinite_def (m₁ m₂ : ℕ) (lam₁ lam₂ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂ ↔
      IntegrableOn
        (fun ζ : ℝ ↦
          (ζ ^ (lam₁ * lam₂) * g₁ ζ * (g₂ ζ) ^ lam₁) ^ (-1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ))) *
            ζ ^ (1 / ((m₁ : ℝ) + lam₁ * (m₂ : ℝ)) - 1))
        (Set.Ioi 1) volume := Iff.rfl

/-- Small-scale divergence condition `(2.2)` (`T2.1.2`):
`∫_0^1 r^{(n - m₂) μ₁ μ₂ - m₁ μ₂ - n - 1} h₁(r)^{μ₂} h₂(r) dr = ∞`. -/
def smallScaleIntegralInfinite (n m₁ m₂ : ℕ) (mu₁ mu₂ : ℝ) (h₁ h₂ : ℝ → ℝ) : Prop :=
  ∫⁻ r in Set.Ioc (0 : ℝ) 1,
    ENNReal.ofReal
      (r ^ (((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂) - (m₁ : ℝ) * mu₂ - (n : ℝ) - 1) *
        (h₁ r) ^ mu₂ * h₂ r) = ⊤

lemma smallScaleIntegralInfinite_def (n m₁ m₂ : ℕ) (mu₁ mu₂ : ℝ) (h₁ h₂ : ℝ → ℝ) :
    smallScaleIntegralInfinite n m₁ m₂ mu₁ mu₂ h₁ h₂ ↔
      ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal
          (r ^ (((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂) - (m₁ : ℝ) * mu₂ - (n : ℝ) - 1) *
            (h₁ r) ^ mu₂ * h₂ r) = ⊤ := Iff.rfl

/-- Critical large-scale integrability condition `(2.7)` (`C2.4.1`) for `λ₁ = λ₂ = μ₁ = μ₂ = 1`:
`∫_1^∞ ((g₁(ζ) g₂(ζ))^{1/(m₁ + m₂)} ζ)^{-1} dζ < ∞`. -/
def criticalLargeScaleIntegralFinite (m₁ m₂ : ℕ) (g₁ g₂ : ℝ → ℝ) : Prop :=
  IntegrableOn
    (fun ζ : ℝ ↦ 1 / ((g₁ ζ * g₂ ζ) ^ (1 / ((m₁ : ℝ) + (m₂ : ℝ))) * ζ))
    (Set.Ioi 1) volume

lemma criticalLargeScaleIntegralFinite_def (m₁ m₂ : ℕ) (g₁ g₂ : ℝ → ℝ) :
    criticalLargeScaleIntegralFinite m₁ m₂ g₁ g₂ ↔
      IntegrableOn
        (fun ζ : ℝ ↦ 1 / ((g₁ ζ * g₂ ζ) ^ (1 / ((m₁ : ℝ) + (m₂ : ℝ))) * ζ))
        (Set.Ioi 1) volume := Iff.rfl

/-- Normalized `L¹` ball average `I_i(r) = |B_{2R}|⁻¹ ∫_{B_r} |u_i| dx` (`(3.10)` / `L3.2.3`). -/
noncomputable def ballMeanNorm (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (R r : ℝ) : ℝ :=
  (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ *
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x|

lemma ballMeanNorm_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (R r : ℝ) :
    ballMeanNorm n u R r =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| := rfl

lemma ballMeanNorm_nonneg (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (R r : ℝ) :
    0 ≤ ballMeanNorm n u R r := by
  rw [ballMeanNorm_def]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _)

/-- Nonlinearity ball integral `J_1(r) = ∫_{B_r} f₂(|u₁|) dx` or
`J_2(r) = ∫_{B_r} f₁(|u₂|) dx` (`(3.16)` / `L3.6.3`). -/
noncomputable def ballNonlinIntegral (n : ℕ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f |u x|

lemma ballNonlinIntegral_def (n : ℕ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    ballNonlinIntegral n f u r =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, f |u x| := rfl

lemma ballNonlinIntegral_nonneg {n : ℕ} {f : ℝ → ℝ} (hf : IsConvexNonlinearity f)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    0 ≤ ballNonlinIntegral n f u r := by
  rw [ballNonlinIntegral_def]
  exact setIntegral_nonneg measurableSet_ball fun x _ ↦ hf.nonneg (abs_nonneg (u x))

end Papers.arxiv_2507_10495

end
