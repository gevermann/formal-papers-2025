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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2501_07379.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2501_07379.ReproductionMoments
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Moment Evolution Equations and Leibniz Time Differentiation

This module formalizes time-differentiation under the spatial integral sign for classical
solutions `IsSingleSpeciesSolution` of the trait-structured evolution equation in
`arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually reproducing
interacting populations with time-dependent birth and mortality rates*, by Manh Hong Duong,
Fabian Spill, and Blaine van Rensburg), and derives the exact evolution equations for population
size, normalized trait observables, mean trait, and central moments of arbitrary order on `[0, ∞)`.
All proofs hold under standard Lean axioms.

## Main results

* `continuousOn_integral_mul_solution`, `continuousOn_popSize`, `exists_pos_popSize_bounds_Icc`,
  `continuousOn_traitAverage`, `continuousOn_meanTrait`, `centralMoment_eq_sum_traitAverage`,
  `continuousOn_centralMoment`, `continuousOn_absCentralMoment`: continuity on `[0, ∞)` of
  spatial observable integrals, total population size, normalized trait averages, mean trait, and
  signed/absolute central moments.
* `hasDerivWithinAt_integral_mul_solution`, `hasDerivWithinAt_popSize`,
  `hasDerivWithinAt_traitAverage`, `hasDerivWithinAt_meanTrait`,
  `hasDerivWithinAt_centralMoment`: Leibniz differentiation of spatial moments and exact ODEs on
  `[0, ∞)` via Fubini and the fundamental theorem of calculus.

## Source correspondence

* Single-species population and trait-distribution ODEs: `\label{eqn:distribution}`,
  `\label{eqn:barf_evo}`.
* Central moments and binomial expansion: `\label{eq: central moments}`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory

/-! ### Continuity of Moments and Leibniz Time Differentiation -/

private lemma continuousOn_Ici_of_Icc {f : ℝ → ℝ}
    (hf : ∀ T ≥ 0, ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOn f (Set.Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hc := (hf (t + 1) (by linarith)) t ⟨ht0, by linarith⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio (t + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith), fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero ℝ ℝ volume
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivWithinAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {u : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) u t) :
    HasDerivWithinAt (fun τ ↦ ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i) u t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t u (0 : ℝ)
  | @insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine (h1.congr (fun τ _ ↦ ?_) ?_).congr_deriv ?_
    · exact Finset.sum_insert ha
    · exact Finset.sum_insert ha
    · exact (Finset.sum_insert ha).symm

private lemma hasDerivWithinAt_neg_pow {M : ℝ → ℝ} {M' : ℝ} {u : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' u t) (k : ℕ) :
    HasDerivWithinAt (fun τ ↦ (-M τ) ^ k) ((k : ℝ) * (-M t) ^ (k - 1) * (-M')) u t := by
  induction k with
  | zero => simpa using hasDerivWithinAt_const t u (1 : ℝ)
  | succ k ih =>
    have hmul := ih.mul hM.neg
    have heq : (fun τ ↦ (-M τ) ^ k * -M τ) = fun τ ↦ (-M τ) ^ (k + 1) := by
      ext τ; rw [pow_succ]
    refine (hmul.congr (fun τ _ ↦ (congrFun heq τ).symm) (congrFun heq t).symm).congr_deriv ?_
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ (-M t) k]
      change ((k + 1 : ℕ) : ℝ) * (-M t) ^ k * -M' * (-M t) + (-M t) ^ k * (-M t) * -M' =
        ((k + 1 + 1 : ℕ) : ℝ) * ((-M t) ^ k * -M t) * -M'
      push_cast; ring

private lemma choose_mul_sub_eq (m j : ℕ) (hj : j < m) :
    (m - j) * m.choose j = m * (m - 1).choose j := by
  rcases m with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    induction n generalizing j with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; simp
    | succ n ih =>
      rcases j with _ | j
      · simp
      · have hle : j ≤ n := by omega
        have hstep1 : (n + 2 - (j + 1)) * (n + 2).choose (j + 1) =
            (n + 1 - j) * (n + 1).choose j +
              (n + 1 - (j + 1)) * (n + 1).choose (j + 1) + (n + 1).choose (j + 1) := by
          rw [show n + 2 - (j + 1) = n + 1 - j by omega,
            show (n + 2).choose (j + 1) = (n + 1).choose j + (n + 1).choose (j + 1) from
              Nat.choose_succ_succ (n + 1) j,
            Nat.mul_add]
          have hsub : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
          conv_lhs => rhs; rw [hsub, Nat.add_mul, one_mul]
          omega
        have h1 : (n + 1 - j) * (n + 1).choose j = (n + 1) * n.choose j := ih j (by omega)
        have h2 : (n + 1 - (j + 1)) * (n + 1).choose (j + 1) = (n + 1) * n.choose (j + 1) := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · simp
          · exact ih (j + 1) (by omega)
        rw [hstep1, h1, h2, ← Nat.mul_add, ← Nat.choose_succ_succ n j]
        ring

private lemma pow_add_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ n ≤ (2 * b) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (2 : ℝ) ^ n * b ^ n := mul_pow 2 b n
      _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by gcongr; linarith [pow_nonneg ha n]
  · calc (a + b) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (2 : ℝ) ^ n * a ^ n := mul_pow 2 a n
      _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by gcongr; linarith [pow_nonneg hb n]

private lemma integrable_poly_mul_exp {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x| ^ d) * Real.exp (-β * |x|)) := by
  have hexp : ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-β * |x|)) := fun k ↦
    integrable_abs_pow_mul_of_exp_decay (C := 1) (by fun_prop)
      (fun _ ↦ Real.exp_nonneg _) hβ (fun x ↦ by simp) k
  refine ((hexp 0).add (hexp d)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [pow_zero]; ring

private lemma integrable_poly2_mul_exp {β : ℝ} (hβ : 0 < β) (d N : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x| ^ d) * (1 + |x| ^ N) * Real.exp (-β * |x|)) := by
  have hexp : ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-β * |x|)) := fun k ↦
    integrable_abs_pow_mul_of_exp_decay (C := 1) (by fun_prop)
      (fun _ ↦ Real.exp_nonneg _) hβ (fun x ↦ by simp) k
  have hsum := ((hexp 0).add (hexp d)).add ((hexp N).add (hexp (d + N)))
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [pow_zero, pow_add]; ring

private lemma offspringKernel_le_inv_mul_sqrt_pi {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    offspringKernel ε z ≤ (ε * Real.sqrt Real.pi)⁻¹ := by
  rw [offspringKernel_apply]
  have hexp : Real.exp (-(z ^ 2) / ε ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (sq_nonneg ε))
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (ε * Real.sqrt Real.pi)⁻¹)

private lemma integrable_offspringKernel_prod {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : Integrable q) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) (volume.prod volume) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ q p.1 * q p.2) (volume.prod volume) := hq.mul_prod hq
  refine (hprod.norm.const_mul (ε * Real.sqrt Real.pi)⁻¹).mono'
    (((continuous_offspringKernel ε).comp
      (continuous_const.sub ((continuous_fst.add continuous_snd).div_const 2))
      |>.aestronglyMeasurable).mul hprod.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change ‖offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)‖ ≤
    (ε * Real.sqrt Real.pi)⁻¹ * ‖q p.1 * q p.2‖
  rw [norm_mul, Real.norm_of_nonneg (offspringKernel_nonneg hε _)]
  exact mul_le_mul_of_nonneg_right (offspringKernel_le_inv_mul_sqrt_pi hε _) (norm_nonneg _)

private lemma reproductionOp_mono_of_nonneg {ε : ℝ} (hε : 0 < ε) {q₁ q₂ : ℝ → ℝ}
    (hq₁_int : Integrable q₁) (hq₂_int : Integrable q₂)
    (hq₁_nn : ∀ y, 0 ≤ q₁ y) (hle : ∀ y, q₁ y ≤ q₂ y) (x : ℝ) :
    reproductionOp ε q₁ x ≤ reproductionOp ε q₂ x := by
  have h1 := integrable_offspringKernel_prod hε hq₁_int x
  have h2 := integrable_offspringKernel_prod hε hq₂_int x
  rw [reproductionOp_apply, reproductionOp_apply, ← integral_prod _ h1, ← integral_prod _ h2]
  refine integral_mono h1 h2 fun p ↦ mul_le_mul_of_nonneg_left ?_ (offspringKernel_nonneg hε _)
  exact mul_le_mul (hle p.1) (hle p.2) (hq₁_nn p.2) ((hq₁_nn p.1).trans (hle p.1))

/-- Continuity on `[0, ∞)` of `t ↦ ∫ x, ψ x * n x t` for any continuous polynomially bounded
observable `ψ` along a classical solution `IsSingleSpeciesSolution`. -/
theorem continuousOn_integral_mul_solution
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    {C_ψ : ℝ} {d : ℕ} (hCψ : 0 ≤ C_ψ) (hψ_poly : ∀ x, |ψ x| ≤ C_ψ * (1 + |x| ^ d)) :
    ContinuousOn (fun t ↦ ∫ x, ψ x * n x t) (Set.Ici 0) := by
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨_, hn_nn, _, hn_cont, hn_uncurry, _, ⟨β, hβ, htail⟩, _⟩
  refine continuousOn_Ici_of_Icc fun T hT ↦ ?_
  rcases htail T hT with ⟨C, hC, hbound⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let dom : ℝ → ℝ := fun x ↦ C_ψ * C * ((1 + |x| ^ d) * Real.exp (-β * |x|))
  have hdom : Integrable dom := (integrable_poly_mul_exp hβ d).const_mul (C_ψ * C)
  refine continuous_of_dominated
    (fun s ↦ (hψ_cont.mul (hn_cont s.1 s.2.1)).aestronglyMeasurable)
    (fun s ↦ Filter.Eventually.of_forall fun x ↦ ?_) hdom
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn_nn x s.1 s.2.1)]
    calc |ψ x| * n x s.1 ≤ (C_ψ * (1 + |x| ^ d)) * (C * Real.exp (-β * |x|)) :=
          mul_le_mul (hψ_poly x) (hbound s.1 s.2 x) (hn_nn x s.1 s.2.1) (by positivity)
      _ = dom x := by dsimp [dom]; ring
  · exact continuous_const.mul
      (hn_uncurry.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun s ↦ ⟨trivial, s.2.1⟩)

/-- Total population size `popSize n` is continuous on `[0, ∞)` for any
`IsSingleSpeciesSolution`. -/
theorem continuousOn_popSize
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) :
    ContinuousOn (popSize n) (Set.Ici 0) := by
  have hc := continuousOn_integral_mul_solution hsol (ψ := fun _ ↦ 1) continuous_const
    (C_ψ := 1) (d := 0) zero_le_one fun x ↦ by simp
  simpa [popSize_def] using hc

/-- On any compact interval `[0, T]`, `popSize n` is uniformly bounded away from `0` and `∞`. -/
theorem exists_pos_popSize_bounds_Icc
    {ε κ T : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (hT : 0 ≤ T) :
    ∃ ρ_min > 0, ∃ ρ_max > 0, ∀ t ∈ Set.Icc 0 T,
      ρ_min ≤ popSize n t ∧ popSize n t ≤ ρ_max := by
  have hpos : ∀ t ≥ 0, 0 < popSize n t := (isSingleSpeciesSolution_iff.mp hsol).2.2.1
  have hcont : ContinuousOn (popSize n) (Set.Icc 0 T) :=
    (continuousOn_popSize hsol).mono fun s hs ↦ hs.1
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  rcases isCompact_Icc.exists_isMinOn hne hcont with ⟨t₁, ht₁, hmin⟩
  rcases isCompact_Icc.exists_isMaxOn hne hcont with ⟨t₂, ht₂, hmax⟩
  exact ⟨popSize n t₁, hpos t₁ ht₁.1, popSize n t₂, hpos t₂ ht₂.1,
    fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩

/-- Continuity on `[0, ∞)` of `traitAverage φ (traitDist n)` for any continuous polynomially
bounded observable `φ`. -/
theorem continuousOn_traitAverage
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {C_φ : ℝ} {d : ℕ} (hCφ : 0 ≤ C_φ) (hφ_poly : ∀ x, |φ x| ≤ C_φ * (1 + |x| ^ d)) :
    ContinuousOn (traitAverage φ (traitDist n)) (Set.Ici 0) := by
  have hpos : ∀ t ≥ 0, 0 < popSize n t := (isSingleSpeciesSolution_iff.mp hsol).2.2.1
  have hnum := continuousOn_integral_mul_solution hsol hφ_cont hCφ hφ_poly
  have hdiv := hnum.div (continuousOn_popSize hsol) fun t ht ↦ (hpos t ht).ne'
  refine hdiv.congr fun t _ ↦ ?_
  rw [traitAverage_apply]
  simp_rw [traitDist_apply]
  dsimp only [Pi.div_apply]
  rw [← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Continuity on `[0, ∞)` of the mean trait `meanTrait (traitDist n)`. -/
theorem continuousOn_meanTrait
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) :
    ContinuousOn (meanTrait (traitDist n)) (Set.Ici 0) := by
  have hc := continuousOn_traitAverage hsol (φ := fun x ↦ x) continuous_id
    (C_φ := 1) (d := 1) zero_le_one fun x ↦ by simp [pow_one]
  refine hc.congr fun t _ ↦ ?_
  rw [meanTrait_apply, traitAverage_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm x _)

/-- Binomial expansion of `centralMoment q m s` in terms of `meanTrait q s` and polynomial
trait averages. -/
theorem centralMoment_eq_sum_traitAverage {q : ℝ → ℝ → ℝ} {s : ℝ} (m : ℕ)
    (hq : Integrable (fun x ↦ q x s)) (hqm : Integrable (fun x ↦ |x| ^ m * q x s)) :
    centralMoment q m s =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (-meanTrait q s) ^ (m - j) *
          traitAverage (fun x ↦ x ^ j) q s := by
  rw [centralMoment_apply]
  have hexp : ∀ x : ℝ,
      (x - meanTrait q s) ^ m * q x s =
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * (-meanTrait q s) ^ (m - j)) * (q x s * x ^ j) := by
    intro x
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_real _ fun j hj ↦ by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hxj : Integrable (fun x ↦ q x s * x ^ j) := by
      refine (integrable_sub_pow_mul_of_le hq hqm 0 hjm).congr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [mul_comm]
    exact hxj.const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← traitAverage_apply, mul_assoc]

/-- Continuity on `[0, ∞)` of every signed central moment `centralMoment (traitDist n) m`. -/
theorem continuousOn_centralMoment
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (m : ℕ) :
    ContinuousOn (centralMoment (traitDist n) m) (Set.Ici 0) := by
  have hsum_cont : ContinuousOn
      (fun s ↦ ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (-meanTrait (traitDist n) s) ^ (m - j) *
          traitAverage (fun x ↦ x ^ j) (traitDist n) s) (Set.Ici 0) := by
    refine continuousOn_finsetSum _ fun j _ ↦ ?_
    have h1 : ContinuousOn (fun s ↦ (m.choose j : ℝ) * (-meanTrait (traitDist n) s) ^ (m - j))
        (Set.Ici 0) :=
      continuousOn_const.mul (((continuousOn_meanTrait hsol).neg).pow (m - j))
    have h2 : ContinuousOn (traitAverage (fun x ↦ x ^ j) (traitDist n)) (Set.Ici 0) :=
      continuousOn_traitAverage hsol (continuous_id.pow j) (C_φ := 1) (d := j) zero_le_one
        fun x ↦ by simp [abs_pow]
    exact h1.mul h2
  refine hsum_cont.congr fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs
  have hq_int : Integrable (fun x ↦ traitDist n x s) := by
    simp_rw [traitDist_apply]
    exact (hsol.integrable hs0).div_const _
  have hqm_int : Integrable (fun x ↦ |x| ^ m * traitDist n x s) := by
    simp_rw [traitDist_apply, ← mul_div_assoc]
    exact (hsol.integrable_pow_abs_mul m hs0).div_const _
  exact centralMoment_eq_sum_traitAverage m hq_int hqm_int

/-- Continuity on `[0, ∞)` of every absolute central moment `absCentralMoment (traitDist n) m`. -/
theorem continuousOn_absCentralMoment
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (m : ℕ) :
    ContinuousOn (absCentralMoment (traitDist n) m) (Set.Ici 0) := by
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨_, hn_nn, hpop_pos, hn_cont, hn_uncurry, _, ⟨β, hβ, htail⟩, _⟩
  refine continuousOn_Ici_of_Icc fun T hT ↦ ?_
  rcases htail T hT with ⟨C, hC, hbound⟩
  have hM_cont : ContinuousOn (meanTrait (traitDist n)) (Set.Icc 0 T) :=
    (continuousOn_meanTrait hsol).mono fun s hs ↦ hs.1
  rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hM_cont.norm with ⟨s₀, _, hM_max⟩
  let B : ℝ := |meanTrait (traitDist n) s₀|
  have hB_nn : 0 ≤ B := abs_nonneg _
  have hnum_cont : ContinuousOn
      (fun s ↦ ∫ x, |x - meanTrait (traitDist n) s| ^ m * n x s) (Set.Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let dom : ℝ → ℝ := fun x ↦
      (2 : ℝ) ^ m * C * (1 + B ^ m) * ((1 + |x| ^ m) * Real.exp (-β * |x|))
    have hdom : Integrable dom := (integrable_poly_mul_exp hβ m).const_mul _
    refine continuous_of_dominated
      (fun s ↦ ((((continuous_id.sub continuous_const).abs.pow m).mul
        (hn_cont s.1 s.2.1)).aestronglyMeasurable))
      (fun s ↦ Filter.Eventually.of_forall fun x ↦ ?_) hdom
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_nonneg (hn_nn x s.1 s.2.1)]
      have hMs : |meanTrait (traitDist n) s.1| ≤ B := hM_max s.2
      have htri : |x - meanTrait (traitDist n) s.1| ≤ |x| + B := by
        calc |x - meanTrait (traitDist n) s.1| ≤ |x| + |meanTrait (traitDist n) s.1| := by
              simpa [sub_eq_add_neg] using abs_add_le x (-meanTrait (traitDist n) s.1)
          _ ≤ |x| + B := by linarith
      have hpow := (pow_le_pow_left₀ (abs_nonneg _) htri m).trans
        (pow_add_le_two_pow_mul (abs_nonneg x) hB_nn m)
      have hsub_dom : |x| ^ m + B ^ m ≤ (1 + B ^ m) * (1 + |x| ^ m) := by
        nlinarith [pow_nonneg (abs_nonneg x) m, pow_nonneg hB_nn m]
      calc |x - meanTrait (traitDist n) s.1| ^ m * n x s.1 ≤
              ((2 : ℝ) ^ m * ((1 + B ^ m) * (1 + |x| ^ m))) * (C * Real.exp (-β * |x|)) :=
            mul_le_mul (hpow.trans (mul_le_mul_of_nonneg_left hsub_dom (by positivity)))
              (hbound s.1 s.2 x) (hn_nn x s.1 s.2.1) (by positivity)
        _ = dom x := by dsimp [dom]; ring
    · have hMc : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ meanTrait (traitDist n) s.1) :=
        continuousOn_iff_continuous_domRestrict.mp hM_cont
      exact (((continuous_const.sub hMc).abs.pow m).mul
        (hn_uncurry.comp_continuous (continuous_const.prodMk continuous_subtype_val)
          fun s ↦ ⟨trivial, s.2.1⟩))
  have hdiv := hnum_cont.div ((continuousOn_popSize hsol).mono fun s hs ↦ hs.1)
    fun s hs ↦ (hpop_pos s hs.1).ne'
  refine hdiv.congr fun s _ ↦ ?_
  rw [absCentralMoment_apply]
  simp_rw [traitDist_apply, ← mul_div_assoc]
  dsimp only [Pi.div_apply]
  rw [← integral_div]

/-- Leibniz rule on `[0, T)` for `s ↦ ∫ x, ψ x * n x s` along `IsSingleSpeciesSolution`, proved
via Fubini and the fundamental theorem of calculus with zero spatial derivatives. -/
theorem hasDerivWithinAt_integral_mul_solution
    {ε κ T : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (hT : 0 ≤ T)
    (hr : ContinuousOn r (Set.Icc 0 T))
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Icc 0 T))
    (hm_poly : ∃ M ≥ 0, ∃ N : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |mTilde x s| ≤ M * (1 + |x| ^ N))
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    {C_ψ : ℝ} {d : ℕ} (hCψ : 0 ≤ C_ψ) (hψ_poly : ∀ x, |ψ x| ≤ C_ψ * (1 + |x| ^ d))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ x, ψ x * n x s)
      (∫ x, ψ x * ((r t * infinitesimalOp ε (fun y ↦ n y t) x -
        (mTilde x t + κ * popSize n t) * n x t) / ε ^ 2))
      (Set.Ici 0) t := by
  have hsol_all := hsol
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨hε, hn_nn, hpop_pos, hn_cont, hn_uncurry, _, ⟨β, hβ, htail⟩, hderiv⟩
  rcases htail T hT with ⟨C, hC, hbound⟩
  rcases hm_poly with ⟨M, hM, N, hm_bd⟩
  rcases exists_pos_popSize_bounds_Icc hsol_all hT with ⟨ρ_min, hρ_min, ρ_max, hρ_max, hρ_bd⟩
  rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hr.norm with ⟨s_r, _, hr_max⟩
  let R_max : ℝ := |r s_r|
  have hR_nn : 0 ≤ R_max := abs_nonneg _
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc 0 T := fun s ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs ↦
    (max_eq_right (by simpa [min_eq_right hs.2] using hs.1)).trans (min_eq_right hs.2)
  let g0 : ℝ → ℝ := fun y ↦ C * Real.exp (-β * |y|)
  have hg0_int : Integrable g0 := by
    simp_rw [g0, neg_mul]
    exact (TauCeti.integrable_exp_neg_mul_abs hβ).const_mul C
  rcases reproductionOp_le_exp_neg_mul_abs hε (by fun_prop)
      (fun y ↦ mul_nonneg hC (Real.exp_nonneg _)) hβ hC (fun _ ↦ le_rfl) with
    ⟨C_rep, hCrep_nn, hrep_g0⟩
  have hrep_bd : ∀ s ∈ Set.Icc 0 T, ∀ x,
      reproductionOp ε (fun y ↦ n y s) x ≤ C_rep * Real.exp (-β * |x|) := fun s hs x ↦
    (reproductionOp_mono_of_nonneg hε (hsol_all.integrable hs.1) hg0_int
      (fun y ↦ hn_nn y s hs.1) (fun y ↦ hbound s hs y) x).trans (hrep_g0 x)
  have hrep_cont : Continuous (fun p : ℝ × ℝ ↦
      reproductionOp ε (fun y ↦ n y (clamp p.2)) p.1) := by
    have hrepr : (fun p : ℝ × ℝ ↦ reproductionOp ε (fun y ↦ n y (clamp p.2)) p.1) =
        fun p ↦ ∫ q : ℝ × ℝ,
          offspringKernel ε (p.1 - (q.1 + q.2) / 2) *
            (n q.1 (clamp p.2) * n q.2 (clamp p.2)) ∂(volume.prod volume) := by
      ext p
      rw [reproductionOp_apply, ← integral_prod _
        (integrable_offspringKernel_prod hε (hsol_all.integrable (hclamp_mem p.2).1) p.1)]
    rw [hrepr]
    refine continuous_of_dominated
      (fun p ↦ (integrable_offspringKernel_prod hε
        (hsol_all.integrable (hclamp_mem p.2).1) p.1).aestronglyMeasurable)
      (fun p ↦ Filter.Eventually.of_forall fun q ↦ ?_)
      ((hg0_int.mul_prod hg0_int).const_mul (ε * Real.sqrt Real.pi)⁻¹)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · have hs := hclamp_mem p.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (offspringKernel_nonneg hε _),
        abs_mul, abs_of_nonneg (hn_nn q.1 _ hs.1), abs_of_nonneg (hn_nn q.2 _ hs.1)]
      exact mul_le_mul (offspringKernel_le_inv_mul_sqrt_pi hε _)
        (mul_le_mul (hbound _ hs q.1) (hbound _ hs q.2) (hn_nn q.2 _ hs.1)
          (mul_nonneg hC (Real.exp_nonneg _)))
        (mul_nonneg (hn_nn q.1 _ hs.1) (hn_nn q.2 _ hs.1)) (by positivity)
    · have hn1 : Continuous (fun p : ℝ × ℝ ↦ n q.1 (clamp p.2)) :=
        hn_uncurry.comp_continuous (continuous_const.prodMk (hclamp_cont.comp continuous_snd))
          fun p ↦ ⟨trivial, (hclamp_mem p.2).1⟩
      have hn2 : Continuous (fun p : ℝ × ℝ ↦ n q.2 (clamp p.2)) :=
        hn_uncurry.comp_continuous (continuous_const.prodMk (hclamp_cont.comp continuous_snd))
          fun p ↦ ⟨trivial, (hclamp_mem p.2).1⟩
      exact (((continuous_offspringKernel ε).comp (continuous_fst.sub continuous_const)).mul
        (hn1.mul hn2))
  let rhs : ℝ → ℝ → ℝ := fun x s ↦
    (r s * infinitesimalOp ε (fun y ↦ n y s) x - (mTilde x s + κ * popSize n s) * n x s) / ε ^ 2
  let g : ℝ → ℝ → ℝ := fun x s ↦ ψ x * rhs x (clamp s)
  have hg_cont : Continuous (Function.uncurry g) := by
    have hr_c : Continuous (fun p : ℝ × ℝ ↦ r (clamp p.2)) :=
      hr.comp_continuous (hclamp_cont.comp continuous_snd) fun p ↦ hclamp_mem p.2
    have hpop_c : Continuous (fun p : ℝ × ℝ ↦ popSize n (clamp p.2)) :=
      (continuousOn_popSize hsol_all).comp_continuous (hclamp_cont.comp continuous_snd)
        fun p ↦ (hclamp_mem p.2).1
    have hinv_c : Continuous (fun p : ℝ × ℝ ↦ (popSize n (clamp p.2))⁻¹) :=
      hpop_c.inv₀ fun p ↦ (hpop_pos _ (hclamp_mem p.2).1).ne'
    have hm_c : Continuous (fun p : ℝ × ℝ ↦ mTilde p.1 (clamp p.2)) :=
      hm_cont.comp_continuous (continuous_fst.prodMk (hclamp_cont.comp continuous_snd))
        fun p ↦ ⟨trivial, hclamp_mem p.2⟩
    have hn_c : Continuous (fun p : ℝ × ℝ ↦ n p.1 (clamp p.2)) :=
      hn_uncurry.comp_continuous (continuous_fst.prodMk (hclamp_cont.comp continuous_snd))
        fun p ↦ ⟨trivial, (hclamp_mem p.2).1⟩
    have heq : Function.uncurry g = fun p : ℝ × ℝ ↦
        ψ p.1 * ((r (clamp p.2) * ((popSize n (clamp p.2))⁻¹ *
          reproductionOp ε (fun y ↦ n y (clamp p.2)) p.1) -
          (mTilde p.1 (clamp p.2) + κ * popSize n (clamp p.2)) * n p.1 (clamp p.2)) / ε ^ 2) := by
      ext p
      dsimp only [Function.uncurry, g, rhs]
      simp only [infinitesimalOp_apply, popSize_apply]
    rw [heq]
    exact (hψ_cont.comp continuous_fst).mul
      (((hr_c.mul (hinv_c.mul hrep_cont)).sub
        ((hm_c.add (continuous_const.mul hpop_c)).mul hn_c)).div_const (ε ^ 2))
  let K_dom : ℝ := (R_max * ρ_min⁻¹ * C_rep + (M + |κ| * ρ_max) * C) / ε ^ 2
  have hK_nn : 0 ≤ K_dom := by positivity
  let dom : ℝ → ℝ := fun x ↦
    C_ψ * K_dom * ((1 + |x| ^ d) * (1 + |x| ^ N) * Real.exp (-β * |x|))
  have hdom_int : Integrable dom := (integrable_poly2_mul_exp hβ d N).const_mul (C_ψ * K_dom)
  have hg_le : ∀ x s, ‖g x s‖ ≤ dom x := by
    intro x s
    have hs := hclamp_mem s
    have hρs := hρ_bd (clamp s) hs
    have hrs : |r (clamp s)| ≤ R_max := hr_max hs
    have h1N : (1 : ℝ) ≤ 1 + |x| ^ N := by linarith [pow_nonneg (abs_nonneg x) N]
    have hinf_le : |r (clamp s) * infinitesimalOp ε (fun y ↦ n y (clamp s)) x| ≤
        R_max * ρ_min⁻¹ * C_rep * (1 + |x| ^ N) * Real.exp (-β * |x|) := by
      rw [infinitesimalOp_apply, ← popSize_apply, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (hpop_pos _ hs.1)),
        abs_of_nonneg (reproductionOp_nonneg hε (fun y ↦ hn_nn y _ hs.1) x)]
      have hinv_le : (popSize n (clamp s))⁻¹ ≤ ρ_min⁻¹ := inv_anti₀ hρ_min hρs.1
      have hmul_nn : 0 ≤ (popSize n (clamp s))⁻¹ * reproductionOp ε (fun y ↦ n y (clamp s)) x :=
        mul_nonneg (inv_nonneg.mpr (hpop_pos _ hs.1).le)
          (reproductionOp_nonneg hε (fun y ↦ hn_nn y _ hs.1) x)
      calc |r (clamp s)| * ((popSize n (clamp s))⁻¹ *
              reproductionOp ε (fun y ↦ n y (clamp s)) x) ≤
            R_max * (ρ_min⁻¹ * (C_rep * Real.exp (-β * |x|))) :=
          mul_le_mul hrs
            (mul_le_mul hinv_le (hrep_bd (clamp s) hs x)
              (reproductionOp_nonneg hε (fun y ↦ hn_nn y _ hs.1) x) (by positivity))
            hmul_nn hR_nn
        _ = R_max * ρ_min⁻¹ * C_rep * 1 * Real.exp (-β * |x|) := by ring
        _ ≤ R_max * ρ_min⁻¹ * C_rep * (1 + |x| ^ N) * Real.exp (-β * |x|) := by gcongr
    have hmort_le : |(mTilde x (clamp s) + κ * popSize n (clamp s)) * n x (clamp s)| ≤
        (M + |κ| * ρ_max) * C * (1 + |x| ^ N) * Real.exp (-β * |x|) := by
      rw [abs_mul, abs_of_nonneg (hn_nn x _ hs.1)]
      have hm1 : |mTilde x (clamp s) + κ * popSize n (clamp s)| ≤
          (M + |κ| * ρ_max) * (1 + |x| ^ N) := by
        calc |mTilde x (clamp s) + κ * popSize n (clamp s)| ≤
              |mTilde x (clamp s)| + |κ| * |popSize n (clamp s)| :=
                (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ M * (1 + |x| ^ N) + |κ| * ρ_max * 1 := by
                rw [abs_of_pos (hpop_pos _ hs.1)]
                linarith [hm_bd (clamp s) hs x, mul_le_mul_of_nonneg_left hρs.2 (abs_nonneg κ)]
          _ ≤ M * (1 + |x| ^ N) + |κ| * ρ_max * (1 + |x| ^ N) := by gcongr
          _ = (M + |κ| * ρ_max) * (1 + |x| ^ N) := by ring
      calc |mTilde x (clamp s) + κ * popSize n (clamp s)| * n x (clamp s) ≤
            ((M + |κ| * ρ_max) * (1 + |x| ^ N)) * (C * Real.exp (-β * |x|)) :=
          mul_le_mul hm1 (hbound _ hs x) (hn_nn x _ hs.1) (by positivity)
        _ = (M + |κ| * ρ_max) * C * (1 + |x| ^ N) * Real.exp (-β * |x|) := by ring
    have hrhs_le : |rhs x (clamp s)| ≤ K_dom * (1 + |x| ^ N) * Real.exp (-β * |x|) := by
      dsimp only [rhs, K_dom]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hε)]
      have htri : |r (clamp s) * infinitesimalOp ε (fun y ↦ n y (clamp s)) x -
          (mTilde x (clamp s) + κ * popSize n (clamp s)) * n x (clamp s)| ≤
          (R_max * ρ_min⁻¹ * C_rep + (M + |κ| * ρ_max) * C) *
            (1 + |x| ^ N) * Real.exp (-β * |x|) := by
        calc _ ≤ |r (clamp s) * infinitesimalOp ε (fun y ↦ n y (clamp s)) x| +
              |(mTilde x (clamp s) + κ * popSize n (clamp s)) * n x (clamp s)| := abs_sub _ _
          _ ≤ _ := by linarith
      calc _ ≤ ((R_max * ρ_min⁻¹ * C_rep + (M + |κ| * ρ_max) * C) *
              (1 + |x| ^ N) * Real.exp (-β * |x|)) / ε ^ 2 :=
            div_le_div_of_nonneg_right htri (sq_nonneg ε)
        _ = ((R_max * ρ_min⁻¹ * C_rep + (M + |κ| * ρ_max) * C) / ε ^ 2) *
              (1 + |x| ^ N) * Real.exp (-β * |x|) := by ring
    rw [Real.norm_eq_abs, abs_mul]
    calc |ψ x| * |rhs x (clamp s)| ≤
          (C_ψ * (1 + |x| ^ d)) * (K_dom * (1 + |x| ^ N) * Real.exp (-β * |x|)) :=
        mul_le_mul (hψ_poly x) hrhs_le (abs_nonneg _) (by positivity)
      _ = dom x := by dsimp [dom]; ring
  let G : ℝ → ℝ := fun s ↦ ∫ x, g x s
  have hG_cont : Continuous G :=
    continuous_of_dominated
      (fun s ↦ (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun s ↦ Filter.Eventually.of_forall fun x ↦ hg_le x s)
      hdom_int
      (Filter.Eventually.of_forall fun x ↦ hg_cont.comp (continuous_const.prodMk continuous_id))
  have hftc_eq : ∀ s ∈ Set.Icc 0 T,
      (∫ x, ψ x * n x s) = (∫ x, ψ x * n x 0) + ∫ τ in (0 : ℝ)..s, G τ := by
    intro s hs
    let μ_s : Measure ℝ := volume.restrict (Set.Ioc 0 s)
    have hconst_s : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ_s :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hg_prod : Integrable (Function.uncurry g) (volume.prod μ_s) :=
      (hdom_int.mul_prod hconst_s).mono' hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [g, Function.uncurry] using hg_le p.1 p.2)
    have hfub :=
      (integral_prod_symm (Function.uncurry g) hg_prod).symm.trans
        (integral_prod (Function.uncurry g) hg_prod)
    dsimp only [Function.uncurry] at hfub
    change (∫ τ, (∫ x, g x τ) ∂μ_s) = ∫ x, (∫ τ, g x τ ∂μ_s) at hfub
    rw [← intervalIntegral.integral_of_le hs.1] at hfub
    have hslice : ∀ x : ℝ, (∫ τ, g x τ ∂μ_s) = ψ x * n x s - ψ x * n x 0 := by
      intro x
      rw [← intervalIntegral.integral_of_le hs.1]
      have hf_cont : ContinuousOn (fun τ ↦ ψ x * n x τ) (Set.uIcc 0 s) := by
        rw [Set.uIcc_of_le hs.1]
        exact continuousOn_const.mul
          (hn_uncurry.comp (continuousOn_const.prodMk continuousOn_id)
            fun τ hτ ↦ ⟨trivial, hτ.1⟩)
      have hf_deriv : ∀ τ ∈ Set.Ioo (min 0 s) (max 0 s),
          HasDerivWithinAt (fun u ↦ ψ x * n x u) (g x τ) (Set.Ioi τ) τ := by
        intro τ hτ
        rw [min_eq_left hs.1, max_eq_right hs.1] at hτ
        have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans hs.2⟩
        have hd := ((hderiv x τ hτ.1.le).const_mul (ψ x)).mono
          (show Set.Ioi τ ⊆ Set.Ici 0 from fun u hu ↦ (hτ.1.trans hu).le)
        exact hd.congr_deriv (by dsimp [g]; rw [hclamp_eq τ hτT])
      have hg_iint : IntervalIntegrable (g x) volume 0 s :=
        (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 s
      exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont hf_deriv hg_iint
    simp_rw [hslice] at hfub
    have hint_s : Integrable (fun x ↦ ψ x * n x s) := by
      refine ((integrable_poly_mul_exp hβ d).const_mul (C_ψ * C)).mono'
        (hψ_cont.mul (hn_cont s hs.1)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn_nn x s hs.1)]
      calc |ψ x| * n x s ≤ (C_ψ * (1 + |x| ^ d)) * (C * Real.exp (-β * |x|)) :=
            mul_le_mul (hψ_poly x) (hbound s hs x) (hn_nn x s hs.1) (by positivity)
        _ = C_ψ * C * ((1 + |x| ^ d) * Real.exp (-β * |x|)) := by ring
    have hint_0 : Integrable (fun x ↦ ψ x * n x 0) := by
      refine ((integrable_poly_mul_exp hβ d).const_mul (C_ψ * C)).mono'
        (hψ_cont.mul (hn_cont 0 le_rfl)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn_nn x 0 le_rfl)]
      calc |ψ x| * n x 0 ≤ (C_ψ * (1 + |x| ^ d)) * (C * Real.exp (-β * |x|)) :=
            mul_le_mul (hψ_poly x) (hbound 0 ⟨le_rfl, hT⟩ x) (hn_nn x 0 le_rfl) (by positivity)
        _ = C_ψ * C * ((1 + |x| ^ d) * Real.exp (-β * |x|)) := by ring
    rw [integral_sub hint_s hint_0] at hfub
    dsimp only [G]
    linarith
  have hG_deriv : HasDerivWithinAt
      (fun s ↦ (∫ x, ψ x * n x 0) + ∫ τ in (0 : ℝ)..s, G τ) (G t) (Set.Ici 0) t :=
    ((hG_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _).hasDerivWithinAt
  have hev : (fun s ↦ ∫ x, ψ x * n x s) =ᶠ[nhdsWithin t (Set.Ici 0)]
      fun s ↦ (∫ x, ψ x * n x 0) + ∫ τ in (0 : ℝ)..s, G τ := by
    refine Filter.eventually_of_mem ?_ fun s hs ↦ hftc_eq s hs
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio T, isOpen_Iio, ht.2, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
  refine (hG_deriv.congr_of_eventuallyEq hev (hftc_eq t ht_Icc)).congr_deriv ?_
  dsimp only [G, g, rhs]
  simp_rw [hclamp_eq t ht_Icc]

private lemma integrable_mul_poly_traitDist
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {C_φ : ℝ} {d : ℕ} (hφ_poly : ∀ x, |φ x| ≤ C_φ * (1 + |x| ^ d))
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ φ x * traitDist n x t) := by
  rcases isSingleSpeciesSolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, hn_cont, _, _, _, _⟩
  have hρ : 0 < popSize n t := hpop_pos t ht
  have hq0 : Integrable (fun x ↦ traitDist n x t) := by
    simp_rw [traitDist_apply]
    exact (hsol.integrable ht).div_const _
  have hqd : Integrable (fun x ↦ |x| ^ d * traitDist n x t) := by
    simp_rw [traitDist_apply, ← mul_div_assoc]
    exact (hsol.integrable_pow_abs_mul d ht).div_const _
  refine ((hq0.add hqd).const_mul C_φ).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hq_meas : AEStronglyMeasurable (fun x ↦ traitDist n x t) volume := by
      simp_rw [traitDist_apply]
      exact ((hn_cont t ht).div_const _).aestronglyMeasurable
    exact hφ_cont.aestronglyMeasurable.mul hq_meas
  · have hq_nn : 0 ≤ traitDist n x t := by
      rw [traitDist_apply]
      exact div_nonneg (hn_nn x t ht) hρ.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq_nn]
    calc |φ x| * traitDist n x t ≤ (C_φ * (1 + |x| ^ d)) * traitDist n x t :=
          mul_le_mul_of_nonneg_right (hφ_poly x) hq_nn
      _ = C_φ * (traitDist n x t + |x| ^ d * traitDist n x t) := by ring

private lemma integrable_mul_mTilde_poly_traitDist
    {ε κ T : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Icc 0 T))
    {M : ℝ} {N : ℕ} (hM : 0 ≤ M)
    (hm_bd : ∀ s ∈ Set.Icc 0 T, ∀ x, |mTilde x s| ≤ M * (1 + |x| ^ N))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {C_φ : ℝ} {d : ℕ} (hCφ : 0 ≤ C_φ) (hφ_poly : ∀ x, |φ x| ≤ C_φ * (1 + |x| ^ d))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Integrable (fun x ↦ mTilde x t * φ x * traitDist n x t) := by
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨_, hn_nn, hpop_pos, hn_cont, _, _, ⟨β, hβ, htail⟩, _⟩
  rcases htail T (ht.1.trans ht.2) with ⟨C, hC, hbound⟩
  have hρ : 0 < popSize n t := hpop_pos t ht.1
  let dom : ℝ → ℝ := fun x ↦
    (M * C_φ * (C / popSize n t)) * ((1 + |x| ^ d) * (1 + |x| ^ N) * Real.exp (-β * |x|))
  have hm_c : Continuous (fun x ↦ mTilde x t) :=
    hm_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x ↦ ⟨trivial, ht⟩
  have hq_meas : AEStronglyMeasurable (fun x ↦ traitDist n x t) volume := by
    simp_rw [traitDist_apply]
    exact ((hn_cont t ht.1).div_const _).aestronglyMeasurable
  refine ((integrable_poly2_mul_exp hβ d N).const_mul (M * C_φ * (C / popSize n t))).mono'
    ((hm_c.mul hφ_cont).aestronglyMeasurable.mul hq_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hq_nn : 0 ≤ traitDist n x t := by
    rw [traitDist_apply]
    exact div_nonneg (hn_nn x t ht.1) hρ.le
  have hq_le : traitDist n x t ≤ (C / popSize n t) * Real.exp (-β * |x|) := by
    rw [traitDist_apply, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hbound t ht x) hρ.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq_nn]
  calc |mTilde x t| * |φ x| * traitDist n x t ≤
        (M * (1 + |x| ^ N)) * (C_φ * (1 + |x| ^ d)) *
          ((C / popSize n t) * Real.exp (-β * |x|)) :=
      mul_le_mul (mul_le_mul (hm_bd t ht x) (hφ_poly x) (abs_nonneg _) (by positivity))
        hq_le hq_nn (by positivity)
    _ = dom x := by dsimp [dom]; ring

private lemma integrable_mul_reproductionOp_traitDist
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {C_φ : ℝ} {d : ℕ} (hφ_poly : ∀ x, |φ x| ≤ C_φ * (1 + |x| ^ d))
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ φ x * reproductionOp ε (fun y ↦ traitDist n y t) x) := by
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨hε, hn_nn, hpop_pos, _, _, _, ⟨β, hβ, htail⟩, _⟩
  rcases htail t ht with ⟨C, hC, hbd⟩
  have hρ : 0 < popSize n t := hpop_pos t ht
  have hq_int : Integrable (fun y ↦ traitDist n y t) := by
    simp_rw [traitDist_apply]
    exact (hsol.integrable ht).div_const _
  have hq_nn : ∀ y, 0 ≤ traitDist n y t := fun y ↦ by
    rw [traitDist_apply]
    exact div_nonneg (hn_nn y t ht) hρ.le
  have hrep0 := integrable_abs_pow_mul_reproductionOp_of_exp_decay hε
    hq_int.aestronglyMeasurable hq_nn hβ (div_nonneg hC hρ.le)
    (fun y ↦ by
      rw [traitDist_apply, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hbd t ⟨ht, le_rfl⟩ y) hρ.le) 0
  have hrepd := integrable_abs_pow_mul_reproductionOp_of_exp_decay hε
    hq_int.aestronglyMeasurable hq_nn hβ (div_nonneg hC hρ.le)
    (fun y ↦ by
      rw [traitDist_apply, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hbd t ⟨ht, le_rfl⟩ y) hρ.le) d
  refine ((hrep0.add hrepd).const_mul C_φ).mono'
    (hφ_cont.mul (continuous_reproductionOp hε hq_int)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hrep_nn := reproductionOp_nonneg hε hq_nn x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrep_nn]
  calc |φ x| * reproductionOp ε (fun y ↦ traitDist n y t) x ≤
        (C_φ * (1 + |x| ^ d)) * reproductionOp ε (fun y ↦ traitDist n y t) x :=
      mul_le_mul_of_nonneg_right (hφ_poly x) hrep_nn
    _ = C_φ * (|x| ^ 0 * reproductionOp ε (fun y ↦ traitDist n y t) x +
          |x| ^ d * reproductionOp ε (fun y ↦ traitDist n y t) x) := by rw [pow_zero]; ring

/-- Population size ODE along `IsSingleSpeciesSolution`. -/
theorem hasDerivWithinAt_popSize
    {ε κ T : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (hT : 0 ≤ T)
    (hr : ContinuousOn r (Set.Icc 0 T))
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Icc 0 T))
    (hm_poly : ∃ M ≥ 0, ∃ N : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |mTilde x s| ≤ M * (1 + |x| ^ N))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (popSize n)
      (((r t - (∫ y, mTilde y t * traitDist n y t) - κ * popSize n t) * popSize n t) / ε ^ 2)
      (Set.Ici 0) t := by
  have hsol_all := hsol
  rcases isSingleSpeciesSolution_iff.mp hsol with ⟨hε, _, hpop_pos, _, _, _, _, _⟩
  rcases hm_poly with ⟨M, hM, N, hm_bd⟩
  have hd := hasDerivWithinAt_integral_mul_solution hsol_all hT hr hm_cont ⟨M, hM, N, hm_bd⟩
    (ψ := fun _ ↦ 1) continuous_const (C_ψ := 1) (d := 0) zero_le_one (fun x ↦ by simp) ht
  have hpop_eq : (fun s ↦ ∫ x, (1 : ℝ) * n x s) = popSize n := by ext s; simp [popSize_apply]
  rw [hpop_eq] at hd
  refine hd.congr_deriv ?_
  have hρ_pos : 0 < popSize n t := hpop_pos t ht.1
  have hρ_int_ne : ∫ z, n z t ≠ 0 := by simpa [← popSize_apply] using hρ_pos.ne'
  have hn_int : Integrable (fun x ↦ n x t) := hsol_all.integrable ht.1
  have hq_int : Integrable (fun x ↦ traitDist n x t) := by
    simp_rw [traitDist_apply]
    exact hn_int.div_const _
  have hq1 : ∫ x, traitDist n x t = 1 := hsol_all.integral_traitDist_eq_one ht.1
  have hm1_int := integrable_mul_mTilde_poly_traitDist hsol_all hm_cont hM hm_bd
    (φ := fun _ ↦ 1) continuous_const (C_φ := 1) (d := 0) zero_le_one (fun _ ↦ by simp)
    ⟨ht.1, ht.2.le⟩
  have hm_int : Integrable (fun x ↦ mTilde x t * n x t) := by
    refine (hm1_int.mul_const (popSize n t)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [traitDist_apply]
    field_simp [hρ_pos.ne']
  have hrep1_int := integrable_mul_reproductionOp_traitDist hsol_all (φ := fun _ ↦ 1)
    continuous_const (C_φ := 1) (d := 0) (fun _ ↦ by simp) ht.1
  have hinf_int : Integrable (fun x ↦ r t * infinitesimalOp ε (fun y ↦ n y t) x) := by
    refine (hrep1_int.const_mul (r t * popSize n t)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [infinitesimalOp_eq_mul_reproductionOp_div hρ_int_ne, ← popSize_apply]
    simp_rw [traitDist_apply]; ring
  have hsub_eq :
      (fun x ↦ (r t * infinitesimalOp ε (fun y ↦ n y t) x -
          (mTilde x t + κ * popSize n t) * n x t) / ε ^ 2) =
        fun x ↦ (r t * infinitesimalOp ε (fun y ↦ n y t) x -
          (mTilde x t * n x t + (κ * popSize n t) * n x t)) / ε ^ 2 := by
    ext x; ring
  have hm_add : Integrable (fun x ↦ mTilde x t * n x t + (κ * popSize n t) * n x t) :=
    hm_int.add (hn_int.const_mul _)
  simp_rw [one_mul]
  rw [hsub_eq, integral_div, integral_sub hinf_int hm_add]
  have h1 : (∫ x, r t * infinitesimalOp ε (fun y ↦ n y t) x) = r t * popSize n t := by
    have heq : (fun x ↦ r t * infinitesimalOp ε (fun y ↦ n y t) x) =
        fun x ↦ (r t * popSize n t) * reproductionOp ε (fun y ↦ traitDist n y t) x := by
      ext x
      rw [infinitesimalOp_eq_mul_reproductionOp_div hρ_int_ne, ← popSize_apply]
      simp_rw [traitDist_apply]; ring
    rw [heq, integral_const_mul, integral_reproductionOp_eq_one hε hq_int hq1, mul_one]
  have h2 : (∫ x, mTilde x t * n x t + (κ * popSize n t) * n x t) =
      (∫ y, mTilde y t * traitDist n y t) * popSize n t + κ * popSize n t * popSize n t := by
    rw [integral_add hm_int (hn_int.const_mul _), integral_const_mul, ← popSize_apply]
    congr 1
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [traitDist_apply]
    field_simp [hρ_pos.ne']
  rw [h1, h2]
  ring

/-- Normalized observable ODE for `traitAverage φ (traitDist n)` along
`IsSingleSpeciesSolution`. -/
theorem hasDerivWithinAt_traitAverage
    {ε κ T : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (hT : 0 ≤ T)
    (hr : ContinuousOn r (Set.Icc 0 T))
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Icc 0 T))
    (hm_poly : ∃ M ≥ 0, ∃ N : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |mTilde x s| ≤ M * (1 + |x| ^ N))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {C_φ : ℝ} {d : ℕ} (hCφ : 0 ≤ C_φ) (hφ_poly : ∀ x, |φ x| ≤ C_φ * (1 + |x| ^ d))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (traitAverage φ (traitDist n))
      ((r t * ((∫ x, φ x * reproductionOp ε (fun y ↦ traitDist n y t) x) -
          traitAverage φ (traitDist n) t) -
        ((∫ x, mTilde x t * φ x * traitDist n x t) -
          (∫ y, mTilde y t * traitDist n y t) * traitAverage φ (traitDist n) t)) / ε ^ 2)
      (Set.Ici 0) t := by
  have hsol_all := hsol
  rcases isSingleSpeciesSolution_iff.mp hsol with ⟨hε, _, hpop_pos, _, _, _, _, _⟩
  rcases hm_poly with ⟨M, hM, N, hm_bd⟩
  have hA := hasDerivWithinAt_integral_mul_solution hsol_all hT hr hm_cont ⟨M, hM, N, hm_bd⟩
    hφ_cont hCφ hφ_poly ht
  have hρ := hasDerivWithinAt_popSize hsol_all hT hr hm_cont ⟨M, hM, N, hm_bd⟩ ht
  have hρ_pos : 0 < popSize n t := hpop_pos t ht.1
  have hρ_int_ne : ∫ z, n z t ≠ 0 := by simpa [← popSize_apply] using hρ_pos.ne'
  have hquot := hA.div hρ hρ_pos.ne'
  have hfn_eq : ((fun s ↦ ∫ x, φ x * n x s) / popSize n) = traitAverage φ (traitDist n) := by
    ext s
    dsimp only [Pi.div_apply]
    rw [traitAverage_apply, ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [traitDist_apply]; ring)
  rw [hfn_eq] at hquot
  refine hquot.congr_deriv ?_
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
  have hφ_rep_int := integrable_mul_reproductionOp_traitDist hsol_all hφ_cont hφ_poly ht.1
  have hmφ_int := integrable_mul_mTilde_poly_traitDist hsol_all hm_cont hM hm_bd
    hφ_cont hCφ hφ_poly ht_Icc
  have hφq_int := integrable_mul_poly_traitDist hsol_all hφ_cont hφ_poly ht.1
  have hAt : (∫ x, φ x * n x t) = popSize n t * traitAverage φ (traitDist n) t := by
    rw [traitAverage_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [traitDist_apply]
    field_simp [hρ_pos.ne']
  have hA' :
      (∫ x, φ x * ((r t * infinitesimalOp ε (fun y ↦ n y t) x -
          (mTilde x t + κ * popSize n t) * n x t) / ε ^ 2)) =
        (popSize n t / ε ^ 2) *
          (r t * (∫ x, φ x * reproductionOp ε (fun y ↦ traitDist n y t) x) -
            (∫ x, mTilde x t * φ x * traitDist n x t) -
            κ * popSize n t * traitAverage φ (traitDist n) t) := by
    have hrew :
        (fun x ↦ φ x * ((r t * infinitesimalOp ε (fun y ↦ n y t) x -
            (mTilde x t + κ * popSize n t) * n x t) / ε ^ 2)) =
          fun x ↦ (popSize n t / ε ^ 2) *
            (r t * (φ x * reproductionOp ε (fun y ↦ traitDist n y t) x) -
              (mTilde x t * φ x * traitDist n x t +
                (κ * popSize n t) * (φ x * traitDist n x t))) := by
      ext x
      rw [infinitesimalOp_eq_mul_reproductionOp_div hρ_int_ne, ← popSize_apply]
      simp_rw [traitDist_apply]
      field_simp [hρ_pos.ne', hε.ne']
    have hφq_comm : (∫ x, φ x * traitDist n x t) = traitAverage φ (traitDist n) t := by
      rw [traitAverage_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have hmφ_add : Integrable (fun x ↦ mTilde x t * φ x * traitDist n x t +
        (κ * popSize n t) * (φ x * traitDist n x t)) :=
      hmφ_int.add (hφq_int.const_mul _)
    rw [hrew, integral_const_mul,
      integral_sub (hφ_rep_int.const_mul (r t)) hmφ_add,
      integral_const_mul, integral_add hmφ_int (hφq_int.const_mul _),
      integral_const_mul, hφq_comm]
    ring
  rw [hAt, hA']
  field_simp [hρ_pos.ne', hε.ne']
  ring

/-- First moment (mean trait) ODE along `IsSingleSpeciesSolution`; the sexual reproduction term
vanishes identically by mean preservation `integral_mul_reproductionOp`. -/
theorem hasDerivWithinAt_meanTrait
    {ε κ T : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (hT : 0 ≤ T)
    (hr : ContinuousOn r (Set.Icc 0 T))
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Icc 0 T))
    (hm_poly : ∃ M ≥ 0, ∃ N : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |mTilde x s| ≤ M * (1 + |x| ^ N))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (meanTrait (traitDist n))
      (-((∫ x, x * mTilde x t * traitDist n x t) -
          (∫ y, mTilde y t * traitDist n y t) * meanTrait (traitDist n) t) / ε ^ 2)
      (Set.Ici 0) t := by
  have hsol_all := hsol
  rcases isSingleSpeciesSolution_iff.mp hsol with ⟨hε, _, _, _, _, _, _, _⟩
  have hd := hasDerivWithinAt_traitAverage hsol_all hT hr hm_cont hm_poly
    (φ := fun x ↦ x) continuous_id (C_φ := 1) (d := 1) zero_le_one (fun x ↦ by simp [pow_one]) ht
  have hfn_eq : traitAverage (fun x ↦ x) (traitDist n) = meanTrait (traitDist n) := by
    ext s; rw [traitAverage_apply, meanTrait_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ x)
  rw [hfn_eq] at hd
  refine hd.congr_deriv ?_
  have hq_int : Integrable (fun x ↦ traitDist n x t) := by
    simp_rw [traitDist_apply]
    exact (hsol_all.integrable ht.1).div_const _
  have hq1 : ∫ x, traitDist n x t = 1 := hsol_all.integral_traitDist_eq_one ht.1
  have hq_abs1 : Integrable (fun x ↦ |x| ^ 1 * traitDist n x t) := by
    simp_rw [traitDist_apply, ← mul_div_assoc]
    exact (hsol_all.integrable_pow_abs_mul 1 ht.1).div_const _
  rw [integral_mul_reproductionOp hε hq_int hq1 hq_abs1, ← meanTrait_apply, sub_self, mul_zero,
    zero_sub]
  have hcomm : (∫ x, mTilde x t * x * traitDist n x t) = ∫ x, x * mTilde x t * traitDist n x t :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hcomm]

/-- Central moment ODE of any order `m ≥ 1` along `IsSingleSpeciesSolution`, derived by binomial
differentiation of `centralMoment_eq_sum_traitAverage` without spatial derivatives. -/
theorem hasDerivWithinAt_centralMoment
    {ε κ T : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (hT : 0 ≤ T)
    (hr : ContinuousOn r (Set.Icc 0 T))
    (hm_cont : ContinuousOn (Function.uncurry mTilde) (Set.univ ×ˢ Set.Icc 0 T))
    (hm_poly : ∃ M ≥ 0, ∃ N : ℕ, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |mTilde x s| ≤ M * (1 + |x| ^ N))
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    let q := traitDist n
    let M₁ := meanTrait q t
    let M₁' := -((∫ x, x * mTilde x t * q x t) - (∫ y, mTilde y t * q y t) * M₁) / ε ^ 2
    HasDerivWithinAt (centralMoment q m)
      ((r t * ((∫ x, (x - M₁) ^ m * reproductionOp ε (fun y ↦ q y t) x) -
            centralMoment q m t) -
          ((∫ x, mTilde x t * (x - M₁) ^ m * q x t) -
            (∫ y, mTilde y t * q y t) * centralMoment q m t)) / ε ^ 2 -
        (m : ℝ) * M₁' * centralMoment q (m - 1) t)
      (Set.Ici 0) t := by
  intro q M₁ M₁'
  rcases hm_poly with ⟨M, hM, N, hm_bd⟩
  have hM₁_deriv : HasDerivWithinAt (meanTrait q) M₁' (Set.Ici 0) t :=
    hasDerivWithinAt_meanTrait hsol hT hr hm_cont ⟨M, hM, N, hm_bd⟩ ht
  let A : ℕ → ℝ → ℝ := fun j ↦ traitAverage (fun x ↦ x ^ j) q
  let A' : ℕ → ℝ := fun j ↦
    (r t * ((∫ x, x ^ j * reproductionOp ε (fun y ↦ q y t) x) - A j t) -
      ((∫ x, mTilde x t * x ^ j * q x t) - (∫ y, mTilde y t * q y t) * A j t)) / ε ^ 2
  have hA_deriv : ∀ j : ℕ, HasDerivWithinAt (A j) (A' j) (Set.Ici 0) t := fun j ↦
    hasDerivWithinAt_traitAverage hsol hT hr hm_cont ⟨M, hM, N, hm_bd⟩
      (continuous_pow j) (C_φ := 1) (d := j) zero_le_one (fun x ↦ by simp [abs_pow]) ht
  let c : ℕ → ℝ → ℝ := fun j s ↦ (m.choose j : ℝ) * (-meanTrait q s) ^ (m - j)
  let c' : ℕ → ℝ := fun j ↦
    (m.choose j : ℝ) * (((m - j : ℕ) : ℝ) * (-M₁) ^ (m - j - 1) * (-M₁'))
  have hc_deriv : ∀ j : ℕ, HasDerivWithinAt (c j) (c' j) (Set.Ici 0) t := fun j ↦
    (hasDerivWithinAt_neg_pow hM₁_deriv (m - j)).const_mul (m.choose j : ℝ)
  have hsum_deriv : HasDerivWithinAt
      (fun s ↦ ∑ j ∈ Finset.range (m + 1), c j s * A j s)
      (∑ j ∈ Finset.range (m + 1), (c' j * A j t + c j t * A' j)) (Set.Ici 0) t :=
    hasDerivWithinAt_finset_sum _ fun j _ ↦ (hc_deriv j).mul (hA_deriv j)
  have heq_on : ∀ s ∈ Set.Ici (0 : ℝ),
      centralMoment q m s = ∑ j ∈ Finset.range (m + 1), c j s * A j s := by
    intro s hs
    have hs0 : 0 ≤ s := hs
    have hq_s : Integrable (fun x ↦ q x s) := by
      simp_rw [q, traitDist_apply]
      exact (hsol.integrable hs0).div_const _
    have hqm_s : Integrable (fun x ↦ |x| ^ m * q x s) := by
      simp_rw [q, traitDist_apply, ← mul_div_assoc]
      exact (hsol.integrable_pow_abs_mul m hs0).div_const _
    exact centralMoment_eq_sum_traitAverage m hq_s hqm_s
  have hd := hsum_deriv.congr (fun s hs ↦ heq_on s hs) (heq_on t ht.1)
  refine hd.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hq_int : Integrable (fun x ↦ q x t) := by
    simp_rw [q, traitDist_apply]
    exact (hsol.integrable ht.1).div_const _
  have hqm_int : Integrable (fun x ↦ |x| ^ m * q x t) := by
    simp_rw [q, traitDist_apply, ← mul_div_assoc]
    exact (hsol.integrable_pow_abs_mul m ht.1).div_const _
  have hqm1_int : Integrable (fun x ↦ |x| ^ (m - 1) * q x t) :=
    integrable_abs_pow_mul_of_le hq_int hqm_int (by omega)
  have hS2 : (∑ j ∈ Finset.range (m + 1), c' j * A j t) =
      -(m : ℝ) * M₁' * centralMoment q (m - 1) t := by
    rw [Finset.sum_range_succ]
    have htop0 : c' m * A m t = 0 := by simp [c']
    rw [htop0, add_zero, centralMoment_eq_sum_traitAverage (m - 1) hq_int hqm1_int,
      show m - 1 + 1 = m by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hchoose : ((m - j : ℕ) : ℝ) * (m.choose j : ℝ) =
        (m : ℝ) * ((m - 1).choose j : ℝ) := by
      exact_mod_cast choose_mul_sub_eq m j hjm
    dsimp only [c', A, M₁]
    rw [show m - j - 1 = m - 1 - j by omega]
    calc (m.choose j : ℝ) * (((m - j : ℕ) : ℝ) * (-meanTrait q t) ^ (m - 1 - j) * -M₁') *
            traitAverage (fun x ↦ x ^ j) q t =
          (((m - j : ℕ) : ℝ) * (m.choose j : ℝ)) *
            ((-meanTrait q t) ^ (m - 1 - j) * -M₁' * traitAverage (fun x ↦ x ^ j) q t) := by ring
      _ = ((m : ℝ) * ((m - 1).choose j : ℝ)) *
            ((-meanTrait q t) ^ (m - 1 - j) * -M₁' * traitAverage (fun x ↦ x ^ j) q t) := by
            rw [hchoose]
      _ = -(m : ℝ) * M₁' * (((m - 1).choose j : ℝ) * (-meanTrait q t) ^ (m - 1 - j) *
            traitAverage (fun x ↦ x ^ j) q t) := by ring
  have hS1 : (∑ j ∈ Finset.range (m + 1), c j t * A' j) =
      (r t * ((∫ x, (x - M₁) ^ m * reproductionOp ε (fun y ↦ q y t) x) -
            centralMoment q m t) -
          ((∫ x, mTilde x t * (x - M₁) ^ m * q x t) -
            (∫ y, mTilde y t * q y t) * centralMoment q m t)) / ε ^ 2 := by
    have hbin : ∀ x : ℝ, (x - M₁) ^ m =
        ∑ j ∈ Finset.range (m + 1), c j t * x ^ j := by
      intro x
      rw [sub_eq_add_neg, add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [c, M₁]; ring
    have hsum_rep : (∑ j ∈ Finset.range (m + 1),
        c j t * ∫ x, x ^ j * reproductionOp ε (fun y ↦ q y t) x) =
        ∫ x, (x - M₁) ^ m * reproductionOp ε (fun y ↦ q y t) x := by
      simp_rw [hbin, Finset.sum_mul]
      rw [integral_finset_sum_real _ fun j _ ↦ by
        have hint := integrable_mul_reproductionOp_traitDist hsol
          (continuous_pow j) (C_φ := 1) (d := j) (fun x ↦ by simp [abs_pow]) ht.1
        exact (hint.const_mul (c j t)).congr (Filter.Eventually.of_forall fun x ↦ by ring)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    have hsum_m : (∑ j ∈ Finset.range (m + 1),
        c j t * ∫ x, mTilde x t * x ^ j * q x t) =
        ∫ x, mTilde x t * (x - M₁) ^ m * q x t := by
      simp_rw [hbin, Finset.mul_sum, Finset.sum_mul]
      rw [integral_finset_sum_real _ fun j _ ↦ by
        have hint := integrable_mul_mTilde_poly_traitDist hsol hm_cont hM hm_bd
          (continuous_pow j) (C_φ := 1) (d := j) zero_le_one (fun x ↦ by simp [abs_pow])
          ⟨ht.1, ht.2.le⟩
        exact (hint.const_mul (c j t)).congr (Filter.Eventually.of_forall fun x ↦ by ring)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    have hsum_A : (∑ j ∈ Finset.range (m + 1), c j t * A j t) = centralMoment q m t :=
      (heq_on t ht.1).symm
    have hlin : (∑ j ∈ Finset.range (m + 1), c j t * A' j) =
        (r t * ((∑ j ∈ Finset.range (m + 1),
              c j t * ∫ x, x ^ j * reproductionOp ε (fun y ↦ q y t) x) -
            (∑ j ∈ Finset.range (m + 1), c j t * A j t)) -
          ((∑ j ∈ Finset.range (m + 1), c j t * ∫ x, mTilde x t * x ^ j * q x t) -
            (∫ y, mTilde y t * q y t) * (∑ j ∈ Finset.range (m + 1), c j t * A j t))) / ε ^ 2 := by
      dsimp only [A']
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      congr 1
      simp_rw [mul_sub, mul_left_comm (c _ t) (r t),
        mul_left_comm (c _ t) (∫ y, mTilde y t * q y t),
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin, hsum_rep, hsum_m, hsum_A]
  rw [hS1, hS2]
  ring

end Papers.arxiv_2501_07379
