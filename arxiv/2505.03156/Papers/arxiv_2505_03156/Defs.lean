module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Mayrink Verdun, Alex Oesterling,
   Himabindu Lakkaraju, Flavio P. Calmon, "Soft Best-of-n Sampling for Model Alignment",
   arXiv:2505.03156 (v1), https://arxiv.org/abs/2505.03156. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Definitions and Canonical API for Soft Best-of-n Sampling

This module introduces the formal definitions and foundational finite-space measure-theoretic API
for Best-of-`n` sampling, Soft Best-of-`n` sampling, exponential tilting, and blockwise additive
rewards over a finite alphabet, built directly on `MeasureTheory.Measure.tilted`,
`MeasureTheory.Measure.pi`, `InformationTheory.klDiv`, and `ProbabilityTheory.probTvDist`.

## Main declarations

* `Papers.arxiv_2505_03156.tiltedDist`: exponentially tilted target distribution
  `P.tilted (fun x ↦ r x / lam)`.
* `Papers.arxiv_2505_03156.softBonWeight`: softmax selection weights over `n` samples.
* `Papers.arxiv_2505_03156.softBonCondMeasure`,
  `Papers.arxiv_2505_03156.softBonKernel`,
  `Papers.arxiv_2505_03156.softBonMeasure`: Soft Best-of-`n` sampling distribution `P_{n, λ}`.
* `Papers.arxiv_2505_03156.bonArgmaxIndex`,
  `Papers.arxiv_2505_03156.bonSample`,
  `Papers.arxiv_2505_03156.bonMeasure`: Best-of-`n` sampling distribution.
* `Papers.arxiv_2505_03156.additiveReward`,
  `Papers.arxiv_2505_03156.blockwiseTiltedDist`,
  `Papers.arxiv_2505_03156.blockwiseSoftBonMeasure`: blockwise additive reward setup and
  factorization `P^{*m}_λ = (P^*_{m λ})^{⊗ m}`.

## Source correspondence

* `arxiv/intro.tex`: equation `\label{eq:Pstar-def}` (`tiltedDist`).
* `arxiv/problem_formulation.tex`:
  `\label{defn:best-of-n}` (`bonMeasure`),
  `\label{defn:n-tilt}` / `\label{eq:n_tilt_def}` (`softBonMeasure`).
* `arxiv/additive_reward.tex`:
  additive reward model and blockwise tilted factorization (`additiveReward`,
  `blockwiseTiltedDist_eq_pi_tiltedDist`), `\label{defn:n-tilt-blockwise}`
  (`blockwiseSoftBonMeasure`).

## Formalization Notes

* In `arxiv/additive_reward.tex` (Definition 3), the statement prints `k ≥ 1` for the sample
  count `n ≥ 1` and
  writes `Y = X_Z` for the selected sequence `Y^m = X^m_Z`.

-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2505_03156

section FiniteSpaceAPI

/-- On a finite space with measurable singletons, the integral of any real function against a
finite measure equals the finite sum over singletons. -/
theorem integral_eq_sum_measureReal {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    ∫ x, f x ∂μ = ∑ x : X, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul]

/-- If `μ {x} = 0` whenever `ν {x} = 0` on a finite space with measurable singletons, then
`μ ≪ ν`. -/
theorem absolutelyContinuous_of_singleton_eq_zero {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X}
    (hsupp : ∀ x : X, ν {x} = 0 → μ {x} = 0) : μ ≪ ν := by
  let _ : Fintype X := Fintype.ofFinite X
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx_mem : x ∈ s := (Set.toFinite s).mem_toFinset.mp hx
  exact hsupp x (measure_mono_null (Set.singleton_subset_iff.mpr hx_mem) hs)

/-- Real-valued finite-sum formula for `klDiv μ ν` between finite measures on a finite space
whenever `ν {x} = 0 → μ {x} = 0`. -/
theorem klDiv_eq_ofReal_sum_log_singleton_of_supp {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsupp : ∀ x : X, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal
      ((∑ x : X, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
        ν.real Set.univ - μ.real Set.univ) := by
  have hac : μ ≪ ν := absolutelyContinuous_of_singleton_eq_zero hsupp
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  have hsum : (∑ x : X, μ.real {x} • llr μ ν x) =
      ∑ x : X, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_eq_mul]
    by_cases hνx : ν {x} = 0
    · have hμx : μ {x} = 0 := hsupp x hνx
      simp [Measure.real, hμx]
    · rw [Measure.llr_eq_log_real_div_real_singleton μ ν x hνx (measure_ne_top ν _)]
  rw [hsum]

/-- For probability measures on a finite space satisfying `ν {x} = 0 → μ {x} = 0`, `klDiv μ ν`
equals `ENNReal.ofReal (∑ x, μ.real {x} * Real.log (μ.real {x} / ν.real {x}))`. -/
theorem klDiv_prob_eq_ofReal_sum_log_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsupp : ∀ x : X, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal (∑ x : X, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) := by
  rw [klDiv_eq_ofReal_sum_log_singleton_of_supp hsupp, probReal_univ, probReal_univ]
  ring_nf

end FiniteSpaceAPI

section TiltedDist

/-- Exponentially tilted optimal distribution `P^*_λ(x) = P(x) exp(r(x) / λ) / E_P[exp(r / λ)]`
from equation `\label{eq:Pstar-def}` of `arXiv:2505.03156v1`. -/
noncomputable def tiltedDist {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ)
    (lam : ℝ) : Measure X :=
  P.tilted (fun x ↦ r x / lam)

/-- Definitional unfolding of `tiltedDist`. -/
theorem tiltedDist_def {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ) (lam : ℝ) :
    tiltedDist P r lam = P.tilted (fun x ↦ r x / lam) := by rfl

/-- On a finite space, `exp (r x / lam)` has strictly positive integral under any probability
measure `P`. -/
theorem integral_exp_div_pos {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (lam : ℝ) : 0 < ∫ y, Real.exp (r y / lam) ∂P :=
  MeasureTheory.integral_exp_pos Integrable.of_finite

/-- `tiltedDist P r lam` is a probability measure whenever `P` is a probability measure. -/
instance isProbabilityMeasure_tiltedDist {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) (lam : ℝ) : IsProbabilityMeasure (tiltedDist P r lam) :=
  MeasureTheory.isProbabilityMeasure_tilted Integrable.of_finite

/-- Singleton mass of `tiltedDist P r lam`. -/
@[simp]
theorem tiltedDist_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) (x : X) :
    tiltedDist P r lam {x} =
      ENNReal.ofReal (P.real {x} * Real.exp (r x / lam) / ∫ y, Real.exp (r y / lam) ∂P) := by
  rw [tiltedDist_def, tilted_apply_eq_ofReal_integral' _ (measurableSet_singleton x),
    MeasureTheory.integral_singleton, smul_eq_mul]
  congr 1
  ring

/-- Real singleton mass of `tiltedDist P r lam`. -/
@[simp]
theorem tiltedDist_real_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) (r : X → ℝ) (lam : ℝ) (x : X) :
    (tiltedDist P r lam).real {x} =
      P.real {x} * Real.exp (r x / lam) / ∫ y, Real.exp (r y / lam) ∂P := by
  rw [Measure.real, tiltedDist_singleton, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- `tiltedDist P r lam` assigns zero mass to a singleton iff `P` assigns zero mass to it. -/
theorem tiltedDist_singleton_eq_zero_iff {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (lam : ℝ) (x : X) : tiltedDist P r lam {x} = 0 ↔ P {x} = 0 := by
  have hZ : 0 < ∫ y, Real.exp (r y / lam) ∂P := integral_exp_div_pos P r lam
  rw [tiltedDist_singleton, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    have hmul : P.real {x} * Real.exp (r x / lam) ≤ 0 := by
      rcases div_nonpos_iff.mp h with ⟨_, hZ_le⟩ | ⟨hnum, _⟩
      · exact absurd hZ (not_lt.mpr hZ_le)
      · exact hnum
    have hP0 : P.real {x} ≤ 0 := nonpos_of_mul_nonpos_left hmul (Real.exp_pos _)
    have hPeq : P.real {x} = 0 := le_antisymm hP0 ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp hPeq).resolve_right (measure_ne_top P _)
  · intro hP0
    simp [Measure.real, hP0]

end TiltedDist

section SoftBestOfN

/-- Softmax selection probability `exp(r(x_i) / λ) / ∑_j exp(r(x_j) / λ)` at index `i` for a
tuple `xs : Fin n → X`. -/
noncomputable def softBonWeight {X : Type*} (r : X → ℝ) (n : ℕ) (lam : ℝ)
    (xs : Fin n → X) (i : Fin n) : ℝ :=
  Real.exp (r (xs i) / lam) / ∑ j : Fin n, Real.exp (r (xs j) / lam)

/-- Definitional unfolding of `softBonWeight`. -/
theorem softBonWeight_def {X : Type*} (r : X → ℝ) (n : ℕ) (lam : ℝ)
    (xs : Fin n → X) (i : Fin n) :
    softBonWeight r n lam xs i =
      Real.exp (r (xs i) / lam) / ∑ j : Fin n, Real.exp (r (xs j) / lam) := by rfl

/-- Nonnegativity of `softBonWeight`. -/
theorem softBonWeight_nonneg {X : Type*} (r : X → ℝ) (n : ℕ) (lam : ℝ)
    (xs : Fin n → X) (i : Fin n) : 0 ≤ softBonWeight r n lam xs i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma sum_exp_div_pos {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ)
    (xs : Fin n → X) : 0 < ∑ j : Fin n, Real.exp (r (xs j) / lam) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Strict positivity of `softBonWeight` when `0 < n`. -/
theorem softBonWeight_pos {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ)
    (xs : Fin n → X) (i : Fin n) : 0 < softBonWeight r n lam xs i :=
  div_pos (Real.exp_pos _) (sum_exp_div_pos r hn lam xs)

/-- The softmax weights `softBonWeight` sum to `1` over `Fin n` when `0 < n`. -/
@[simp]
theorem sum_softBonWeight {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ)
    (xs : Fin n → X) : ∑ i : Fin n, softBonWeight r n lam xs i = 1 := by
  simp_rw [softBonWeight_def, ← Finset.sum_div]
  exact div_self (sum_exp_div_pos r hn lam xs).ne'

/-- Conditional distribution on `X` returned by step 2–3 of Soft Best-of-`n` given the `n`
drawn candidates `xs : Fin n → X`. -/
noncomputable def softBonCondMeasure {X : Type*} [MeasurableSpace X] (r : X → ℝ) (n : ℕ)
    (lam : ℝ) (xs : Fin n → X) : Measure X :=
  ∑ i : Fin n, ENNReal.ofReal (softBonWeight r n lam xs i) • Measure.dirac (xs i)

/-- Definitional unfolding of `softBonCondMeasure`. -/
theorem softBonCondMeasure_def {X : Type*} [MeasurableSpace X] (r : X → ℝ) (n : ℕ) (lam : ℝ)
    (xs : Fin n → X) :
    softBonCondMeasure r n lam xs =
      ∑ i : Fin n, ENNReal.ofReal (softBonWeight r n lam xs i) • Measure.dirac (xs i) := by rfl

/-- Evaluation of `softBonCondMeasure` on any measurable set `s : Set X`. -/
theorem softBonCondMeasure_apply_measurable {X : Type*} [MeasurableSpace X]
    (r : X → ℝ) (n : ℕ) (lam : ℝ) (xs : Fin n → X) {s : Set X} (hs : MeasurableSet s) :
    softBonCondMeasure r n lam xs s =
      ∑ i : Fin n, ENNReal.ofReal (softBonWeight r n lam xs i) * s.indicator 1 (xs i) := by
  rw [softBonCondMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- Evaluation of `softBonCondMeasure` on any set `s : Set X` over a finite space. -/
@[simp]
theorem softBonCondMeasure_apply {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (r : X → ℝ) (n : ℕ) (lam : ℝ) (xs : Fin n → X)
    (s : Set X) :
    softBonCondMeasure r n lam xs s =
      ∑ i : Fin n, ENNReal.ofReal (softBonWeight r n lam xs i) * s.indicator 1 (xs i) :=
  softBonCondMeasure_apply_measurable r n lam xs (Set.toFinite s).measurableSet

/-- When `0 < n`, `softBonCondMeasure r n lam xs` is a probability measure. -/
theorem isProbabilityMeasure_softBonCondMeasure {X : Type*} [MeasurableSpace X]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ)
    (xs : Fin n → X) : IsProbabilityMeasure (softBonCondMeasure r n lam xs) := by
  constructor
  rw [softBonCondMeasure_apply_measurable r n lam xs MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ softBonWeight_nonneg r n lam xs i),
    sum_softBonWeight r hn lam xs, ENNReal.ofReal_one]

/-- Markov kernel from `Fin n → X` to `X` executing steps 2–3 of Soft Best-of-`n` sampling. -/
noncomputable def softBonKernel {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (r : X → ℝ) (n : ℕ) (lam : ℝ) :
    Kernel (Fin n → X) X :=
  Kernel.ofFunOfCountable (softBonCondMeasure r n lam)

/-- `softBonKernel` is a Markov kernel when `0 < n`. -/
theorem isMarkovKernel_softBonKernel {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) :
    IsMarkovKernel (softBonKernel r n lam) where
  isProbabilityMeasure xs := isProbabilityMeasure_softBonCondMeasure r hn lam xs

/-- Evaluation of `softBonKernel`. -/
@[simp]
theorem softBonKernel_apply {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (r : X → ℝ) (n : ℕ) (lam : ℝ) (xs : Fin n → X) :
    softBonKernel r n lam xs = softBonCondMeasure r n lam xs := by rfl

/-- Soft Best-of-`n` sampling distribution `P_{n, λ}` from Definition 2: draw `n` i.i.d.
candidates from `P` via `Measure.pi`, then select an
index via `softBonKernel`. Returns `0` in the degenerate case `n = 0`. -/
noncomputable def softBonMeasure {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) (r : X → ℝ) (n : ℕ) (lam : ℝ) : Measure X :=
  if 0 < n then
    softBonKernel r n lam ∘ₘ Measure.pi (fun _ : Fin n ↦ P)
  else
    0

/-- Unfolding of `softBonMeasure` for `0 < n`. -/
@[simp]
theorem softBonMeasure_of_pos {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (lam : ℝ) :
    softBonMeasure P r n lam = softBonKernel r n lam ∘ₘ Measure.pi (fun _ : Fin n ↦ P) := by
  simp [softBonMeasure, hn]

/-- `softBonMeasure P r n lam` is a probability measure whenever `P` is a probability measure and
`0 < n`. -/
theorem isProbabilityMeasure_softBonMeasure {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) :
    IsProbabilityMeasure (softBonMeasure P r n lam) := by
  have _ : IsMarkovKernel (softBonKernel r n lam) := isMarkovKernel_softBonKernel r hn lam
  rw [softBonMeasure_of_pos P r hn lam]
  infer_instance

/-- Finite-sum formula for `(softBonMeasure P r n lam) s` on any set `s`. -/
theorem softBonMeasure_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) (s : Set X) :
    softBonMeasure P r n lam s =
      ∑ xs : Fin n → X, (∏ k : Fin n, P {xs k}) *
        ∑ i : Fin n, ENNReal.ofReal (softBonWeight r n lam xs i) * s.indicator 1 (xs i) := by
  rw [softBonMeasure_of_pos P r hn lam,
    Measure.bind_apply (Set.toFinite s).measurableSet (Kernel.aemeasurable _), lintegral_fintype]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [softBonKernel_apply, softBonCondMeasure_apply, Measure.pi_singleton, mul_comm]

/-- Real singleton mass of `softBonMeasure P r n lam`. -/
theorem softBonMeasure_real_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) (y : X) :
    (softBonMeasure P r n lam).real {y} =
      ∑ xs : Fin n → X, (∏ k : Fin n, P.real {xs k}) *
        ∑ i : Fin n, ({y} : Set X).indicator (fun _ ↦ softBonWeight r n lam xs i) (xs i) := by
  rw [Measure.real, softBonMeasure_apply P r hn lam {y},
    ENNReal.toReal_sum (fun xs _ ↦ ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ by simp)
      (ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top (by simp) (by
        by_cases hmem : xs i ∈ ({y} : Set X) <;> simp [hmem])))]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_sum (fun i _ ↦
    ENNReal.mul_ne_top (by simp) (by by_cases hmem : xs i ∈ ({y} : Set X) <;> simp [hmem]))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxy : xs i = y
  · subst hxy
    simp [ENNReal.toReal_ofReal (softBonWeight_nonneg r n lam xs i)]
  · simp [hxy]

/-- Strict positivity of `(softBonMeasure P r n lam).real {y}` whenever `P {y} ≠ 0` and
`0 < n`. -/
theorem softBonMeasure_real_singleton_pos_of_pos {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) {y : X} (hy : P {y} ≠ 0) :
    0 < (softBonMeasure P r n lam).real {y} := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [softBonMeasure_real_singleton P r hn lam y]
  have hPpos : 0 < P.real {y} := ENNReal.toReal_pos hy (measure_ne_top P _)
  have hmem : (fun _ : Fin n ↦ y) ∈ (Finset.univ : Finset (Fin n → X)) := Finset.mem_univ _
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun xs : Fin n → X ↦
      (∏ k : Fin n, P.real {xs k}) *
        ∑ i : Fin n, ({y} : Set X).indicator (fun _ ↦ softBonWeight r n lam xs i) (xs i))
    (fun xs _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦
        softBonWeight_nonneg r n lam xs i) (xs i))) hmem)
  refine mul_pos (Finset.prod_pos fun _ _ ↦ hPpos) ?_
  exact Finset.sum_pos (fun i _ ↦ by
    simp [softBonWeight_pos r hn lam (fun _ ↦ y) i]) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Whenever `softBonMeasure P r n lam {y} = 0`, we have `P {y} = 0` and hence
`tiltedDist P r lam {y} = 0`. -/
theorem tiltedDist_singleton_eq_zero_of_softBonMeasure {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) (y : X)
    (hsoft : softBonMeasure P r n lam {y} = 0) :
    tiltedDist P r lam {y} = 0 := by
  rw [tiltedDist_singleton_eq_zero_iff]
  by_contra hPy
  have hpos := softBonMeasure_real_singleton_pos_of_pos P r hn lam hPy
  rw [Measure.real, hsoft, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Real-sum formula for `klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)`. -/
theorem klDiv_tiltedDist_softBonMeasure_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ) :
    klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) =
      ENNReal.ofReal (∑ x : X, (tiltedDist P r lam).real {x} *
        Real.log ((tiltedDist P r lam).real {x} / (softBonMeasure P r n lam).real {x})) := by
  have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  exact klDiv_prob_eq_ofReal_sum_log_singleton
    (tiltedDist_singleton_eq_zero_of_softBonMeasure P r hn lam)

end SoftBestOfN

section BestOfN

private lemma exists_max_reward_index {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) :
    let _ := Classical.propDecidable
    (Finset.univ.filter fun j : Fin n ↦ ∀ k : Fin n, r (xs k) ≤ r (xs j)).Nonempty := by
  let _ := Classical.propDecidable
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun j : Fin n ↦ r (xs j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ hj k (Finset.mem_univ _)⟩⟩

/-- Smallest index `j : Fin n` maximizing `r (xs j)` for `0 < n`. -/
noncomputable def bonArgmaxIndex {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) : Fin n :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun j : Fin n ↦ ∀ k : Fin n, r (xs k) ≤ r (xs j)).min'
    (exists_max_reward_index r hn xs)

/-- `bonArgmaxIndex` depends only on the reward vector `fun k ↦ r (xs k)`. -/
theorem bonArgmaxIndex_congr {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    {xs xs' : Fin n → X} (h : ∀ k : Fin n, r (xs' k) = r (xs k)) :
    bonArgmaxIndex r hn xs' = bonArgmaxIndex r hn xs := by
  unfold bonArgmaxIndex
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
  · have hmem := Finset.min'_mem _ (exists_max_reward_index r hn xs)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h] at hmem ⊢
    exact hmem
  · have hmem := Finset.min'_mem _ (exists_max_reward_index r hn xs')
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h] at hmem ⊢
    exact hmem

/-- The index chosen by `bonArgmaxIndex` achieves at least the reward of every sample `xs k`. -/
theorem le_reward_bonArgmaxIndex {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) (k : Fin n) :
    r (xs k) ≤ r (xs (bonArgmaxIndex r hn xs)) := by
  let _ := Classical.propDecidable
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun j : Fin n ↦ ∀ k : Fin n, r (xs k) ≤ r (xs j))
    (exists_max_reward_index r hn xs)
  exact (Finset.mem_filter.mp hmem).2 k

/-- Sample returned by Best-of-`n` from a candidate vector `xs : Fin n → X`. -/
noncomputable def bonSample {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) : X :=
  xs (bonArgmaxIndex r hn xs)

/-- Definitional unfolding of `bonSample`. -/
theorem bonSample_def {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n) (xs : Fin n → X) :
    bonSample r hn xs = xs (bonArgmaxIndex r hn xs) := by rfl

/-- Reward achieved by `bonSample` equals `sup'` of candidate rewards. -/
theorem reward_bonSample_eq_sup' {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) :
    r (bonSample r hn xs) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ r (xs j)) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup' (fun j : Fin n ↦ r (xs j)) (Finset.mem_univ _)
  · exact Finset.sup'_le _ _ fun j _ ↦ le_reward_bonArgmaxIndex r hn xs j

/-- Threshold characterization for Best-of-`n`: `t ≤ r (bonSample r hn xs)` iff
`∃ j, t ≤ r (xs j)`. -/
theorem le_reward_bonSample_iff {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) (t : ℝ) :
    t ≤ r (bonSample r hn xs) ↔ ∃ j : Fin n, t ≤ r (xs j) :=
  ⟨fun h ↦ ⟨bonArgmaxIndex r hn xs, h⟩,
   fun ⟨j, hj⟩ ↦ hj.trans (le_reward_bonArgmaxIndex r hn xs j)⟩

/-- Strict upper bound characterization for Best-of-`n`:
`r (bonSample r hn xs) < t` iff `∀ j, r (xs j) < t`. -/
theorem reward_bonSample_lt_iff {X : Type*} (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → X) (t : ℝ) :
    r (bonSample r hn xs) < t ↔ ∀ j : Fin n, r (xs j) < t := by
  constructor
  · intro h j
    exact lt_of_le_of_lt (le_reward_bonArgmaxIndex r hn xs j) h
  · intro h
    exact h (bonArgmaxIndex r hn xs)

/-- Best-of-`n` sampling distribution from Definition 1: pushforward of
`P^{⊗ n}` along `bonSample r hn`. Returns `0` in the degenerate case `n = 0`. -/
noncomputable def bonMeasure {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ)
    (n : ℕ) : Measure X :=
  if hn : 0 < n then
    (Measure.pi (fun _ : Fin n ↦ P)).map (bonSample r hn)
  else
    0

/-- Unfolding of `bonMeasure` for `0 < n`. -/
@[simp]
theorem bonMeasure_of_pos {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) :
    bonMeasure P r n = (Measure.pi (fun _ : Fin n ↦ P)).map (bonSample r hn) := by
  simp [bonMeasure, hn]

/-- `bonMeasure P r n` is a probability measure whenever `P` is a probability measure and
`0 < n`. -/
theorem isProbabilityMeasure_bonMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (r : X → ℝ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (bonMeasure P r n) := by
  rw [bonMeasure_of_pos P r hn]
  infer_instance

end BestOfN

section AdditiveReward

/-- Sequence-level additive reward `r(x^m) = (1 / m) ∑_{i=1}^m r(x_i)` from Section IV of
`arXiv:2505.03156v1`. -/
noncomputable def additiveReward {X : Type*} (r : X → ℝ) (m : ℕ) (xs : Fin m → X) : ℝ :=
  (∑ i : Fin m, r (xs i)) / m

/-- Definitional unfolding of `additiveReward`. -/
theorem additiveReward_def {X : Type*} (r : X → ℝ) (m : ℕ) (xs : Fin m → X) :
    additiveReward r m xs = (∑ i : Fin m, r (xs i)) / m := by rfl

/-- Evaluation simp lemma for `additiveReward`. -/
@[simp]
theorem additiveReward_apply {X : Type*} (r : X → ℝ) (m : ℕ) (xs : Fin m → X) :
    additiveReward r m xs = (∑ i : Fin m, r (xs i)) / m := by rfl

/-- Bounds `0 ≤ r ≤ 1` on single symbols lift to `0 ≤ additiveReward r m ≤ 1`. -/
theorem additiveReward_mem_Icc {X : Type*} (r : X → ℝ) (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1)
    {m : ℕ} (hm : 0 < m) (xs : Fin m → X) :
    0 ≤ additiveReward r m xs ∧ additiveReward r m xs ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [additiveReward_apply]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hr (xs i)).1) hm_pos.le, ?_⟩
  rw [div_le_one hm_pos]
  calc
    ∑ i : Fin m, r (xs i) ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hr (xs i)).2
    _ = m := by simp

/-- Blockwise exponentially tilted distribution `P^{*m}_λ` over sequences of length `m`. -/
noncomputable def blockwiseTiltedDist {X : Type*} [MeasurableSpace X] (P : Measure X)
    (r : X → ℝ) (m : ℕ) (lam : ℝ) : Measure (Fin m → X) :=
  tiltedDist (Measure.pi (fun _ : Fin m ↦ P)) (additiveReward r m) lam

/-- Definitional unfolding of `blockwiseTiltedDist`. -/
theorem blockwiseTiltedDist_def {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ)
    (m : ℕ) (lam : ℝ) :
    blockwiseTiltedDist P r m lam =
      tiltedDist (Measure.pi (fun _ : Fin m ↦ P)) (additiveReward r m) lam := by rfl

/-- `blockwiseTiltedDist P r m lam` is a probability measure whenever `P` is a probability
measure. -/
instance isProbabilityMeasure_blockwiseTiltedDist {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) (m : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (blockwiseTiltedDist P r m lam) :=
  isProbabilityMeasure_tiltedDist _ _ _

/-- Blockwise Soft Best-of-`n` sampling distribution `P^m_{n, λ}` from Definition 3: draw `n`
sequences of length `m` i.i.d. from `P^{⊗ m}` and
select one using `additiveReward r m` at temperature `lam`. -/
noncomputable def blockwiseSoftBonMeasure {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) (r : X → ℝ) (m n : ℕ) (lam : ℝ) :
    Measure (Fin m → X) :=
  softBonMeasure (Measure.pi (fun _ : Fin m ↦ P)) (additiveReward r m) n lam

/-- Definitional unfolding of `blockwiseSoftBonMeasure`. -/
theorem blockwiseSoftBonMeasure_def {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) (r : X → ℝ) (m n : ℕ) (lam : ℝ) :
    blockwiseSoftBonMeasure P r m n lam =
      softBonMeasure (Measure.pi (fun _ : Fin m ↦ P)) (additiveReward r m) n lam := by rfl

/-- `blockwiseSoftBonMeasure P r m n lam` is a probability measure whenever `P` is a probability
measure and `0 < n`. -/
theorem isProbabilityMeasure_blockwiseSoftBonMeasure {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) (lam : ℝ) :
    IsProbabilityMeasure (blockwiseSoftBonMeasure P r m n lam) :=
  isProbabilityMeasure_softBonMeasure _ _ hn _

/-- Partition function factorization for the additive reward:
`∫ x^m, exp(r(x^m) / λ) ∂P^{⊗ m} = (∫ x, exp(r(x) / (m λ)) ∂P)^m`. -/
theorem integral_exp_additiveReward_pi_eq {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (r : X → ℝ) (m : ℕ) (lam : ℝ) :
    ∫ xs : Fin m → X, Real.exp (additiveReward r m xs / lam) ∂(Measure.pi fun _ : Fin m ↦ P) =
      (∫ x : X, Real.exp (r x / (m * lam)) ∂P) ^ m := by
  calc
    ∫ xs : Fin m → X, Real.exp (additiveReward r m xs / lam) ∂(Measure.pi fun _ : Fin m ↦ P)
        = ∫ xs : Fin m → X, ∏ i : Fin m, Real.exp (r (xs i) / (m * lam))
            ∂(Measure.pi fun _ : Fin m ↦ P) := by
          refine integral_congr_ae (ae_of_all _ fun xs ↦ ?_)
          dsimp only
          rw [additiveReward_apply, div_div, Finset.sum_div, Real.exp_sum]
    _ = (∫ x : X, Real.exp (r x / (m * lam)) ∂P) ^ m := by
          rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (r x / (m * lam))), Fintype.card_fin]

/-- Factorization of the blockwise tilted distribution from Section IV.A (`additive_reward.tex`):
`P^{*m}_λ = (P^*_{m λ})^{⊗ m}`. -/
theorem blockwiseTiltedDist_eq_pi_tiltedDist {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) (m : ℕ) (lam : ℝ) :
    blockwiseTiltedDist P r m lam =
      Measure.pi (fun _ : Fin m ↦ tiltedDist P r (m * lam)) := by
  refine Measure.ext_of_singleton fun xs ↦ ?_
  rw [blockwiseTiltedDist_def, tiltedDist_singleton, Measure.pi_singleton]
  have h_lhs_mass : (Measure.pi fun _ : Fin m ↦ P).real {xs} = ∏ i : Fin m, P.real {xs i} := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  have h_exp : Real.exp (additiveReward r m xs / lam) =
      ∏ i : Fin m, Real.exp (r (xs i) / (m * lam)) := by
    rw [additiveReward_apply, div_div, Finset.sum_div, Real.exp_sum]
  have h_int := integral_exp_additiveReward_pi_eq P r m lam
  have hZ : 0 < ∫ x : X, Real.exp (r x / (m * lam)) ∂P := integral_exp_div_pos P r (m * lam)
  rw [h_lhs_mass, h_exp, h_int]
  simp_rw [tiltedDist_singleton]
  have h_prod : (∏ i : Fin m, P.real {xs i}) * (∏ i : Fin m, Real.exp (r (xs i) / (m * lam))) /
      (∫ x : X, Real.exp (r x / (m * lam)) ∂P) ^ m =
      ∏ i : Fin m, (P.real {xs i} * Real.exp (r (xs i) / (m * lam)) /
        ∫ x : X, Real.exp (r x / (m * lam)) ∂P) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  rw [h_prod, ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZ.le

end AdditiveReward

end Papers.arxiv_2505_03156
