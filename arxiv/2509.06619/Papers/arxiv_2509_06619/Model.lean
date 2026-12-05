module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Deterministic Monopoly Pricing Model and Ambiguity Sets

Defines the monopoly pricing revenue, optimal revenue, competitive ratio, conditional tail
expectation, mean-range and mean-dispersion-support ambiguity sets on `MeasureTheory.Measure ℝ`,
two- and three-point discrete distributions, basic bounds (including uniform positivity of optimal
revenue and weak-duality integration inequalities), and unit-cost shift invariance.

## Main declarations

- `rev`, `optRev`, `compRatio`, `condExpTail`: pricing performance quantities on `Measure ℝ`.
- `meanRangeSet`, `ambiguitySet`, `shiftedAmbiguitySet`: partial-information ambiguity sets.
- `supTail`, `infTail`, `supCondExp`, `infCompRatio`, `infRev`: extremal pricing functionals.
- `twoPointMeasure`, `threePointMeasure`: discrete Dirac-mixture constructors and full APIs.
- `optRev_pos`, `rev_le_tail_mul_condExpTail`: non-degeneracy and tail-revenue bounds.
- `inf_unitCostCompRatio_eq_shifted`: invariance of the inner minimization under unit cost shifts.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec:model`
  (equations `mxxm`, `CPR`, `eq:ambiguityk`), Section `mainthr1` (`eq:ambimeanrange`),
  and Section `mainthr2` (`CR_c`, `eq:ambiguityk2`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set

/-! ### Core Pricing Functionals -/

/-- Expected revenue `p * P(X ≥ p)` of posted price `p` under valuation distribution `P`. -/
noncomputable def rev (p : ℝ) (P : Measure ℝ) : ℝ :=
  p * P.real (Ici p)

lemma rev_def (p : ℝ) (P : Measure ℝ) : rev p P = p * P.real (Ici p) := by rfl

/-- Optimal full-information revenue `sup_{p > 0} REV(p, P)` under valuation distribution `P`. -/
noncomputable def optRev (P : Measure ℝ) : ℝ :=
  sSup ((fun p ↦ rev p P) '' Ioi 0)

lemma optRev_def (P : Measure ℝ) : optRev P = sSup ((fun p ↦ rev p P) '' Ioi 0) := by rfl

/-- Competitive ratio `REV(p, P) / OPT(P)` of posted price `p` under valuation distribution `P`. -/
noncomputable def compRatio (p : ℝ) (P : Measure ℝ) : ℝ :=
  rev p P / optRev P

lemma compRatio_def (p : ℝ) (P : Measure ℝ) : compRatio p P = rev p P / optRev P := by rfl

/-- Conditional expectation `E_P[X | X ≥ p]` on the tail event `{x | p ≤ x}`. -/
noncomputable def condExpTail (p : ℝ) (P : Measure ℝ) : ℝ :=
  (∫ x in Ici p, x ∂P) / P.real (Ici p)

lemma condExpTail_def (p : ℝ) (P : Measure ℝ) :
    condExpTail p P = (∫ x in Ici p, x ∂P) / P.real (Ici p) := by rfl

/-! ### Ambiguity Sets and Extremal Functionals -/

/-- Ambiguity set `P(μ, β)` of probability measures on `[0, β]` with mean `μ`. -/
def meanRangeSet (μ β : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ ∫ x, x ∂P = μ}

lemma meanRangeSet_def (μ β : ℝ) :
    meanRangeSet μ β = {P | IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ ∫ x, x ∂P = μ} := by rfl

@[simp]
lemma mem_meanRangeSet_iff {μ β : ℝ} {P : Measure ℝ} :
    P ∈ meanRangeSet μ β ↔ IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ ∫ x, x ∂P = μ := by
  rfl

/-- Ambiguity set `P(μ, s, β, φ)` of probability measures on `[0, β]` with mean `μ` and
dispersion `E[φ(X)] = s`. -/
def ambiguitySet (μ s β : ℝ) (φ : ℝ → ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ Integrable φ P ∧
    ∫ x, x ∂P = μ ∧ ∫ x, φ x ∂P = s}

lemma ambiguitySet_def (μ s β : ℝ) (φ : ℝ → ℝ) :
    ambiguitySet μ s β φ = {P | IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ Integrable φ P ∧
      ∫ x, x ∂P = μ ∧ ∫ x, φ x ∂P = s} := by rfl

@[simp]
lemma mem_ambiguitySet_iff {μ s β : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ} :
    P ∈ ambiguitySet μ s β φ ↔ IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ Integrable φ P ∧
      ∫ x, x ∂P = μ ∧ ∫ x, φ x ∂P = s := by
  rfl

/-- Ambiguity set `P̄(μ, s, α, β, φ)` supported on `[α, β]` with mean `μ` and
`φ`-moment `s`. -/
def shiftedAmbiguitySet (μ s α β : ℝ) (φ : ℝ → ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ P (Icc α β)ᶜ = 0 ∧ Integrable φ P ∧
    ∫ x, x ∂P = μ ∧ ∫ x, φ x ∂P = s}

lemma shiftedAmbiguitySet_def (μ s α β : ℝ) (φ : ℝ → ℝ) :
    shiftedAmbiguitySet μ s α β φ = {P | IsProbabilityMeasure P ∧ P (Icc α β)ᶜ = 0 ∧
      Integrable φ P ∧ ∫ x, x ∂P = μ ∧ ∫ x, φ x ∂P = s} := by rfl

@[simp]
lemma mem_shiftedAmbiguitySet_iff {μ s α β : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ} :
    P ∈ shiftedAmbiguitySet μ s α β φ ↔ IsProbabilityMeasure P ∧ P (Icc α β)ᶜ = 0 ∧
      Integrable φ P ∧ ∫ x, x ∂P = μ ∧ ∫ x, φ x ∂P = s := by
  rfl

/-- Best-case tail probability `sup_{P ∈ S} P(X ≥ p)`. -/
noncomputable def supTail (S : Set (Measure ℝ)) (p : ℝ) : ℝ :=
  sSup ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S)

lemma supTail_def (S : Set (Measure ℝ)) (p : ℝ) :
    supTail S p = sSup ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S) := by rfl

/-- Worst-case tail probability `inf_{P ∈ S} P(X ≥ p)`. -/
noncomputable def infTail (S : Set (Measure ℝ)) (p : ℝ) : ℝ :=
  sInf ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S)

lemma infTail_def (S : Set (Measure ℝ)) (p : ℝ) :
    infTail S p = sInf ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S) := by rfl

/-- Best-case conditional expectation `sup_{P ∈ S, P(X ≥ p) > 0} E_P[X | X ≥ p]`. -/
noncomputable def supCondExp (S : Set (Measure ℝ)) (p : ℝ) : ℝ :=
  sSup ((fun P : Measure ℝ ↦ condExpTail p P) '' {P ∈ S | 0 < P.real (Ici p)})

lemma supCondExp_def (S : Set (Measure ℝ)) (p : ℝ) :
    supCondExp S p =
      sSup ((fun P : Measure ℝ ↦ condExpTail p P) '' {P ∈ S | 0 < P.real (Ici p)}) := by rfl

/-- Worst-case competitive ratio `inf_{P ∈ S} CR(p, P)`. -/
noncomputable def infCompRatio (S : Set (Measure ℝ)) (p : ℝ) : ℝ :=
  sInf ((fun P : Measure ℝ ↦ compRatio p P) '' S)

lemma infCompRatio_def (S : Set (Measure ℝ)) (p : ℝ) :
    infCompRatio S p = sInf ((fun P : Measure ℝ ↦ compRatio p P) '' S) := by rfl

/-- Worst-case expected revenue `inf_{P ∈ S} REV(p, P)`. -/
noncomputable def infRev (S : Set (Measure ℝ)) (p : ℝ) : ℝ :=
  sInf ((fun P : Measure ℝ ↦ rev p P) '' S)

lemma infRev_def (S : Set (Measure ℝ)) (p : ℝ) :
    infRev S p = sInf ((fun P : Measure ℝ ↦ rev p P) '' S) := by rfl

/-! ### Measure-Theoretic Support and Integrability Lemmas -/

/-- Any function continuous on `[α, β]` is integrable with respect to any finite measure supported
on `[α, β]`. -/
theorem integrable_of_continuousOn_Icc {P : Measure ℝ} [IsFiniteMeasure P] {α β : ℝ}
    (hsupp : P (Icc α β)ᶜ = 0) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc α β)) :
    Integrable f P := by
  have h : IntegrableOn f (Icc α β) P := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)] at h

/-- The identity function is integrable under any finite measure supported on `[α, β]`. -/
theorem integrable_id_of_support_Icc {P : Measure ℝ} [IsFiniteMeasure P] {α β : ℝ}
    (hsupp : P (Icc α β)ᶜ = 0) : Integrable (fun x : ℝ ↦ x) P :=
  integrable_of_continuousOn_Icc hsupp continuous_id.continuousOn

/-- Any probability measure has `P(X ≥ p) ≤ 1`. -/
theorem measureReal_Ici_le_one (P : Measure ℝ) [IsProbabilityMeasure P] (p : ℝ) :
    P.real (Ici p) ≤ 1 := by
  calc P.real (Ici p) ≤ P.real univ := measureReal_mono (subset_univ _)
    _ = 1 := by simp [measureReal_def]

/-- If `P` is supported on `[α, β]` and `f ≤ g` pointwise on `[α, β]`, then `∫ f ≤ ∫ g`. -/
theorem integral_mono_on_Icc {P : Measure ℝ} {α β : ℝ} (hsupp : P (Icc α β)ᶜ = 0)
    {f g : ℝ → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hfg : ∀ x ∈ Icc α β, f x ≤ g x) :
    ∫ x, f x ∂P ≤ ∫ x, g x ∂P := by
  refine integral_mono_ae hf hg ?_
  filter_upwards [ae_iff.mpr hsupp] with x hx
  exact hfg x hx

/-- For a probability measure supported on `[α, β]`, an affine-plus-`φ` test function `F`
dominating `1_{x ≥ p}` on `[α, β]` yields the upper bound `P(X ≥ p) ≤ c₀ + c₁ μ + c₂ s`. -/
theorem measureReal_Ici_le_of_dual {P : Measure ℝ} [IsProbabilityMeasure P] {α β p : ℝ}
    {φ : ℝ → ℝ} (hsupp : P (Icc α β)ᶜ = 0) (hφ : Integrable φ P)
    {c₀ c₁ c₂ : ℝ} (hdom : ∀ x ∈ Icc α β, (if p ≤ x then (1 : ℝ) else 0) ≤ c₀ + c₁ * x + c₂ * φ x) :
    P.real (Ici p) ≤ c₀ + c₁ * (∫ x, x ∂P) + c₂ * (∫ x, φ x ∂P) := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hind : Integrable (indicator (Ici p) (fun _ : ℝ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hF01 : Integrable (fun x : ℝ ↦ c₀ + c₁ * x) P :=
    (integrable_const c₀).add (hid.const_mul c₁)
  have hF : Integrable (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * φ x) P :=
    hF01.add (hφ.const_mul c₂)
  have hle : ∫ x, indicator (Ici p) (fun _ : ℝ ↦ (1 : ℝ)) x ∂P ≤
      ∫ x, (c₀ + c₁ * x + c₂ * φ x) ∂P := by
    refine integral_mono_on_Icc hsupp hind hF fun x hx ↦ ?_
    have hdx := hdom x hx
    by_cases hpx : p ≤ x
    · rw [indicator_of_mem (show x ∈ Ici p from hpx)]
      simpa [hpx] using hdx
    · rw [indicator_of_notMem (show x ∉ Ici p from hpx)]
      simpa [hpx] using hdx
  have hlhs : ∫ x, indicator (Ici p) (fun _ : ℝ ↦ (1 : ℝ)) x ∂P = P.real (Ici p) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hrhs : ∫ x, (c₀ + c₁ * x + c₂ * φ x) ∂P =
      c₀ + c₁ * (∫ x, x ∂P) + c₂ * (∫ x, φ x ∂P) := by
    rw [integral_add hF01 (hφ.const_mul c₂), integral_add (integrable_const c₀) (hid.const_mul c₁),
      integral_const, integral_const_mul, integral_const_mul]
    simp [measureReal_def]
  linarith

/-- Dual lower bound: if `c₀ + c₁ x + c₂ φ(x) ≤ 1_{x > p}` on `[α, β]`, then
`c₀ + c₁ μ + c₂ s ≤ P(X > p)`. -/
theorem dual_le_measureReal_Ioi {P : Measure ℝ} [IsProbabilityMeasure P] {α β p : ℝ}
    {φ : ℝ → ℝ} (hsupp : P (Icc α β)ᶜ = 0) (hφ : Integrable φ P)
    {c₀ c₁ c₂ : ℝ} (hdom : ∀ x ∈ Icc α β, c₀ + c₁ * x + c₂ * φ x ≤ if p < x then (1 : ℝ) else 0) :
    c₀ + c₁ * (∫ x, x ∂P) + c₂ * (∫ x, φ x ∂P) ≤ P.real (Ioi p) := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hind : Integrable (indicator (Ioi p) (fun _ : ℝ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hF01 : Integrable (fun x : ℝ ↦ c₀ + c₁ * x) P :=
    (integrable_const c₀).add (hid.const_mul c₁)
  have hF : Integrable (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * φ x) P :=
    hF01.add (hφ.const_mul c₂)
  have hle : ∫ x, (c₀ + c₁ * x + c₂ * φ x) ∂P ≤
      ∫ x, indicator (Ioi p) (fun _ : ℝ ↦ (1 : ℝ)) x ∂P := by
    refine integral_mono_on_Icc hsupp hF hind fun x hx ↦ ?_
    have hdx := hdom x hx
    by_cases hpx : p < x
    · rw [indicator_of_mem (show x ∈ Ioi p from hpx)]
      simpa [hpx] using hdx
    · rw [indicator_of_notMem (show x ∉ Ioi p from hpx)]
      simpa [hpx] using hdx
  have hrhs : ∫ x, indicator (Ioi p) (fun _ : ℝ ↦ (1 : ℝ)) x ∂P = P.real (Ioi p) := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
  have hlhs : ∫ x, (c₀ + c₁ * x + c₂ * φ x) ∂P =
      c₀ + c₁ * (∫ x, x ∂P) + c₂ * (∫ x, φ x ∂P) := by
    rw [integral_add hF01 (hφ.const_mul c₂), integral_add (integrable_const c₀) (hid.const_mul c₁),
      integral_const, integral_const_mul, integral_const_mul]
    simp [measureReal_def]
  linarith

/-! ### Revenue, Optimal Revenue, and Conditional Expectation Bounds -/

/-- Non-negativity of `rev p P` for `0 ≤ p`. -/
theorem rev_nonneg {p : ℝ} (hp : 0 ≤ p) (P : Measure ℝ) : 0 ≤ rev p P :=
  mul_nonneg hp measureReal_nonneg

/-- Markov bound on the tail: `p * P(X ≥ p) ≤ ∫_{x ≥ p} x dP` for `P` supported on `[0, β]`. -/
theorem rev_le_setIntegral_Ici {P : Measure ℝ} [IsFiniteMeasure P] {β p : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) :
    rev p P ≤ ∫ x in Ici p, x ∂P := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hle : ∫ _ in Ici p, p ∂P ≤ ∫ x in Ici p, x ∂P := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hid.integrableOn
      measurableSet_Ici fun x hx ↦ hx
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at hle

/-- Revenue at any price `p` is bounded above by the mean `∫ x dP` when `P` is supported
on `[0, β]`. -/
theorem rev_le_mean {P : Measure ℝ} [IsFiniteMeasure P] {β p : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) :
    rev p P ≤ ∫ x, x ∂P := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  calc rev p P ≤ ∫ x in Ici p, x ∂P := rev_le_setIntegral_Ici hsupp
    _ ≤ ∫ x, x ∂P := by
      refine setIntegral_le_integral hid ?_
      filter_upwards [ae_iff.mpr hsupp] with x hx
      exact hx.1

/-- For `p > β`, the revenue under any measure supported on `[0, β]` vanishes. -/
theorem rev_eq_zero_of_gt_beta {P : Measure ℝ} {β p : ℝ} (hsupp : P (Icc 0 β)ᶜ = 0)
    (hp : β < p) : rev p P = 0 := by
  have hsub : Ici p ⊆ (Icc 0 β)ᶜ := fun x hx hmem ↦ not_lt.mpr hmem.2 (lt_of_lt_of_le hp hx)
  have hzero : P (Ici p) = 0 := measure_mono_null hsub hsupp
  simp [rev, measureReal_def, hzero]

/-- The image `(fun p ↦ rev p P) '' Ioi 0` is bounded above by `∫ x, x ∂P`. -/
theorem bddAbove_rev_image {P : Measure ℝ} [IsFiniteMeasure P] {β : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) :
    BddAbove ((fun p ↦ rev p P) '' Ioi 0) :=
  ⟨∫ x, x ∂P, by rintro _ ⟨p, _, rfl⟩; exact rev_le_mean hsupp⟩

/-- For every `p > 0`, `rev p P ≤ optRev P`. -/
theorem rev_le_optRev {P : Measure ℝ} [IsFiniteMeasure P] {β p : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) (hp : 0 < p) :
    rev p P ≤ optRev P :=
  le_csSup (bddAbove_rev_image hsupp) ⟨p, hp, rfl⟩

/-- Optimal revenue is bounded above by the mean `∫ x, x ∂P`. -/
theorem optRev_le_mean {P : Measure ℝ} [IsFiniteMeasure P] {β : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) :
    optRev P ≤ ∫ x, x ∂P := by
  refine csSup_le (Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
  rintro _ ⟨p, _, rfl⟩
  exact rev_le_mean hsupp

/-- Uniform positive lower bound `μ ^ 2 / (4 * β) ≤ OPT(P)` for every probability measure
supported on `[0, β]` with mean `μ > 0`. -/
theorem optRev_ge_quarter_sq_div {P : Measure ℝ} [IsProbabilityMeasure P] {μ β : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hsupp : P (Icc 0 β)ᶜ = 0) (hmean : ∫ x, x ∂P = μ) :
    μ ^ 2 / (4 * β) ≤ optRev P := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hhalf_pos : 0 < μ / 2 := half_pos hμ
  have hle : μ ≤ μ / 2 + β * P.real (Ici (μ / 2)) := by
    have hpt : ∀ x ∈ Icc 0 β,
        x ≤ μ / 2 + β * indicator (Ici (μ / 2)) (fun _ : ℝ ↦ (1 : ℝ)) x := by
      intro x hx
      by_cases hxm : μ / 2 ≤ x
      · simp [indicator_of_mem (show x ∈ Ici (μ / 2) from hxm)]
        linarith [hx.2]
      · simp [indicator_of_notMem (show x ∉ Ici (μ / 2) from hxm)]
        linarith
    have hind_part : Integrable
        (fun x : ℝ ↦ β * indicator (Ici (μ / 2)) (fun _ : ℝ ↦ (1 : ℝ)) x) P :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul β
    have hind : Integrable (fun x : ℝ ↦
        μ / 2 + β * indicator (Ici (μ / 2)) (fun _ : ℝ ↦ (1 : ℝ)) x) P :=
      (integrable_const _).add hind_part
    have hint := integral_mono_on_Icc hsupp hid hind hpt
    rw [hmean, integral_add (integrable_const _) hind_part,
      integral_const, integral_const_mul, integral_indicator measurableSet_Ici,
      setIntegral_const] at hint
    simpa [measureReal_def] using hint
  have htail : μ / (2 * β) ≤ P.real (Ici (μ / 2)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hrev : μ ^ 2 / (4 * β) ≤ rev (μ / 2) P := by
    rw [rev_def]
    calc μ ^ 2 / (4 * β) = (μ / 2) * (μ / (2 * β)) := by ring
      _ ≤ (μ / 2) * P.real (Ici (μ / 2)) := mul_le_mul_of_nonneg_left htail hhalf_pos.le
  exact hrev.trans (rev_le_optRev hsupp hhalf_pos)

/-- Strict positivity of `optRev P` for any probability measure on `[0, β]` with mean `μ > 0`. -/
theorem optRev_pos {P : Measure ℝ} [IsProbabilityMeasure P] {μ β : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hsupp : P (Icc 0 β)ᶜ = 0) (hmean : ∫ x, x ∂P = μ) :
    0 < optRev P :=
  lt_of_lt_of_le (by positivity) (optRev_ge_quarter_sq_div hμ hβ hsupp hmean)

/-- Non-negativity of `compRatio p P` for `0 ≤ p` and `0 ≤ optRev P`. -/
theorem compRatio_nonneg {p : ℝ} (hp : 0 ≤ p) {P : Measure ℝ} (hopt : 0 ≤ optRev P) :
    0 ≤ compRatio p P :=
  div_nonneg (rev_nonneg hp P) hopt

/-- Upper bound `compRatio p P ≤ 1` for `0 < p` and `0 < optRev P`. -/
theorem compRatio_le_one {P : Measure ℝ} [IsFiniteMeasure P] {β p : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) (hp : 0 < p) (hopt : 0 < optRev P) :
    compRatio p P ≤ 1 :=
  (div_le_one hopt).mpr (rev_le_optRev hsupp hp)

/-- Conditional tail expectation is bounded above by `β` when `P` is supported on `[0, β]`. -/
theorem condExpTail_le_beta {P : Measure ℝ} [IsFiniteMeasure P] {β p : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) (hpos : 0 < P.real (Ici p)) :
    condExpTail p P ≤ β := by
  rw [condExpTail_def, div_le_iff₀ hpos]
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hle : ∫ x in Ici p, x ∂P ≤ ∫ _ in Ici p, β ∂P := by
    refine setIntegral_mono_ae_restrict hid.integrableOn (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr hsupp)] with x hx
    exact hx.2
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at hle

/-- Conditional tail expectation is at least `p` whenever `P(X ≥ p) > 0`. -/
theorem le_condExpTail {P : Measure ℝ} [IsFiniteMeasure P] {β p : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) (hpos : 0 < P.real (Ici p)) :
    p ≤ condExpTail p P := by
  rw [condExpTail_def, le_div_iff₀ hpos]
  simpa [rev_def] using rev_le_setIntegral_Ici (p := p) hsupp

/-- Tail revenue bound for prices `t ≥ p`: `rev t P ≤ P(X ≥ p) * E_P[X | X ≥ p]` whenever
`P(X ≥ p) > 0` and `P` is supported on `[0, β]`. -/
theorem rev_le_tail_mul_condExpTail {P : Measure ℝ} [IsFiniteMeasure P] {β p t : ℝ}
    (hsupp : P (Icc 0 β)ᶜ = 0) (hpt : p ≤ t) (hpos : 0 < P.real (Ici p)) :
    rev t P ≤ P.real (Ici p) * condExpTail p P := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  rw [condExpTail_def, mul_div_cancel₀ _ hpos.ne']
  calc rev t P ≤ ∫ x in Ici t, x ∂P := rev_le_setIntegral_Ici hsupp
    _ ≤ ∫ x in Ici p, x ∂P := by
      refine setIntegral_mono_set hid.integrableOn ?_
        (Filter.Eventually.of_forall (Ici_subset_Ici.mpr hpt))
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr hsupp)] with x hx
      exact hx.1

/-- Worst-case revenue scales linearly with `p ≥ 0`: `infRev S p = p * infTail S p`. -/
theorem infRev_eq_mul_infTail {S : Set (Measure ℝ)} {p : ℝ} (hp : 0 ≤ p)
    (hne : S.Nonempty) :
    infRev S p = p * infTail S p := by
  rw [infRev_def, infTail_def]
  have hbdd : BddBelow ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S) :=
    ⟨0, by rintro _ ⟨P, _, rfl⟩; exact measureReal_nonneg⟩
  have himg : (fun P : Measure ℝ ↦ rev p P) '' S =
      (fun x ↦ p * x) '' ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S) := by
    ext y; simp [rev_def]
  rw [himg]
  have hmono : Monotone (fun x : ℝ ↦ p * x) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hp
  have hne' : ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S).Nonempty := hne.image _
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hp0 : p = 0
    · subst hp0
      have h0 : sInf ((fun x : ℝ ↦ 0 * x) ''
          ((fun P : Measure ℝ ↦ P.real (Ici 0)) '' S)) = 0 := by
        refine le_antisymm ?_ ?_
        · obtain ⟨P, hP⟩ := hne
          exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
            ⟨P.real (Ici 0), ⟨P, hP, rfl⟩, by simp⟩
        · exact le_csInf (hne'.image _) (by rintro _ ⟨_, _, rfl⟩; simp)
      linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      obtain ⟨y, ⟨P, hP, rfl⟩, hy⟩ :=
        exists_lt_of_csInf_lt hne' (lt_add_of_pos_right _ (div_pos hε hp_pos))
      have hle : sInf ((fun x ↦ p * x) '' ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S)) ≤
          p * P.real (Ici p) :=
        csInf_le ⟨0, by rintro _ ⟨x, ⟨Q, _, rfl⟩, rfl⟩; exact mul_nonneg hp measureReal_nonneg⟩
          ⟨P.real (Ici p), ⟨P, hP, rfl⟩, rfl⟩
      have hmul : p * P.real (Ici p) <
          p * sInf ((fun P : Measure ℝ ↦ P.real (Ici p)) '' S) + ε := by
        have := mul_lt_mul_of_pos_left hy hp_pos
        rwa [mul_add, mul_div_cancel₀ _ hp_pos.ne'] at this
      linarith
  · refine le_csInf (hne'.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmono (csInf_le hbdd hx)

/-! ### Two-Point and Three-Point Discrete Distributions -/

/-- Two-point discrete measure `wx • δ_x + wy • δ_y` on `ℝ`. -/
noncomputable def twoPointMeasure (x y wx wy : ℝ) : Measure ℝ :=
  ENNReal.ofReal wx • Measure.dirac x + ENNReal.ofReal wy • Measure.dirac y

lemma twoPointMeasure_def (x y wx wy : ℝ) :
    twoPointMeasure x y wx wy =
      ENNReal.ofReal wx • Measure.dirac x + ENNReal.ofReal wy • Measure.dirac y := by rfl

/-- Three-point discrete measure `wx • δ_x + wy • δ_y + wz • δ_z` on `ℝ`. -/
noncomputable def threePointMeasure (x y z wx wy wz : ℝ) : Measure ℝ :=
  ENNReal.ofReal wx • Measure.dirac x + ENNReal.ofReal wy • Measure.dirac y +
    ENNReal.ofReal wz • Measure.dirac z

lemma threePointMeasure_def (x y z wx wy wz : ℝ) :
    threePointMeasure x y z wx wy wz =
      ENNReal.ofReal wx • Measure.dirac x + ENNReal.ofReal wy • Measure.dirac y +
        ENNReal.ofReal wz • Measure.dirac z := by rfl

/-- A two-point measure with non-negative weights summing to `1` is a probability measure. -/
theorem isProbabilityMeasure_twoPointMeasure {x y wx wy : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (hsum : wx + wy = 1) :
    IsProbabilityMeasure (twoPointMeasure x y wx wy) := by
  refine ⟨?_⟩
  simp [twoPointMeasure, ← ENNReal.ofReal_add hwx hwy, hsum]

/-- A three-point measure with non-negative weights summing to `1` is a probability measure. -/
theorem isProbabilityMeasure_threePointMeasure {x y z wx wy wz : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (hwz : 0 ≤ wz) (hsum : wx + wy + wz = 1) :
    IsProbabilityMeasure (threePointMeasure x y z wx wy wz) := by
  refine ⟨?_⟩
  simp [threePointMeasure, ← ENNReal.ofReal_add hwx hwy,
    ← ENNReal.ofReal_add (add_nonneg hwx hwy) hwz, hsum]

/-- Support of `twoPointMeasure x y wx wy` lies in `[α, β]` when `x, y ∈ [α, β]`. -/
theorem twoPointMeasure_compl_Icc_eq_zero {x y wx wy α β : ℝ}
    (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) :
    twoPointMeasure x y wx wy (Icc α β)ᶜ = 0 := by
  simp [twoPointMeasure, Measure.dirac_apply' _ measurableSet_Icc.compl, hx, hy]

/-- Support of `threePointMeasure x y z wx wy wz` lies in `[α, β]` when `x, y, z ∈ [α, β]`. -/
theorem threePointMeasure_compl_Icc_eq_zero {x y z wx wy wz α β : ℝ}
    (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (hz : z ∈ Icc α β) :
    threePointMeasure x y z wx wy wz (Icc α β)ᶜ = 0 := by
  simp [threePointMeasure, Measure.dirac_apply' _ measurableSet_Icc.compl, hx, hy, hz]

/-- Every function `f : ℝ → ℝ` is integrable under `twoPointMeasure`. -/
theorem integrable_twoPointMeasure (x y wx wy : ℝ) (f : ℝ → ℝ) :
    Integrable f (twoPointMeasure x y wx wy) := by
  rw [twoPointMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Every function `f : ℝ → ℝ` is integrable under `threePointMeasure`. -/
theorem integrable_threePointMeasure (x y z wx wy wz : ℝ) (f : ℝ → ℝ) :
    Integrable f (threePointMeasure x y z wx wy wz) := by
  rw [threePointMeasure_def]
  exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Expectation of `f` under `twoPointMeasure x y wx wy`. -/
theorem integral_twoPointMeasure {x y wx wy : ℝ} (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (f : ℝ → ℝ) :
    ∫ t, f t ∂(twoPointMeasure x y wx wy) = wx * f x + wy * f y := by
  rw [twoPointMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal hwx, ENNReal.toReal_ofReal hwy]

/-- Expectation of `f` under `threePointMeasure x y z wx wy wz`. -/
theorem integral_threePointMeasure {x y z wx wy wz : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (hwz : 0 ≤ wz) (f : ℝ → ℝ) :
    ∫ t, f t ∂(threePointMeasure x y z wx wy wz) = wx * f x + wy * f y + wz * f z := by
  have h1 := (integrable_dirac (a := x) (f := f) (by simp)).smul_measure
    (c := ENNReal.ofReal wx) ENNReal.ofReal_ne_top
  have h2 := (integrable_dirac (a := y) (f := f) (by simp)).smul_measure
    (c := ENNReal.ofReal wy) ENNReal.ofReal_ne_top
  have h3 := (integrable_dirac (a := z) (f := f) (by simp)).smul_measure
    (c := ENNReal.ofReal wz) ENNReal.ofReal_ne_top
  rw [threePointMeasure_def, integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal hwx, ENNReal.toReal_ofReal hwy, ENNReal.toReal_ofReal hwz]

/-- Real measure of a measurable set `s` under `twoPointMeasure x y wx wy`. -/
theorem twoPointMeasure_real {x y wx wy : ℝ} (hwx : 0 ≤ wx) (hwy : 0 ≤ wy)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (twoPointMeasure x y wx wy).real s =
      s.indicator (fun _ ↦ wx) x + s.indicator (fun _ ↦ wy) y := by
  classical
  rw [measureReal_def, twoPointMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hne1 : (if x ∈ s then ENNReal.ofReal wx else 0) ≠ ⊤ := by split_ifs <;> simp
  have hne2 : (if y ∈ s then ENNReal.ofReal wy else 0) ≠ ⊤ := by split_ifs <;> simp
  rw [ENNReal.toReal_add hne1 hne2]
  split_ifs <;> simp [ENNReal.toReal_ofReal hwx, ENNReal.toReal_ofReal hwy]

/-- Real tail probability `P(X ≥ p)` under `twoPointMeasure x y wx wy`. -/
theorem twoPointMeasure_real_Ici {x y wx wy : ℝ} (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (p : ℝ) :
    (twoPointMeasure x y wx wy).real (Ici p) =
      (if p ≤ x then wx else 0) + (if p ≤ y then wy else 0) := by
  rw [twoPointMeasure_real hwx hwy measurableSet_Ici]
  simp [indicator_apply]

/-- Real strict tail probability `P(X > p)` under `twoPointMeasure x y wx wy`. -/
theorem twoPointMeasure_real_Ioi {x y wx wy : ℝ} (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (p : ℝ) :
    (twoPointMeasure x y wx wy).real (Ioi p) =
      (if p < x then wx else 0) + (if p < y then wy else 0) := by
  rw [twoPointMeasure_real hwx hwy measurableSet_Ioi]
  simp [indicator_apply]

/-- Real measure of a measurable set `s` under `threePointMeasure x y z wx wy wz`. -/
theorem threePointMeasure_real {x y z wx wy wz : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (hwz : 0 ≤ wz) {s : Set ℝ} (hs : MeasurableSet s) :
    (threePointMeasure x y z wx wy wz).real s =
      s.indicator (fun _ ↦ wx) x + s.indicator (fun _ ↦ wy) y + s.indicator (fun _ ↦ wz) z := by
  classical
  rw [measureReal_def, threePointMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hne1 : (if x ∈ s then ENNReal.ofReal wx else 0) ≠ ⊤ := by split_ifs <;> simp
  have hne2 : (if y ∈ s then ENNReal.ofReal wy else 0) ≠ ⊤ := by split_ifs <;> simp
  have hne3 : (if z ∈ s then ENNReal.ofReal wz else 0) ≠ ⊤ := by split_ifs <;> simp
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hne3,
    ENNReal.toReal_add hne1 hne2]
  split_ifs <;> simp [ENNReal.toReal_ofReal hwx, ENNReal.toReal_ofReal hwy,
    ENNReal.toReal_ofReal hwz]

/-- Real tail probability `P(X ≥ p)` under `threePointMeasure x y z wx wy wz`. -/
theorem threePointMeasure_real_Ici {x y z wx wy wz : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (hwz : 0 ≤ wz) (p : ℝ) :
    (threePointMeasure x y z wx wy wz).real (Ici p) =
      (if p ≤ x then wx else 0) + (if p ≤ y then wy else 0) + (if p ≤ z then wz else 0) := by
  rw [threePointMeasure_real hwx hwy hwz measurableSet_Ici]
  simp [indicator_apply]

/-- Real strict tail probability `P(X > p)` under `threePointMeasure x y z wx wy wz`. -/
theorem threePointMeasure_real_Ioi {x y z wx wy wz : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (hwz : 0 ≤ wz) (p : ℝ) :
    (threePointMeasure x y z wx wy wz).real (Ioi p) =
      (if p < x then wx else 0) + (if p < y then wy else 0) + (if p < z then wz else 0) := by
  rw [threePointMeasure_real hwx hwy hwz measurableSet_Ioi]
  simp [indicator_apply]

/-- Optimal revenue of a two-point distribution on `0 ≤ x < y`. -/
theorem optRev_twoPointMeasure {x y wx wy : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) :
    optRev (twoPointMeasure x y wx wy) = max (x * (wx + wy)) (y * wy) := by
  rw [optRev_def]
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      rev t (twoPointMeasure x y wx wy) ≤ max (x * (wx + wy)) (y * wy) := by
    intro t _
    rw [rev_def, twoPointMeasure_real_Ici hwx hwy]
    by_cases htx : t ≤ x
    · have hty : t ≤ y := htx.trans hxy.le
      simp only [htx, hty, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right htx (add_nonneg hwx hwy)).trans (le_max_left _ _)
    · by_cases hty : t ≤ y
      · simp only [htx, hty, ↓reduceIte, zero_add]
        exact (mul_le_mul_of_nonneg_right hty hwy).trans (le_max_right _ _)
      · simp only [htx, hty, ↓reduceIte, add_zero, mul_zero]
        exact le_trans (mul_nonneg (hx.trans hxy.le) hwy) (le_max_right _ _)
  apply le_antisymm
  · refine csSup_le (Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hle t ht
  · have hbdd : BddAbove ((fun p ↦ rev p (twoPointMeasure x y wx wy)) '' Ioi 0) :=
      ⟨max (x * (wx + wy)) (y * wy), by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩
    apply max_le
    · by_cases hx0 : x = 0
      · subst hx0
        have hy_pos : 0 < y := hxy
        have hmem : rev y (twoPointMeasure 0 y wx wy) ∈
            (fun p ↦ rev p (twoPointMeasure 0 y wx wy)) '' Ioi 0 := ⟨y, hy_pos, rfl⟩
        have h0 : 0 ≤ rev y (twoPointMeasure 0 y wx wy) := rev_nonneg hy_pos.le _
        simpa using h0.trans (le_csSup hbdd hmem)
      · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hmem : rev x (twoPointMeasure x y wx wy) ∈
            (fun p ↦ rev p (twoPointMeasure x y wx wy)) '' Ioi 0 := ⟨x, hx_pos, rfl⟩
        have hrev : rev x (twoPointMeasure x y wx wy) = x * (wx + wy) := by
          rw [rev_def, twoPointMeasure_real_Ici hwx hwy]
          simp [hxy.le]
        exact hrev ▸ le_csSup hbdd hmem
    · have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
      have hmem : rev y (twoPointMeasure x y wx wy) ∈
          (fun p ↦ rev p (twoPointMeasure x y wx wy)) '' Ioi 0 := ⟨y, hy_pos, rfl⟩
      have hrev : rev y (twoPointMeasure x y wx wy) = y * wy := by
        rw [rev_def, twoPointMeasure_real_Ici hwx hwy]
        simp [not_le.mpr hxy]
      exact hrev ▸ le_csSup hbdd hmem

/-- Optimal revenue of a three-point distribution supported on `0 < y < z`. -/
theorem optRev_threePointMeasure {y z w0 wy wz : ℝ} (hy : 0 < y) (hyz : y < z)
    (hw0 : 0 ≤ w0) (hwy : 0 ≤ wy) (hwz : 0 ≤ wz) :
    optRev (threePointMeasure 0 y z w0 wy wz) = max (y * (wy + wz)) (z * wz) := by
  rw [optRev_def]
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      rev t (threePointMeasure 0 y z w0 wy wz) ≤ max (y * (wy + wz)) (z * wz) := by
    intro t ht
    rw [rev_def, threePointMeasure_real_Ici hw0 hwy hwz]
    have ht0 : ¬ t ≤ 0 := not_le.mpr ht
    by_cases hty : t ≤ y
    · have htz : t ≤ z := hty.trans hyz.le
      simp only [ht0, hty, htz, ↓reduceIte, zero_add]
      exact (mul_le_mul_of_nonneg_right hty (add_nonneg hwy hwz)).trans (le_max_left _ _)
    · by_cases htz : t ≤ z
      · simp only [ht0, hty, htz, ↓reduceIte, add_zero, zero_add]
        exact (mul_le_mul_of_nonneg_right htz hwz).trans (le_max_right _ _)
      · simp only [ht0, hty, htz, ↓reduceIte, add_zero, mul_zero]
        exact le_trans (mul_nonneg (hy.le.trans hyz.le) hwz) (le_max_right _ _)
  apply le_antisymm
  · refine csSup_le (Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hle t ht
  · have hbdd : BddAbove ((fun p ↦ rev p (threePointMeasure 0 y z w0 wy wz)) '' Ioi 0) :=
      ⟨max (y * (wy + wz)) (z * wz), by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩
    apply max_le
    · have hmem : rev y (threePointMeasure 0 y z w0 wy wz) ∈
          (fun p ↦ rev p (threePointMeasure 0 y z w0 wy wz)) '' Ioi 0 := ⟨y, hy, rfl⟩
      have hrev : rev y (threePointMeasure 0 y z w0 wy wz) = y * (wy + wz) := by
        rw [rev_def, threePointMeasure_real_Ici hw0 hwy hwz]
        simp [not_le.mpr hy, hyz.le]
      exact hrev ▸ le_csSup hbdd hmem
    · have hz_pos : 0 < z := hy.trans hyz
      have hmem : rev z (threePointMeasure 0 y z w0 wy wz) ∈
          (fun p ↦ rev p (threePointMeasure 0 y z w0 wy wz)) '' Ioi 0 := ⟨z, hz_pos, rfl⟩
      have hrev : rev z (threePointMeasure 0 y z w0 wy wz) = z * wz := by
        rw [rev_def, threePointMeasure_real_Ici hw0 hwy hwz]
        simp [not_le.mpr hz_pos, not_le.mpr hyz]
      exact hrev ▸ le_csSup hbdd hmem

/-- Conditional tail expectation of `twoPointMeasure x y wx wy` given `X ≥ p` when `x < p ≤ y`
and `wy > 0` equals `y`. -/
theorem condExpTail_twoPointMeasure_hi {x y wx wy p : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 < wy) (hxp : x < p) (hpy : p ≤ y) :
    condExpTail p (twoPointMeasure x y wx wy) = y := by
  rw [condExpTail_def, twoPointMeasure_real_Ici hwx hwy.le]
  have htail : (if p ≤ x then wx else 0) + (if p ≤ y then wy else 0) = wy := by
    simp [not_le.mpr hxp, hpy]
  rw [htail, ← integral_indicator measurableSet_Ici,
    integral_twoPointMeasure hwx hwy.le (indicator (Ici p) (fun t : ℝ ↦ t))]
  simp [indicator_of_notMem (show x ∉ Ici p from not_le.mpr hxp),
    indicator_of_mem (show y ∈ Ici p from hpy), mul_div_cancel_left₀ _ hwy.ne']

/-- Conditional tail expectation of `threePointMeasure 0 y z w0 wy wz` given `X ≥ p` when
`0 ≤ y < p ≤ z` and `wz > 0` equals `z`. -/
theorem condExpTail_threePointMeasure_hi {y z w0 wy wz p : ℝ}
    (hy : 0 ≤ y) (hw0 : 0 ≤ w0) (hwy : 0 ≤ wy) (hwz : 0 < wz) (hyp : y < p) (hpz : p ≤ z) :
    condExpTail p (threePointMeasure 0 y z w0 wy wz) = z := by
  rw [condExpTail_def, threePointMeasure_real_Ici hw0 hwy hwz.le]
  have h0p : ¬ p ≤ 0 := not_le.mpr (lt_of_le_of_lt hy hyp)
  have htail : (if p ≤ (0 : ℝ) then w0 else 0) + (if p ≤ y then wy else 0) +
      (if p ≤ z then wz else 0) = wz := by
    simp [h0p, not_le.mpr hyp, hpz]
  rw [htail, ← integral_indicator measurableSet_Ici,
    integral_threePointMeasure hw0 hwy hwz.le (indicator (Ici p) (fun t : ℝ ↦ t))]
  simp [indicator_of_notMem (show (0 : ℝ) ∉ Ici p from h0p),
    indicator_of_notMem (show y ∉ Ici p from not_le.mpr hyp),
    indicator_of_mem (show z ∈ Ici p from hpz), mul_div_cancel_left₀ _ hwz.ne']

/-! ### Unit-Cost Shift Invariance -/

/-- Competitive ratio with unit production cost `c`:
`((p - c) P(X ≥ p)) / sup_{t > c} ((t - c) P(X ≥ t))`. -/
noncomputable def unitCostCompRatio (c p : ℝ) (P : Measure ℝ) : ℝ :=
  ((p - c) * P.real (Ici p)) / sSup ((fun t ↦ (t - c) * P.real (Ici t)) '' Ioi c)

lemma unitCostCompRatio_def (c p : ℝ) (P : Measure ℝ) :
    unitCostCompRatio c p P =
      ((p - c) * P.real (Ici p)) / sSup ((fun t ↦ (t - c) * P.real (Ici t)) '' Ioi c) := by rfl

private def shiftSubEquiv (c : ℝ) : ℝ ≃ᵐ ℝ where
  toFun x := x - c
  invFun y := y + c
  left_inv x := sub_add_cancel x c
  right_inv y := add_sub_cancel_right y c
  measurable_toFun := measurable_id.sub_const c
  measurable_invFun := measurable_id.add_const c

private theorem map_sub_mem_shifted {μ s β c : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    (hP : P ∈ ambiguitySet μ s β φ) :
    P.map (fun x ↦ x - c) ∈ shiftedAmbiguitySet (μ - c) s (-c) (β - c) (fun y ↦ φ (y + c)) := by
  rcases hP with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
  let e := shiftSubEquiv c
  have hprob' : IsProbabilityMeasure (P.map e) :=
    ⟨by rw [Measure.map_apply e.measurable .univ, preimage_univ, measure_univ]⟩
  have hsupp' : (P.map e) (Icc (-c) (β - c))ᶜ = 0 := by
    rw [Measure.map_apply e.measurable measurableSet_Icc.compl]
    have hpre : e ⁻¹' (Icc (-c) (β - c))ᶜ = (Icc 0 β)ᶜ := by
      ext x; simp [e, shiftSubEquiv]
    rw [hpre, hsupp]
  have hφ' : Integrable (fun y ↦ φ (y + c)) (P.map e) := by
    rw [e.measurableEmbedding.integrable_map_iff]
    have hcomp : (fun y ↦ φ (y + c)) ∘ e = φ := by
      ext x; simp [e, shiftSubEquiv]
    rwa [hcomp]
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hmean' : ∫ y, y ∂(P.map e) = μ - c := by
    rw [e.measurableEmbedding.integral_map]
    change ∫ x, (x - c) ∂P = μ - c
    rw [integral_sub hid (integrable_const c), hmean, integral_const]
    simp [measureReal_def]
  have hdisp' : ∫ y, φ (y + c) ∂(P.map e) = s := by
    rw [e.measurableEmbedding.integral_map]
    have hcomp : (fun x ↦ φ (e x + c)) = φ := by
      ext x; simp [e, shiftSubEquiv]
    rw [hcomp, hdisp]
  exact ⟨hprob', hsupp', hφ', hmean', hdisp'⟩

private theorem map_add_mem_ambiguity {μ s β c : ℝ} {φ : ℝ → ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ shiftedAmbiguitySet (μ - c) s (-c) (β - c) (fun y ↦ φ (y + c))) :
    Q.map (fun y ↦ y + c) ∈ ambiguitySet μ s β φ := by
  rcases hQ with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
  let e := (shiftSubEquiv c).symm
  have hprob' : IsProbabilityMeasure (Q.map e) :=
    ⟨by rw [Measure.map_apply e.measurable .univ, preimage_univ, measure_univ]⟩
  have hsupp' : (Q.map e) (Icc 0 β)ᶜ = 0 := by
    rw [Measure.map_apply e.measurable measurableSet_Icc.compl]
    have hpre : e ⁻¹' (Icc 0 β)ᶜ = (Icc (-c) (β - c))ᶜ := by
      ext y; simp [e, shiftSubEquiv, le_sub_iff_add_le, neg_le_iff_add_nonneg]
    rw [hpre, hsupp]
  have hφ' : Integrable φ (Q.map e) := by
    rw [e.measurableEmbedding.integrable_map_iff]
    exact hφ
  have hid : Integrable (fun y : ℝ ↦ y) Q := integrable_id_of_support_Icc hsupp
  have hmean' : ∫ x, x ∂(Q.map e) = μ := by
    rw [e.measurableEmbedding.integral_map]
    change ∫ y, (y + c) ∂Q = μ
    rw [integral_add hid (integrable_const c), hmean, integral_const]
    simp [measureReal_def]
  have hdisp' : ∫ x, φ x ∂(Q.map e) = s := by
    rw [e.measurableEmbedding.integral_map]
    exact hdisp
  exact ⟨hprob', hsupp', hφ', hmean', hdisp'⟩

/-- Unit-cost competitive ratio minimization on `P(μ, s, β, φ)` equals zero-cost competitive ratio
minimization on the shifted ambiguity set `P̄(μ - c, s, -c, β - c, φ(· + c))` at price `p - c`. -/
theorem inf_unitCostCompRatio_eq_shifted (μ s β c p : ℝ) (φ : ℝ → ℝ) :
    sInf ((fun P ↦ unitCostCompRatio c p P) '' ambiguitySet μ s β φ) =
      infCompRatio (shiftedAmbiguitySet (μ - c) s (-c) (β - c) (fun y ↦ φ (y + c))) (p - c) := by
  rw [infCompRatio_def]
  congr 1
  ext r
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨P.map (fun x ↦ x - c), map_sub_mem_shifted hP, ?_⟩
    have hmeas : Measurable (fun x : ℝ ↦ x - c) := measurable_id.sub_const c
    have htail : ∀ t : ℝ, (P.map (fun x ↦ x - c)).real (Ici (t - c)) = P.real (Ici t) := by
      intro t
      rw [measureReal_def, measureReal_def, Measure.map_apply hmeas measurableSet_Ici]
      have hpre : (fun x : ℝ ↦ x - c) ⁻¹' Ici (t - c) = Ici t := by
        ext x; simp
      rw [hpre]
    dsimp only
    rw [compRatio_def, rev_def, optRev_def, unitCostCompRatio_def, htail p]
    congr 2
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u + c, mem_Ioi.mpr (by linarith [mem_Ioi.mp hu]), ?_⟩
      dsimp only
      rw [rev_def, add_sub_cancel_right]
      have := htail (u + c)
      rw [add_sub_cancel_right] at this
      rw [this]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - c, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp ht)), ?_⟩
      dsimp only
      rw [rev_def, htail t]
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q.map (fun y ↦ y + c), map_add_mem_ambiguity hQ, ?_⟩
    have hmeas : Measurable (fun y : ℝ ↦ y + c) := measurable_id.add_const c
    have htail : ∀ t : ℝ, (Q.map (fun y ↦ y + c)).real (Ici t) = Q.real (Ici (t - c)) := by
      intro t
      rw [measureReal_def, measureReal_def, Measure.map_apply hmeas measurableSet_Ici]
      have hpre : (fun y : ℝ ↦ y + c) ⁻¹' Ici t = Ici (t - c) := by
        ext y; simp
      rw [hpre]
    dsimp only
    rw [compRatio_def, rev_def, optRev_def, unitCostCompRatio_def, htail p]
    congr 2
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - c, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp ht)), ?_⟩
      dsimp only
      rw [rev_def, htail t]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u + c, mem_Ioi.mpr (by linarith [mem_Ioi.mp hu]), ?_⟩
      dsimp only
      rw [rev_def, add_sub_cancel_right]
      have := htail (u + c)
      rw [add_sub_cancel_right] at this
      rw [this]

end Papers.arxiv_2509_06619
