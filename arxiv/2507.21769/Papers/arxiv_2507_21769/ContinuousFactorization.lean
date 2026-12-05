/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.PointEvaluation

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Continuous Extremal Mechanisms and Factorization Proposition

Formalization of Section 4.1 and Section 7.2 (slice notation) from Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`):

1. **Continuous extremal randomizations and level-set slices** (`eq : cond norm mu continue`,
   `eq : def random generic extr ctn`, `eq: bound mu E`, L1050–1079, L2446–2462):
   the unconditional Markov kernel `extremalContKernel 𝒳 α μ` on `closedBallSet 𝒳 α`, mass bounds
   `exp (-α) ≤ μ.real Set.univ ≤ 1`, and `Q⁺_x`/`Q⁻_x` slice identities.
2. **Continuous factorization proposition** (`prop : factor ctn`, L1097–1234):
   automatic nonnegativity `0 ≤ α` and `Nonempty 𝒵`, essential infimum `underlineQ`, Choquet
   representation on `hyperrectSet 𝒳 α`, countable-output Radon–Nikodym post-processing kernel,
   pointwise factorization, and Markov-kernel composition equality.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- Extremal kernels & slices: `extremalContNormalized`, `extremalContGoodSet`,
  `extremalContDensity`, `extremalContKernel`, `mass_bounds_of_extremalContNormalized`,
  `extremalPosSlice`, `extremalNegSlice`, `ae_exp_mul_posSlice_add_negSlice_eq_one`,
  `ae_add_sub_mul_posSlice_eq_one`.
- Continuous factorization: `IsContAlphaLDP.nonempty_codomain`, `IsContAlphaLDP.nonneg_alpha`,
  `underlineQ`, `countableKernel`, `continuous_factorization`.

## Source correspondence

Corresponds to `FactorizationFisher.tex`:
- Section 4.1 (`L976–1086`): `extremalContNormalized`, `extremalContKernel`,
  `mass_bounds_of_extremalContNormalized`.
- Subsection 4.2, Proposition `\ref{prop : factor ctn}` (`L1088–1234`): `underlineQ`,
  `countableKernel`, `continuous_factorization`.
- Subsection 7.2 (`L2442–2463`): `extremalPosSlice`, `extremalNegSlice`,
  `ae_extremalContKernel_eq_indicator_slices`, `ae_exp_mul_posSlice_add_negSlice_eq_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology
open scoped ENNReal NNReal BigOperators Topology Matrix InnerProductSpace Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 1. Continuous Extremal Randomizations and Level-Set Slices -/

section ExtremalContinuousKernels

variable {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}

/-- The zero functional belongs to `closedBallSet 𝒳 α` for every `α : ℝ`. -/
lemma zero_mem_closedBallSet (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    (0 : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) ∈ closedBallSet 𝒳 α := by
  rw [closedBallSet_def, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  simpa using (Real.exp_pos α).le

/-- Canonical fallback point `0` in `closedBallSet 𝒳 α`. -/
noncomputable def zeroClosedBall (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    closedBallSet 𝒳 α :=
  ⟨0, zero_mem_closedBallSet 𝒳 α⟩

/-- On any nonempty open domain `𝒳 ⊆ ℝ^d`, `domainMeasure 𝒳` is nonzero. -/
theorem domainMeasure_ne_zero_of_isOpen_nonempty (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty) :
    domainMeasure 𝒳 ≠ 0 := by
  intro h0
  have huniv : domainMeasure 𝒳 Set.univ = 0 := by simp [h0]
  rw [domainMeasure_def, Measure.restrict_apply_univ] at huniv
  exact (h𝒳_open.measure_pos volume h𝒳_ne).ne' huniv

/-- Normalization condition `\eqref{eq : cond norm mu continue}` for a measure `μ` on
`closedBallSet 𝒳 α`: `∫ r, evalOp 𝒳 r.1 x ∂μ = 1` for `domainMeasure 𝒳`-a.e. `x`. -/
def extremalContNormalized (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) : Prop :=
  ∀ᵐ x ∂(domainMeasure 𝒳), ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ = 1

/-- Definitional unfolding of `extremalContNormalized`. -/
lemma extremalContNormalized_def (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    extremalContNormalized 𝒳 α μ =
      (∀ᵐ x ∂(domainMeasure 𝒳), ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ = 1) := by rfl

/-- Characterization of `extremalContNormalized`. -/
lemma extremalContNormalized_iff (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} :
    extremalContNormalized 𝒳 α μ ↔
      ∀ᵐ x ∂(domainMeasure 𝒳), ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ = 1 := by rfl

/-- Locus of points `x ∈ ℝ^d` where `r ↦ ENNReal.ofReal (evalOp 𝒳 r.1 x)` integrates to `1`
under `μ`. -/
noncomputable def extremalContGoodSet (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | (∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (evalOp 𝒳 r.1 x) ∂μ) = 1 }

/-- Definitional unfolding of `extremalContGoodSet`. -/
lemma extremalContGoodSet_def (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    extremalContGoodSet 𝒳 α μ =
      { x | (∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (evalOp 𝒳 r.1 x) ∂μ) = 1 } := by rfl

/-- `extremalContGoodSet 𝒳 α μ` is Borel measurable whenever `MeasurableSet 𝒳` and `SFinite μ`. -/
theorem measurableSet_extremalContGoodSet (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) [SFinite μ] :
    MeasurableSet (extremalContGoodSet 𝒳 α μ) := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (evalOp 𝒳 r.1 x) ∂μ :=
    (measurable_evalOp h𝒳 α).ennreal_ofReal.lintegral_prod_left'
  exact hm (measurableSet_singleton 1)

/-- Nonnegative everywhere-normalized density for `extremalContKernel`: equals
`max 0 (evalOp 𝒳 r.1 x)` on `extremalContGoodSet 𝒳 α μ` and `(μ.real Set.univ)⁻¹` outside. -/
noncomputable def extremalContDensity (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α))
    (x : EuclideanSpace ℝ (Fin d)) (r : closedBallSet 𝒳 α) : ℝ :=
  @ite _ (x ∈ extremalContGoodSet 𝒳 α μ) (Classical.propDecidable _)
    (max 0 (evalOp 𝒳 r.1 x)) (μ.real Set.univ)⁻¹

/-- Definitional unfolding of `extremalContDensity`. -/
lemma extremalContDensity_def (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α))
    (x : EuclideanSpace ℝ (Fin d)) (r : closedBallSet 𝒳 α) :
    extremalContDensity 𝒳 α μ x r =
      @ite _ (x ∈ extremalContGoodSet 𝒳 α μ) (Classical.propDecidable _)
        (max 0 (evalOp 𝒳 r.1 x)) (μ.real Set.univ)⁻¹ := by
  rfl

/-- `extremalContDensity 𝒳 α μ x r` is everywhere nonnegative. -/
theorem extremalContDensity_nonneg (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) (x : EuclideanSpace ℝ (Fin d)) (r : closedBallSet 𝒳 α) :
    0 ≤ extremalContDensity 𝒳 α μ x r := by
  rw [extremalContDensity_def]
  split_ifs
  · exact le_max_left 0 _
  · exact inv_nonneg.mpr ENNReal.toReal_nonneg

private lemma measurable_evalOp_swap (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × closedBallSet 𝒳 α ↦ evalOp 𝒳 p.2.1 p.1 := by
  have h := (measurable_evalOp h𝒳 α).comp
    (measurable_swap (α := EuclideanSpace ℝ (Fin d)) (β := closedBallSet 𝒳 α))
  exact h

private lemma measurable_evalOp_right (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x := by
  have h := (measurable_evalOp h𝒳 α).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : closedBallSet 𝒳 α ↦ x))
  exact h

/-- Joint Borel measurability of `(x, r) ↦ extremalContDensity 𝒳 α μ x r`. -/
theorem measurable_uncurry_extremalContDensity (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) [SFinite μ] :
    Measurable (Function.uncurry (extremalContDensity 𝒳 α μ)) := by
  have hev := measurable_evalOp_swap h𝒳 α
  have hgood : MeasurableSet { p : EuclideanSpace ℝ (Fin d) × closedBallSet 𝒳 α |
      p.1 ∈ extremalContGoodSet 𝒳 α μ } :=
    (measurableSet_extremalContGoodSet h𝒳 μ).preimage measurable_fst
  have hmax : Measurable fun p : EuclideanSpace ℝ (Fin d) × closedBallSet 𝒳 α ↦
      max (0 : ℝ) (evalOp 𝒳 p.2.1 p.1) :=
    (continuous_const.max continuous_id).measurable.comp hev
  have hfun : Function.uncurry (extremalContDensity 𝒳 α μ) = fun p ↦
      @ite _ (p.1 ∈ extremalContGoodSet 𝒳 α μ) (Classical.propDecidable _)
        (max 0 (evalOp 𝒳 p.2.1 p.1)) (μ.real Set.univ)⁻¹ := by
    ext ⟨x, r⟩; exact extremalContDensity_def 𝒳 α μ x r
  rw [hfun]
  exact Measurable.ite hgood hmax measurable_const

private lemma isFiniteMeasure_of_real_univ_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hpos : 0 < μ.real Set.univ) : IsFiniteMeasure μ := by
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at hpos
  exact lt_irrefl 0 hpos

private lemma lintegral_extremalContDensity_eq_one
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hμ_pos : 0 < μ.real Set.univ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (extremalContDensity 𝒳 α μ x r) ∂μ = 1 := by
  classical
  have hfin : μ Set.univ ≠ ∞ := (isFiniteMeasure_of_real_univ_pos hμ_pos).measure_univ_lt_top.ne
  have hfn : (fun r : closedBallSet 𝒳 α ↦ ENNReal.ofReal (extremalContDensity 𝒳 α μ x r)) =
      fun r ↦ if x ∈ extremalContGoodSet 𝒳 α μ then ENNReal.ofReal (evalOp 𝒳 r.1 x)
        else ENNReal.ofReal (μ.real Set.univ)⁻¹ := by
    funext r
    rw [extremalContDensity_def]
    split_ifs
    · rcases le_total 0 (evalOp 𝒳 r.1 x) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rfl
  rw [hfn]
  by_cases hx : x ∈ extremalContGoodSet 𝒳 α μ
  · simp only [hx, ↓reduceIte]
    exact hx
  · simp only [hx, ↓reduceIte, lintegral_const]
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr
      hμ_pos.le), inv_mul_cancel₀ hμ_pos.ne', ENNReal.ofReal_one]

/-- Continuous extremal Markov kernel `q^{(μ)}` (`\eqref{eq : def random generic extr ctn}`),
unconditionally a Markov kernel into `closedBallSet 𝒳 α` and given everywhere by
`μ.withDensity (fun r ↦ ENNReal.ofReal (extremalContDensity 𝒳 α μ x r))` whenever
`MeasurableSet 𝒳` and `0 < μ.real Set.univ`. -/
noncomputable def extremalContKernel (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    Kernel (EuclideanSpace ℝ (Fin d)) (closedBallSet 𝒳 α) :=
  @dite _ (MeasurableSet 𝒳 ∧ 0 < μ.real Set.univ) (Classical.propDecidable _)
    (fun h ↦
      have : IsFiniteMeasure μ := isFiniteMeasure_of_real_univ_pos h.2
      ⟨fun x ↦ μ.withDensity (fun r ↦ ENNReal.ofReal (extremalContDensity 𝒳 α μ x r)),
        Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          simp_rw [withDensity_apply _ hs]
          exact
            (measurable_uncurry_extremalContDensity h.1 μ).ennreal_ofReal.lintegral_prod_right'⟩)
    (fun _ ↦ Kernel.const (EuclideanSpace ℝ (Fin d)) (Measure.dirac (zeroClosedBall 𝒳 α)))

/-- Everywhere `withDensity` representation of `extremalContKernel` when `MeasurableSet 𝒳` and
`0 < μ.real Set.univ`. -/
theorem extremalContKernel_apply_eq_withDensity (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hμ_pos : 0 < μ.real Set.univ)
    (x : EuclideanSpace ℝ (Fin d)) :
    extremalContKernel 𝒳 α μ x =
      μ.withDensity (fun r ↦ ENNReal.ofReal (extremalContDensity 𝒳 α μ x r)) := by
  have h : MeasurableSet 𝒳 ∧ 0 < μ.real Set.univ := ⟨h𝒳, hμ_pos⟩
  dsimp only [extremalContKernel]
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- `extremalContKernel 𝒳 α μ` is unconditionally a Markov kernel. -/
scoped instance isMarkovKernel_extremalContKernel (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) : IsMarkovKernel (extremalContKernel 𝒳 α μ) := by
  by_cases h : MeasurableSet 𝒳 ∧ 0 < μ.real Set.univ
  · refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [extremalContKernel_apply_eq_withDensity h.1 h.2 x,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_extremalContDensity_eq_one h.2 x
  · refine ⟨fun x ↦ ?_⟩
    have hconst : extremalContKernel 𝒳 α μ x = Measure.dirac (zeroClosedBall 𝒳 α) := by
      dsimp only [extremalContKernel]
      split_ifs with h'
      · exact absurd h' h
      · rfl
    rw [hconst]
    infer_instance

private lemma ae_ae_evalOp_mem_Icc_of_hyperrect (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [SFinite μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) :
    ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ r ∂μ, 1 ≤ evalOp 𝒳 r.1 x ∧ evalOp 𝒳 r.1 x ≤ Real.exp α := by
  let F : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ evalOp 𝒳 p.1.1 p.2
  let S : Set (closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d)) :=
    (F ⁻¹' Set.Icc 1 (Real.exp α))ᶜ
  have hS_meas : MeasurableSet S := (measurable_evalOp h𝒳 α measurableSet_Icc).compl
  have hprod : (μ.prod (domainMeasure 𝒳)) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (hsupp.mono fun r hr ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hsec : Prod.mk r ⁻¹' S =
        { x | ¬ (1 ≤ evalOp 𝒳 r.1 x ∧ evalOp 𝒳 r.1 x ≤ Real.exp α) } := by
      ext x; simp [S, F]
    rw [hsec]
    exact ae_iff.mp (evalOp_mem_Icc_ae_of_mem_hyperrectSet h𝒳 hr)
  have hsymm : ((domainMeasure 𝒳).prod μ) (Prod.swap ⁻¹' S) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS_meas] at hprod
    exact hprod
  have hswap_ae : ∀ᵐ p ∂((domainMeasure 𝒳).prod μ),
      1 ≤ evalOp 𝒳 p.2.1 p.1 ∧ evalOp 𝒳 p.2.1 p.1 ≤ Real.exp α := by
    rw [ae_iff]
    have hpre : { p : EuclideanSpace ℝ (Fin d) × closedBallSet 𝒳 α |
        ¬ (1 ≤ evalOp 𝒳 p.2.1 p.1 ∧ evalOp 𝒳 p.2.1 p.1 ≤ Real.exp α) } = Prod.swap ⁻¹' S := by
      ext ⟨x, r⟩; simp [S, F]
    rwa [hpre]
  exact Measure.ae_ae_of_ae_prod hswap_ae

/-- When `μ` is finite, concentrated on `hyperrectSet 𝒳 α`, and normalized,
`domainMeasure 𝒳`-a.e. `x` belongs to `extremalContGoodSet 𝒳 α μ`. -/
theorem ae_mem_extremalContGoodSet_of_normalized (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    ∀ᵐ x ∂(domainMeasure 𝒳), x ∈ extremalContGoodSet 𝒳 α μ := by
  filter_upwards [hnorm, ae_ae_evalOp_mem_Icc_of_hyperrect h𝒳 hsupp] with x hx_int hx_bd
  have hint : Integrable (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) μ :=
    Integrable.of_bound ((measurable_evalOp h𝒳 α).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Real.exp α)
      (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_evalOp_le_exp r.2 x)
  have hnn : 0 ≤ᵐ[μ] fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
    hx_bd.mono fun r h ↦ by dsimp only [Pi.zero_apply]; linarith [h.1]
  change ∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (evalOp 𝒳 r.1 x) ∂μ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hx_int, ENNReal.ofReal_one]

/-- Mass bounds `\eqref{eq: bound mu E}` (`L1077`): if `μ` is finite, concentrated on
`hyperrectSet 𝒳 α`, and satisfies `extremalContNormalized 𝒳 α μ` on a domain of positive
measure, then `exp (-α) ≤ μ.real Set.univ ≤ 1`. -/
theorem mass_bounds_of_extremalContNormalized (h𝒳 : MeasurableSet 𝒳)
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 := by
  have hne : (ae (domainMeasure 𝒳)).NeBot := ae_neBot.mpr h𝒳_pos
  obtain ⟨x, hx_int, hx_bd⟩ := (hnorm.and (ae_ae_evalOp_mem_Icc_of_hyperrect h𝒳 hsupp)).exists
  have hint : Integrable (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) μ :=
    Integrable.of_bound ((measurable_evalOp h𝒳 α).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Real.exp α)
      (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_evalOp_le_exp r.2 x)
  have hle1 : μ.real Set.univ ≤ 1 := by
    calc μ.real Set.univ = ∫ _ : closedBallSet 𝒳 α, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ :=
          integral_mono_ae (integrable_const _) hint (hx_bd.mono fun _ h ↦ h.1)
      _ = 1 := hx_int
  have hge : Real.exp (-α) ≤ μ.real Set.univ := by
    have h1 : 1 ≤ Real.exp α * μ.real Set.univ := by
      calc (1 : ℝ) = ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ := hx_int.symm
        _ ≤ ∫ _ : closedBallSet 𝒳 α, Real.exp α ∂μ :=
            integral_mono_ae hint (integrable_const _) (hx_bd.mono fun _ h ↦ h.2)
        _ = Real.exp α * μ.real Set.univ := by simp [mul_comm]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-α)).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  exact ⟨hge, hle1⟩

/-- Mass bounds `\eqref{eq: bound mu E}` on a nonempty open domain `𝒳 ⊆ ℝ^d`. -/
theorem mass_bounds_of_extremalContNormalized_isOpen (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 :=
  mass_bounds_of_extremalContNormalized h𝒳_open.measurableSet
    (domainMeasure_ne_zero_of_isOpen_nonempty h𝒳_open h𝒳_ne) hsupp hnorm

/-- Positivity of `μ.real Set.univ` under `extremalContNormalized`. -/
lemma measureReal_univ_pos_of_extremalContNormalized (h𝒳 : MeasurableSet 𝒳)
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    0 < μ.real Set.univ :=
  lt_of_lt_of_le (Real.exp_pos (-α))
    (mass_bounds_of_extremalContNormalized h𝒳 h𝒳_pos hsupp hnorm).1

/-- Almost-everywhere identification `q^{(μ)}_x(dr) = e_x(r) μ(dr)`
(`\eqref{eq : def random generic extr ctn}`). -/
theorem ae_extremalContKernel_eq_withDensity_evalOp (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    ∀ᵐ x ∂(domainMeasure 𝒳),
      extremalContKernel 𝒳 α μ x =
        μ.withDensity (fun r ↦ ENNReal.ofReal (evalOp 𝒳 r.1 x)) := by
  filter_upwards [ae_mem_extremalContGoodSet_of_normalized h𝒳 hsupp hnorm,
    ae_ae_evalOp_mem_Icc_of_hyperrect h𝒳 hsupp] with x hx_good hx_bd
  rw [extremalContKernel_apply_eq_withDensity h𝒳 hμ_pos x]
  refine withDensity_congr_ae (hx_bd.mono fun r hr ↦ ?_)
  dsimp only
  rw [extremalContDensity_def]
  simp only [hx_good, ↓reduceIte]
  rw [max_eq_right (by linarith [hr.1])]

/-- Positive evaluation slice `Q⁺_x = { r ∈ ℰ | e_x(r) = exp α }` (`L2448`). -/
def extremalPosSlice (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (closedBallSet 𝒳 α) :=
  { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α ∧ evalOp 𝒳 r.1 x = Real.exp α }

/-- Negative evaluation slice `Q⁻_x = { r ∈ ℰ | e_x(r) = 1 }` (`L2449`). -/
def extremalNegSlice (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (closedBallSet 𝒳 α) :=
  { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α ∧ evalOp 𝒳 r.1 x = 1 }

/-- Definitional unfolding of `extremalPosSlice`. -/
lemma extremalPosSlice_def (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    extremalPosSlice 𝒳 α x =
      { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α ∧ evalOp 𝒳 r.1 x = Real.exp α } := by rfl

/-- Definitional unfolding of `extremalNegSlice`. -/
lemma extremalNegSlice_def (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    extremalNegSlice 𝒳 α x =
      { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α ∧ evalOp 𝒳 r.1 x = 1 } := by rfl

/-- `extremalPosSlice 𝒳 α x` is Borel measurable whenever `MeasurableSet 𝒳`. -/
theorem measurableSet_extremalPosSlice (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (extremalPosSlice 𝒳 α x) := by
  have hm_ext : MeasurableSet { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α } :=
    (measurableSet_extremalSet 𝒳 α).preimage continuous_subtype_val.measurable
  have hm_ev := measurable_evalOp_right h𝒳 α x
  have hEq : extremalPosSlice 𝒳 α x =
      { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α } ∩
        (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) ⁻¹' {Real.exp α} := by
    ext r; simp [extremalPosSlice_def]
  rw [hEq]
  exact hm_ext.inter (hm_ev (measurableSet_singleton (Real.exp α)))

/-- `extremalNegSlice 𝒳 α x` is Borel measurable whenever `MeasurableSet 𝒳`. -/
theorem measurableSet_extremalNegSlice (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (extremalNegSlice 𝒳 α x) := by
  have hm_ext : MeasurableSet { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α } :=
    (measurableSet_extremalSet 𝒳 α).preimage continuous_subtype_val.measurable
  have hm_ev := measurable_evalOp_right h𝒳 α x
  have hEq : extremalNegSlice 𝒳 α x =
      { r : closedBallSet 𝒳 α | r.1 ∈ extremalSet 𝒳 α } ∩
        (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) ⁻¹' {(1 : ℝ)} := by
    ext r; simp [extremalNegSlice_def]
  rw [hEq]
  exact hm_ext.inter (hm_ev (measurableSet_singleton (1 : ℝ)))

/-- For `0 < α`, `extremalPosSlice 𝒳 α x` and `extremalNegSlice 𝒳 α x` are disjoint. -/
theorem disjoint_extremalPosSlice_extremalNegSlice (hα : 0 < α) (x : EuclideanSpace ℝ (Fin d)) :
    Disjoint (extremalPosSlice 𝒳 α x) (extremalNegSlice 𝒳 α x) := by
  rw [Set.disjoint_left]
  intro r hr1 hr2
  have hlt : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  linarith [hr1.2, hr2.2]

private lemma ae_ae_evalOp_mem_pair_of_extremal (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [SFinite μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) :
    ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ r ∂μ,
      r.1 ∈ extremalSet 𝒳 α ∧ (evalOp 𝒳 r.1 x = 1 ∨ evalOp 𝒳 r.1 x = Real.exp α) := by
  let F : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ evalOp 𝒳 p.1.1 p.2
  let E : Set (closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d)) :=
    { p | p.1.1 ∈ extremalSet 𝒳 α }
  let S : Set (closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d)) :=
    (E ∩ (F ⁻¹' {(1 : ℝ)} ∪ F ⁻¹' {Real.exp α}))ᶜ
  have hS_meas : MeasurableSet S := by
    have hm1 : MeasurableSet E :=
      ((measurableSet_extremalSet 𝒳 α).preimage continuous_subtype_val.measurable).preimage
        measurable_fst
    have hm2 : Measurable F := measurable_evalOp h𝒳 α
    exact (hm1.inter ((hm2 (measurableSet_singleton (1 : ℝ))).union
      (hm2 (measurableSet_singleton (Real.exp α))))).compl
  have hprod : (μ.prod (domainMeasure 𝒳)) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (hsupp.mono fun r hr ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hsec : Prod.mk r ⁻¹' S =
        { x | ¬ (r.1 ∈ extremalSet 𝒳 α ∧ (evalOp 𝒳 r.1 x = 1 ∨ evalOp 𝒳 r.1 x = Real.exp α)) } := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_ofPred_eq, S, E, F]
    rw [hsec]
    have hae := evalOp_mem_pair_ae_of_mem_extremalSet h𝒳 hr
    exact ae_iff.mp (hae.mono fun _ hx ↦ ⟨hr, hx⟩)
  have hsymm : ((domainMeasure 𝒳).prod μ) (Prod.swap ⁻¹' S) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS_meas] at hprod
    exact hprod
  have hswap_ae : ∀ᵐ p ∂((domainMeasure 𝒳).prod μ),
      p.2.1 ∈ extremalSet 𝒳 α ∧ (evalOp 𝒳 p.2.1 p.1 = 1 ∨ evalOp 𝒳 p.2.1 p.1 = Real.exp α) := by
    rw [ae_iff]
    have hpre : { p : EuclideanSpace ℝ (Fin d) × closedBallSet 𝒳 α |
        ¬ (p.2.1 ∈ extremalSet 𝒳 α ∧
          (evalOp 𝒳 p.2.1 p.1 = 1 ∨ evalOp 𝒳 p.2.1 p.1 = Real.exp α)) } = Prod.swap ⁻¹' S := by
      ext ⟨x, r⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Prod.swap_prod_mk, S, E, F]
    rwa [hpre]
  exact Measure.ae_ae_of_ae_prod hswap_ae

/-- Slice indicator representation of `evalOp 𝒳 r.1 x` (`L2453`): for `0 < α` and `μ` supported
on `extremalSet 𝒳 α`, `evalOp 𝒳 r.1 x = exp α * 1_{Q⁺_x}(r) + 1_{Q⁻_x}(r)` for a.e. `x` and
`μ`-a.e. `r`. -/
theorem ae_evalOp_eq_indicator_slices (h𝒳 : MeasurableSet 𝒳) (hα : 0 < α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [SFinite μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) :
    ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ r ∂μ,
      evalOp 𝒳 r.1 x =
        Real.exp α * (extremalPosSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r +
          (extremalNegSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r := by
  have hne : Real.exp α ≠ 1 := (Real.one_lt_exp_iff.mpr hα).ne'
  filter_upwards [ae_ae_evalOp_mem_pair_of_extremal h𝒳 hsupp] with x hx
  filter_upwards [hx] with r ⟨hre, hval⟩
  rcases hval with h1 | h2
  · have hnot : r ∉ extremalPosSlice 𝒳 α x := fun h ↦ hne (h.2.symm.trans h1)
    have hmem : r ∈ extremalNegSlice 𝒳 α x := ⟨hre, h1⟩
    simp [h1, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
  · have hmem : r ∈ extremalPosSlice 𝒳 α x := ⟨hre, h2⟩
    have hnot : r ∉ extremalNegSlice 𝒳 α x := fun h ↦ hne (h2.symm.trans h.2)
    simp [h2, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]

/-- Slice kernel representation (`L2453`): `q^{(μ)}_x(dr) = (e^α 1_{Q⁺_x} + 1_{Q⁻_x}) μ(dr)` for
`domainMeasure 𝒳`-a.e. `x` when `0 < α`. -/
theorem ae_extremalContKernel_eq_indicator_slices (h𝒳 : MeasurableSet 𝒳) (hα : 0 < α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    ∀ᵐ x ∂(domainMeasure 𝒳),
      extremalContKernel 𝒳 α μ x =
        μ.withDensity (fun r ↦ ENNReal.ofReal
          (Real.exp α * (extremalPosSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r +
            (extremalNegSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r)) := by
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    hsupp.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  filter_upwards [ae_extremalContKernel_eq_withDensity_evalOp h𝒳 hμ_pos hhyp hnorm,
    ae_evalOp_eq_indicator_slices h𝒳 hα hsupp] with x hker hind
  rw [hker]
  exact withDensity_congr_ae (hind.mono fun r hr ↦ by dsimp only; rw [hr])

/-- Slice normalization identity (`L2457`): for `0 < α`, `exp α * μ(Q⁺_x) + μ(Q⁻_x) = 1` for
`domainMeasure 𝒳`-a.e. `x`. -/
theorem ae_exp_mul_posSlice_add_negSlice_eq_one (h𝒳 : MeasurableSet 𝒳) (hα : 0 < α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    ∀ᵐ x ∂(domainMeasure 𝒳),
      Real.exp α * μ.real (extremalPosSlice 𝒳 α x) + μ.real (extremalNegSlice 𝒳 α x) = 1 := by
  filter_upwards [hnorm, ae_evalOp_eq_indicator_slices h𝒳 hα hsupp] with x hx_int hx_ind
  have h1 : Integrable (fun r ↦ Real.exp α * (extremalPosSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r)
      μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_extremalPosSlice h𝒳 α x)).const_mul _
  have h2 : Integrable (fun r ↦ (extremalNegSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_extremalNegSlice h𝒳 α x)
  rw [← hx_int, integral_congr_ae hx_ind, integral_add h1 h2, integral_const_mul,
    integral_indicator (measurableSet_extremalPosSlice h𝒳 α x),
    integral_indicator (measurableSet_extremalNegSlice h𝒳 α x),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- Slice normalization identity valid for every `α : ℝ` (including `α = 0`):
`μ.real Set.univ + (exp α - 1) * μ.real (extremalPosSlice 𝒳 α x) = 1` a.e. -/
theorem ae_add_sub_mul_posSlice_eq_one (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    ∀ᵐ x ∂(domainMeasure 𝒳),
      μ.real Set.univ + (Real.exp α - 1) * μ.real (extremalPosSlice 𝒳 α x) = 1 := by
  filter_upwards [hnorm, ae_ae_evalOp_mem_pair_of_extremal h𝒳 hsupp] with x hx_int hx
  have hind : (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) =ᵐ[μ]
      fun r ↦ 1 + (Real.exp α - 1) * (extremalPosSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r := by
    filter_upwards [hx] with r ⟨hre, hval⟩
    by_cases hpos : evalOp 𝒳 r.1 x = Real.exp α
    · have hmem : r ∈ extremalPosSlice 𝒳 α x := ⟨hre, hpos⟩
      simp [hpos, Set.indicator_of_mem hmem]
    · have h1 : evalOp 𝒳 r.1 x = 1 := hval.resolve_right hpos
      have hnot : r ∉ extremalPosSlice 𝒳 α x := fun h ↦ hpos h.2
      simp [h1, Set.indicator_of_notMem hnot]
  have hi2 : Integrable (fun r ↦ (Real.exp α - 1) *
      (extremalPosSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_extremalPosSlice h𝒳 α x)).const_mul _
  calc μ.real Set.univ + (Real.exp α - 1) * μ.real (extremalPosSlice 𝒳 α x)
      = (∫ _ : closedBallSet 𝒳 α, (1 : ℝ) ∂μ) +
          ∫ r, (Real.exp α - 1) *
            (extremalPosSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r ∂μ := by
        rw [integral_const, integral_const_mul,
          integral_indicator (measurableSet_extremalPosSlice h𝒳 α x), setIntegral_const,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    _ = ∫ r : closedBallSet 𝒳 α,
          (1 + (Real.exp α - 1) *
            (extremalPosSlice 𝒳 α x).indicator (fun _ ↦ (1 : ℝ)) r) ∂μ :=
        (integral_add (integrable_const _) hi2).symm
    _ = ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ := integral_congr_ae hind.symm
    _ = 1 := hx_int

/-- Pushforward of a measure on `closedBallSet 𝒳 α` to the ambient weak-* dual space. -/
noncomputable def ambientMeasureOfClosedBall (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    Measure (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :=
  μ.map Subtype.val

/-- Ambient pushforward preserves concentration on `extremalSet 𝒳 α` and total mass. -/
theorem ambientMeasureOfClosedBall_props (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α))
    (hsupp : μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0) :
    ambientMeasureOfClosedBall 𝒳 α μ (extremalSet 𝒳 α)ᶜ = 0 ∧
      ambientMeasureOfClosedBall 𝒳 α μ Set.univ = μ Set.univ := by
  have hm : Measurable (Subtype.val : closedBallSet 𝒳 α → _) := continuous_subtype_val.measurable
  refine ⟨?_, ?_⟩
  · rw [ambientMeasureOfClosedBall, Measure.map_apply hm (measurableSet_extremalSet 𝒳 α).compl]
    exact hsupp
  · rw [ambientMeasureOfClosedBall, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]

end ExtremalContinuousKernels

/-! ### 2. Continuous Factorization Proposition (`prop : factor ctn`) -/

section ContinuousFactorization
open scoped Papers.arxiv_2507_21769

variable {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {𝒵 : Type*}

/-- Any continuous `α`-LDP mechanism on a domain of positive measure has nonempty codomain `𝒵`. -/
theorem IsContAlphaLDP.nonempty_codomain {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0) (hq : IsContAlphaLDP 𝒳 q α) : Nonempty 𝒵 := by
  have hne : (ae (domainMeasure 𝒳)).NeBot := ae_neBot.mpr h𝒳_pos
  obtain ⟨x, hx⟩ := hq.2.2.1.exists
  by_contra hemp
  have : IsEmpty 𝒵 := not_nonempty_iff.mp hemp
  simp at hx

/-- Any continuous `α`-LDP mechanism on a domain of positive measure with countable codomain
automatically satisfies `0 ≤ α`. -/
theorem IsContAlphaLDP.nonneg_alpha [Countable 𝒵] {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0) (hq : IsContAlphaLDP 𝒳 q α) : 0 ≤ α := by
  have hne : (ae (domainMeasure 𝒳)).NeBot := ae_neBot.mpr h𝒳_pos
  have hex_z : ∃ z₀ : 𝒵, ¬ (∀ᵐ x ∂(domainMeasure 𝒳), q x z₀ = 0) := by
    by_contra hall
    push Not at hall
    obtain ⟨x, hx1, hx0⟩ := (hq.2.2.1.and (ae_all_iff.mpr hall)).exists
    have hsum0 : ∑' z : 𝒵, q x z = 0 := by simp [hx0]
    linarith
  obtain ⟨z₀, hz₀⟩ := hex_z
  have hsymm : ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ x' ∂(domainMeasure 𝒳),
      q x' z₀ ≤ Real.exp α * q x z₀ := by
    let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      { p | ¬ (q p.1 z₀ ≤ Real.exp α * q p.2 z₀) }
    have hS : MeasurableSet S :=
      (measurableSet_le ((hq.2.1 z₀).comp measurable_fst)
        (measurable_const.mul ((hq.2.1 z₀).comp measurable_snd))).compl
    have hprod : ((domainMeasure 𝒳).prod (domainMeasure 𝒳)) S = 0 := by
      rw [Measure.prod_apply hS]
      exact lintegral_eq_zero_of_ae_eq_zero ((hq.2.2.2 z₀).mono fun x hx ↦ ae_iff.mp hx)
    have hswap : ((domainMeasure 𝒳).prod (domainMeasure 𝒳)) (Prod.swap ⁻¹' S) = 0 := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS] at hprod
      exact hprod
    exact Measure.ae_ae_of_ae_prod (ae_iff.mpr hswap)
  have hA_ne : domainMeasure 𝒳 { x | 0 < q x z₀ } ≠ 0 := by
    intro h0
    apply hz₀
    have hae : ∀ᵐ x ∂(domainMeasure 𝒳), ¬ (0 < q x z₀) := ae_iff.mpr (by simpa using h0)
    exact hae.mono fun x hx ↦ le_antisymm (not_lt.mp hx) (hq.1 x z₀)
  have h_ex : ∃ x₁, 0 < q x₁ z₀ ∧
      (∀ᵐ x' ∂(domainMeasure 𝒳), q x₁ z₀ ≤ Real.exp α * q x' z₀) ∧
      (∀ᵐ x' ∂(domainMeasure 𝒳), q x' z₀ ≤ Real.exp α * q x₁ z₀) := by
    by_contra hnone
    have hnull : domainMeasure 𝒳 { x | 0 < q x z₀ } = 0 := by
      have hae : ∀ᵐ x ∂(domainMeasure 𝒳), ¬ (0 < q x z₀) := by
        filter_upwards [hq.2.2.2 z₀, hsymm] with x hx1 hx2 hpos
        exact hnone ⟨x, hpos, hx1, hx2⟩
      simpa using ae_iff.mp hae
    exact hA_ne hnull
  obtain ⟨x₁, hpos, h1, h2⟩ := h_ex
  obtain ⟨x', hx1, hx2⟩ := (h1.and h2).exists
  have hchain : 1 * q x₁ z₀ ≤ Real.exp (2 * α) * q x₁ z₀ := by
    rw [one_mul]
    calc q x₁ z₀ ≤ Real.exp α * q x' z₀ := hx1
      _ ≤ Real.exp α * (Real.exp α * q x₁ z₀) :=
          mul_le_mul_of_nonneg_left hx2 (Real.exp_pos α).le
      _ = Real.exp (2 * α) * q x₁ z₀ := by
          rw [← mul_assoc, ← Real.exp_add, two_mul]
  have h1le : 1 ≤ Real.exp (2 * α) := (mul_le_mul_iff_left₀ hpos).mp hchain
  have h2α : 0 ≤ 2 * α := Real.one_le_exp_iff.mp h1le
  linarith

/-- Essential infimum `\underline{q}(z) = \mathrm{ess\,inf}_{x \in \mathcal{X}} q_x(z)`
(`L1118`). -/
noncomputable def underlineQ (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (z : 𝒵) : ℝ :=
  sSup { c : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), c ≤ q x z }

/-- Definitional unfolding of `underlineQ`. -/
lemma underlineQ_def (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (z : 𝒵) :
    underlineQ 𝒳 q z = sSup { c : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), c ≤ q x z } := by rfl

private lemma bddAbove_underlineQ_set {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0) (hq : IsContAlphaLDP 𝒳 q α) (z : 𝒵) :
    BddAbove { c : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), c ≤ q x z } := by
  refine ⟨1, fun c hc ↦ ?_⟩
  have hne : (ae (domainMeasure 𝒳)).NeBot := ae_neBot.mpr h𝒳_pos
  obtain ⟨x, hx_sum, hcx⟩ := (hq.2.2.1.and hc).exists
  have hsumm : Summable (q x) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hx_sum
    exact zero_ne_one hx_sum
  have hle1 : q x z ≤ 1 := by
    rw [← hx_sum]
    exact hsumm.le_tsum z (fun z' _ ↦ hq.1 x z')
  exact hcx.trans hle1

/-- `0 ≤ underlineQ 𝒳 q z ≤ 1` under `IsContAlphaLDP`. -/
theorem underlineQ_mem_Icc {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0) (hq : IsContAlphaLDP 𝒳 q α) (z : 𝒵) :
    0 ≤ underlineQ 𝒳 q z ∧ underlineQ 𝒳 q z ≤ 1 := by
  have hbdd := bddAbove_underlineQ_set h𝒳_pos hq z
  have h0 : (0 : ℝ) ∈ { c : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), c ≤ q x z } :=
    show ∀ᵐ x ∂(domainMeasure 𝒳), (0 : ℝ) ≤ q x z from .of_forall fun x ↦ hq.1 x z
  refine ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun c hc ↦ ?_⟩
  have hne : (ae (domainMeasure 𝒳)).NeBot := ae_neBot.mpr h𝒳_pos
  obtain ⟨x, hx_sum, hcx⟩ := (hq.2.2.1.and hc).exists
  have hsumm : Summable (q x) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hx_sum
    exact zero_ne_one hx_sum
  exact hcx.trans (hx_sum ▸ hsumm.le_tsum z (fun z' _ ↦ hq.1 x z'))

/-- Almost-everywhere lower bound `underlineQ 𝒳 q z ≤ q x z`. -/
theorem ae_underlineQ_le {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (hq : IsContAlphaLDP 𝒳 q α) (z : 𝒵) :
    ∀ᵐ x ∂(domainMeasure 𝒳), underlineQ 𝒳 q z ≤ q x z := by
  have h0 : (0 : ℝ) ∈ { c : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), c ≤ q x z } :=
    show ∀ᵐ x ∂(domainMeasure 𝒳), (0 : ℝ) ≤ q x z from .of_forall fun x ↦ hq.1 x z
  have hstep : ∀ n : ℕ, ∀ᵐ x ∂(domainMeasure 𝒳),
      underlineQ 𝒳 q z - 1 / ((n : ℝ) + 1) ≤ q x z := fun n ↦ by
    have hlt : underlineQ 𝒳 q z - 1 / ((n : ℝ) + 1) < underlineQ 𝒳 q z := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨c, hc_mem, hlt_c⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hlt
    exact hc_mem.mono fun x hx ↦ hlt_c.le.trans hx
  filter_upwards [ae_all_iff.mpr hstep] with x hx
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  linarith [hx n]

/-- Almost-everywhere privacy upper bound `q x z ≤ exp α * underlineQ 𝒳 q z`. -/
theorem ae_le_exp_mul_underlineQ {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0) (hq : IsContAlphaLDP 𝒳 q α) (z : 𝒵) :
    ∀ᵐ x ∂(domainMeasure 𝒳), q x z ≤ Real.exp α * underlineQ 𝒳 q z := by
  have hbdd := bddAbove_underlineQ_set h𝒳_pos hq z
  filter_upwards [hq.2.2.2 z] with x hx
  have hmem : Real.exp (-α) * q x z ∈ { c : ℝ | ∀ᵐ x' ∂(domainMeasure 𝒳), c ≤ q x' z } := by
    filter_upwards [hx] with x' hx'
    have hmul := mul_le_mul_of_nonneg_left hx' (Real.exp_pos (-α)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hle : Real.exp (-α) * q x z ≤ underlineQ 𝒳 q z := le_csSup hbdd hmem
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos α).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- If `underlineQ 𝒳 q z = 0`, then `q x z = 0` for `domainMeasure 𝒳`-a.e. `x` (L580, L1120). -/
theorem ae_eq_zero_of_underlineQ_eq_zero {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (h𝒳_pos : domainMeasure 𝒳 ≠ 0) (hq : IsContAlphaLDP 𝒳 q α) {z : 𝒵}
    (hz : underlineQ 𝒳 q z = 0) :
    ∀ᵐ x ∂(domainMeasure 𝒳), q x z = 0 := by
  filter_upwards [ae_le_exp_mul_underlineQ h𝒳_pos hq z] with x hx
  rw [hz, mul_zero] at hx
  exact le_antisymm hx (hq.1 x z)

/-- Countable-output Markov kernel induced by `q : Ω → 𝒵 → ℝ` with fallback `Measure.dirac z₀`
outside the normalized nonnegative measurable locus. Unconditionally a Markov kernel. -/
noncomputable def countableKernel {Ω 𝒵 : Type*} [MeasurableSpace Ω] [Countable 𝒵]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (q : Ω → 𝒵 → ℝ) (z₀ : 𝒵) : Kernel Ω 𝒵 :=
  @dite _ (∀ z : 𝒵, Measurable fun ω ↦ q ω z) (Classical.propDecidable _)
    (fun hm ↦
      let S : Set Ω :=
        { ω | (∀ z : 𝒵, 0 ≤ q ω z) ∧ (∑' z : 𝒵, ENNReal.ofReal (q ω z)) = 1 }
      have hS : MeasurableSet S := by
        have hSeq : S = (⋂ z : 𝒵, { ω | (0 : ℝ) ≤ q ω z }) ∩
            { ω | (∑' z : 𝒵, ENNReal.ofReal (q ω z)) = 1 } := by
          ext ω; simp [S]
        rw [hSeq]
        exact (MeasurableSet.iInter fun z ↦ measurableSet_le measurable_const (hm z)).inter
          ((Measurable.tsum fun z ↦ (hm z).ennreal_ofReal) (measurableSet_singleton 1))
      ⟨fun ω ↦ @ite _ (ω ∈ S) (Classical.propDecidable _)
          (discretePMFMeasure (q ω)) (Measure.dirac z₀),
        Measure.measurable_of_measurable_coe _ fun s _ ↦ by
          have hcoe : (fun ω ↦ (@ite _ (ω ∈ S) (Classical.propDecidable _)
                (discretePMFMeasure (q ω)) (Measure.dirac z₀)) s) =
              fun ω ↦ @ite _ (ω ∈ S) (Classical.propDecidable _)
                (discretePMFMeasure (q ω) s) (Measure.dirac z₀ s) := by
            ext ω; split_ifs <;> rfl
          rw [hcoe]
          refine Measurable.ite hS ?_ measurable_const
          have hfun : (fun ω ↦ discretePMFMeasure (q ω) s) =
              fun ω ↦ ∑' z : 𝒵, s.indicator (fun z ↦ ENNReal.ofReal (q ω z)) z :=
            funext fun ω ↦ discretePMFMeasure_apply (q ω) s
          rw [hfun]
          refine Measurable.tsum fun z ↦ ?_
          by_cases hz : z ∈ s
          · simpa [Set.indicator_of_mem hz] using (hm z).ennreal_ofReal
          · simp [Set.indicator_of_notMem hz]⟩)
    (fun _ ↦ Kernel.const Ω (Measure.dirac z₀))

private lemma countableKernel_apply_of_meas {Ω 𝒵 : Type*} [MeasurableSpace Ω] [Countable 𝒵]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {q : Ω → 𝒵 → ℝ} (z₀ : 𝒵) (hm : ∀ z : 𝒵, Measurable fun ω ↦ q ω z) (ω : Ω) :
    countableKernel q z₀ ω =
      @ite _ ((∀ z : 𝒵, 0 ≤ q ω z) ∧ (∑' z : 𝒵, ENNReal.ofReal (q ω z)) = 1)
        (Classical.propDecidable _) (discretePMFMeasure (q ω)) (Measure.dirac z₀) := by
  dsimp only [countableKernel]
  rw [dite_eq_left hm]
  rfl

/-- `countableKernel q z₀` is unconditionally a Markov kernel. -/
scoped instance isMarkovKernel_countableKernel {Ω 𝒵 : Type*} [MeasurableSpace Ω] [Countable 𝒵]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (q : Ω → 𝒵 → ℝ) (z₀ : 𝒵) : IsMarkovKernel (countableKernel q z₀) := by
  by_cases hm : ∀ z : 𝒵, Measurable fun ω ↦ q ω z
  · refine ⟨fun ω ↦ ?_⟩
    rw [countableKernel_apply_of_meas z₀ hm ω]
    split_ifs with hω
    · refine ⟨?_⟩
      rw [discretePMFMeasure_apply]
      simpa only [Set.indicator_univ] using hω.2
    · infer_instance
  · refine ⟨fun ω ↦ ?_⟩
    have hk : countableKernel q z₀ = Kernel.const Ω (Measure.dirac z₀) := by
      dsimp only [countableKernel]
      rw [dite_eq_right hm]
    rw [congrArg (fun k : Kernel Ω 𝒵 ↦ k ω) hk]
    change IsProbabilityMeasure (Measure.dirac z₀)
    infer_instance

/-- Row evaluation of `countableKernel q z₀` at any normalized nonnegative point `ω`. -/
theorem countableKernel_apply_of_tsum_eq_one {Ω 𝒵 : Type*} [MeasurableSpace Ω] [Countable 𝒵]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {q : Ω → 𝒵 → ℝ} (z₀ : 𝒵) (hm : ∀ z : 𝒵, Measurable fun ω ↦ q ω z)
    {ω : Ω} (hnn : ∀ z : 𝒵, 0 ≤ q ω z) (hsum : ∑' z : 𝒵, q ω z = 1) :
    countableKernel q z₀ ω = discretePMFMeasure (q ω) := by
  have hsumm : Summable (q ω) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hsum
    exact zero_ne_one hsum
  have henn : (∑' z : 𝒵, ENNReal.ofReal (q ω z)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, hsum, ENNReal.ofReal_one]
  rw [countableKernel_apply_of_meas z₀ hm ω]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hnot ↦
    (hnot ⟨hnn, henn⟩).elim

/-- Singleton mass of `discretePMFMeasure p` on a countable space. -/
lemma discretePMFMeasure_singleton_countable [Countable 𝒵] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] (p : 𝒵 → ℝ) (z : 𝒵) :
    discretePMFMeasure p {z} = ENNReal.ofReal (p z) := by
  rw [discretePMFMeasure_apply]
  rw [tsum_eq_single z]
  · simp
  · intro z' hz'
    exact Set.indicator_of_notMem (by simpa using hz') _

/-- Almost-everywhere row evaluation of `countableKernel q z₀` for `IsContAlphaLDP 𝒳 q α`. -/
theorem ae_countableKernel_eq_discretePMFMeasure [Countable 𝒵] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ}
    (hq : IsContAlphaLDP 𝒳 q α) (z₀ : 𝒵) :
    ∀ᵐ x ∂(domainMeasure 𝒳), countableKernel q z₀ x = discretePMFMeasure (q x) :=
  hq.2.2.1.mono fun x hx ↦ countableKernel_apply_of_tsum_eq_one z₀ hq.2.1 (hq.1 x) hx

private lemma measure_ext_of_singleton_countable [Countable 𝒵] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] {μ ν : Measure 𝒵} (h : ∀ z : 𝒵, μ {z} = ν {z}) :
    μ = ν := by
  ext s _
  have hsub : s = ⋃ z ∈ s, ({z} : Set 𝒵) := (Set.biUnion_of_singleton s).symm
  rw [hsub, measure_biUnion (Set.to_countable s)
    (fun z₁ _ z₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun z _ ↦ measurableSet_singleton z),
    measure_biUnion (Set.to_countable s)
    (fun z₁ _ z₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun z _ ↦ measurableSet_singleton z)]
  exact tsum_congr fun z ↦ h z.1

/-- **Continuous Factorization Proposition (`prop : factor ctn`, L1097–1234)**:
Every continuous-domain `α`-LDP mechanism `q` from a nonempty open subset `𝒳 ⊆ ℝ^d` to a countable
output space `𝒵` factorizes through an extremal continuous mechanism `extremalContKernel 𝒳 α μ`
and a countable-output Markov kernel `q₂`, where `μ` is a finite Borel measure on
`closedBallSet 𝒳 α` concentrated on `extremalSet 𝒳 α` with `exp (-α) ≤ μ.real Set.univ ≤ 1` and
`extremalContNormalized 𝒳 α μ`. -/
theorem continuous_factorization [Countable 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {α : ℝ} (hq : IsContAlphaLDP 𝒳 q α) :
    ∃ (μ : Measure (closedBallSet 𝒳 α)) (q₂ : closedBallSet 𝒳 α → 𝒵 → ℝ),
      IsFiniteMeasure μ ∧
      μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      extremalContNormalized 𝒳 α μ ∧
      Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      (∀ r z, 0 ≤ q₂ r z) ∧
      (∀ z : 𝒵, Measurable fun r : closedBallSet 𝒳 α ↦ q₂ r z) ∧
      (∀ r : closedBallSet 𝒳 α, ∑' z : 𝒵, q₂ r z = 1) ∧
      (∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳),
        q x z = ∫ r : closedBallSet 𝒳 α, q₂ r z * evalOp 𝒳 r.1 x ∂μ) ∧
      (∀ z₀ : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳),
        (countableKernel q₂ z₀ ∘ₖ extremalContKernel 𝒳 α μ) x = countableKernel q z₀ x) ∧
      (∀ (z₀ : 𝒵) (P₀ : Measure (EuclideanSpace ℝ (Fin d))),
        P₀ ≪ domainMeasure 𝒳 →
        countableKernel q z₀ ∘ₘ P₀ =
          countableKernel q₂ z₀ ∘ₘ (extremalContKernel 𝒳 α μ ∘ₘ P₀)) := by
  classical
  have h𝒳 : MeasurableSet 𝒳 := h𝒳_open.measurableSet
  have h𝒳_pos : domainMeasure 𝒳 ≠ 0 := domainMeasure_ne_zero_of_isOpen_nonempty h𝒳_open h𝒳_ne
  have hα : 0 ≤ α := hq.nonneg_alpha h𝒳_pos
  have : Nonempty 𝒵 := hq.nonempty_codomain h𝒳_pos
  let z₁ : 𝒵 := Classical.arbitrary 𝒵
  let c : 𝒵 → ℝ := underlineQ 𝒳 q
  have hc_mem : ∀ z, 0 ≤ c z ∧ c z ≤ 1 := underlineQ_mem_Icc h𝒳_pos hq
  let u : 𝒵 → EuclideanSpace ℝ (Fin d) → ℝ := fun z x ↦
    if 0 < c z then q x z / c z else 1
  have hu_meas : ∀ z, Measurable (u z) := fun z ↦ by
    dsimp only [u]; split_ifs
    · exact (hq.2.1 z).div_const _
    · exact measurable_const
  have hu_bd : ∀ z, ∀ᵐ x ∂(domainMeasure 𝒳), 1 ≤ u z x ∧ u z x ≤ Real.exp α := fun z ↦ by
    by_cases hcz : 0 < c z
    · filter_upwards [ae_underlineQ_le hq z, ae_le_exp_mul_underlineQ h𝒳_pos hq z] with
        x hlo hhi
      simp only [u, hcz, ↓reduceIte]
      exact ⟨(one_le_div hcz).mpr hlo, (div_le_iff₀ hcz).mpr hhi⟩
    · exact .of_forall fun _ ↦ by simp only [u, hcz, ↓reduceIte]; exact ⟨le_rfl, Real.one_le_exp hα⟩
  have hq_eq_cu : ∀ z, ∀ᵐ x ∂(domainMeasure 𝒳), q x z = c z * u z x := fun z ↦ by
    by_cases hcz : 0 < c z
    · exact .of_forall fun x ↦ by
        simp only [u, hcz, ↓reduceIte]
        exact (mul_div_cancel₀ (q x z) hcz.ne').symm
    · have hc0 : c z = 0 := le_antisymm (not_lt.mp hcz) (hc_mem z).1
      filter_upwards [ae_eq_zero_of_underlineQ_eq_zero h𝒳_pos hq hc0] with x hx
      simp [hx, hc0]
  have hu_memLp : ∀ z, MemLp (u z) ∞ (domainMeasure 𝒳) := fun z ↦
    memLp_top_of_bound (hu_meas z).aestronglyMeasurable (Real.exp α)
      ((hu_bd z).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
        exact hx.2)
  let v : 𝒵 → WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) := fun z ↦
    toLpWeakDual 𝒳 (hu_memLp z).toLp
  have hv_mem : ∀ z, v z ∈ hyperrectSet 𝒳 α := fun z ↦ by
    rw [mem_hyperrectSet_iff]
    filter_upwards [hu_bd z, (hu_memLp z).coeFn_toLp] with x hbx hcoe
    rwa [ofLpWeakDual_toLpWeakDual, hcoe]
  let ι : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
    fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
  have hι_meas : Measurable ι :=
    (continuous_subtype_val.subtype_mk
      fun r ↦ hyperrectSet_subset_closedBallSet 𝒳 hα r.2).measurable
  have hchoq : ∀ z : 𝒵, ∃ μz : Measure (closedBallSet 𝒳 α),
      IsProbabilityMeasure μz ∧
      μz { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      gelfandIntegral μz (fun r : closedBallSet 𝒳 α ↦ r.1) = v z := fun z ↦ by
    obtain ⟨νz, hν_prob, hν_ext, hν_bary⟩ :=
      exists_choquet_measure_subtype_hyperrectSet 𝒳 α (hv_mem z)
    have hmap_prob : IsProbabilityMeasure (νz.map ι) :=
      ⟨by rw [Measure.map_apply hι_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ⟨νz.map ι, hmap_prob, ?_, ?_⟩
    · have hmeas_compl : MeasurableSet { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } :=
        (measurableSet_extremalSet 𝒳 α).compl.preimage continuous_subtype_val.measurable
      rw [Measure.map_apply hι_meas hmeas_compl]
      have hpre : ι ⁻¹' { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } =
          ((Subtype.val : hyperrectSet 𝒳 α → _) ⁻¹' extremalSet 𝒳 α)ᶜ := rfl
      rw [hpre]
      exact (prob_compl_eq_zero_iff
        ((measurableSet_extremalSet 𝒳 α).preimage continuous_subtype_val.measurable)).mpr hν_ext
    · have hsc : IsWeakStarScalarlyIntegrable (fun r : closedBallSet 𝒳 α ↦ r.1) (νz.map ι) :=
        isWeakStarScalarlyIntegrable_of_closedBallSet (νz.map ι) measurable_id
      apply WeakDual.ext; intro φ
      rw [gelfandIntegral_apply hsc φ]
      have hfm : AEStronglyMeasurable (fun t : closedBallSet 𝒳 α ↦ t.1 φ) (νz.map ι) :=
        ((WeakDual.eval_continuous φ).comp continuous_subtype_val).aestronglyMeasurable
      rw [integral_map hι_meas.aemeasurable hfm]
      exact (hν_bary φ).2
  choose μz hμz_prob hμz_ext hμz_gel using hchoq
  have hq_rep : ∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳),
      q x z = c z * ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μz z) := fun z ↦ by
    have hge := evalOp_gelfandIntegral_ae_eq h𝒳 (μz z) (by simp)
    rw [hμz_gel z] at hge
    filter_upwards [hq_eq_cu z, (hu_memLp z).coeFn_toLp, hge] with x hqcu hcoe ⟨h1, h2⟩
    have hvx : ofLpWeakDual 𝒳 (v z) x = u z x := by
      dsimp only [v]; rw [ofLpWeakDual_toLpWeakDual, hcoe]
    rw [hqcu, ← hvx, h1, h2]
  have hc_summ : Summable c ∧ ∑' z : 𝒵, c z ≤ 1 := by
    have hne : (ae (domainMeasure 𝒳)).NeBot := ae_neBot.mpr h𝒳_pos
    obtain ⟨x, hx_sum, hx_le⟩ :=
      (hq.2.2.1.and (ae_all_iff.mpr fun z ↦ ae_underlineQ_le hq z)).exists
    have hqs : Summable (q x) := by
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at hx_sum
      exact zero_ne_one hx_sum
    have hcs : Summable c :=
      Summable.of_nonneg_of_le (fun z ↦ (hc_mem z).1) (fun z ↦ hx_le z) hqs
    exact ⟨hcs, (hcs.tsum_le_tsum hx_le hqs).trans_eq hx_sum⟩
  let νz : 𝒵 → Measure (closedBallSet 𝒳 α) := fun z ↦ ENNReal.ofReal (c z) • μz z
  have hν_fin : ∀ z : 𝒵, IsFiniteMeasure (νz z) := fun z ↦
    ⟨by simp [νz, (hμz_prob z).measure_univ]⟩
  let μ : Measure (closedBallSet 𝒳 α) := Measure.sum νz
  have hμ_univ_le : μ Set.univ ≤ 1 := by
    rw [Measure.sum_apply_of_countable]
    have hterm : ∀ z : 𝒵, νz z Set.univ = ENNReal.ofReal (c z) := fun z ↦ by
      simp [νz, (hμz_prob z).measure_univ]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ (hc_mem z).1) hc_summ.1]
    exact (ENNReal.ofReal_le_ofReal hc_summ.2).trans_eq ENNReal.ofReal_one
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨hμ_univ_le.trans_lt (by norm_num : (1 : ℝ≥0∞) < ∞)⟩
  have hμ_ext : μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 := by
    rw [Measure.sum_apply_of_countable]
    refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    simp [νz, hμz_ext z]
  have hμ_ext_ae : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α := by
    rw [ae_iff]; exact hμ_ext
  have hμ_hyp_ae : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    hμ_ext_ae.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hμ_norm : extremalContNormalized 𝒳 α μ := by
    filter_upwards [hq.2.2.1, ae_all_iff.mpr hq_rep,
      ae_ae_evalOp_mem_Icc_of_hyperrect h𝒳 hμ_hyp_ae,
      ae_all_iff.mpr fun z ↦ ae_ae_evalOp_mem_Icc_of_hyperrect h𝒳
        ((ae_iff.mpr (hμz_ext z)).mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr)] with
      x hx_sum hx_rep hx_bd hx_bdz
    have hint_μ : Integrable (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) μ :=
      Integrable.of_bound ((measurable_evalOp h𝒳 α).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Real.exp α)
        (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_evalOp_le_exp r.2 x)
    have hnn_μ : 0 ≤ᵐ[μ] fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
      hx_bd.mono fun _ h ↦ by dsimp only [Pi.zero_apply]; linarith [h.1]
    have hlint : ∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (evalOp 𝒳 r.1 x) ∂μ = 1 := by
      rw [lintegral_sum_measure]
      have hterm : ∀ z : 𝒵,
          ∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (evalOp 𝒳 r.1 x) ∂(νz z) =
            ENNReal.ofReal (q x z) := fun z ↦ by
        have hint_z : Integrable (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) (μz z) :=
          Integrable.of_bound ((measurable_evalOp h𝒳 α).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Real.exp α)
            (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_evalOp_le_exp r.2 x)
        have hnn_z : 0 ≤ᵐ[μz z] fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
          (hx_bdz z).mono fun _ h ↦ by dsimp only [Pi.zero_apply]; linarith [h.1]
        rw [lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal hint_z hnn_z,
          ← ENNReal.ofReal_mul (hc_mem z).1, ← hx_rep z]
      simp_rw [hterm]
      have hqs : Summable (q x) := by
        by_contra hns
        rw [tsum_eq_zero_of_not_summable hns] at hx_sum
        exact zero_ne_one hx_sum
      rw [← ENNReal.ofReal_tsum_of_nonneg (hq.1 x) hqs, hx_sum, ENNReal.ofReal_one]
    have hof : ENNReal.ofReal (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_μ hnn_μ, hlint, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_μ) zero_le_one).mp hof
  have hmass := mass_bounds_of_extremalContNormalized h𝒳 h𝒳_pos hμ_hyp_ae hμ_norm
  have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hmass.1
  have hν_le : ∀ z : 𝒵, νz z ≤ μ := fun z ↦ Measure.le_sum νz z
  have hν_ac : ∀ z : 𝒵, νz z ≪ μ := fun z ↦ Measure.absolutelyContinuous_of_le (hν_le z)
  have hrn_sum : ∀ᵐ r ∂μ, (∑' z : 𝒵, (νz z).rnDeriv μ r) = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Measurable.tsum fun z ↦ Measure.measurable_rnDeriv (νz z) μ) measurable_const
      fun A hA _ ↦ ?_
    rw [lintegral_tsum fun z ↦ (Measure.measurable_rnDeriv (νz z) μ).aemeasurable.restrict]
    have hterm : ∀ z : 𝒵, ∫⁻ r in A, (νz z).rnDeriv μ r ∂μ = νz z A := fun z ↦
      Measure.setLIntegral_rnDeriv (hν_ac z) A
    simp_rw [hterm]
    rw [← Measure.sum_apply_of_countable, setLIntegral_const, one_mul]
  let goodR : Set (closedBallSet 𝒳 α) := { r | (∑' z : 𝒵, (νz z).rnDeriv μ r) = 1 }
  have hgoodR_meas : MeasurableSet goodR :=
    (Measurable.tsum fun z ↦ Measure.measurable_rnDeriv (νz z) μ) (measurableSet_singleton 1)
  let q₂ : closedBallSet 𝒳 α → 𝒵 → ℝ := fun r z ↦
    if r ∈ goodR then ((νz z).rnDeriv μ r).toReal else if z = z₁ then 1 else 0
  have hq2_nn : ∀ r z, 0 ≤ q₂ r z := fun r z ↦ by
    dsimp only [q₂]; split_ifs <;> [exact ENNReal.toReal_nonneg; norm_num; norm_num]
  have hq2_meas : ∀ z : 𝒵, Measurable fun r : closedBallSet 𝒳 α ↦ q₂ r z := fun z ↦
    Measurable.ite hgoodR_meas (Measure.measurable_rnDeriv (νz z) μ).ennreal_toReal
      measurable_const
  have hq2_sum : ∀ r : closedBallSet 𝒳 α, ∑' z : 𝒵, q₂ r z = 1 := fun r ↦ by
    by_cases hr : r ∈ goodR
    · have hne : ∀ z : 𝒵, (νz z).rnDeriv μ r ≠ ⊤ := fun z htop ↦ by
        have hle : (⊤ : ℝ≥0∞) ≤ ∑' z' : 𝒵, (νz z').rnDeriv μ r :=
          htop ▸ le_tsum (f := fun z' : 𝒵 ↦ (νz z').rnDeriv μ r) z
        have heq1 : (∑' z' : 𝒵, (νz z').rnDeriv μ r) = 1 := hr
        rw [heq1] at hle
        exact ENNReal.one_ne_top (top_unique hle)
      have htsum : (∑' z : 𝒵, ((νz z).rnDeriv μ r).toReal) =
          (∑' z : 𝒵, (νz z).rnDeriv μ r).toReal := (ENNReal.tsum_toReal_eq hne).symm
      have hfun : (fun z : 𝒵 ↦ q₂ r z) = fun z ↦ ((νz z).rnDeriv μ r).toReal :=
        funext fun z ↦ by simp [q₂, hr]
      rw [hfun, htsum, hr, ENNReal.toReal_one]
    · have hfun : (fun z : 𝒵 ↦ q₂ r z) = fun z ↦ if z = z₁ then (1 : ℝ) else 0 :=
        funext fun z ↦ by simp [q₂, hr]
      rw [hfun, tsum_ite_eq]
  have hq2_ae : ∀ z : 𝒵, (fun r ↦ q₂ r z) =ᵐ[μ] fun r ↦ ((νz z).rnDeriv μ r).toReal := fun z ↦
    hrn_sum.mono fun r hr ↦ by simp [q₂, goodR, hr]
  have hpt_fact : ∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳),
      q x z = ∫ r : closedBallSet 𝒳 α, q₂ r z * evalOp 𝒳 r.1 x ∂μ := fun z ↦ by
    have : IsFiniteMeasure (νz z) := hν_fin z
    filter_upwards [hq_rep z] with x hqx
    have h1 : ∫ r : closedBallSet 𝒳 α, q₂ r z * evalOp 𝒳 r.1 x ∂μ =
        ∫ r : closedBallSet 𝒳 α, ((νz z).rnDeriv μ r).toReal * evalOp 𝒳 r.1 x ∂μ :=
      integral_congr_ae ((hq2_ae z).mono fun r hr ↦ by
        dsimp only at hr ⊢; rw [hr])
    have h2 : ∫ r : closedBallSet 𝒳 α, ((νz z).rnDeriv μ r).toReal * evalOp 𝒳 r.1 x ∂μ =
        ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(νz z) :=
      integral_toReal_rnDeriv_mul (hν_ac z) (f := fun r ↦ evalOp 𝒳 r.1 x)
    have h3 : ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(νz z) =
        c z * ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μz z) := by
      simp only [νz, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hc_mem z).1]
    rw [h1, h2, h3, ← hqx]
  have hker_comp : ∀ z₀ : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳),
      (countableKernel q₂ z₀ ∘ₖ extremalContKernel 𝒳 α μ) x = countableKernel q z₀ x := fun z₀ ↦ by
    filter_upwards [ae_all_iff.mpr hpt_fact,
      ae_extremalContKernel_eq_withDensity_evalOp h𝒳 hμ_pos hμ_hyp_ae hμ_norm,
      ae_ae_evalOp_mem_Icc_of_hyperrect h𝒳 hμ_hyp_ae,
      ae_countableKernel_eq_discretePMFMeasure hq z₀] with x hx_fact hx_ker hx_bd hx_q
    rw [hx_q]
    refine measure_ext_of_singleton_countable fun z ↦ ?_
    have hm_ev : Measurable fun r : closedBallSet 𝒳 α ↦ ENNReal.ofReal (evalOp 𝒳 r.1 x) :=
      ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [Kernel.comp_apply, Measure.bind_apply (measurableSet_singleton z)
      (countableKernel q₂ z₀).aemeasurable, hx_ker,
      lintegral_withDensity_eq_lintegral_mul _ hm_ev
        ((countableKernel q₂ z₀).measurable_coe (measurableSet_singleton z))]
    have hrow : ∀ r : closedBallSet 𝒳 α,
        countableKernel q₂ z₀ r {z} = ENNReal.ofReal (q₂ r z) := fun r ↦ by
      rw [countableKernel_apply_of_tsum_eq_one z₀ hq2_meas (hq2_nn r) (hq2_sum r),
        discretePMFMeasure_singleton_countable]
    simp_rw [hrow]
    have hint : Integrable (fun r : closedBallSet 𝒳 α ↦ q₂ r z * evalOp 𝒳 r.1 x) μ := by
      refine Integrable.of_bound (((hq2_meas z).mul ((measurable_evalOp h𝒳 α).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable) (Real.exp α)
        (.of_forall fun r ↦ ?_)
      have hq2_le1 : q₂ r z ≤ 1 := by
        have hsumm : Summable (q₂ r) := by
          by_contra hns
          have h0 := tsum_eq_zero_of_not_summable hns
          linarith [hq2_sum r]
        exact (hsumm.le_tsum z fun z' _ ↦ hq2_nn r z').trans_eq (hq2_sum r)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq2_nn r z)]
      exact (mul_le_mul hq2_le1 (abs_evalOp_le_exp r.2 x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hprod_eq : (fun r : closedBallSet 𝒳 α ↦
        ENNReal.ofReal (evalOp 𝒳 r.1 x) * ENNReal.ofReal (q₂ r z)) =ᵐ[μ]
        fun r ↦ ENNReal.ofReal (q₂ r z * evalOp 𝒳 r.1 x) :=
      hx_bd.mono fun r hr ↦ by
        dsimp only; rw [mul_comm, ← ENNReal.ofReal_mul (hq2_nn r z)]
    have hnn_prod : 0 ≤ᵐ[μ] fun r : closedBallSet 𝒳 α ↦ q₂ r z * evalOp 𝒳 r.1 x :=
      hx_bd.mono fun r hr ↦ by
        dsimp only [Pi.zero_apply]; exact mul_nonneg (hq2_nn r z) (by linarith [hr.1])
    simp only [Pi.mul_apply]
    rw [lintegral_congr_ae hprod_eq, ← ofReal_integral_eq_lintegral_ofReal hint hnn_prod,
      ← hx_fact z, discretePMFMeasure_singleton_countable]
  have hbind_eq : ∀ (z₀ : 𝒵) (P₀ : Measure (EuclideanSpace ℝ (Fin d))),
      P₀ ≪ domainMeasure 𝒳 →
      countableKernel q z₀ ∘ₘ P₀ =
        countableKernel q₂ z₀ ∘ₘ (extremalContKernel 𝒳 α μ ∘ₘ P₀) := fun z₀ P₀ hP₀ ↦ by
    rw [Measure.bind_bind (extremalContKernel 𝒳 α μ).aemeasurable
      (countableKernel q₂ z₀).aemeasurable]
    exact (Measure.bind_congr_right (hP₀.ae_le (hker_comp z₀))).symm
  exact ⟨μ, q₂, hμ_fin, hμ_ext, hμ_norm, hmass.1, hmass.2, hq2_nn, hq2_meas, hq2_sum,
    hpt_fact, hker_comp, hbind_eq⟩

end ContinuousFactorization

end Papers.arxiv_2507_21769
