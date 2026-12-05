module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.LeverageSampling
public import Papers.arxiv_2501_01801.ChiSquaredProd
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Preliminaries for Coarse Leverage Score Estimation

This module formalizes the probabilistic and matrix-analytic building blocks for the recursive
CLMMPS (2015) coarse leverage score estimator (`CoarseLeverageScores.lean`) and the lazy John
ellipsoid algorithm (`LazyJohnEllipsoid.lean`):
1. Uniform `[0, 1]^n` Bernoulli thresholding (`unitCubeMeasure`, `bernoulliOfUniform`) and
   reusable Tonelli product-event / union-bound probability lemmas (`prod_event_measure_sub_ge`,
   `prob_iInter_fin_ge`).
2. Singular PSD spectral equivalence (`range_eq_of_isApproxLoewner`,
   `pseudoInverse_quad_approx_of_isApproxLoewner`) and rank-1 generalized leverage score bounds.
3. Single-trial coarse leverage score estimator (`coarseTrialEst`) and its Gaussian projection
   guarantee (`coarseTrialEst_bounds`, `coarseTrialEst_gauss_prob`).
4. Masked Bernoulli cardinality tail (`bernoulli_masked_card_tail`) and multi-trial CLMMPS
   Markov bound (`clmmps_multi_trial_markov`).
-/

public section

namespace Papers.arxiv_2501_01801

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix MatrixOrder NNReal

/-! ### Section 1: Uniform `[0, 1]^n` thresholding and Tonelli product-event lemma -/

/-- Uniform probability measure on `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitInterval : IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Product uniform probability measure on `[0, 1]^n`. -/
noncomputable def unitCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ unitIntervalMeasure

instance instIsProbabilityMeasureUnitCube (n : ℕ) : IsProbabilityMeasure (unitCubeMeasure n) := by
  unfold unitCubeMeasure
  exact Measure.pi.instIsProbabilityMeasure _

/-- Indicator Bernoulli vector obtained by thresholding `u : Fin n → ℝ` at `p : Fin n → ℝ`. -/
noncomputable def bernoulliOfUniform {n : ℕ} (p u : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ by classical exact decide (u i ≤ p i)

theorem measurable_bernoulliOfUniform_pair {n : ℕ} :
    Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ bernoulliOfUniform x.1 x.2) := by
  classical
  have hsingle : ∀ ω : Fin n → Bool,
      MeasurableSet ((fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ bernoulliOfUniform x.1 x.2) ⁻¹' {ω}) := by
    intro ω
    have hpre : (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ bernoulliOfUniform x.1 x.2) ⁻¹' {ω} =
        ⋂ i : Fin n, if ω i then {x : (Fin n → ℝ) × (Fin n → ℝ) | x.2 i ≤ x.1 i}
          else {x : (Fin n → ℝ) × (Fin n → ℝ) | ¬ (x.2 i ≤ x.1 i)} := by
      ext ⟨p, u⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff,
        bernoulliOfUniform]
      refine forall_congr' fun i ↦ ?_
      cases ω i
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, decide_eq_false_iff_not]
      · simp only [↓reduceIte, Set.mem_ofPred_eq, decide_eq_true_eq]
    rw [hpre]
    refine MeasurableSet.iInter fun i ↦ ?_
    have h1 : Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have h2 : Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    cases ω i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (measurableSet_le h1 h2).compl
    · simp only [↓reduceIte]
      exact measurableSet_le h1 h2
  intro s _
  have hdecomp : (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ bernoulliOfUniform x.1 x.2) ⁻¹' s =
      ⋃ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦ ω ∈ s),
        (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ bernoulliOfUniform x.1 x.2) ⁻¹' {ω} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨_, hω, heq⟩ ↦ heq ▸ hω⟩
  rw [hdecomp]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun ω _ ↦ hsingle ω

theorem measurable_bernoulliOfUniform {n : ℕ} (p : Fin n → ℝ) :
    Measurable (bernoulliOfUniform p) :=
  measurable_bernoulliOfUniform_pair.comp (measurable_const.prodMk measurable_id)

theorem unitCubeMeasure_preimage_bernoulliOfUniform {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (E : Set (Fin n → Bool)) :
    unitCubeMeasure n (bernoulliOfUniform p ⁻¹' E) = bernoulliSampleMeasure p E := by
  classical
  have hcoord : ∀ (i : Fin n) (b : Bool),
      unitIntervalMeasure (if b then {x : ℝ | x ≤ p i} else {x : ℝ | ¬ (x ≤ p i)}) =
        ENNReal.ofReal (if b then p i else 1 - p i) := by
    intro i b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, not_le]
      change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioi (p i)) = ENNReal.ofReal (1 - p i)
      rw [Measure.restrict_apply measurableSet_Ioi]
      have hinter : Set.Ioi (p i) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (p i) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        constructor
        · intro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · intro ⟨h1, h2⟩; exact ⟨h1, le_trans (hp0 i) h1.le, h2⟩
      rw [hinter, Real.volume_Ioc]
    · simp only [↓reduceIte]
      change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic (p i)) = ENNReal.ofReal (p i)
      rw [Measure.restrict_apply measurableSet_Iic]
      have hinter : Set.Iic (p i) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (p i) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · intro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 (hp1 i)⟩
      rw [hinter, Real.volume_Icc, sub_zero]
  have hsingle : ∀ ω : Fin n → Bool,
      unitCubeMeasure n (bernoulliOfUniform p ⁻¹' {ω}) =
        ENNReal.ofReal (bernoulliWeight p ω) := by
    intro ω
    have hpre : bernoulliOfUniform p ⁻¹' {ω} =
        Set.univ.pi fun i : Fin n ↦
          if ω i then {x : ℝ | x ≤ p i} else {x : ℝ | ¬ (x ≤ p i)} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff,
        bernoulliOfUniform]
      refine forall_congr' fun i ↦ ?_
      cases ω i
      · simp [decide_eq_false_iff_not]
      · simp [decide_eq_true_eq]
    rw [hpre, unitCubeMeasure, Measure.pi_pi]
    simp_rw [hcoord]
    rw [bernoulliWeight_eq, ENNReal.ofReal_prod_of_nonneg]
    intro i _
    cases ω i
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp1 i]
    · simp only [↓reduceIte]; exact hp0 i
  have hdecomp : bernoulliOfUniform p ⁻¹' E =
      ⋃ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦ ω ∈ E),
        bernoulliOfUniform p ⁻¹' {ω} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun hu ↦ ⟨bernoulliOfUniform p u, hu, rfl⟩, fun ⟨_, hω, heq⟩ ↦ heq ▸ hω⟩
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter (fun ω : Fin n → Bool ↦ ω ∈ E)) : Set (Fin n → Bool))
      (fun ω ↦ bernoulliOfUniform p ⁻¹' {ω}) := by
    intro ω₁ _ ω₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    exact hne (hu₁.symm.trans hu₂)
  rw [hdecomp, measure_biUnion_finset hdisj
    (fun ω _ ↦ (measurable_bernoulliOfUniform p) (MeasurableSet.of_discrete))]
  simp_rw [hsingle]
  rw [bernoulliSampleMeasure_apply hp0 hp1 E,
    ← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ bernoulliWeight_nonneg hp0 hp1 ω)]
  congr 1
  rw [← Finset.sum_filter]

theorem unitCubeMeasure_real_preimage_bernoulliOfUniform {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (E : Set (Fin n → Bool)) :
    (unitCubeMeasure n).real (bernoulliOfUniform p ⁻¹' E) =
      (bernoulliSampleMeasure p E).toReal := by
  rw [Measure.real, unitCubeMeasure_preimage_bernoulliOfUniform hp0 hp1 E]

/-- Reusable Tonelli union-bound probability lemma for product measures: if `μ.real A ≥ 1 - δ₁`
and for every `a ∈ A`, `ν.real {b | (a, b) ∈ E} ≥ 1 - δ₂`, then
`(μ.prod ν).real E ≥ 1 - (δ₁ + δ₂)`. -/
theorem prod_event_measure_sub_ge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} {E : Set (α × β)} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hμ : 1 - δ₁ ≤ μ.real A)
    (hν : ∀ a ∈ A, 1 - δ₂ ≤ ν.real {b | (a, b) ∈ E}) :
    1 - (δ₁ + δ₂) ≤ (μ.prod ν).real E := by
  by_cases hge1 : 1 ≤ δ₁ + δ₂
  · have hnn : 0 ≤ (μ.prod ν).real E := ENNReal.toReal_nonneg
    linarith
  · push Not at hge1
    have h1d1 : 0 ≤ 1 - δ₁ := by linarith
    have h1d2 : 0 ≤ 1 - δ₂ := by linarith
    rw [Measure.real]
    have hge_enn : ENNReal.ofReal (1 - δ₂) * μ A ≤ (μ.prod ν) E := by
      rw [Measure.prod_apply hE]
      have hle_int :
          ∫⁻ a, (A.indicator (fun _ ↦ ENNReal.ofReal (1 - δ₂))) a ∂μ ≤
          ∫⁻ a, ν (Prod.mk a ⁻¹' E) ∂μ := by
        refine lintegral_mono fun a ↦ ?_
        by_cases ha : a ∈ A
        · simp only [Set.indicator_of_mem ha]
          have hslice := hν a ha
          rw [Measure.real] at hslice
          exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hslice
        · simp [Set.indicator_of_notMem ha]
      refine le_trans ?_ hle_int
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
    have htoReal : (1 - δ₂) * (μ A).toReal ≤ ((μ.prod ν) E).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top (μ.prod ν) E) hge_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1d2] at h1
      exact h1
    rw [Measure.real] at hμ
    have hmul : (1 - δ₂) * (1 - δ₁) ≤ (1 - δ₂) * (μ A).toReal :=
      mul_le_mul_of_nonneg_left hμ h1d2
    nlinarith

/-- Finite union bound for `Fin r` events under a probability measure. -/
theorem prob_iInter_fin_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ} (E : Fin r → Set Ω) (hEm : ∀ j, MeasurableSet (E j))
    {δ : Fin r → ℝ} (hE : ∀ j, 1 - δ j ≤ μ.real (E j)) :
    1 - ∑ j : Fin r, δ j ≤ μ.real (⋂ j : Fin r, E j) := by
  have hcompl_eq : (⋂ j : Fin r, E j)ᶜ = ⋃ j : Fin r, (E j)ᶜ := Set.compl_iInter _
  have hbad : μ.real (⋂ j : Fin r, E j)ᶜ ≤ ∑ j : Fin r, δ j := by
    rw [hcompl_eq]
    calc μ.real (⋃ j : Fin r, (E j)ᶜ)
        ≤ ∑ j : Fin r, μ.real (E j)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ j : Fin r, δ j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hadd := probReal_add_probReal_compl (μ := μ) (hEm j)
          linarith [hE j]
  have hadd := probReal_add_probReal_compl (μ := μ) (MeasurableSet.iInter hEm)
  linarith

/-! ### Section 2: Singular PSD spectral equivalence and rank-1 leverage score bounds -/

/-- Cauchy–Schwarz inequality for any real positive semidefinite matrix `Q`. -/
theorem posSemidef_cauchy_schwarz {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (x y : Fin d → ℝ) :
    (x ⬝ᵥ (Q *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (Q *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) := by
  have hsymm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hcross : y ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have hquad : ∀ t : ℝ,
      0 ≤ (x ⬝ᵥ (Q *ᵥ x)) * t ^ 2 + 2 * (x ⬝ᵥ (Q *ᵥ y)) * t + (y ⬝ᵥ (Q *ᵥ y)) := by
    intro t
    have h0 := hQ.dotProduct_mulVec_nonneg (t • x + y)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross] at h0
    linarith
  have ha : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by simpa using hQ.dotProduct_mulVec_nonneg x
  by_cases ha0 : x ⬝ᵥ (Q *ᵥ x) = 0
  · have hb : x ⬝ᵥ (Q *ᵥ y) = 0 := by
      by_contra hne
      have hspec := hquad (-(y ⬝ᵥ (Q *ᵥ y) + 1) / (2 * (x ⬝ᵥ (Q *ᵥ y))))
      rw [ha0, zero_mul, zero_add] at hspec
      have h2 : 2 * (x ⬝ᵥ (Q *ᵥ y)) ≠ 0 := mul_ne_zero two_ne_zero hne
      rw [mul_div_cancel₀ _ h2] at hspec
      linarith
    rw [ha0, hb]; simp
  · have hapos : 0 < x ⬝ᵥ (Q *ᵥ x) := lt_of_le_of_ne ha (Ne.symm ha0)
    have hspec := hquad (-(x ⬝ᵥ (Q *ᵥ y)) / (x ⬝ᵥ (Q *ᵥ x)))
    have hmul := mul_nonneg hapos.le hspec
    have hrew : (x ⬝ᵥ (Q *ᵥ x)) * ((x ⬝ᵥ (Q *ᵥ x)) * (-(x ⬝ᵥ (Q *ᵥ y)) / (x ⬝ᵥ (Q *ᵥ x))) ^ 2 +
        2 * (x ⬝ᵥ (Q *ᵥ y)) * (-(x ⬝ᵥ (Q *ᵥ y)) / (x ⬝ᵥ (Q *ᵥ x))) + (y ⬝ᵥ (Q *ᵥ y))) =
        (x ⬝ᵥ (Q *ᵥ x)) * (y ⬝ᵥ (Q *ᵥ y)) - (x ⬝ᵥ (Q *ᵥ y)) ^ 2 := by
      field_simp [hapos.ne']; ring
    linarith

/-- For a real PSD matrix `Q`, `Q *ᵥ x = 0` iff `x ⬝ᵥ (Q *ᵥ x) = 0`. -/
theorem posSemidef_mulVec_eq_zero_iff {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (x : Fin d → ℝ) : Q *ᵥ x = 0 ↔ x ⬝ᵥ (Q *ᵥ x) = 0 := by
  constructor
  · intro h; simp [h]
  · intro h0
    have hsymm : Qᵀ = Q := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
    have hdot : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = 0 := by
      have hcs := posSemidef_cauchy_schwarz hQ x (Q *ᵥ x)
      rw [h0, zero_mul] at hcs
      have hcross : x ⬝ᵥ (Q *ᵥ (Q *ᵥ x)) = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
      rw [hcross] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    ext i
    have hsum : ∑ j : Fin d, (Q *ᵥ x) j ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    have hi : (Q *ᵥ x) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi

/-- Range characterization via the orthogonal kernel projection `1 - Q * Q⁺`. -/
theorem projKer_mulVec_eq_zero_iff {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (v : Fin d → ℝ) :
    (1 - Q * Q.covariancePseudoInverse) *ᵥ v = 0 ↔ ∀ x : Fin d → ℝ, Q *ᵥ x = 0 → v ⬝ᵥ x = 0 := by
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hP_symm : (Q * Q.covariancePseudoInverse)ᵀ = Q * Q.covariancePseudoInverse := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_covariancePseudoInverse Q
  have hcomm := (Matrix.commute_covariancePseudoInverse Q).eq
  have hmul : Q * Q.covariancePseudoInverse * Q = Q := Matrix.mul_covariancePseudoInverse_mul hQ
  have hidem : (Q * Q.covariancePseudoInverse) * (Q * Q.covariancePseudoInverse) =
      Q * Q.covariancePseudoInverse := by
    calc (Q * Q.covariancePseudoInverse) * (Q * Q.covariancePseudoInverse)
        = (Q * Q.covariancePseudoInverse * Q) * Q.covariancePseudoInverse := by
            simp [Matrix.mul_assoc]
      _ = Q * Q.covariancePseudoInverse := by rw [hmul]
  constructor
  · intro hv x hx
    have hveq : v = Q *ᵥ (Q.covariancePseudoInverse *ᵥ v) := by
      have h1 : v - (Q * Q.covariancePseudoInverse) *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv
      rw [Matrix.mulVec_mulVec]
      exact sub_eq_zero.mp h1
    rw [hveq, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm,
      dotProduct_comm, hx, dotProduct_zero]
  · intro horth
    set w : Fin d → ℝ := (1 - Q * Q.covariancePseudoInverse) *ᵥ v
    have hQw : Q *ᵥ w = 0 := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
      have h3 : Q * Q * Q.covariancePseudoInverse = Q := by
        calc Q * Q * Q.covariancePseudoInverse = Q * (Q * Q.covariancePseudoInverse) :=
              Matrix.mul_assoc _ _ _
          _ = Q * (Q.covariancePseudoInverse * Q) := by rw [hcomm]
          _ = Q * Q.covariancePseudoInverse * Q := (Matrix.mul_assoc _ _ _).symm
          _ = Q := hmul
      rw [h3, sub_self, Matrix.zero_mulVec]
    have hvw : v ⬝ᵥ w = 0 := horth w hQw
    have hww : w ⬝ᵥ w = 0 := by
      have hP2 : (1 - Q * Q.covariancePseudoInverse)ᵀ * (1 - Q * Q.covariancePseudoInverse) =
          1 - Q * Q.covariancePseudoInverse := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidem]
        abel
      calc w ⬝ᵥ w = v ⬝ᵥ (((1 - Q * Q.covariancePseudoInverse)ᵀ *
              (1 - Q * Q.covariancePseudoInverse)) *ᵥ v) := by
            symm
            dsimp only [w]
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = v ⬝ᵥ w := by rw [hP2]
        _ = 0 := hvw
    ext i
    have hsum : ∑ j : Fin d, w j ^ 2 = 0 := by simpa [dotProduct, sq] using hww
    have hi : w i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi

/-- If `IsApproxLoewner (1 / 2) Qtilde Q` for PSD `Q`, then `Qtilde` is PSD and has the exact
same range (and kernel projection `1 - Q * Q⁺`) as `Q`. -/
theorem range_eq_of_isApproxLoewner {d : ℕ} {Q Qtilde : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hlo : IsApproxLoewner (1 / 2) Qtilde Q) :
    Qtilde.PosSemidef ∧
    ∀ v : Fin d → ℝ,
      (1 - Q * Q.covariancePseudoInverse) *ᵥ v = 0 ↔
        (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ v = 0 := by
  have h1 := Matrix.le_iff.mp (isApproxLoewner_iff.mp hlo).1
  have h2 := Matrix.le_iff.mp (isApproxLoewner_iff.mp hlo).2
  have hQtilde_psd : Qtilde.PosSemidef := by
    have heq : Qtilde = (Qtilde - (1 - 1 / 2 : ℝ) • Q) + (1 - 1 / 2 : ℝ) • Q := by abel
    rw [heq]
    exact h1.add (hQ.smul (by norm_num))
  refine ⟨hQtilde_psd, fun v ↦ ?_⟩
  rw [projKer_mulVec_eq_zero_iff hQ v, projKer_mulVec_eq_zero_iff hQtilde_psd v]
  have hker : ∀ x : Fin d → ℝ, Q *ᵥ x = 0 ↔ Qtilde *ᵥ x = 0 := by
    intro x
    rw [posSemidef_mulVec_eq_zero_iff hQ, posSemidef_mulVec_eq_zero_iff hQtilde_psd]
    have hq1 := h1.dotProduct_mulVec_nonneg x
    have hq2 := h2.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hq1 hq2
    constructor <;> intro hx <;> linarith
  exact ⟨fun h x hx ↦ h x ((hker x).mpr hx), fun h x hx ↦ h x ((hker x).mp hx)⟩

/-- Pseudoinverse quadratic form equivalence for singular PSD matrices: if
`IsApproxLoewner (1 / 2) Qtilde Q` and `v ∈ range(Q)`, then
`(2 / 3) (vᵀ Q⁺ v) ≤ vᵀ Qtilde⁺ v ≤ 2 (vᵀ Q⁺ v)`. -/
theorem pseudoInverse_quad_approx_of_isApproxLoewner {d : ℕ} {Q Qtilde : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hlo : IsApproxLoewner (1 / 2) Qtilde Q) {v : Fin d → ℝ}
    (hv : (1 - Q * Q.covariancePseudoInverse) *ᵥ v = 0) :
    (2 / 3 : ℝ) * (v ⬝ᵥ (Q.covariancePseudoInverse *ᵥ v)) ≤
      v ⬝ᵥ (Qtilde.covariancePseudoInverse *ᵥ v) ∧
    v ⬝ᵥ (Qtilde.covariancePseudoInverse *ᵥ v) ≤
      2 * (v ⬝ᵥ (Q.covariancePseudoInverse *ᵥ v)) := by
  obtain ⟨hQt, hrange⟩ := range_eq_of_isApproxLoewner hQ hlo
  have hvt : (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ v = 0 := (hrange v).mp hv
  have hvQ : Q *ᵥ (Q.covariancePseudoInverse *ᵥ v) = v := by
    have h1 : v - (Q * Q.covariancePseudoInverse) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv
    rw [Matrix.mulVec_mulVec]
    exact (sub_eq_zero.mp h1).symm
  have hvQt : Qtilde *ᵥ (Qtilde.covariancePseudoInverse *ᵥ v) = v := by
    have h1 : v - (Qtilde * Qtilde.covariancePseudoInverse) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hvt
    rw [Matrix.mulVec_mulVec]
    exact (sub_eq_zero.mp h1).symm
  set x : Fin d → ℝ := Q.covariancePseudoInverse *ᵥ v
  set y : Fin d → ℝ := Qtilde.covariancePseudoInverse *ᵥ v
  have hxQ : x ⬝ᵥ (Q *ᵥ x) = v ⬝ᵥ x := by rw [hvQ, dotProduct_comm]
  have hyQt : y ⬝ᵥ (Qtilde *ᵥ y) = v ⬝ᵥ y := by rw [hvQt, dotProduct_comm]
  have hvx_nn : 0 ≤ v ⬝ᵥ x := by
    simpa [x] using (Matrix.posSemidef_covariancePseudoInverse Q).dotProduct_mulVec_nonneg v
  have hvy_nn : 0 ≤ v ⬝ᵥ y := by
    simpa [y] using (Matrix.posSemidef_covariancePseudoInverse Qtilde).dotProduct_mulVec_nonneg v
  have h1 := Matrix.le_iff.mp (isApproxLoewner_iff.mp hlo).1
  have h2 := Matrix.le_iff.mp (isApproxLoewner_iff.mp hlo).2
  constructor
  · have hcs := posSemidef_cauchy_schwarz hQt x y
    have hxy : x ⬝ᵥ (Qtilde *ᵥ y) = v ⬝ᵥ x := by rw [hvQt, dotProduct_comm]
    have hx_hi : x ⬝ᵥ (Qtilde *ᵥ x) ≤ (3 / 2 : ℝ) * (v ⬝ᵥ x) := by
      have hq := h2.dotProduct_mulVec_nonneg x
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hxQ] at hq
      linarith
    rw [hxy, hyQt] at hcs
    have hstep : (v ⬝ᵥ x) ^ 2 ≤ ((3 / 2 : ℝ) * (v ⬝ᵥ x)) * (v ⬝ᵥ y) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hx_hi hvy_nn)
    by_cases hx0 : v ⬝ᵥ x = 0
    · rw [hx0, mul_zero]; exact hvy_nn
    · have hxpos : 0 < v ⬝ᵥ x := lt_of_le_of_ne hvx_nn (Ne.symm hx0)
      nlinarith
  · have hcs := posSemidef_cauchy_schwarz hQ y x
    have hyx : y ⬝ᵥ (Q *ᵥ x) = v ⬝ᵥ y := by rw [hvQ, dotProduct_comm]
    have hy_hi : y ⬝ᵥ (Q *ᵥ y) ≤ 2 * (v ⬝ᵥ y) := by
      have hq := h1.dotProduct_mulVec_nonneg y
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hyQt] at hq
      linarith
    rw [hyx, hxQ] at hcs
    have hstep : (v ⬝ᵥ y) ^ 2 ≤ (2 * (v ⬝ᵥ y)) * (v ⬝ᵥ x) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hy_hi hvx_nn)
    by_cases hy0 : v ⬝ᵥ y = 0
    · rw [hy0]; linarith
    · have hypos : 0 < v ⬝ᵥ y := lt_of_le_of_ne hvy_nn (Ne.symm hy0)
      nlinarith

/-- If row `A i` is NOT in `range((maskRows A ω)ᵀ * (maskRows A ω))`, then its generalized
leverage score with respect to `maskRows A (Function.update ω i true)` equals `1`. -/
theorem leverageScore_maskRows_update_of_not_range {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (ω : Fin n → Bool) (i : Fin n)
    (hout : (1 - ((maskRows A ω)ᵀ * maskRows A ω) *
      ((maskRows A ω)ᵀ * maskRows A ω).covariancePseudoInverse) *ᵥ A i ≠ 0) :
    leverageScore (maskRows A (Function.update ω i true)) i = 1 := by
  set B : Matrix (Fin n) (Fin d) ℝ := maskRows A ω
  set B' : Matrix (Fin n) (Fin d) ℝ := maskRows A (Function.update ω i true)
  set Q : Matrix (Fin d) (Fin d) ℝ := Bᵀ * B
  have hQ : Q.PosSemidef := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hex : ∃ x : Fin d → ℝ, Q *ᵥ x = 0 ∧ A i ⬝ᵥ x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hout ((projKer_mulVec_eq_zero_iff hQ (A i)).mpr hall)
  rcases hex with ⟨x, hQx, hAix⟩
  have hBx : B *ᵥ x = 0 := by
    have hnorm : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
      have h1 : x ⬝ᵥ (Q *ᵥ x) = 0 := by simp [hQx]
      simpa [Q, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] using h1
    ext j
    have hsum : ∑ r : Fin n, (B *ᵥ x) r ^ 2 = 0 := by simpa [dotProduct, sq] using hnorm
    have hj : (B *ᵥ x) j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg _)).mp hsum j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  have hB'x_i : (B' *ᵥ x) i = A i ⬝ᵥ x := by simp [B', Matrix.mulVec, maskRows_apply]
  have hB'x_ne : ∀ j : Fin n, j ≠ i → (B' *ᵥ x) j = 0 := by
    intro j hji
    have hjB : (B *ᵥ x) j = 0 := congrFun hBx j
    simpa [B', B, Matrix.mulVec, maskRows_apply, Function.update, hji] using hjB
  have hB'x_nz : B' *ᵥ x ≠ 0 := fun h0 ↦ hAix (by rw [← hB'x_i, h0]; rfl)
  have hnormB' : (B' *ᵥ x) ⬝ᵥ (B' *ᵥ x) = (A i ⬝ᵥ x) ^ 2 := by
    rw [dotProduct, Finset.sum_eq_single i]
    · rw [hB'x_i, sq]
    · intro j _ hji; simp [hB'x_ne j hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  refine le_antisymm (leverageScore_le_one B' i) ?_
  rw [leverageScore_eq_sSup B' i]
  have hbdd : BddAbove {r : ℝ | ∃ y : Fin d → ℝ, B' *ᵥ y ≠ 0 ∧
      r = (B' *ᵥ y) i ^ 2 / ((B' *ᵥ y) ⬝ᵥ (B' *ᵥ y))} := by
    refine ⟨1, ?_⟩
    rintro r ⟨y, hBy, rfl⟩
    have hdot_sq : (B' *ᵥ y) ⬝ᵥ (B' *ᵥ y) = ∑ j : Fin n, (B' *ᵥ y) j ^ 2 := by
      simp [dotProduct, sq]
    have hpos : 0 < (B' *ᵥ y) ⬝ᵥ (B' *ᵥ y) := by
      have hex' : ∃ j, (B' *ᵥ y) j ≠ 0 := by
        by_contra h; push Not at h; exact hBy (funext h)
      rcases hex' with ⟨j0, hj0⟩
      rw [hdot_sq]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
    rw [div_le_one hpos, hdot_sq]
    exact Finset.single_le_sum (f := fun j ↦ (B' *ᵥ y) j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hmem : (1 : ℝ) ∈ {r : ℝ | ∃ y : Fin d → ℝ, B' *ᵥ y ≠ 0 ∧
      r = (B' *ᵥ y) i ^ 2 / ((B' *ᵥ y) ⬝ᵥ (B' *ᵥ y))} := by
    refine ⟨x, hB'x_nz, ?_⟩
    rw [hB'x_i, hnormB', div_self (sq_pos_of_ne_zero hAix).ne']
  exact le_csSup hbdd hmem

/-- If row `A i` lies in `range((maskRows A ω)ᵀ * (maskRows A ω))`, then setting
`t = A i ⬝ᵥ (Q⁺ *ᵥ A i)`, we have
`t / (1 + t) ≤ leverageScore (maskRows A (Function.update ω i true)) i ≤ min 1 t`. -/
theorem leverageScore_maskRows_update_of_range {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (ω : Fin n → Bool) (i : Fin n)
    (hin : (1 - ((maskRows A ω)ᵀ * maskRows A ω) *
      ((maskRows A ω)ᵀ * maskRows A ω).covariancePseudoInverse) *ᵥ A i = 0) :
    let Q : Matrix (Fin d) (Fin d) ℝ := (maskRows A ω)ᵀ * maskRows A ω
    let t : ℝ := A i ⬝ᵥ (Q.covariancePseudoInverse *ᵥ A i)
    t / (1 + t) ≤ leverageScore (maskRows A (Function.update ω i true)) i ∧
    leverageScore (maskRows A (Function.update ω i true)) i ≤ min 1 t := by
  intro Q t
  set B : Matrix (Fin n) (Fin d) ℝ := maskRows A ω
  set B' : Matrix (Fin n) (Fin d) ℝ := maskRows A (Function.update ω i true)
  have hQ : Q.PosSemidef := by
    simpa [Q, B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hvQ : Q *ᵥ (Q.covariancePseudoInverse *ᵥ A i) = A i := by
    have h1 : A i - (Q * Q.covariancePseudoInverse) *ᵥ A i = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hin
    rw [Matrix.mulVec_mulVec]
    exact (sub_eq_zero.mp h1).symm
  have ht_nn : 0 ≤ t := by
    simpa [t] using (Matrix.posSemidef_covariancePseudoInverse Q).dotProduct_mulVec_nonneg (A i)
  have hquad_B : ∀ x : Fin d → ℝ, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := fun x ↦ by
    symm
    dsimp only [Q, B]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdot_sq : ∀ (v : Fin n → ℝ), v ⬝ᵥ v = ∑ j : Fin n, v j ^ 2 := fun v ↦ by
    simp [dotProduct, sq]
  have hnorm_ge : ∀ x : Fin d → ℝ, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ (B' *ᵥ x) ⬝ᵥ (B' *ᵥ x) := by
    intro x
    rw [hdot_sq, hdot_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [B, B', Matrix.mulVec, maskRows_apply, Function.update_self, ↓reduceIte]
      split_ifs
      · exact le_refl _
      · simp [sq_nonneg]
    · simp [B, B', Matrix.mulVec, maskRows_apply, Function.update, hji]
  have hnorm_le : ∀ x : Fin d → ℝ,
      (B' *ᵥ x) ⬝ᵥ (B' *ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) + (A i ⬝ᵥ x) ^ 2 := by
    intro x
    rw [hdot_sq, hdot_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (B' *ᵥ x) j ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (B *ᵥ x) j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [B, B', Matrix.mulVec, maskRows_apply, Function.update, hji]
    have hi' : (B' *ᵥ x) i ^ 2 = (A i ⬝ᵥ x) ^ 2 := by simp [B', Matrix.mulVec, maskRows_apply]
    have hi_nn : 0 ≤ (B *ᵥ x) i ^ 2 := sq_nonneg _
    linarith
  constructor
  · by_cases ht0 : t = 0
    · rw [ht0, zero_div]; exact leverageScore_nonneg B' i
    · have htpos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      set x : Fin d → ℝ := Q.covariancePseudoInverse *ᵥ A i
      have hAix : A i ⬝ᵥ x = t := rfl
      have hB'xi : (B' *ᵥ x) i = t := by
        simp only [B', Matrix.mulVec, maskRows_apply, Function.update_self, ↓reduceIte]
        exact hAix
      have hB'x_nz : B' *ᵥ x ≠ 0 := fun h0 ↦ htpos.ne' (by rw [← hB'xi, h0]; rfl)
      have hB'x_pos : 0 < (B' *ᵥ x) ⬝ᵥ (B' *ᵥ x) := by
        rw [hdot_sq]
        exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
          ⟨i, Finset.mem_univ i, by rw [hB'xi]; exact sq_pos_of_ne_zero htpos.ne'⟩
      have hden_le : (B' *ᵥ x) ⬝ᵥ (B' *ᵥ x) ≤ t * (1 + t) := by
        have h1 := hnorm_le x
        rw [hquad_B x, hvQ, dotProduct_comm x (A i), hAix] at h1
        linarith
      rw [leverageScore_eq_sSup B' i]
      have hbdd : BddAbove {r : ℝ | ∃ y : Fin d → ℝ, B' *ᵥ y ≠ 0 ∧
          r = (B' *ᵥ y) i ^ 2 / ((B' *ᵥ y) ⬝ᵥ (B' *ᵥ y))} := by
        refine ⟨1, ?_⟩
        rintro r ⟨y, hBy, rfl⟩
        have hpos : 0 < (B' *ᵥ y) ⬝ᵥ (B' *ᵥ y) := by
          have hex' : ∃ j, (B' *ᵥ y) j ≠ 0 := by
            by_contra h; push Not at h; exact hBy (funext h)
          rcases hex' with ⟨j0, hj0⟩
          rw [hdot_sq]
          exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
            ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
        rw [div_le_one hpos, hdot_sq]
        exact Finset.single_le_sum (f := fun j ↦ (B' *ᵥ y) j ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hmem : (B' *ᵥ x) i ^ 2 / ((B' *ᵥ x) ⬝ᵥ (B' *ᵥ x)) ∈
          {r : ℝ | ∃ y : Fin d → ℝ, B' *ᵥ y ≠ 0 ∧
            r = (B' *ᵥ y) i ^ 2 / ((B' *ᵥ y) ⬝ᵥ (B' *ᵥ y))} := ⟨x, hB'x_nz, rfl⟩
      refine le_trans ?_ (le_csSup hbdd hmem)
      rw [hB'xi]
      calc t / (1 + t) = t ^ 2 / (t * (1 + t)) := by
            field_simp [htpos.ne', (show 0 < 1 + t by linarith).ne']
        _ ≤ t ^ 2 / ((B' *ᵥ x) ⬝ᵥ (B' *ᵥ x)) :=
            div_le_div_of_nonneg_left (sq_nonneg t) hB'x_pos hden_le
  · refine le_min (leverageScore_le_one B' i) ?_
    rw [leverageScore_eq_sSup B' i]
    set S : Set ℝ := {r : ℝ | ∃ y : Fin d → ℝ, B' *ᵥ y ≠ 0 ∧
      r = (B' *ᵥ y) i ^ 2 / ((B' *ᵥ y) ⬝ᵥ (B' *ᵥ y))}
    by_cases hne : S.Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨y, hBy, rfl⟩
      have hpos : 0 < (B' *ᵥ y) ⬝ᵥ (B' *ᵥ y) := by
        have hex' : ∃ j, (B' *ᵥ y) j ≠ 0 := by
          by_contra h; push Not at h; exact hBy (funext h)
        rcases hex' with ⟨j0, hj0⟩
        rw [hdot_sq]
        exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
          ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
      rw [div_le_iff₀ hpos]
      have hnum : (B' *ᵥ y) i ^ 2 = ((Q.covariancePseudoInverse *ᵥ A i) ⬝ᵥ (Q *ᵥ y)) ^ 2 := by
        have hi : (B' *ᵥ y) i = A i ⬝ᵥ y := by simp [B', Matrix.mulVec, maskRows_apply]
        have hdot_eq : A i ⬝ᵥ y = (Q.covariancePseudoInverse *ᵥ A i) ⬝ᵥ (Q *ᵥ y) := by
          calc A i ⬝ᵥ y = (Q *ᵥ (Q.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ y := by rw [hvQ]
            _ = y ⬝ᵥ (Q *ᵥ (Q.covariancePseudoInverse *ᵥ A i)) := dotProduct_comm _ _
            _ = (Q *ᵥ y) ⬝ᵥ (Q.covariancePseudoInverse *ᵥ A i) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm]
            _ = (Q.covariancePseudoInverse *ᵥ A i) ⬝ᵥ (Q *ᵥ y) := dotProduct_comm _ _
        rw [hi, hdot_eq]
      have hcs := posSemidef_cauchy_schwarz hQ (Q.covariancePseudoInverse *ᵥ A i) y
      have hleft : (Q.covariancePseudoInverse *ᵥ A i) ⬝ᵥ
          (Q *ᵥ (Q.covariancePseudoInverse *ᵥ A i)) = t := by
        rw [hvQ, dotProduct_comm]
      rw [hleft, ← hquad_B y] at hcs
      rw [hnum]
      exact le_trans hcs (mul_le_mul_of_nonneg_left (hnorm_ge y) ht_nn)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact ht_nn

/-- For any nonzero vector `v : Fin d → ℝ`, the hyperplane `{g | g ⬝ᵥ v = 0}` has measure zero
under the standard Gaussian measure on `Fin d → ℝ`. -/
theorem gaussianVec_hyperplane_measure_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) {g : Fin d → ℝ | g ⬝ᵥ v = 0} = 0 := by
  have hv_pos : 0 < v ⬝ᵥ v := by
    have hex : ∃ j : Fin d, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    rcases hex with ⟨j0, hj0⟩
    have hdot_sq : v ⬝ᵥ v = ∑ j : Fin d, v j ^ 2 := by simp [dotProduct, sq]
    rw [hdot_sq]
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
  have hnn : Real.toNNReal (v ⬝ᵥ v) ≠ 0 := by
    intro h0
    have : v ⬝ᵥ v ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  have hlaw := (hasLaw_dotProduct_pi_gaussianReal v).map_eq
  have hmeas : Measurable (fun g : Fin d → ℝ ↦ g ⬝ᵥ v) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  have hpre : {g : Fin d → ℝ | g ⬝ᵥ v = 0} = (fun g : Fin d → ℝ ↦ g ⬝ᵥ v) ⁻¹' ({0} : Set ℝ) := rfl
  rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0), hlaw]
  rw [gaussianReal_of_var_ne_zero 0 hnn, withDensity_apply _ (measurableSet_singleton 0)]
  simp

/-! ### Section 3: Single-trial coarse estimator and Gaussian projection analysis -/

/-- Number of active (`true`) coordinates of a Boolean mask `mask : Fin n → Bool`. -/
def activeCount {n : ℕ} (mask : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ mask i = true).card

theorem activeCount_eq {n : ℕ} (mask : Fin n → Bool) :
    activeCount mask = (Finset.univ.filter fun i : Fin n ↦ mask i = true).card := by rfl

theorem activeCount_le {n : ℕ} (mask : Fin n → Bool) : activeCount mask ≤ n := by
  unfold activeCount
  calc (Finset.univ.filter fun i : Fin n ↦ mask i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

theorem activeCount_const_true (n : ℕ) : activeCount (fun _ : Fin n ↦ true) = n := by
  unfold activeCount
  simp

theorem measurable_activeCount (n : ℕ) : Measurable (activeCount (n := n)) := by
  have heq : (activeCount (n := n)) = fun mask : Fin n → Bool ↦
      ∑ i : Fin n, if mask i = true then (1 : ℕ) else 0 := by
    funext mask
    unfold activeCount
    rw [Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const

/-- Single-trial coarse leverage score estimate from a spectral sketch `Qtilde` of a uniform
subsample of `maskRows M mask`, a `k × d` Gaussian JL matrix `G`, and a `d`-dimensional Gaussian
kernel-test vector `g`. -/
noncomputable def coarseTrialEst {n d k : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (mask : Fin n → Bool) (Qtilde : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin k) (Fin d) ℝ) (g : Fin d → ℝ) (θ₁ : ℝ) (i : Fin n) : ℝ :=
  if mask i then
    let Qpinv : Matrix (Fin d) (Fin d) ℝ := Qtilde.covariancePseudoInverse
    let Pperp : Matrix (Fin d) (Fin d) ℝ := 1 - Qtilde * Qpinv
    let C : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Qpinv
    if g ⬝ᵥ (Pperp *ᵥ M i) ≠ 0 then 1
    else min 1 (2 * (n : ℝ) ^ θ₁ * ((G *ᵥ (C *ᵥ M i)) ⬝ᵥ (G *ᵥ (C *ᵥ M i))))
  else 0

theorem coarseTrialEst_nonneg {n d k : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (mask : Fin n → Bool) (Qtilde : Matrix (Fin d) (Fin d) ℝ)
    (G : Matrix (Fin k) (Fin d) ℝ) (g : Fin d → ℝ) (θ₁ : ℝ) (i : Fin n) :
    0 ≤ coarseTrialEst M mask Qtilde G g θ₁ i := by
  unfold coarseTrialEst
  dsimp only
  by_cases hm : mask i = true
  · rw [ite_eq_left hm]
    by_cases hg : g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0
    · rw [ite_eq_left hg]; exact zero_le_one
    · rw [ite_eq_right hg]
      refine le_min zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg
        (Nat.cast_nonneg n) _)) ?_)
      exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _
  · rw [ite_eq_right hm]

theorem measurable_matrix_entry {m₁ m₂ : ℕ} (r : Fin m₁) (c : Fin m₂) :
    Measurable (fun M : Matrix (Fin m₁) (Fin m₂) ℝ ↦ M r c) :=
  (measurable_pi_apply c).comp (measurable_pi_apply r)

theorem measurable_sqrt_covariancePseudoInverse (d : ℕ) :
    Measurable (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ CFC.sqrt Q.covariancePseudoInverse) := by
  have heq : (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ CFC.sqrt Q.covariancePseudoInverse) =
      (cfc Real.sqrt) ∘ Matrix.covariancePseudoInverse := by
    funext Q
    simp only [Function.comp_apply]
    rw [CFC.sqrt_eq_real_sqrt Q.covariancePseudoInverse
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_covariancePseudoInverse Q)),
      cfcₙ_eq_cfc]
  rw [heq]
  exact (TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp
    Matrix.measurable_covariancePseudoInverse

theorem measurable_leverageScore_maskRows {n d : ℕ} (mask : Fin n → Bool) :
    Measurable (fun M : Matrix (Fin n) (Fin d) ℝ ↦
      fun i : Fin n ↦ leverageScore (maskRows M mask) i) := by
  have hm_row : ∀ (i : Fin n) (c : Fin d),
      Measurable (fun M : Matrix (Fin n) (Fin d) ℝ ↦ maskRows M mask i c) := fun i c ↦ by
    by_cases h : mask i = true
    · have heq : (fun M : Matrix (Fin n) (Fin d) ℝ ↦ maskRows M mask i c) =
          fun M ↦ M i c := by funext M; simp [maskRows_apply, h]
      rw [heq]; exact measurable_matrix_entry i c
    · have hf : mask i = false := Bool.eq_false_iff.mpr h
      have heq : (fun M : Matrix (Fin n) (Fin d) ℝ ↦ maskRows M mask i c) =
          fun _ ↦ (0 : ℝ) := by funext M; simp [maskRows_apply, hf]
      rw [heq]; exact measurable_const
  have hm_gram : Measurable (fun M : Matrix (Fin n) (Fin d) ℝ ↦
      (maskRows M mask)ᵀ * maskRows M mask) := by
    refine Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun i _ ↦ (hm_row i r).mul (hm_row i c)
  have hm_pinv : Measurable (fun M : Matrix (Fin n) (Fin d) ℝ ↦
      ((maskRows M mask)ᵀ * maskRows M mask).covariancePseudoInverse) :=
    Matrix.measurable_covariancePseudoInverse.comp hm_gram
  refine Measurable.of_eval fun i ↦ ?_
  have hrew : (fun M : Matrix (Fin n) (Fin d) ℝ ↦ leverageScore (maskRows M mask) i) =
      fun M ↦ maskRows M mask i ⬝ᵥ
        (((maskRows M mask)ᵀ * maskRows M mask).covariancePseudoInverse *ᵥ
          maskRows M mask i) := by
    funext M
    have h := leverageScore_weighted (maskRows M mask) (w := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) i
    have h1 : Matrix.diagonal (fun _ : Fin n ↦ Real.sqrt (1 : ℝ)) * maskRows M mask =
        maskRows M mask := by simp [Matrix.diagonal_one]
    have h2 : weightedGram (maskRows M mask) (fun _ ↦ (1 : ℝ)) =
        (maskRows M mask)ᵀ * maskRows M mask := by
      rw [weightedGram_eq_sqrt_transpose_mul _ (fun _ ↦ zero_le_one), h1]
    simpa [h1, h2] using h
  rw [hrew]
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun r _ ↦
    (hm_row i r).mul (Finset.measurable_sum _ fun c _ ↦
      ((measurable_matrix_entry r c).comp hm_pinv).mul (hm_row i c))

theorem measurable_coarseTrialEst_joint {n d k : ℕ} (mask : Fin n → Bool) (θ₁ : ℝ) :
    Measurable (fun x : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ×
        Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ) ↦
      coarseTrialEst x.1 mask x.2.1 x.2.2.1 x.2.2.2 θ₁) := by
  classical
  let Dom := Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ×
    Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ)
  refine Measurable.of_eval fun i ↦ ?_
  unfold coarseTrialEst
  by_cases hm : mask i = true
  · simp only [hm, ↓reduceIte]
    have hQ : Measurable (fun x : Dom ↦ x.2.1) := measurable_fst.comp measurable_snd
    have hpinv : Measurable (fun x : Dom ↦ x.2.1.covariancePseudoInverse) :=
      Matrix.measurable_covariancePseudoInverse.comp hQ
    have hPperp_entry : ∀ r c : Fin d, Measurable (fun x : Dom ↦
        (1 - x.2.1 * x.2.1.covariancePseudoInverse) r c) := by
      intro r c
      have h2 : Measurable (fun x : Dom ↦ (x.2.1 * x.2.1.covariancePseudoInverse) r c) := by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun j _ ↦
          ((measurable_matrix_entry r j).comp hQ).mul ((measurable_matrix_entry j c).comp hpinv)
      exact measurable_const.sub h2
    have hdot_g : Measurable (fun x : Dom ↦
        x.2.2.2 ⬝ᵥ ((1 - x.2.1 * x.2.1.covariancePseudoInverse) *ᵥ x.1 i)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum _ fun r _ ↦ ?_
      have hg : Measurable (fun x : Dom ↦ x.2.2.2 r) :=
        (measurable_pi_apply r).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hp : Measurable (fun x : Dom ↦
          ∑ c : Fin d, (1 - x.2.1 * x.2.1.covariancePseudoInverse) r c * x.1 i c) :=
        Finset.measurable_sum _ fun c _ ↦
          (hPperp_entry r c).mul ((measurable_matrix_entry i c).comp measurable_fst)
      exact hg.mul hp
    have hsqrt : Measurable (fun x : Dom ↦ CFC.sqrt x.2.1.covariancePseudoInverse) :=
      (measurable_sqrt_covariancePseudoInverse d).comp hQ
    have hG_entry : ∀ (r : Fin k), Measurable (fun x : Dom ↦
        (x.2.2.1 *ᵥ (CFC.sqrt x.2.1.covariancePseudoInverse *ᵥ x.1 i)) r) := by
      intro r
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hG : Measurable (fun x : Dom ↦ x.2.2.1 r j) :=
        (measurable_matrix_entry r j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hC : Measurable (fun x : Dom ↦
          ∑ c : Fin d, CFC.sqrt x.2.1.covariancePseudoInverse j c * x.1 i c) :=
        Finset.measurable_sum _ fun c _ ↦
          ((measurable_matrix_entry j c).comp hsqrt).mul
            ((measurable_matrix_entry i c).comp measurable_fst)
      exact hG.mul hC
    have hnorm : Measurable (fun x : Dom ↦
        min 1 (2 * (n : ℝ) ^ θ₁ *
          ((x.2.2.1 *ᵥ (CFC.sqrt x.2.1.covariancePseudoInverse *ᵥ x.1 i)) ⬝ᵥ
            (x.2.2.1 *ᵥ (CFC.sqrt x.2.1.covariancePseudoInverse *ᵥ x.1 i))))) := by
      have hsq : Measurable (fun x : Dom ↦
          (x.2.2.1 *ᵥ (CFC.sqrt x.2.1.covariancePseudoInverse *ᵥ x.1 i)) ⬝ᵥ
            (x.2.2.1 *ᵥ (CFC.sqrt x.2.1.covariancePseudoInverse *ᵥ x.1 i))) :=
        Finset.measurable_sum _ fun r _ ↦ (hG_entry r).mul (hG_entry r)
      exact measurable_const.min (measurable_const.mul hsq)
    exact Measurable.ite (measurableSet_eq_fun hdot_g measurable_const).compl
      measurable_const hnorm
  · have hf : mask i = false := Bool.eq_false_iff.mpr hm
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact measurable_const

theorem measurable_coarseTrialEst {n d k : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (mask : Fin n → Bool) (θ₁ : ℝ) :
    Measurable (fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ) ↦
      coarseTrialEst M mask x.1 x.2.1 x.2.2 θ₁) :=
  (measurable_coarseTrialEst_joint mask θ₁).comp (measurable_const.prodMk measurable_id)

theorem norm_sq_sqrt_pinv_mulVec {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (CFC.sqrt Q.covariancePseudoInverse *ᵥ v) ⬝ᵥ (CFC.sqrt Q.covariancePseudoInverse *ᵥ v) =
      v ⬝ᵥ (Q.covariancePseudoInverse *ᵥ v) := by
  have hpsd := Matrix.posSemidef_covariancePseudoInverse Q
  have hC_symm : (CFC.sqrt Q.covariancePseudoInverse)ᵀ = CFC.sqrt Q.covariancePseudoInverse := by
    have hH := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg Q.covariancePseudoInverse)).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hsq : CFC.sqrt Q.covariancePseudoInverse * (CFC.sqrt Q.covariancePseudoInverse)ᵀ =
      Q.covariancePseudoInverse := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hpsd
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC_symm, Matrix.mulVec_mulVec]
  have hsq' : CFC.sqrt Q.covariancePseudoInverse * CFC.sqrt Q.covariancePseudoInverse =
      Q.covariancePseudoInverse := by rwa [hC_symm] at hsq
  rw [hsq', dotProduct_comm]

private theorem min_one_mul_le_div {M t : ℝ} (hM : 1 ≤ M) (ht : 0 ≤ t) :
    min 1 (M * t) ≤ 2 * M * (t / (1 + t)) := by
  by_cases ht1 : t ≤ 1
  · refine le_trans (min_le_right _ _) ?_
    have hpos : 0 < 1 + t := by linarith
    rw [mul_div_assoc', le_div_iff₀ hpos]
    have h1 : M * t * (1 + t) ≤ M * t * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) ht)
    linarith
  · push Not at ht1
    refine le_trans (min_le_left _ _) ?_
    have hpos : 0 < 1 + t := by linarith
    rw [mul_div_assoc', le_div_iff₀ hpos]
    nlinarith

/-- Deterministic accuracy and overestimation guarantee for `coarseTrialEst`. -/
theorem coarseTrialEst_bounds {n d k : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin d) ℝ)
    (mask ω : Fin n → Bool) {Qtilde : Matrix (Fin d) (Fin d) ℝ}
    {θ₁ : ℝ} (hθ₁ : 0 < θ₁)
    (hQlo : IsApproxLoewner (1 / 2) Qtilde
      ((maskRows (maskRows M mask) ω)ᵀ * maskRows (maskRows M mask) ω))
    {G : Matrix (Fin k) (Fin d) ℝ} {g : Fin d → ℝ}
    (hker : ∀ i : Fin n,
      (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 →
      g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0)
    (hjl : ∀ i : Fin n,
      let u := CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i
      ((n : ℝ) ^ θ₁)⁻¹ * (u ⬝ᵥ u) ≤ (G *ᵥ u) ⬝ᵥ (G *ᵥ u) ∧
      (G *ᵥ u) ⬝ᵥ (G *ᵥ u) ≤ (n : ℝ) ^ θ₁ * (u ⬝ᵥ u)) :
    ∀ i : Fin n,
      leverageScore (maskRows M mask) i ≤ coarseTrialEst M mask Qtilde G g θ₁ i ∧
      coarseTrialEst M mask Qtilde G g θ₁ i ≤
        8 * (n : ℝ) ^ (2 * θ₁) *
          leverageScore (maskRows (maskRows M mask) (Function.update ω i true)) i := by
  set M₀ : Matrix (Fin n) (Fin d) ℝ := maskRows M mask
  set B : Matrix (Fin n) (Fin d) ℝ := maskRows M₀ ω
  set Q : Matrix (Fin d) (Fin d) ℝ := Bᵀ * B
  have hQ : Q.PosSemidef := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  obtain ⟨_, hrange⟩ := range_eq_of_isApproxLoewner hQ hQlo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ θ₁ := Real.one_le_rpow hn1 hθ₁.le
  have hpow2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * θ₁) := Real.one_le_rpow hn1 (by linarith)
  have hpow_sq : (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₁ = (n : ℝ) ^ (2 * θ₁) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  intro i
  by_cases hmi : mask i = true
  · have hM₀i : M₀ i = M i := by simp [M₀, maskRows_apply, hmi]
    have hτ_le_upd :
        leverageScore M₀ i ≤ leverageScore (maskRows M₀ (Function.update ω i true)) i :=
      leverageScore_le_maskRows_update M₀ ω i
    by_cases hout : (1 - Q * Q.covariancePseudoInverse) *ᵥ M i ≠ 0
    · have hout' : (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 :=
        fun h0 ↦ hout ((hrange (M i)).mpr h0)
      have hg_ne : g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0 := hker i hout'
      have hest : coarseTrialEst M mask Qtilde G g θ₁ i = 1 := by
        unfold coarseTrialEst
        simp [hmi, hg_ne]
      have hupd_eq : leverageScore (maskRows M₀ (Function.update ω i true)) i = 1 := by
        refine leverageScore_maskRows_update_of_not_range M₀ ω i ?_
        simpa [hM₀i, Q, B] using hout
      rw [hest, hupd_eq, mul_one]
      exact ⟨leverageScore_le_one M₀ i, by linarith⟩
    · push Not at hout
      have hin' : (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i = 0 :=
        (hrange (M i)).mp hout
      have hg_zero : g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) = 0 := by
        simp [hin']
      have hest : coarseTrialEst M mask Qtilde G g θ₁ i =
          min 1 (2 * (n : ℝ) ^ θ₁ *
            ((G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i)) ⬝ᵥ
              (G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i)))) := by
        unfold coarseTrialEst
        simp [hmi, hg_zero]
      have hupd := leverageScore_maskRows_update_of_range M₀ ω i (by simpa [hM₀i, Q, B] using hout)
      dsimp only at hupd
      rw [hM₀i] at hupd
      set t : ℝ := M i ⬝ᵥ (Q.covariancePseudoInverse *ᵥ M i)
      set tt : ℝ := M i ⬝ᵥ (Qtilde.covariancePseudoInverse *ᵥ M i)
      have ht_nn : 0 ≤ t := by
        simpa [t] using (Matrix.posSemidef_covariancePseudoInverse Q).dotProduct_mulVec_nonneg (M i)
      have hpinv_eq := pseudoInverse_quad_approx_of_isApproxLoewner hQ hQlo hout
      have hjli := hjl i
      dsimp only at hjli
      rw [norm_sq_sqrt_pinv_mulVec Qtilde (M i)] at hjli
      rw [hest]
      constructor
      · refine le_trans hτ_le_upd (le_trans hupd.2 ?_)
        refine min_le_min_left 1 ?_
        have h1 : 2 * tt ≤ 2 * (n : ℝ) ^ θ₁ *
            ((G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i)) ⬝ᵥ
              (G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i))) := by
          have hm := mul_le_mul_of_nonneg_left hjli.1 (show 0 ≤ 2 * (n : ℝ) ^ θ₁ by positivity)
          have hcan : 2 * (n : ℝ) ^ θ₁ * (((n : ℝ) ^ θ₁)⁻¹ * tt) = 2 * tt := by
            have hne : (n : ℝ) ^ θ₁ ≠ 0 := (Real.rpow_pos_of_pos hn_pos θ₁).ne'
            field_simp [hne]
          linarith
        linarith [hpinv_eq.1]
      · have hhi1 : 2 * (n : ℝ) ^ θ₁ *
            ((G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i)) ⬝ᵥ
              (G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i))) ≤
            4 * (n : ℝ) ^ (2 * θ₁) * t := by
          have hm := mul_le_mul_of_nonneg_left hjli.2 (show 0 ≤ 2 * (n : ℝ) ^ θ₁ by positivity)
          have h1 : 2 * (n : ℝ) ^ θ₁ * ((n : ℝ) ^ θ₁ * tt) = 2 * (n : ℝ) ^ (2 * θ₁) * tt := by
            calc 2 * (n : ℝ) ^ θ₁ * ((n : ℝ) ^ θ₁ * tt)
                = 2 * ((n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₁) * tt := by ring
              _ = 2 * (n : ℝ) ^ (2 * θ₁) * tt := by rw [hpow_sq]
          have h2 : 2 * (n : ℝ) ^ (2 * θ₁) * tt ≤ 2 * (n : ℝ) ^ (2 * θ₁) * (2 * t) :=
            mul_le_mul_of_nonneg_left hpinv_eq.2 (by positivity)
          linarith
        calc min 1 (2 * (n : ℝ) ^ θ₁ *
                ((G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i)) ⬝ᵥ
                  (G *ᵥ (CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i))))
            ≤ min 1 (4 * (n : ℝ) ^ (2 * θ₁) * t) := min_le_min_left 1 hhi1
          _ ≤ 2 * (4 * (n : ℝ) ^ (2 * θ₁)) * (t / (1 + t)) :=
              min_one_mul_le_div (by linarith) ht_nn
          _ = 8 * (n : ℝ) ^ (2 * θ₁) * (t / (1 + t)) := by ring
          _ ≤ 8 * (n : ℝ) ^ (2 * θ₁) *
                leverageScore (maskRows M₀ (Function.update ω i true)) i :=
              mul_le_mul_of_nonneg_left hupd.1 (by positivity)
  · have hf : mask i = false := Bool.eq_false_iff.mpr hmi
    have hest : coarseTrialEst M mask Qtilde G g θ₁ i = 0 := by
      unfold coarseTrialEst; simp [hf]
    have hτ0 : leverageScore M₀ i = 0 := by
      rw [leverageScore_eq_sSup]
      have hrow : M₀ i = 0 := by simp [M₀, maskRows_apply, hf]
      set S : Set ℝ := {r : ℝ | ∃ x : Fin d → ℝ, M₀ *ᵥ x ≠ 0 ∧
        r = (M₀ *ᵥ x) i ^ 2 / ((M₀ *ᵥ x) ⬝ᵥ (M₀ *ᵥ x))}
      have hz : ∀ r ∈ S, r = 0 := by rintro r ⟨x, _, rfl⟩; simp [Matrix.mulVec, hrow]
      by_cases hne : S.Nonempty
      · exact le_antisymm (csSup_le hne fun r hr ↦ (hz r hr).le)
          (le_csSup_of_le ⟨0, fun r hr ↦ (hz r hr).le⟩ hne.some_mem (hz _ hne.some_mem).ge)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    rw [hest, hτ0]
    exact ⟨le_refl 0, mul_nonneg (by positivity) (leverageScore_nonneg _ i)⟩

/-- Gaussian projection success probability for a single trial of `coarseTrialEst`: with
`k = blowUpDof θ₁ (p + 1)` Gaussian columns and one kernel-test vector `g`, the events `hker` and
`hjl` hold simultaneously for all `n` rows with probability at least `1 - n^{-p}`. -/
theorem coarseTrialEst_gauss_prob {n d : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin d) ℝ)
    (Qtilde : Matrix (Fin d) (Fin d) ℝ) {θ₁ p : ℝ} (hθ₁ : 0 < θ₁)
    (h1_le : (1 : ℝ) ≤ blowUpConst θ₁ (p + 1) * Real.log (n : ℝ)) :
    let k : ℕ := blowUpDof θ₁ (p + 1)
    let μG := gaussianMatMeasure k d
    let μg := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
    1 - (n : ℝ) ^ (-p) ≤
      (μG.prod μg).real {pair |
        (∀ i : Fin n,
          (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 →
          pair.2 ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0) ∧
        (∀ i : Fin n,
          let u := CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i
          ((n : ℝ) ^ θ₁)⁻¹ * (u ⬝ᵥ u) ≤ (pair.1 *ᵥ u) ⬝ᵥ (pair.1 *ᵥ u) ∧
          (pair.1 *ᵥ u) ⬝ᵥ (pair.1 *ᵥ u) ≤ (n : ℝ) ^ θ₁ * (u ⬝ᵥ u))} := by
  intro k μG μg
  have : IsProbabilityMeasure μg := Measure.pi.instIsProbabilityMeasure _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Event on `G`: each row's `χ²_k` factor lies in `[n^{-θ₁}, n^{θ₁}]`.
  set u : Fin n → Fin d → ℝ := fun i ↦ CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i
  set E_G : Set (Matrix (Fin k) (Fin d) ℝ) :=
    ⋂ i : Fin n, {G | ((n : ℝ) ^ θ₁)⁻¹ * (u i ⬝ᵥ u i) ≤ (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ∧
      (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ≤ (n : ℝ) ^ θ₁ * (u i ⬝ᵥ u i)}
  have hE_G_m : ∀ i : Fin n, MeasurableSet
      {G : Matrix (Fin k) (Fin d) ℝ |
        ((n : ℝ) ^ θ₁)⁻¹ * (u i ⬝ᵥ u i) ≤ (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ∧
        (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ≤ (n : ℝ) ^ θ₁ * (u i ⬝ᵥ u i)} := by
    intro i
    have hm : Measurable (fun G : Matrix (Fin k) (Fin d) ℝ ↦ (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i)) := by
      have hr : ∀ r : Fin k, Measurable (fun G : Matrix (Fin k) (Fin d) ℝ ↦ (G *ᵥ u i) r) := by
        intro r
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ ↦ (measurable_matrix_entry r j).mul measurable_const
      exact Finset.measurable_sum _ fun r _ ↦ (hr r).mul (hr r)
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hE_G_each : ∀ i : Fin n,
      1 - (n : ℝ) ^ (-(p + 1)) ≤ μG.real {G : Matrix (Fin k) (Fin d) ℝ |
        ((n : ℝ) ^ θ₁)⁻¹ * (u i ⬝ᵥ u i) ≤ (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ∧
        (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ≤ (n : ℝ) ^ θ₁ * (u i ⬝ᵥ u i)} := by
    intro i
    by_cases hu0 : u i ⬝ᵥ u i = 0
    · have hui : u i = 0 := by
        ext j
        have hsum : ∑ c : Fin d, (u i c) ^ 2 = 0 := by simpa [dotProduct, sq] using hu0
        have hj : (u i j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ sq_nonneg _)).mp hsum j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hj
      have huniv : {G : Matrix (Fin k) (Fin d) ℝ |
          ((n : ℝ) ^ θ₁)⁻¹ * (u i ⬝ᵥ u i) ≤ (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ∧
          (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ≤ (n : ℝ) ^ θ₁ * (u i ⬝ᵥ u i)} = Set.univ := by
        ext G; simp [hui]
      rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
      have : 0 ≤ (n : ℝ) ^ (-(p + 1)) := Real.rpow_nonneg hn_pos.le _
      linarith
    · have hbu := chi_squared_prod_blow_up (θ := θ₁) (p := p + 1) hθ₁ (n := n) (t := 1) hn
        (by simpa using h1_le)
      have hlaw := hasLaw_sq_norm_div_gaussianMat_mulVec (m := k) (a := u i) hu0
      have : IsProbabilityMeasure (chiSquaredMeasure (k : ℝ)) :=
        isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
      have h1eq : (Measure.pi fun _ : Fin 1 ↦ chiSquaredMeasure (k : ℝ)).map
          (fun x : Fin 1 → ℝ ↦ x 0) = chiSquaredMeasure (k : ℝ) :=
        (measurePreserving_eval (fun _ : Fin 1 ↦ chiSquaredMeasure (k : ℝ)) 0).map_eq
      set I : Set ℝ := Set.Icc (((n : ℝ) ^ θ₁)⁻¹) ((n : ℝ) ^ θ₁)
      have hI_meas : MeasurableSet I := measurableSet_Icc
      have hchi_ge : 1 - (n : ℝ) ^ (-(p + 1)) ≤ (chiSquaredMeasure (k : ℝ)).real I := by
        rw [Measure.real, ← h1eq, Measure.map_apply (measurable_pi_apply 0) hI_meas]
        refine le_trans hbu (le_of_eq ?_)
        rw [Measure.real]
        congr 2
        ext x; simp [I]
      have hpos : 0 < u i ⬝ᵥ u i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) (Ne.symm hu0)
      have hpre : (fun G : Matrix (Fin k) (Fin d) ℝ ↦
          ((G *ᵥ u i) ⬝ᵥ (G *ᵥ u i)) / (u i ⬝ᵥ u i)) ⁻¹' I =
          {G : Matrix (Fin k) (Fin d) ℝ |
            ((n : ℝ) ^ θ₁)⁻¹ * (u i ⬝ᵥ u i) ≤ (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ∧
            (G *ᵥ u i) ⬝ᵥ (G *ᵥ u i) ≤ (n : ℝ) ^ θ₁ * (u i ⬝ᵥ u i)} := by
        ext G
        simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq, I, le_div_iff₀ hpos,
          div_le_iff₀ hpos]
      have hmeas_div : Measurable (fun G : Matrix (Fin k) (Fin d) ℝ ↦
          ((G *ᵥ u i) ⬝ᵥ (G *ᵥ u i)) / (u i ⬝ᵥ u i)) := by
        have hr : ∀ r : Fin k, Measurable (fun G : Matrix (Fin k) (Fin d) ℝ ↦ (G *ᵥ u i) r) := by
          intro r
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum _ fun j _ ↦ (measurable_matrix_entry r j).mul measurable_const
        exact (Finset.measurable_sum _ fun r _ ↦ (hr r).mul (hr r)).div_const _
      rw [← hpre, Measure.real, ← Measure.map_apply hmeas_div hI_meas, hlaw.map_eq]
      exact hchi_ge
  have hG_prob : 1 - (n : ℝ) ^ (-p) ≤ μG.real E_G := by
    have hu := prob_iInter_fin_ge (μ := μG) _ hE_G_m hE_G_each
    have hsum_eq : ∑ _i : Fin n, (n : ℝ) ^ (-(p + 1)) = (n : ℝ) ^ (-p) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (n : ℝ) * (n : ℝ) ^ (-(p + 1))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p + 1)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -(p + 1)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (-p) := by congr 1; ring
    linarith [hu, hsum_eq]
  -- Event on `g`: avoids all `≤ n` hyperplanes (measure `1`).
  set E_g : Set (Fin d → ℝ) :=
    ⋂ i : Fin n, {g | (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 →
      g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0}
  have hE_g_m : MeasurableSet E_g := by
    refine MeasurableSet.iInter fun i ↦ ?_
    by_cases hv : (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i = 0
    · have : {g : Fin d → ℝ | (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 →
          g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0} = Set.univ := by
        ext g; simp [hv]
      rw [this]; exact MeasurableSet.univ
    · have hmg : Measurable (fun g : Fin d → ℝ ↦
          g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i)) :=
        Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
      have : {g : Fin d → ℝ | (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 →
          g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0} =
          {g | g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0} := by
        ext g; simp [hv]
      rw [this]; exact (measurableSet_eq_fun hmg measurable_const).compl
  have hg_prob : 1 - 0 ≤ μg.real E_g := by
    have hcompl : E_gᶜ ⊆ ⋃ i : Fin n, {g : Fin d → ℝ |
        (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 ∧
        g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) = 0} := by
      intro g hg
      simp only [Set.mem_compl_iff, E_g, Set.mem_iInter, Set.mem_ofPred_eq, not_forall,
        not_not] at hg
      rcases hg with ⟨i, hi1, hi2⟩
      exact Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩
    have hzero : μg E_gᶜ = 0 := by
      refine le_antisymm ?_ bot_le
      calc μg E_gᶜ ≤ μg (⋃ i : Fin n, {g : Fin d → ℝ |
              (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 ∧
              g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) = 0}) :=
            measure_mono hcompl
        _ ≤ ∑ i : Fin n, μg {g : Fin d → ℝ |
              (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 ∧
              g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) = 0} :=
            measure_iUnion_fintype_le _ _
        _ = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hv : (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i = 0
            · have : {g : Fin d → ℝ |
                  (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 ∧
                  g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) = 0} = ∅ := by
                ext g; simp [hv]
              rw [this, measure_empty]
            · have : {g : Fin d → ℝ |
                  (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 ∧
                  g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) = 0} =
                  {g | g ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) = 0} := by
                ext g; simp [hv]
              rw [this]; exact gaussianVec_hyperplane_measure_zero hv
    have hadd := probReal_add_probReal_compl (μ := μg) hE_g_m
    have hrc : μg.real E_gᶜ = 0 := by rw [Measure.real, hzero, ENNReal.toReal_zero]
    linarith
  have hprod_eq : E_G ×ˢ E_g =
      {pair : Matrix (Fin k) (Fin d) ℝ × (Fin d → ℝ) |
        (∀ i : Fin n,
          (1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i ≠ 0 →
          pair.2 ⬝ᵥ ((1 - Qtilde * Qtilde.covariancePseudoInverse) *ᵥ M i) ≠ 0) ∧
        (∀ i : Fin n,
          let u := CFC.sqrt Qtilde.covariancePseudoInverse *ᵥ M i
          ((n : ℝ) ^ θ₁)⁻¹ * (u ⬝ᵥ u) ≤ (pair.1 *ᵥ u) ⬝ᵥ (pair.1 *ᵥ u) ∧
          (pair.1 *ᵥ u) ⬝ᵥ (pair.1 *ᵥ u) ≤ (n : ℝ) ^ θ₁ * (u ⬝ᵥ u))} := by
    ext ⟨G, g⟩
    simp only [Set.mem_prod, E_G, E_g, Set.mem_iInter, Set.mem_ofPred_eq, u]
    tauto
  rw [← hprod_eq, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hEg_one : (μg E_g).toReal = 1 := by
    have hle1 : (μg E_g).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    rw [Measure.real] at hg_prob
    linarith
  rw [hEg_one, mul_one]
  rwa [Measure.real] at hG_prob

/-! ### Section 4: Masked Bernoulli cardinality tail and CLMMPS multi-trial Markov bound -/

/-- Bernoulli cardinality tail restricted to a subset `mask : Fin n → Bool`:
for `0 ≤ q ≤ 1` and `T ≥ 0`, `Pr[#{i | mask i ∧ ω i} ≥ 2 * q * activeCount mask + T] ≤ exp(-T)`. -/
theorem bernoulli_masked_card_tail {n : ℕ} (mask : Fin n → Bool) {q T : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliSampleMeasure (fun _ : Fin n ↦ q)
      {ω : Fin n → Bool | 2 * q * (activeCount mask : ℝ) + T ≤
        (activeCount (fun i ↦ mask i && ω i) : ℝ)}).toReal ≤ Real.exp (-T) := by
  classical
  -- Use Chernoff MGF with `e^{∑_{mask i} 1_{ω i}}`: `E[exp(#{mask i ∧ ω i})] ≤ exp(2 q |mask|)`.
  have hmgf :
      bernoulliExpect (fun _ : Fin n ↦ q)
        (fun ω ↦ Real.exp (activeCount (fun i ↦ mask i && ω i) : ℝ)) ≤
      Real.exp (2 * q * (activeCount mask : ℝ)) := by
    have hprod : ∀ ω : Fin n → Bool,
        Real.exp (activeCount (fun i ↦ mask i && ω i) : ℝ) =
          ∏ i : Fin n, if mask i && ω i then Real.exp 1 else 1 := by
      intro ω
      unfold activeCount
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul,
        mul_one]
    rw [bernoulliExpect_eq]
    simp_rw [hprod, bernoulliWeight_eq, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦
      (if b then q else 1 - q) * (if mask i && b then Real.exp 1 else 1))]
    have hfac : ∀ i : Fin n,
        (∑ b : Bool, (if b then q else 1 - q) * (if mask i && b then Real.exp 1 else 1)) ≤
          Real.exp (if mask i then 2 * q else 0) := by
      intro i
      rw [Fintype.sum_bool]
      cases hm : mask i
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one, Real.exp_zero]
        linarith
      · simp only [Bool.true_and, ↓reduceIte, Bool.false_eq_true, mul_one]
        have he3 : Real.exp 1 ≤ 3 :=
          le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
        have hlin : q * Real.exp 1 + (1 - q) ≤ 2 * q + 1 := by nlinarith
        exact le_trans hlin (Real.add_one_le_exp (2 * q))
    have hnn_f : ∀ i : Fin n, 0 ≤ ∑ b : Bool,
        (if b then q else 1 - q) * (if mask i && b then Real.exp 1 else 1) := fun i ↦ by
      rw [Fintype.sum_bool]
      have : 0 ≤ 1 - q := by linarith
      split_ifs <;> positivity
    calc ∏ i : Fin n, ∑ b : Bool,
            (if b then q else 1 - q) * (if mask i && b then Real.exp 1 else 1)
        ≤ ∏ i : Fin n, Real.exp (if mask i then 2 * q else 0) :=
          Finset.prod_le_prod₀ (fun i _ ↦ hnn_f i) (fun i _ ↦ hfac i)
      _ = Real.exp (∑ i : Fin n, if mask i then 2 * q else 0) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * q * (activeCount mask : ℝ)) := by
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          unfold activeCount; ring
  rw [bernoulliSampleMeasure_apply_toReal (fun _ ↦ hq0) (fun _ ↦ hq1)]
  set B : ℝ := 2 * q * (activeCount mask : ℝ) + T
  have hmarkov :
      Real.exp B * ∑ ω : Fin n → Bool,
        (if ω ∈ {ω | B ≤ (activeCount (fun i ↦ mask i && ω i) : ℝ)}
          then bernoulliWeight (fun _ ↦ q) ω else 0) ≤
      Real.exp (2 * q * (activeCount mask : ℝ)) := by
    refine le_trans ?_ hmgf
    rw [bernoulliExpect_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hw_nn := bernoulliWeight_nonneg (fun _ : Fin n ↦ hq0) (fun _ ↦ hq1) ω
    by_cases hmem : ω ∈ {ω | B ≤ (activeCount (fun i ↦ mask i && ω i) : ℝ)}
    · rw [ite_eq_left hmem, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmem) hw_nn
    · rw [ite_eq_right hmem, mul_zero]
      exact mul_nonneg hw_nn (Real.exp_pos _).le
  have hdiv := (le_div_iff₀' (Real.exp_pos B)).mpr hmarkov
  refine le_trans ?_ (le_trans hdiv (le_of_eq ?_))
  · refine le_of_eq (Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl)
  · rw [← Real.exp_sub]; congr 1; dsimp only [B]; ring

/-- Multi-trial Markov bound for CLMMPS (2015) Lemma 4: among `r` independent uniform `q`-subsamples
of `maskRows M mask`, at least one trial `j : Fin r` achieves total generalized leverage score at
most `M_fac * (d / q)` with probability at least `1 - M_fac⁻¹ ^ r`. -/
theorem clmmps_multi_trial_markov {n d r : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (mask : Fin n → Bool) {q M_fac : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hM : 1 ≤ M_fac) :
    let μ := Measure.pi fun _ : Fin r ↦ unitCubeMeasure n
    1 - M_fac⁻¹ ^ r ≤
      μ.real {u : Fin r → Fin n → ℝ |
        ∃ j : Fin r,
          ∑ i : Fin n,
            leverageScore (maskRows (maskRows M mask)
              (Function.update (bernoulliOfUniform (fun _ ↦ q) (u j)) i true)) i ≤
          M_fac * ((d : ℝ) / q)} := by
  classical
  intro μ
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  set M₀ : Matrix (Fin n) (Fin d) ℝ := maskRows M mask
  set badOne : Set (Fin n → Bool) :=
    {ω | M_fac * ((d : ℝ) / q) <
      ∑ i : Fin n, leverageScore (maskRows M₀ (Function.update ω i true)) i}
  have hsingle_bad : (bernoulliSampleMeasure (fun _ : Fin n ↦ q) badOne).toReal ≤ M_fac⁻¹ := by
    rw [bernoulliSampleMeasure_apply_toReal (fun _ ↦ hq0.le) (fun _ ↦ hq1)]
    have hexp := clmmps_uniform_subset_leverage_expect M₀ hq0 hq1
    have hmark :
        M_fac * ((d : ℝ) / q) * ∑ ω : Fin n → Bool,
          (if ω ∈ badOne then bernoulliWeight (fun _ ↦ q) ω else 0) ≤ (d : ℝ) / q := by
      refine le_trans ?_ hexp
      rw [bernoulliExpect_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hw_nn := bernoulliWeight_nonneg (fun _ : Fin n ↦ hq0.le) (fun _ ↦ hq1) ω
      by_cases hmem : ω ∈ badOne
      · rw [ite_eq_left hmem, mul_comm]
        exact mul_le_mul_of_nonneg_left hmem.le hw_nn
      · rw [ite_eq_right hmem, mul_zero]
        exact mul_nonneg hw_nn (Finset.sum_nonneg fun i _ ↦ leverageScore_nonneg _ i)
    by_cases hd0 : d = 0
    · subst hd0
      have hzero : ∀ ω : Fin n → Bool, ω ∉ badOne := by
        intro ω hmem
        have hle0 : ∀ i : Fin n, leverageScore (maskRows M₀ (Function.update ω i true)) i = 0 := by
          intro i
          have h1 := leverageScore_nonneg (maskRows M₀ (Function.update ω i true)) i
          have h2 : ∑ j : Fin n, leverageScore (maskRows M₀ (Function.update ω i true)) j ≤ 0 := by
            simpa using sum_leverageScore_le (maskRows M₀ (Function.update ω i true))
          have h3 := Finset.single_le_sum
            (f := fun j ↦ leverageScore (maskRows M₀ (Function.update ω i true)) j)
            (fun j _ ↦ leverageScore_nonneg _ j) (Finset.mem_univ i)
          linarith
        have hsum_z : ∑ i : Fin n, leverageScore (maskRows M₀ (Function.update ω i true)) i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ hle0 i
        simp only [badOne, Set.mem_ofPred_eq, Nat.cast_zero, zero_div, mul_zero, hsum_z,
          lt_self_iff_false] at hmem
      have hsum_z : ∑ ω : Fin n → Bool,
          (if ω ∈ badOne then bernoulliWeight (fun _ ↦ q) ω else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ by rw [ite_eq_right (hzero ω)]
      have heq_sum :
          (∑ ω : Fin n → Bool, by classical exact
            if ω ∈ badOne then bernoulliWeight (fun _ ↦ q) ω else 0) =
          ∑ ω : Fin n → Bool, if ω ∈ badOne then bernoulliWeight (fun _ ↦ q) ω else 0 :=
        Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl
      rw [heq_sum, hsum_z]
      exact inv_nonneg.mpr (by linarith)
    · have hdq_pos : 0 < (d : ℝ) / q := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        exact div_pos this hq0
      have hM_pos : 0 < M_fac := by linarith
      have hle : ∑ ω : Fin n → Bool,
          (if ω ∈ badOne then bernoulliWeight (fun _ ↦ q) ω else 0) ≤ M_fac⁻¹ := by
        have h1 : M_fac * (∑ ω : Fin n → Bool,
            (if ω ∈ badOne then bernoulliWeight (fun _ ↦ q) ω else 0)) ≤ 1 := by
          have hmul : (M_fac * ∑ ω : Fin n → Bool,
              (if ω ∈ badOne then bernoulliWeight (fun _ ↦ q) ω else 0)) * ((d : ℝ) / q) ≤
              1 * ((d : ℝ) / q) := by linarith
          exact le_of_mul_le_mul_right hmul hdq_pos
        have hinv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul, mul_one] at hinv
        exact hinv
      refine le_trans (le_of_eq ?_) hle
      exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl
  set badU : Set (Fin n → ℝ) := bernoulliOfUniform (fun _ ↦ q) ⁻¹' badOne
  have hbadU_m : MeasurableSet badU :=
    (measurable_bernoulliOfUniform (fun _ ↦ q)) MeasurableSet.of_discrete
  have hbadU_le : (unitCubeMeasure n badU).toReal ≤ M_fac⁻¹ := by
    rw [unitCubeMeasure_preimage_bernoulliOfUniform (fun _ ↦ hq0.le) (fun _ ↦ hq1)]
    exact hsingle_bad
  set E_good : Set (Fin r → Fin n → ℝ) :=
    {u | ∃ j : Fin r,
      ∑ i : Fin n,
        leverageScore (maskRows M₀
          (Function.update (bernoulliOfUniform (fun _ ↦ q) (u j)) i true)) i ≤
      M_fac * ((d : ℝ) / q)}
  have hcompl : E_goodᶜ = Set.univ.pi (fun _ : Fin r ↦ badU) := by
    ext u
    simp only [Set.mem_compl_iff, E_good, Set.mem_ofPred_eq, not_exists, not_le,
      Set.mem_univ_pi, badU, Set.mem_preimage, badOne]
  have hE_good_m : MeasurableSet E_good := by
    have hcm : MeasurableSet E_goodᶜ := by
      rw [hcompl]; exact MeasurableSet.univ_pi fun _ ↦ hbadU_m
    exact hcm.of_compl
  have hfail : μ.real E_goodᶜ ≤ M_fac⁻¹ ^ r := by
    rw [Measure.real, hcompl, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hbadU_le r
  have hadd := probReal_add_probReal_compl (μ := μ) hE_good_m
  linarith

/-- Pure arithmetic combination lemma bounding the total operation count across all nodes of the
recursive CLMMPS tree by `C_big * (n * d + n^{θ₀ + 3 θ₁} * d^3 * log n)`. -/
theorem coarse_tree_ops_combine {n d r k : ℕ} {θ₀ θ₁ leafRowMax sampRowMax C_leaf C_samp
    T_nodes C_big : ℝ}
    (hn2 : (2 : ℝ) ≤ (n : ℝ)) (hd1 : (1 : ℝ) ≤ (d : ℝ))
    (hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ))
    (hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁))
    (hC_leaf : 0 ≤ C_leaf) (hC_samp : 0 ≤ C_samp) (hT_nn : 0 ≤ T_nodes)
    (hleaf_le : leafRowMax ≤ C_leaf * Real.log (n : ℝ))
    (hsamp_le : sampRowMax ≤ C_samp * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * Real.log (n : ℝ))
    (hC_ge : T_nodes *
      (4 * C_leaf + 2 + (r : ℝ) * (2 + 2 * ((k : ℝ) + 1) + 2 * C_samp + 8 + 4 * (k : ℝ))) ≤
      C_big) :
    T_nodes *
      (4 * leafRowMax * (d : ℝ) ^ 2 + (d : ℝ) ^ 3 +
        (r : ℝ) * (2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
          2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ))) ≤
    C_big * ((n : ℝ) * (d : ℝ) + (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  set B_rhs : ℝ := (n : ℝ) * (d : ℝ) + (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)
  have hnd_B : (n : ℝ) * (d : ℝ) ≤ B_rhs := by
    dsimp only [B_rhs]
    have : 0 ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ) := by positivity
    linarith
  have hn_B : (n : ℝ) ≤ B_rhs := by
    have : (n : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
    linarith
  have hd3_log_B : (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ) ≤ B_rhs := by
    dsimp only [B_rhs]
    have : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
    linarith
  have hd2_le_d3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
    calc (d : ℝ) ^ 2 = (d : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = (d : ℝ) ^ 3 := by ring
  have hd2_log_B : (d : ℝ) ^ 2 * Real.log (n : ℝ) ≤ B_rhs := by
    have ha : (d : ℝ) ^ 2 ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 := by
      calc (d : ℝ) ^ 2 = 1 * (d : ℝ) ^ 2 := (one_mul _).symm
        _ ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 :=
            mul_le_mul hpow_ge1 hd2_le_d3 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right ha hlog_nn
    linarith
  have hd3_B : (d : ℝ) ^ 3 ≤ 2 * B_rhs := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (θ₀ + 3 * θ₁) * (2 * Real.log (n : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hpow_ge1 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d : ℝ) ^ 3 by positivity)
    linarith
  have hd2_B : (d : ℝ) ^ 2 ≤ 2 * B_rhs := by linarith
  have hleaf_term : 4 * leafRowMax * (d : ℝ) ^ 2 ≤ 4 * C_leaf * B_rhs := by
    have h1 : 4 * leafRowMax * (d : ℝ) ^ 2 ≤ 4 * (C_leaf * Real.log (n : ℝ)) * (d : ℝ) ^ 2 := by
      gcongr
    have h2 : 4 * (C_leaf * Real.log (n : ℝ)) * (d : ℝ) ^ 2 =
        4 * C_leaf * ((d : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring
    have h3 := mul_le_mul_of_nonneg_left hd2_log_B (show 0 ≤ 4 * C_leaf by positivity)
    linarith
  have hsamp_term : 2 * sampRowMax * (d : ℝ) ^ 2 ≤ 2 * C_samp * B_rhs := by
    have h1 : 2 * sampRowMax * (d : ℝ) ^ 2 ≤
        2 * (C_samp * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * Real.log (n : ℝ)) * (d : ℝ) ^ 2 := by
      gcongr
    have h2 : 2 * (C_samp * (n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) * Real.log (n : ℝ)) *
        (d : ℝ) ^ 2 =
        2 * C_samp * ((n : ℝ) ^ (θ₀ + 3 * θ₁) * (d : ℝ) ^ 3 * Real.log (n : ℝ)) := by ring
    have h3 := mul_le_mul_of_nonneg_left hd3_log_B (show 0 ≤ 2 * C_samp by positivity)
    linarith
  have hinner_r :
      2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
        2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ) ≤
      (2 + 2 * ((k : ℝ) + 1) + 2 * C_samp + 8 + 4 * (k : ℝ)) * B_rhs := by
    have hk1 : 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) * B_rhs := by
      have := mul_le_mul_of_nonneg_left hnd_B (show 0 ≤ 2 * ((k : ℝ) + 1) by positivity)
      linarith
    have hk2 : 2 * (d : ℝ) ^ 2 * (k : ℝ) ≤ 4 * (k : ℝ) * B_rhs := by
      have := mul_le_mul_of_nonneg_left hd2_B (show 0 ≤ 2 * (k : ℝ) by positivity)
      linarith
    linarith [hn_B, hk1, hsamp_term, hd3_B, hk2]
  have hnode_le :
      4 * leafRowMax * (d : ℝ) ^ 2 + (d : ℝ) ^ 3 +
        (r : ℝ) * (2 * (n : ℝ) + 2 * (n : ℝ) * (d : ℝ) * ((k : ℝ) + 1) +
          2 * sampRowMax * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 * (k : ℝ)) ≤
      (4 * C_leaf + 2 + (r : ℝ) * (2 + 2 * ((k : ℝ) + 1) + 2 * C_samp + 8 + 4 * (k : ℝ))) *
        B_rhs := by
    have hrm := mul_le_mul_of_nonneg_left hinner_r (Nat.cast_nonneg r)
    linarith [hleaf_term, hd3_B, hrm]
  have hB_nn : 0 ≤ B_rhs := by positivity
  calc T_nodes * _ ≤ T_nodes *
        ((4 * C_leaf + 2 + (r : ℝ) * (2 + 2 * ((k : ℝ) + 1) + 2 * C_samp + 8 + 4 * (k : ℝ))) *
          B_rhs) :=
        mul_le_mul_of_nonneg_left hnode_le hT_nn
    _ = (T_nodes * (4 * C_leaf + 2 + (r : ℝ) *
          (2 + 2 * ((k : ℝ) + 1) + 2 * C_samp + 8 + 4 * (k : ℝ)))) * B_rhs := by ring
    _ ≤ C_big * B_rhs := mul_le_mul_of_nonneg_right hC_ge hB_nn

end Papers.arxiv_2501_01801

end
