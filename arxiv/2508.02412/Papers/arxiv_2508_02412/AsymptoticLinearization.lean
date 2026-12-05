module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stochastic Order Calculus and Normalization Linearization

This module develops the stochastic small-o / big-O calculus (`o_P(1)` and `O_P(1)`) on varying
and fixed probability spaces, together with Fréchet linearization for Euclidean norm normalization,
for `arxiv-2508.02412` (*Unsupervised linear discrimination using skewness*, Una Radojičić, Klaus
Nordhausen, Joni Virta, `arXiv:2508.02412v1`).

Leading-eigenvector measurable selection and perturbed rank-one eigenvector linearization live
in `EigenvectorLinearization`.

## Main declarations

* `IsLittleOInProb`, `IsBigOInProb`, `isLittleOInProb_def`, `isLittleOInProb_iff`,
  `isBigOInProb_def`, `isBigOInProb_iff`: stochastic small-o and big-O on varying measure spaces.
* `IsLittleOInProb.{zero,of_norm_le,neg,add,sub,const_smul,congr_eventually,congr_ae_eventually,
  of_tendsto_ae,continuousLinearMap_comp,continuousAt_comp,clm_comp_of_isBigOInProb,
  clm_comp_of_isBigOInProb_right,smul_of_isBigOInProb,mul_of_isBigOInProb,
  of_tendsto_atTop_smul_isBigOInProb,mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb}`: full `o_P(1)`
  algebra and Slutsky calculus.
* `IsBigOInProb.{of_isLittleOInProb,const,of_norm_le,neg,add,sub,const_smul,congr_ae_eventually,
  continuousLinearMap_comp,of_tendstoInDistribution,clm_comp,smul_isLittleOInProb,smul,
  mul_isLittleOInProb,mul}`: `O_P(1)` algebra and tightness bridge.
* `TendstoInDistribution.of_isLittleOInProb_sub`,
  `isLittleOInProb_smul_sub_fderiv_of_isBigOInProb`: Slutsky distributional transfer and Fréchet
  delta linearization under `O_P(1)`.
* `hasFDerivAt_norm_euclidean`, `hasFDerivAt_norm_inv_smul`, `hasFDerivAt_norm_rpow_smul`,
  `isLittleOInProb_sqrt_norm_inv_smul_sub`: Fréchet derivatives and asymptotic linearization of
  Euclidean norm normalization and `‖c‖ ^ (-(2 : ℝ) / 3) • c`.

## Source correspondence

Formalizes the stochastic order calculus and normalization delta linearization tools used throughout
`main.tex` (`arXiv:2508.02412v1`), specifically:
* Delta method for normalized estimators (proof of Theorem `\label{theo:limiting_1}` and
  `\label{lem:method_of_moments_sample}`, `main.tex` lines 845–873 and 1088–1095):
  `hasFDerivAt_norm_inv_smul`, `hasFDerivAt_norm_rpow_smul`,
  `isLittleOInProb_sqrt_norm_inv_smul_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Stochastic Order Calculus `o_P(1)` and `O_P(1)` -/

section StochasticOrder

/-- A sequence of maps `X n : Ω n → E` into a seminormed additive group is `o_P(1)` with respect
to measures `P n` on `Ω n` if `(P n).real {ω | ε ≤ ‖X n ω‖} → 0` as `n → ∞` for every `ε > 0`. -/
def IsLittleOInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : Type*} [SeminormedAddCommGroup E]
    (X : (n : ℕ) → Ω n → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0)

/-- A sequence of maps `X n : Ω n → E` into a seminormed additive group is `O_P(1)` with respect
to measures `P n` on `Ω n` if for every `η > 0` there exists `K > 0` such that eventually
`(P n).real {ω | K < ‖X n ω‖} < η`. -/
def IsBigOInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : Type*} [SeminormedAddCommGroup E]
    (X : (n : ℕ) → Ω n → E) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (P n).real {ω | K < ‖X n ω‖} < η

/-- Definitional unfolding of `IsLittleOInProb`. -/
theorem isLittleOInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : Type*} [SeminormedAddCommGroup E]
    (X : (n : ℕ) → Ω n → E) :
    IsLittleOInProb P X ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isLittleOInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : Type*} [SeminormedAddCommGroup E]
    (X : (n : ℕ) → Ω n → E) :
    IsLittleOInProb P X ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0) :=
  Iff.rfl

/-- Definitional unfolding of `IsBigOInProb`. -/
theorem isBigOInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : Type*} [SeminormedAddCommGroup E]
    (X : (n : ℕ) → Ω n → E) :
    IsBigOInProb P X ↔
      ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (P n).real {ω | K < ‖X n ω‖} < η :=
  Iff.rfl

@[simp, grind =]
theorem isBigOInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : Type*} [SeminormedAddCommGroup E]
    (X : (n : ℕ) → Ω n → E) :
    IsBigOInProb P X ↔
      ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (P n).real {ω | K < ‖X n ω‖} < η :=
  Iff.rfl

section BasicCalculus

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
  {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G]

private lemma measureReal_mono_of_finite [∀ n, IsFiniteMeasure (P n)] (n : ℕ)
    {s₁ s₂ : Set (Ω n)} (h : s₁ ⊆ s₂) :
    (P n).real s₁ ≤ (P n).real s₂ :=
  measureReal_mono h (measure_ne_top (P n) s₂)

/-- `IsLittleOInProb` depends only on the pointwise norms `‖X n ω‖`. -/
theorem isLittleOInProb_norm_iff {X : (n : ℕ) → Ω n → E} :
    IsLittleOInProb P (fun n ω ↦ ‖X n ω‖) ↔ IsLittleOInProb P X := by
  simp only [isLittleOInProb_iff, Real.norm_of_nonneg (norm_nonneg _)]

/-- `IsBigOInProb` depends only on the pointwise norms `‖X n ω‖`. -/
theorem isBigOInProb_norm_iff {X : (n : ℕ) → Ω n → E} :
    IsBigOInProb P (fun n ω ↦ ‖X n ω‖) ↔ IsBigOInProb P X := by
  simp only [isBigOInProb_iff, Real.norm_of_nonneg (norm_nonneg _)]

/-- Strict-threshold characterization of `IsLittleOInProb` on finite measure spaces. -/
theorem isLittleOInProb_iff_lt [∀ n, IsFiniteMeasure (P n)] {X : (n : ℕ) → Ω n → E} :
    IsLittleOInProb P X ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε < ‖X n ω‖}) atTop (𝓝 0) := by
  refine ⟨fun h ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono_of_finite n (s₁ := {ω | ε < ‖X n ω‖})
        (s₂ := {ω | ε ≤ ‖X n ω‖}) fun _ (hω : ε < ‖X n _‖) ↦ le_of_lt hω) (h ε hε),
    fun h ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono_of_finite n (s₁ := {ω | ε ≤ ‖X n ω‖})
        (s₂ := {ω | ε / 2 < ‖X n ω‖}) fun _ (hω : ε ≤ ‖X n _‖) ↦
          (half_lt_self hε).trans_le hω)
      (h (ε / 2) (half_pos hε))⟩

/-- Weak-threshold characterization of `IsBigOInProb` on finite measure spaces. -/
theorem isBigOInProb_iff_le [∀ n, IsFiniteMeasure (P n)] {X : (n : ℕ) → Ω n → E} :
    IsBigOInProb P X ↔
      ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (P n).real {ω | K ≤ ‖X n ω‖} < η := by
  refine ⟨fun h η hη ↦ ?_, fun h η hη ↦ ?_⟩
  · obtain ⟨K, hK, hev⟩ := h η hη
    refine ⟨K + 1, by positivity, hev.mono fun n hn ↦ ?_⟩
    have hsub : {ω | K + 1 ≤ ‖X n ω‖} ⊆ {ω | K < ‖X n ω‖} :=
      fun _ (hω : K + 1 ≤ ‖X n _‖) ↦ lt_of_lt_of_le (lt_add_one K) hω
    exact (measureReal_mono_of_finite n hsub).trans_lt hn
  · obtain ⟨K, hK, hev⟩ := h η hη
    exact ⟨K, hK, hev.mono fun n hn ↦
      (measureReal_mono_of_finite n (s₁ := {ω | K < ‖X n ω‖})
        (s₂ := {ω | K ≤ ‖X n ω‖}) fun _ (hω : K < ‖X n _‖) ↦ hω.le).trans_lt hn⟩

/-- The zero sequence is `o_P(1)`. -/
theorem IsLittleOInProb.zero : IsLittleOInProb P (fun (_ : ℕ) (_ : _) ↦ (0 : E)) := by
  intro ε hε
  simp only [norm_zero, not_le_of_gt hε, Set.ofPred_false, measureReal_empty, tendsto_const_nhds]

/-- Pointwise norm domination `‖Y n ω‖ ≤ C * ‖X n ω‖` preserves `o_P(1)`. -/
theorem IsLittleOInProb.of_norm_le [∀ n, IsFiniteMeasure (P n)] {X : (n : ℕ) → Ω n → E}
    {Y : (n : ℕ) → Ω n → F} (hX : IsLittleOInProb P X) {C : ℝ} (hC : 0 ≤ C)
    (hXY : ∀ᶠ n in atTop, ∀ ω, ‖Y n ω‖ ≤ C * ‖X n ω‖) :
    IsLittleOInProb P Y := by
  intro ε hε
  rcases hC.eq_or_lt with rfl | hC_pos
  · refine tendsto_const_nhds.congr' (hXY.mono fun n hn ↦ ?_)
    dsimp only
    have hemp : {ω | ε ≤ ‖Y n ω‖} = ∅ := Set.eq_empty_of_forall_notMem fun ω (hω : ε ≤ ‖Y n ω‖) ↦
      by have := hn ω; simp only [zero_mul] at this; linarith
    rw [hemp, measureReal_empty]
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hX (ε / C) (div_pos hε hC_pos))
    filter_upwards [hXY] with n hn
    refine measureReal_mono_of_finite n (s₁ := {ω | ε ≤ ‖Y n ω‖})
      (s₂ := {ω | ε / C ≤ ‖X n ω‖}) fun ω (hω : ε ≤ ‖Y n ω‖) ↦ ?_
    change ε / C ≤ ‖X n ω‖
    rw [div_le_iff₀' hC_pos]
    exact hω.trans (hn ω)

/-- Negation stability of `o_P(1)`. -/
theorem IsLittleOInProb.neg {X : (n : ℕ) → Ω n → E} (hX : IsLittleOInProb P X) :
    IsLittleOInProb P (fun n ω ↦ -X n ω) := by
  simpa only [isLittleOInProb_iff, norm_neg] using hX

/-- Additive closure of `o_P(1)`. -/
theorem IsLittleOInProb.add [∀ n, IsFiniteMeasure (P n)] {X Y : (n : ℕ) → Ω n → E}
    (hX : IsLittleOInProb P X) (hY : IsLittleOInProb P Y) :
    IsLittleOInProb P (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε
  have hsum : Tendsto (fun n ↦ (P n).real {ω | ε / 2 ≤ ‖X n ω‖} +
      (P n).real {ω | ε / 2 ≤ ‖Y n ω‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ε ≤ ‖X n ω + Y n ω‖} ⊆
      {ω | ε / 2 ≤ ‖X n ω‖} ∪ {ω | ε / 2 ≤ ‖Y n ω‖} := fun ω (hω : ε ≤ ‖X n ω + Y n ω‖) ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [norm_add_le (X n ω) (Y n ω)]
  exact (measureReal_mono_of_finite n hsub).trans (measureReal_union_le _ _)

/-- Subtraction closure of `o_P(1)`. -/
theorem IsLittleOInProb.sub [∀ n, IsFiniteMeasure (P n)] {X Y : (n : ℕ) → Ω n → E}
    (hX : IsLittleOInProb P X) (hY : IsLittleOInProb P Y) :
    IsLittleOInProb P (fun n ω ↦ X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiplication closure of `o_P(1)`. -/
theorem IsLittleOInProb.const_smul [∀ n, IsFiniteMeasure (P n)] [NormedSpace ℝ E] (c : ℝ)
    {X : (n : ℕ) → Ω n → E} (hX : IsLittleOInProb P X) :
    IsLittleOInProb P (fun n ω ↦ c • X n ω) :=
  hX.of_norm_le (abs_nonneg c) (Eventually.of_forall fun n ω ↦ by rw [norm_smul, Real.norm_eq_abs])

/-- Congruence of `o_P(1)` under eventual everywhere equality. -/
theorem IsLittleOInProb.congr_eventually [∀ n, IsFiniteMeasure (P n)] {X Y : (n : ℕ) → Ω n → E}
    (hX : IsLittleOInProb P X) (heq : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    IsLittleOInProb P Y :=
  hX.of_norm_le zero_le_one (heq.mono fun n hn ω ↦ by rw [hn ω, one_mul])

/-- Congruence of `o_P(1)` under eventual almost-everywhere equality. -/
theorem IsLittleOInProb.congr_ae_eventually [∀ n, IsFiniteMeasure (P n)] {X Y : (n : ℕ) → Ω n → E}
    (hX : IsLittleOInProb P X) (heq : ∀ᶠ n in atTop, X n =ᵐ[P n] Y n) :
    IsLittleOInProb P Y := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hX ε hε)
  filter_upwards [heq] with n hn
  have hnull : (P n).real {ω | ε ≤ ‖Y n ω‖} ≤ (P n).real ({ω | ε ≤ ‖X n ω‖} ∪
      {ω | X n ω ≠ Y n ω}) :=
    measureReal_mono_of_finite n fun ω hω ↦ by
      by_cases hxy : X n ω = Y n ω
      · exact Or.inl (by simpa only [Set.mem_ofPred_eq, hxy] using hω)
      · exact Or.inr hxy
  have hzero : (P n).real {ω | X n ω ≠ Y n ω} = 0 := by
    rw [Measure.real, ae_iff.mp hn, ENNReal.toReal_zero]
  exact hnull.trans ((measureReal_union_le _ _).trans_eq (by rw [hzero, add_zero]))

/-- Almost-sure convergence to `0` on a fixed finite measure space `(Ω, P)` implies `o_P(1)`. -/
theorem IsLittleOInProb.of_tendsto_ae {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsFiniteMeasure P₀] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω₀ → E} (hX : ∀ n, AEMeasurable (X n) P₀)
    (hae : ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) :
    IsLittleOInProb (fun _ ↦ P₀) X := by
  intro ε hε
  have htm : TendstoInMeasure P₀ X atTop (fun _ ↦ (0 : E)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aestronglyMeasurable) hae
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hlim_enn : Tendsto (fun n ↦ P₀ {ω | ENNReal.ofReal ε ≤ edist (X n ω) 0}) atTop (𝓝 0) :=
    htm (ENNReal.ofReal ε) hε_pos
  have hlim_real :
      Tendsto (fun n ↦ P₀.real {ω | ENNReal.ofReal ε ≤ edist (X n ω) 0}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
  refine hlim_real.congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, edist_dist, dist_zero_right]
  exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg (X n ω))

/-- Continuous linear maps preserve `o_P(1)`. -/
theorem IsLittleOInProb.continuousLinearMap_comp [∀ n, IsFiniteMeasure (P n)] [NormedSpace ℝ E]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {X : (n : ℕ) → Ω n → E} (hX : IsLittleOInProb P X) :
    IsLittleOInProb P (fun n ω ↦ L (X n ω)) :=
  hX.of_norm_le (norm_nonneg L) (Eventually.of_forall fun n ω ↦ L.le_opNorm (X n ω))

/-- Continuous mapping theorem in `o_P(1)` form: if `X n - c = o_P(1)` and `g` is continuous at
`c`, then `g (X n) - g c = o_P(1)`. -/
theorem IsLittleOInProb.continuousAt_comp [∀ n, IsFiniteMeasure (P n)] {X : (n : ℕ) → Ω n → E}
    {c : E} {g : E → F} (hX : IsLittleOInProb P (fun n ω ↦ X n ω - c)) (hg : ContinuousAt g c) :
    IsLittleOInProb P (fun n ω ↦ g (X n ω) - g c) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono_of_finite n (s₁ := {ω | ε ≤ ‖g (X n ω) - g c‖})
      (s₂ := {ω | δ ≤ ‖X n ω - c‖}) fun ω hω ↦ ?_) (hX δ hδ_pos)
  by_contra hlt
  have hdist : dist (X n ω) c < δ := by
    rw [dist_eq_norm]
    exact lt_of_not_ge hlt
  have hlt' : ‖g (X n ω) - g c‖ < ε := by
    rw [← dist_eq_norm]
    exact hδ hdist
  exact not_le_of_gt hlt' hω

/-- Every `o_P(1)` sequence is `O_P(1)`. -/
theorem IsBigOInProb.of_isLittleOInProb [∀ n, IsFiniteMeasure (P n)] {X : (n : ℕ) → Ω n → E}
    (hX : IsLittleOInProb P X) :
    IsBigOInProb P X := by
  intro η hη
  exact ⟨1, zero_lt_one, ((isLittleOInProb_iff_lt.mp hX) 1 zero_lt_one).eventually (gt_mem_nhds hη)⟩

/-- A deterministic constant sequence is `O_P(1)`. -/
theorem IsBigOInProb.const (c : E) :
    IsBigOInProb P (fun (_ : ℕ) (_ : _) ↦ c) := by
  intro η hη
  refine ⟨‖c‖ + 1, by positivity, Eventually.of_forall fun n ↦ ?_⟩
  have hemp : {ω : Ω n | ‖c‖ + 1 < ‖c‖} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ (hω : ‖c‖ + 1 < ‖c‖) ↦ by linarith
  rw [hemp, measureReal_empty]
  exact hη

/-- Pointwise norm domination `‖Y n ω‖ ≤ C * ‖X n ω‖` preserves `O_P(1)`. -/
theorem IsBigOInProb.of_norm_le [∀ n, IsFiniteMeasure (P n)] {X : (n : ℕ) → Ω n → E}
    {Y : (n : ℕ) → Ω n → F} (hX : IsBigOInProb P X) {C : ℝ} (hC : 0 ≤ C)
    (hXY : ∀ᶠ n in atTop, ∀ ω, ‖Y n ω‖ ≤ C * ‖X n ω‖) :
    IsBigOInProb P Y := by
  intro η hη
  rcases hC.eq_or_lt with rfl | hC_pos
  · refine ⟨1, zero_lt_one, hXY.mono fun n hn ↦ ?_⟩
    have hemp : {ω : Ω n | 1 < ‖Y n ω‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (hω : 1 < ‖Y n ω‖) ↦
        by have := hn ω; simp only [zero_mul] at this; linarith
    rw [hemp, measureReal_empty]
    exact hη
  · obtain ⟨K, hK_pos, hev⟩ := hX η hη
    refine ⟨C * K, mul_pos hC_pos hK_pos, ?_⟩
    filter_upwards [hXY, hev] with n hn htail
    refine (measureReal_mono_of_finite n (s₁ := {ω | C * K < ‖Y n ω‖})
      (s₂ := {ω | K < ‖X n ω‖}) fun ω (hω : C * K < ‖Y n ω‖) ↦ ?_).trans_lt htail
    change K < ‖X n ω‖
    nlinarith [hn ω]

/-- Negation stability of `O_P(1)`. -/
theorem IsBigOInProb.neg {X : (n : ℕ) → Ω n → E} (hX : IsBigOInProb P X) :
    IsBigOInProb P (fun n ω ↦ -X n ω) := by
  simpa only [isBigOInProb_iff, norm_neg] using hX

/-- Additive closure of `O_P(1)`. -/
theorem IsBigOInProb.add [∀ n, IsFiniteMeasure (P n)] {X Y : (n : ℕ) → Ω n → E}
    (hX : IsBigOInProb P X) (hY : IsBigOInProb P Y) :
    IsBigOInProb P (fun n ω ↦ X n ω + Y n ω) := by
  intro η hη
  obtain ⟨K₁, hK₁, hev₁⟩ := hX (η / 2) (half_pos hη)
  obtain ⟨K₂, hK₂, hev₂⟩ := hY (η / 2) (half_pos hη)
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂
  have hsub : {ω | K₁ + K₂ < ‖X n ω + Y n ω‖} ⊆
      {ω | K₁ < ‖X n ω‖} ∪ {ω | K₂ < ‖Y n ω‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    linarith [norm_add_le (X n ω) (Y n ω), show K₁ + K₂ < ‖X n ω + Y n ω‖ from hω]
  exact ((measureReal_mono_of_finite n hsub).trans (measureReal_union_le _ _)).trans_lt
    (by linarith)

/-- Subtraction closure of `O_P(1)`. -/
theorem IsBigOInProb.sub [∀ n, IsFiniteMeasure (P n)] {X Y : (n : ℕ) → Ω n → E}
    (hX : IsBigOInProb P X) (hY : IsBigOInProb P Y) :
    IsBigOInProb P (fun n ω ↦ X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiplication closure of `O_P(1)`. -/
theorem IsBigOInProb.const_smul [∀ n, IsFiniteMeasure (P n)] [NormedSpace ℝ E] (c : ℝ)
    {X : (n : ℕ) → Ω n → E} (hX : IsBigOInProb P X) :
    IsBigOInProb P (fun n ω ↦ c • X n ω) :=
  hX.of_norm_le (abs_nonneg c) (Eventually.of_forall fun n ω ↦ by rw [norm_smul, Real.norm_eq_abs])

/-- Congruence of `O_P(1)` under eventual almost-everywhere equality. -/
theorem IsBigOInProb.congr_ae_eventually [∀ n, IsFiniteMeasure (P n)] {X Y : (n : ℕ) → Ω n → E}
    (hX : IsBigOInProb P X) (heq : ∀ᶠ n in atTop, X n =ᵐ[P n] Y n) :
    IsBigOInProb P Y := by
  intro η hη
  obtain ⟨K, hK, hev⟩ := hX η hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [heq, hev] with n hn htail
  have hnull : (P n).real {ω | K < ‖Y n ω‖} ≤ (P n).real ({ω | K < ‖X n ω‖} ∪
      {ω | X n ω ≠ Y n ω}) :=
    measureReal_mono_of_finite n fun ω hω ↦ by
      by_cases hxy : X n ω = Y n ω
      · exact Or.inl (by simpa only [Set.mem_ofPred_eq, hxy] using hω)
      · exact Or.inr hxy
  have hzero : (P n).real {ω | X n ω ≠ Y n ω} = 0 := by
    rw [Measure.real, ae_iff.mp hn, ENNReal.toReal_zero]
  exact (hnull.trans ((measureReal_union_le _ _).trans_eq (by rw [hzero, add_zero]))).trans_lt htail

/-- Continuous linear maps preserve `O_P(1)`. -/
theorem IsBigOInProb.continuousLinearMap_comp [∀ n, IsFiniteMeasure (P n)] [NormedSpace ℝ E]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {X : (n : ℕ) → Ω n → E} (hX : IsBigOInProb P X) :
    IsBigOInProb P (fun n ω ↦ L (X n ω)) :=
  hX.of_norm_le (norm_nonneg L) (Eventually.of_forall fun n ω ↦ L.le_opNorm (X n ω))

/-- Every sequence converging in distribution along `atTop` is `O_P(1)`. -/
theorem IsBigOInProb.of_tendstoInDistribution [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace E] [BorelSpace E] {X : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z P P') :
    IsBigOInProb P X := by
  intro η hη
  have hZ : AEMeasurable Z P' := hXZ.aemeasurable_limit
  let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set E := fun M ↦ {x : E | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab x (hx : ((b : ℝ) + 1) ≤ ‖x‖) ↦ by
    change ((a : ℝ) + 1) ≤ ‖x‖
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hη2)).exists
  let K : ℝ := (M : ℝ) + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hlimsup :
      (atTop.limsup fun n ↦ ((⟨(P n).map (X n), inferInstance⟩ : ProbabilityMeasure E) :
        Measure E) (C M)) ≤ (μZ : Measure E) (C M) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)
  have hlt : (atTop.limsup fun n ↦ ((P n).map (X n)) (C M)) < ENNReal.ofReal η :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hmap : ((P n).map (X n)) (C M) = (P n) {ω | K ≤ ‖X n ω‖} :=
    Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable n) (hC_closed M).measurableSet
  rw [hmap] at hn
  exact (measureReal_mono_of_finite n (s₁ := {ω | K < ‖X n ω‖})
    (s₂ := {ω | K ≤ ‖X n ω‖}) fun _ (hω : K < ‖X n _‖) ↦ hω.le).trans_lt
    (ENNReal.toReal_lt_of_lt_ofReal hn)

end BasicCalculus

section SlutskyProductsAndLinearization

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}

private lemma measureReal_mono_finite [∀ n, IsFiniteMeasure (P n)] (n : ℕ)
    {s₁ s₂ : Set (Ω n)} (h : s₁ ⊆ s₂) :
    (P n).real s₁ ≤ (P n).real s₂ :=
  measureReal_mono h (measure_ne_top (P n) s₂)

/-- Bilinear Slutsky rule: `O_P(1) * o_P(1) = o_P(1)` under a continuous bilinear map. -/
theorem IsLittleOInProb.clm_comp_of_isBigOInProb [∀ n, IsFiniteMeasure (P n)] {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {X : (n : ℕ) → Ω n → E} {Y : (n : ℕ) → Ω n → F}
    (hX : IsBigOInProb P X) (hY : IsLittleOInProb P Y) :
    IsLittleOInProb P (fun n ω ↦ B (X n ω) (Y n ω)) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK_pos, hev⟩ := hX (η / 2) (half_pos hη)
  let M : ℝ := ‖B‖ * K + 1
  have hM_pos : 0 < M := by positivity
  have hY_ev := ((hY (ε / M) (div_pos hε hM_pos)).eventually
    (gt_mem_nhds (half_pos hη)))
  filter_upwards [hev, hY_ev] with n hnX hnY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ ‖B (X n ω) (Y n ω)‖} ⊆
      {ω | K < ‖X n ω‖} ∪ {ω | ε / M ≤ ‖Y n ω‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    have hbound : ‖B (X n ω) (Y n ω)‖ ≤ ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ :=
      B.le_opNorm₂ (X n ω) (Y n ω)
    have h1 : ‖B‖ * ‖X n ω‖ ≤ ‖B‖ * K := mul_le_mul_of_nonneg_left hnot.1 (norm_nonneg B)
    have h2 : ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ < M * (ε / M) := by
      have hle : ‖B‖ * ‖X n ω‖ < M := by linarith
      calc
        ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ ≤ M * ‖Y n ω‖ :=
          mul_le_mul_of_nonneg_right hle.le (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hnot.2 hM_pos
    have h3 : M * (ε / M) = ε := by field_simp [hM_pos.ne']
    have h4 : ‖B (X n ω) (Y n ω)‖ < ε := hbound.trans_lt (h2.trans_eq h3)
    exact not_le_of_gt h4 hω
  have hle : (P n).real {ω | ε ≤ ‖B (X n ω) (Y n ω)‖} ≤
      (P n).real {ω | K < ‖X n ω‖} + (P n).real {ω | ε / M ≤ ‖Y n ω‖} :=
    (measureReal_mono_finite n hsub).trans (measureReal_union_le _ _)
  have hnY' : (P n).real {ω | ε / M ≤ ‖Y n ω‖} < η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hnY
  linarith

/-- Bilinear Slutsky rule: `o_P(1) * O_P(1) = o_P(1)` under a continuous bilinear map. -/
theorem IsLittleOInProb.clm_comp_of_isBigOInProb_right [∀ n, IsFiniteMeasure (P n)] {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {X : (n : ℕ) → Ω n → E} {Y : (n : ℕ) → Ω n → F}
    (hX : IsLittleOInProb P X) (hY : IsBigOInProb P Y) :
    IsLittleOInProb P (fun n ω ↦ B (X n ω) (Y n ω)) := by
  have h := IsLittleOInProb.clm_comp_of_isBigOInProb B.flip hY hX
  simpa only [ContinuousLinearMap.flip_apply] using h

/-- Bilinear Slutsky rule: `O_P(1) * O_P(1) = O_P(1)` under a continuous bilinear map. -/
theorem IsBigOInProb.clm_comp [∀ n, IsFiniteMeasure (P n)] {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {X : (n : ℕ) → Ω n → E} {Y : (n : ℕ) → Ω n → F}
    (hX : IsBigOInProb P X) (hY : IsBigOInProb P Y) :
    IsBigOInProb P (fun n ω ↦ B (X n ω) (Y n ω)) := by
  intro η hη
  obtain ⟨K₁, hK₁, hev₁⟩ := hX (η / 2) (half_pos hη)
  obtain ⟨K₂, hK₂, hev₂⟩ := hY (η / 2) (half_pos hη)
  refine ⟨(‖B‖ + 1) * K₁ * K₂, by positivity, ?_⟩
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂
  have hsub : {ω | (‖B‖ + 1) * K₁ * K₂ < ‖B (X n ω) (Y n ω)‖} ⊆
      {ω | K₁ < ‖X n ω‖} ∪ {ω | K₂ < ‖Y n ω‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hbound : ‖B (X n ω) (Y n ω)‖ ≤ ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ :=
      B.le_opNorm₂ (X n ω) (Y n ω)
    have h1 : ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ ≤ (‖B‖ + 1) * K₁ * K₂ := by
      calc
        ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ ≤ (‖B‖ + 1) * ‖X n ω‖ * ‖Y n ω‖ := by
          gcongr; linarith
        _ ≤ (‖B‖ + 1) * K₁ * K₂ := by
          gcongr
          · exact hnot.1
          · exact hnot.2
    linarith [hbound.trans h1, show (‖B‖ + 1) * K₁ * K₂ < ‖B (X n ω) (Y n ω)‖ from hω]
  exact ((measureReal_mono_finite n hsub).trans (measureReal_union_le _ _)).trans_lt
    (by linarith)

/-- Scalar × vector Slutsky rule: `o_P(1) • O_P(1) = o_P(1)`. -/
theorem IsLittleOInProb.smul_of_isBigOInProb [∀ n, IsFiniteMeasure (P n)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : (n : ℕ) → Ω n → ℝ} {X : (n : ℕ) → Ω n → E}
    (ha : IsLittleOInProb P a) (hX : IsBigOInProb P X) :
    IsLittleOInProb P (fun n ω ↦ a n ω • X n ω) :=
  ha.clm_comp_of_isBigOInProb_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hX

/-- Scalar × vector Slutsky rule: `O_P(1) • o_P(1) = o_P(1)`. -/
theorem IsBigOInProb.smul_isLittleOInProb [∀ n, IsFiniteMeasure (P n)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : (n : ℕ) → Ω n → ℝ} {X : (n : ℕ) → Ω n → E}
    (ha : IsBigOInProb P a) (hX : IsLittleOInProb P X) :
    IsLittleOInProb P (fun n ω ↦ a n ω • X n ω) :=
  hX.clm_comp_of_isBigOInProb (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) ha

/-- Scalar × vector closure: `O_P(1) • O_P(1) = O_P(1)`. -/
theorem IsBigOInProb.smul [∀ n, IsFiniteMeasure (P n)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : (n : ℕ) → Ω n → ℝ} {X : (n : ℕ) → Ω n → E}
    (ha : IsBigOInProb P a) (hX : IsBigOInProb P X) :
    IsBigOInProb P (fun n ω ↦ a n ω • X n ω) :=
  ha.clm_comp (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hX

/-- Scalar product rule: `o_P(1) * O_P(1) = o_P(1)`. -/
theorem IsLittleOInProb.mul_of_isBigOInProb [∀ n, IsFiniteMeasure (P n)]
    {a b : (n : ℕ) → Ω n → ℝ} (ha : IsLittleOInProb P a) (hb : IsBigOInProb P b) :
    IsLittleOInProb P (fun n ω ↦ a n ω * b n ω) :=
  ha.smul_of_isBigOInProb hb

/-- Scalar product rule: `O_P(1) * o_P(1) = o_P(1)`. -/
theorem IsBigOInProb.mul_isLittleOInProb [∀ n, IsFiniteMeasure (P n)]
    {a b : (n : ℕ) → Ω n → ℝ} (ha : IsBigOInProb P a) (hb : IsLittleOInProb P b) :
    IsLittleOInProb P (fun n ω ↦ a n ω * b n ω) :=
  ha.smul_isLittleOInProb hb

/-- Scalar product closure: `O_P(1) * O_P(1) = O_P(1)`. -/
theorem IsBigOInProb.mul [∀ n, IsFiniteMeasure (P n)]
    {a b : (n : ℕ) → Ω n → ℝ} (ha : IsBigOInProb P a) (hb : IsBigOInProb P b) :
    IsBigOInProb P (fun n ω ↦ a n ω * b n ω) :=
  ha.smul hb

/-- Rate-scaling consistency: if `r n → +∞` and `r n • X n = O_P(1)`, then `X n = o_P(1)`. -/
theorem IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb [∀ n, IsFiniteMeasure (P n)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ → ℝ} {X : (n : ℕ) → Ω n → E}
    (hr : Tendsto r atTop atTop) (hX : IsBigOInProb P (fun n ω ↦ r n • X n ω)) :
    IsLittleOInProb P X := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK_pos, hev⟩ := hX η hη
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (K / ε))] with n hn hrn
  have hrn_pos : 0 < r n := (div_pos hK_pos hε).trans hrn
  have hsub : {ω | ε ≤ ‖X n ω‖} ⊆ {ω | K < ‖r n • X n ω‖} := fun ω (hω : ε ≤ ‖X n ω‖) ↦ by
    change K < ‖r n • X n ω‖
    rw [norm_smul, Real.norm_of_nonneg hrn_pos.le]
    exact ((div_lt_iff₀ hε).mp hrn).trans_le (mul_le_mul_of_nonneg_left hω hrn_pos.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono_finite n hsub).trans_lt hn

/-- Quadratic remainder vanishing: if `r n → +∞` and `r n • X n = O_P(1)`, then
`r n * ‖X n‖^2 = o_P(1)`. -/
theorem IsLittleOInProb.mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb
    [∀ n, IsFiniteMeasure (P n)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ → ℝ} {X : (n : ℕ) → Ω n → E} (hr : Tendsto r atTop atTop)
    (hX : IsBigOInProb P (fun n ω ↦ r n • X n ω)) :
    IsLittleOInProb P (fun n ω ↦ r n * ‖X n ω‖ ^ 2) := by
  have hX_o : IsLittleOInProb P X := IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hX
  have hnorm_o : IsLittleOInProb P (fun n ω ↦ ‖X n ω‖) := isLittleOInProb_norm_iff.mpr hX_o
  have hnorm_O : IsBigOInProb P (fun n ω ↦ ‖r n • X n ω‖) := isBigOInProb_norm_iff.mpr hX
  have hprod : IsLittleOInProb P (fun n ω ↦ ‖X n ω‖ * ‖r n • X n ω‖) :=
    hnorm_o.mul_of_isBigOInProb hnorm_O
  refine hprod.of_norm_le zero_le_one ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn ω
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg hn.le (sq_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    norm_smul, Real.norm_of_nonneg hn.le]
  nlinarith [sq (‖X n ω‖)]

/-- Distributional transfer across `o_P(1)` perturbations: if `X n → Z` in distribution,
each `Y n` is `(P n)`-a.e. measurable, and `Y n - X n = o_P(1)`, then `Y n → Z` in
distribution. -/
theorem TendstoInDistribution.of_isLittleOInProb_sub [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X Y : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z P P') (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hsub : IsLittleOInProb P (fun n ω ↦ Y n ω - X n ω)) :
    TendstoInDistribution Y atTop Z P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε hε ↦ by
    simpa only [dist_eq_norm] using hsub ε hε

/-- **Fréchet linearization under `O_P(1)`**: if `r n → +∞`, `r n • (Y n - θ) = O_P(1)`, and
`g : E → F` has Fréchet derivative `g'` at `θ`, then
`r n • (g (Y n) - g θ) - g' (r n • (Y n - θ)) = o_P(1)`. -/
theorem isLittleOInProb_smul_sub_fderiv_of_isBigOInProb [∀ n, IsFiniteMeasure (P n)] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ → ℝ} {Y : (n : ℕ) → Ω n → E} {θ : E} {g : E → F} {g' : E →L[ℝ] F}
    (hr : Tendsto r atTop atTop)
    (hY : IsBigOInProb P (fun n ω ↦ r n • (Y n ω - θ)))
    (hg : HasFDerivAt g g' θ) :
    IsLittleOInProb P (fun n ω ↦ r n • (g (Y n ω) - g θ) - g' (r n • (Y n ω - θ))) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK_pos, hev⟩ := hY η hη
  have hc_pos : 0 < ε / (2 * K) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hc_pos)
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (K / δ))] with n hn hrn
  have hrn_pos : 0 < r n := (div_pos hK_pos hδ_pos).trans hrn
  have hsub : {ω | ε ≤ ‖r n • (g (Y n ω) - g θ) - g' (r n • (Y n ω - θ))‖} ⊆
      {ω | K < ‖r n • (Y n ω - θ)‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hnorm_Y : ‖Y n ω - θ‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hrn_pos.le] at hlt
      exact lt_of_mul_lt_mul_left (hlt.trans_lt ((div_lt_iff₀ hδ_pos).mp hrn)) hrn_pos.le
    have hfderiv := hδ (by rwa [dist_eq_norm] : dist (Y n ω) θ < δ)
    have hlin : r n • (g (Y n ω) - g θ) - g' (r n • (Y n ω - θ)) =
        r n • (g (Y n ω) - g θ - g' (Y n ω - θ)) := by
      rw [map_smul, ← smul_sub]
    have hbound : ‖r n • (g (Y n ω) - g θ) - g' (r n • (Y n ω - θ))‖ < ε := by
      rw [hlin, norm_smul, Real.norm_of_nonneg hrn_pos.le]
      calc
        r n * ‖g (Y n ω) - g θ - g' (Y n ω - θ)‖
            ≤ r n * (ε / (2 * K) * ‖Y n ω - θ‖) := mul_le_mul_of_nonneg_left hfderiv hrn_pos.le
        _ = ε / (2 * K) * (r n * ‖Y n ω - θ‖) := by ring
        _ = ε / (2 * K) * ‖r n • (Y n ω - θ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hrn_pos.le]
        _ ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_left hlt hc_pos.le
        _ = ε / 2 := by field_simp [hK_pos.ne']
        _ < ε := half_lt_self hε
    exact not_le_of_gt hbound hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono_finite n hsub).trans_lt hn

end SlutskyProductsAndLinearization

end StochasticOrder

/-! ### 2. Unit-Length Normalization Fréchet Derivative & Linearization -/

section NormalizationDerivative

/-- The Euclidean norm `v ↦ ‖v‖` on `EuclideanSpace ℝ (Fin p)` is Fréchet differentiable at any
nonzero vector `θ ≠ 0` with derivative `‖θ‖⁻¹ • innerSL ℝ θ`. -/
theorem hasFDerivAt_norm_euclidean {p : ℕ} {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ≠ 0) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖) (‖θ‖⁻¹ • innerSL ℝ θ) θ := by
  have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖ ^ 2)
      (2 • innerSL ℝ θ) θ := (hasStrictFDerivAt_norm_sq θ).hasFDerivAt
  have hne : ‖θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hθ)
  have hsqrt := hsq.sqrt hne
  have hfun : (fun v : EuclideanSpace ℝ (Fin p) ↦ √(‖v‖ ^ 2)) =
      fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖ := by
    ext v
    exact Real.sqrt_sq (norm_nonneg v)
  rw [hfun, Real.sqrt_sq (norm_nonneg θ)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  change (1 / (2 * ‖θ‖)) * ((2 • innerSL ℝ θ) v) = ‖θ‖⁻¹ * (innerSL ℝ θ v)
  have h2 : (2 • innerSL ℝ θ) v = 2 * (innerSL ℝ θ v) := by
    rw [FunLike.coe_smul, Pi.smul_apply]
    simp
  rw [h2]
  have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  field_simp [hnorm_pos.ne']

/-- The unit-length normalization map `v ↦ ‖v‖⁻¹ • v` on `EuclideanSpace ℝ (Fin p)` has Fréchet
derivative `‖θ‖⁻¹ • (I_p - θ θᵀ / ‖θ‖²)` at any nonzero `θ : EuclideanSpace ℝ (Fin p)`. -/
theorem hasFDerivAt_norm_inv_smul {p : ℕ} {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ≠ 0) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖⁻¹ • v)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (‖θ‖⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp))) θ := by
  have hnorm := hasFDerivAt_norm_euclidean hθ
  have hinv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖⁻¹)
      (-(‖θ‖ ^ 2)⁻¹ • (‖θ‖⁻¹ • innerSL ℝ θ)) θ := by
    have hcomp := (hasFDerivAt_inv (norm_ne_zero_iff.mpr hθ)).comp θ hnorm
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    change (‖θ‖⁻¹ • innerSL ℝ θ) v • (-(‖θ‖ ^ 2)⁻¹) = _
    rw [smul_eq_mul, mul_comm]
    rfl
  have hprod := hinv.smul (hasFDerivAt_id θ)
  refine hprod.congr_fderiv ?_
  ext v i
  have hinner : innerSL ℝ θ v = ∑ j : Fin p, θ j * v j := by
    rw [innerSL_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hvec : (Matrix.vecMulVec θ.ofLp θ.ofLp).mulVec v.ofLp =
      (fun k ↦ θ k * ∑ j : Fin p, θ j * v j) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  change (‖θ‖⁻¹ * v.ofLp i + (-(‖θ‖ ^ 2)⁻¹ * (‖θ‖⁻¹ * (innerSL ℝ θ v))) * θ.ofLp i) =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (‖θ‖⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) -
      (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp)) v).ofLp i
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, hvec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hinner]
  field_simp [hnorm_pos.ne']
  ring

/-- The map `c ↦ ‖c‖ ^ (-(2 : ℝ) / 3) • c` on `EuclideanSpace ℝ (Fin p)` has Fréchet derivative
`‖c₃‖ ^ (-(2 : ℝ) / 3) • (I_p - (2 / 3) • ‖c₃‖⁻² • c₃ c₃ᵀ)` at any nonzero `c₃`. -/
theorem hasFDerivAt_norm_rpow_smul {p : ℕ} {c₃ : EuclideanSpace ℝ (Fin p)} (hc₃ : c₃ ≠ 0) :
    HasFDerivAt (fun c : EuclideanSpace ℝ (Fin p) ↦ ‖c‖ ^ (-(2 : ℝ) / 3) • c)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (‖c₃‖ ^ (-(2 : ℝ) / 3) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) -
          ((2 : ℝ) / 3) • (‖c₃‖ ^ 2)⁻¹ • Matrix.vecMulVec c₃.ofLp c₃.ofLp))) c₃ := by
  have hnorm := hasFDerivAt_norm_euclidean hc₃
  have hrpow_scalar : HasDerivAt (fun t : ℝ ↦ t ^ (-(2 : ℝ) / 3))
      ((-(2 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3 - 1)) ‖c₃‖ :=
    Real.hasDerivAt_rpow_const (Or.inl (norm_ne_zero_iff.mpr hc₃))
  have hrpow : HasFDerivAt (fun c : EuclideanSpace ℝ (Fin p) ↦ ‖c‖ ^ (-(2 : ℝ) / 3))
      (((-(2 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3 - 1)) • (‖c₃‖⁻¹ • innerSL ℝ c₃)) c₃ :=
    hrpow_scalar.comp_hasFDerivAt c₃ hnorm
  have hprod := hrpow.smul (hasFDerivAt_id c₃)
  refine hprod.congr_fderiv ?_
  ext v i
  have hinner : innerSL ℝ c₃ v = ∑ j : Fin p, c₃ j * v j := by
    rw [innerSL_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hc₃_pos : 0 < ‖c₃‖ := norm_pos_iff.mpr hc₃
  have hpow_rel : ‖c₃‖ ^ (-(2 : ℝ) / 3 - 1) * ‖c₃‖⁻¹ =
      ‖c₃‖ ^ (-(2 : ℝ) / 3) * (‖c₃‖ ^ 2)⁻¹ := by
    rw [Real.rpow_sub hc₃_pos, Real.rpow_one]
    field_simp [hc₃_pos.ne']
  have hvec : (Matrix.vecMulVec c₃.ofLp c₃.ofLp).mulVec v.ofLp =
      (fun k ↦ c₃ k * ∑ j : Fin p, c₃ j * v j) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  change (‖c₃‖ ^ (-(2 : ℝ) / 3) * v.ofLp i +
      ((-(2 : ℝ) / 3 * ‖c₃‖ ^ (-(2 : ℝ) / 3 - 1)) * (‖c₃‖⁻¹ * (innerSL ℝ c₃ v))) * c₃.ofLp i) =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (‖c₃‖ ^ (-(2 : ℝ) / 3) •
      ((1 : Matrix (Fin p) (Fin p) ℝ) -
        ((2 : ℝ) / 3) • (‖c₃‖ ^ 2)⁻¹ • Matrix.vecMulVec c₃.ofLp c₃.ofLp)) v).ofLp i
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, hvec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hinner]
  calc
    ‖c₃‖ ^ (-(2 : ℝ) / 3) * v.ofLp i +
        (-(2 : ℝ) / 3 * ‖c₃‖ ^ (-(2 : ℝ) / 3 - 1) *
          (‖c₃‖⁻¹ * ∑ j : Fin p, c₃.ofLp j * v.ofLp j)) * c₃.ofLp i
        = ‖c₃‖ ^ (-(2 : ℝ) / 3) * v.ofLp i -
            2 / 3 * (‖c₃‖ ^ (-(2 : ℝ) / 3 - 1) * ‖c₃‖⁻¹) *
              (c₃.ofLp i * ∑ j : Fin p, c₃.ofLp j * v.ofLp j) := by ring
    _ = ‖c₃‖ ^ (-(2 : ℝ) / 3) * v.ofLp i -
          2 / 3 * (‖c₃‖ ^ (-(2 : ℝ) / 3) * (‖c₃‖ ^ 2)⁻¹) *
            (c₃.ofLp i * ∑ j : Fin p, c₃.ofLp j * v.ofLp j) := by rw [hpow_rel]
    _ = ‖c₃‖ ^ (-(2 : ℝ) / 3) *
          (v.ofLp i - 2 / 3 * ((‖c₃‖ ^ 2)⁻¹ * (c₃.ofLp i * ∑ j : Fin p, c₃.ofLp j * v.ofLp j))) :=
          by ring

/-- **Unit-length normalization linearization**: if `θ ≠ 0`, `0 < B`, and
`√n • (Y n - B • θ) = O_P(1)`, then
`√n • (‖Y n‖⁻¹ • Y n - ‖θ‖⁻¹ • θ) - (B * ‖θ‖)⁻¹ • Q_θ (√n • (Y n - B • θ)) = o_P(1)`, where
`Q_θ = I_p - ‖θ‖⁻² θ θᵀ`. -/
theorem isLittleOInProb_sqrt_norm_inv_smul_sub {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)]
    {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)} {θ : EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hθ : θ ≠ 0) (hB : 0 < B)
    (hY : IsBigOInProb P (fun n ω ↦ Real.sqrt n • (Y n ω - B • θ))) :
    IsLittleOInProb P (fun n ω ↦
      Real.sqrt n • (‖Y n ω‖⁻¹ • Y n ω - ‖θ‖⁻¹ • θ) -
        (B * ‖θ‖)⁻¹ • Matrix.toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ) -
          (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp)
          (Real.sqrt n • (Y n ω - B • θ))) := by
  have hBθ : B • θ ≠ 0 := smul_ne_zero hB.ne' hθ
  have hnorm_Bθ : ‖B • θ‖ = B * ‖θ‖ := by rw [norm_smul, Real.norm_of_nonneg hB.le]
  have hunit_Bθ : ‖B • θ‖⁻¹ • (B • θ) = ‖θ‖⁻¹ • θ := by
    rw [hnorm_Bθ, mul_inv, smul_smul]
    congr 1
    field_simp [hB.ne']
  have hproj_eq :
      ((‖B • θ‖)⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (‖B • θ‖ ^ 2)⁻¹ • Matrix.vecMulVec (B • θ).ofLp (B • θ).ofLp)) =
      (B * ‖θ‖)⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp) := by
    have hvec : Matrix.vecMulVec (B • θ).ofLp (B • θ).ofLp =
        (B ^ 2) • Matrix.vecMulVec θ.ofLp θ.ofLp := by
      ext i j
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.smul_apply]
      ring
    rw [hnorm_Bθ, hvec, smul_smul, mul_pow]
    congr 2
    field_simp [hB.ne']
  have hderiv := hasFDerivAt_norm_inv_smul hBθ
  rw [hproj_eq] at hderiv
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlin := isLittleOInProb_smul_sub_fderiv_of_isBigOInProb hr hY hderiv
  refine hlin.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
  dsimp only
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) ((B * ‖θ‖)⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp)) (Real.sqrt n • (Y n ω - B • θ)) =
      (B * ‖θ‖)⁻¹ • Matrix.toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp) (Real.sqrt n • (Y n ω - B • θ)) := by
    rw [Matrix.toEuclideanCLM_apply]
    simp only [map_smul, LinearMap.smul_apply]
    rw [smul_comm]
  rw [hunit_Bθ, hclm]

end NormalizationDerivative

end Papers.arxiv_2508_02412
