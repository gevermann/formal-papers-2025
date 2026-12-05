module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.InformationTheory.Entropy.Differential
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Auxiliary Foundations for Frequentist Asymptotics of Variational Laplace

This module establishes the probabilistic Landau notation (`o_P(1)` and `O_P(1)`), convergence-in-
probability calculus, matrix derivative and covariance-optimality identities, quadratic-form
expectations and the Variational Laplace Taylor-ELBO identity, multivariate Gaussian differential
entropy, the ELBO–KL decomposition, consistent testability from uniformly consistent estimators,
and the preliminary lemmas (`lambertlemma` and `fraclemma`) of Janis Keck, *Frequentist
Asymptotics of Variational Laplace* (`arXiv:2507.17697`).

## Main declarations

* `Papers.arxiv_2507_17697.IsLittleOP`, `Papers.arxiv_2507_17697.IsBigOP`: probabilistic
  Landau notation `o_P(1)` and `O_P(1)` (Section `sec:onotation`, L2720–2732).
* `Papers.arxiv_2507_17697.lambertW_exp_linear_unique`: Lemma `lambertlemma` (L2911–2913).
* `Papers.arxiv_2507_17697.isLittleOP_div_add_nonneg`: Lemma `fraclemma` (L1563–1566).
* `Papers.arxiv_2507_17697.hasFDerivAt_trace_mul_left`,
  `Papers.arxiv_2507_17697.hasFDerivAt_log_det_matrix`,
  `Papers.arxiv_2507_17697.hasFDerivAt_approxElboCov`,
  `Papers.arxiv_2507_17697.approxElboCov_le_neg_inv`: matrix derivative identities
  (Eqs. `derivtrace`, `derivlog`) and global optimality of `S* = -H⁻¹` (L406–409, L2273–2282).
* `Papers.arxiv_2507_17697.integral_quadForm_eq_add_trace`,
  `Papers.arxiv_2507_17697.integral_secondOrderTaylor_eq_add_half_trace`: expectation of
  quadratic forms (Eq. `expectquad`, L2885) and the Variational Laplace Taylor-ELBO expectation
  identity (L2214–2268).
* `Papers.arxiv_2507_17697.relDiffEntropy_multivariateGaussian`: multivariate Gaussian
  differential entropy (Eq. `Gaussianentropy`, L2891).
* `Papers.arxiv_2507_17697.log_evidence_eq_elbo_add_klDiv`: ELBO–KL decomposition (Eq. `decomp`,
  L291, L308).
* `Papers.arxiv_2507_17697.consistent_tests_of_uniformly_consistent_estimator`: consistent
  testability from a uniformly consistent estimator (Section `sec:bleiresults`, L2548–2565).
-/

@[expose] public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Probabilistic Landau Notation (`sec:onotation`, L2720–2732) -/

section LandauNotation

variable {Ω E F : Type*} [MeasurableSpace Ω]

/-- `IsLittleOP P X` states that the sequence of random elements `X : ℕ → Ω → E` converges to `0`
in `P`-probability (`X^{(n)} = o_P(1)`), matching Section `sec:onotation` (L2726). -/
def IsLittleOP [SeminormedAddCommGroup E] (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0)

/-- Unfolding lemma for `IsLittleOP`. -/
theorem isLittleOP_def [SeminormedAddCommGroup E] (P : Measure Ω) (X : ℕ → Ω → E) :
    IsLittleOP P X = ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0) :=
  rfl

/-- Characterization of `IsLittleOP`. -/
@[simp]
theorem isLittleOP_iff [SeminormedAddCommGroup E] {P : Measure Ω} {X : ℕ → Ω → E} :
    IsLittleOP P X ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalence between `IsLittleOP P X` and `MeasureTheory.TendstoInMeasure P X atTop 0` for a
finite measure `P`. -/
theorem isLittleOP_iff_tendstoInMeasure [SeminormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → E} :
    IsLittleOP P X ↔ TendstoInMeasure P X atTop (0 : Ω → E) := by
  rw [isLittleOP_iff, tendstoInMeasure_iff_norm]
  refine forall₂_congr fun ε _ ↦ ?_
  have hset (n : ℕ) : {ω | ε ≤ ‖X n ω - (0 : Ω → E) ω‖} = {ω | ε ≤ ‖X n ω‖} := by
    ext ω; simp
  simp_rw [hset]
  constructor
  · intro h
    have h1 := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top P _)
  · intro h
    have h1 := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h
    simpa [Measure.real, Function.comp_def] using h1

/-- `IsBigOP P X` states that `X : ℕ → Ω → E` is bounded in `P`-probability (`X^{(n)} = O_P(1)`),
matching Section `sec:onotation` (L2729). -/
def IsBigOP [SeminormedAddCommGroup E] (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖X n ω‖} < ε

/-- Unfolding lemma for `IsBigOP`. -/
theorem isBigOP_def [SeminormedAddCommGroup E] (P : Measure Ω) (X : ℕ → Ω → E) :
    IsBigOP P X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖X n ω‖} < ε :=
  rfl

/-- Characterization of `IsBigOP`. -/
@[simp]
theorem isBigOP_iff [SeminormedAddCommGroup E] {P : Measure Ω} {X : ℕ → Ω → E} :
    IsBigOP P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖X n ω‖} < ε :=
  Iff.rfl

/-- `X - c = o_P(1)` is equivalent to `TendstoInMeasure P X atTop (fun _ ↦ c)`. -/
theorem isLittleOP_sub_const_iff_tendstoInMeasure [SeminormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → E} {c : E} :
    IsLittleOP P (fun n ω ↦ X n ω - c) ↔ TendstoInMeasure P X atTop (fun _ ↦ c) := by
  rw [isLittleOP_iff, tendstoInMeasure_iff_norm]
  refine forall₂_congr fun ε _ ↦ ?_
  constructor
  · intro h
    have h1 := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top P _)
  · intro h
    have h1 := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h
    simpa [Measure.real, Function.comp_def] using h1

/-- Almost-sure convergence to a constant `c` gives `X - c = o_P(1)`. -/
theorem isLittleOP_sub_const_of_ae_tendsto [SeminormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → E} {c : E} (hX : ∀ n, AEStronglyMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) :
    IsLittleOP P (fun n ω ↦ X n ω - c) :=
  isLittleOP_sub_const_iff_tendstoInMeasure.mpr
    (MeasureTheory.tendstoInMeasure_of_tendsto_ae hX hae)

/-- Congruence along `EventuallyEq` for `IsLittleOP`. -/
theorem IsLittleOP.congr' [SeminormedAddCommGroup E] {P : Measure Ω}
    {X Y : ℕ → Ω → E} (hX : IsLittleOP P X) (heq : X =ᶠ[atTop] Y) :
    IsLittleOP P Y := by
  intro ε hε
  refine (hX ε hε).congr' (heq.mono fun n hn ↦ ?_)
  rw [hn]

/-- Deterministic convergence `a n → 0` implies `IsLittleOP P (fun n _ ↦ a n)`. -/
theorem isLittleOP_const [SeminormedAddCommGroup E] {P : Measure Ω} {a : ℕ → E}
    (ha : Tendsto a atTop (𝓝 0)) :
    IsLittleOP P (fun n _ ↦ a n) := by
  intro ε hε
  have hev : ∀ᶠ n in atTop, ‖a n‖ < ε :=
    (tendsto_zero_iff_norm_tendsto_zero.mp ha).eventually (gt_mem_nhds hε)
  refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
  have hemp : {ω : Ω | ε ≤ ‖a n‖} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hn
  simp [hemp]

/-- Norm domination preserves `IsLittleOP`. -/
theorem isLittleOP_of_norm_le [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → F}
    (hY : IsLittleOP P Y) (hle : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) :
    IsLittleOP P X := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hY ε hε)
  filter_upwards [hle] with n hn
  exact measureReal_mono fun ω hω ↦ hω.trans (hn ω)

/-- Sum of two `o_P(1)` sequences is `o_P(1)`. -/
theorem IsLittleOP.add [SeminormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → E} (hX : IsLittleOP P X) (hY : IsLittleOP P Y) :
    IsLittleOP P (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε
  have hsum : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤ ‖X n ω‖} + P.real {ω | ε / 2 ≤ ‖Y n ω‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ε ≤ ‖X n ω + Y n ω‖} ⊆ {ω | ε / 2 ≤ ‖X n ω‖} ∪ {ω | ε / 2 ≤ ‖Y n ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    linarith [norm_add_le (X n ω) (Y n ω), hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Negation of an `o_P(1)` sequence is `o_P(1)`. -/
theorem IsLittleOP.neg [SeminormedAddCommGroup E] {P : Measure Ω}
    {X : ℕ → Ω → E} (hX : IsLittleOP P X) :
    IsLittleOP P (fun n ω ↦ -X n ω) := by
  intro ε hε
  simpa only [norm_neg] using hX ε hε

/-- Difference of two `o_P(1)` sequences is `o_P(1)`. -/
theorem IsLittleOP.sub [SeminormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → E} (hX : IsLittleOP P X) (hY : IsLittleOP P Y) :
    IsLittleOP P (fun n ω ↦ X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiple of an `o_P(1)` sequence is `o_P(1)`. -/
theorem IsLittleOP.const_mul {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (c : ℝ) (hX : IsLittleOP P X) :
    IsLittleOP P (fun n ω ↦ c * X n ω) := by
  by_cases hc : c = 0
  · subst hc
    intro ε hε
    have hfun : (fun n ↦ P.real {ω | ε ≤ ‖(0 : ℝ) * X n ω‖}) = fun _ ↦ 0 := by
      ext n
      have h0 : {ω : Ω | ε ≤ ‖(0 : ℝ) * X n ω‖} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ (hle : ε ≤ ‖(0 : ℝ) * _‖) ↦ by
          simp only [zero_mul, norm_zero] at hle; linarith
      rw [h0, measureReal_empty]
    rw [hfun]
    exact tendsto_const_nhds
  · intro ε hε
    have hpos : 0 < ε / |c| := div_pos hε (abs_pos.mpr hc)
    refine (hX (ε / |c|) hpos).congr fun n ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul, div_le_iff₀ (abs_pos.mpr hc)]
    rw [mul_comm]

/-- Continuous mapping theorem for convergence in probability to a constant. -/
theorem isLittleOP_sub_of_continuousAt [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → E} {c : E} {g : E → F}
    (hg : ContinuousAt g c) (hX : IsLittleOP P (fun n ω ↦ X n ω - c)) :
    IsLittleOP P (fun n ω ↦ g (X n ω) - g c) := by
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hX δ hδ)
  refine measureReal_mono fun ω hω ↦ ?_
  by_contra hlt
  have hdist : dist (X n ω) c < δ := by
    rw [dist_eq_norm]; exact not_le.mp hlt
  have hgdist : dist (g (X n ω)) (g c) < ε := hmap hdist
  rw [dist_eq_norm] at hgdist
  exact not_lt_of_ge hω hgdist

/-- Every `o_P(1)` sequence is `O_P(1)`. -/
theorem IsLittleOP.isBigOP [SeminormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → E} (hX : IsLittleOP P X) : IsBigOP P X := by
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [(hX 1 zero_lt_one).eventually (gt_mem_nhds hε)] with n hn
  have hsub : {ω | (1 : ℝ) < ‖X n ω‖} ⊆ {ω | (1 : ℝ) ≤ ‖X n ω‖} :=
    fun ω (hω : (1 : ℝ) < ‖X n ω‖) ↦ le_of_lt hω
  exact (measureReal_mono hsub).trans_lt hn

/-- A sequence converging in probability to a constant `c` is `O_P(1)`. -/
theorem isBigOP_of_isLittleOP_sub_const [SeminormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → E} {c : E}
    (hX : IsLittleOP P (fun n ω ↦ X n ω - c)) : IsBigOP P X := by
  intro ε hε
  refine ⟨‖c‖ + 1, by positivity, ?_⟩
  filter_upwards [(hX 1 zero_lt_one).eventually (gt_mem_nhds hε)] with n hn
  have hsub : {ω | ‖c‖ + 1 < ‖X n ω‖} ⊆ {ω | (1 : ℝ) ≤ ‖X n ω - c‖} := by
    intro ω (hω : ‖c‖ + 1 < ‖X n ω‖)
    have htri : ‖X n ω‖ ≤ ‖X n ω - c‖ + ‖c‖ := by
      simpa [sub_add_cancel] using norm_add_le (X n ω - c) c
    change (1 : ℝ) ≤ ‖X n ω - c‖
    linarith
  exact (measureReal_mono hsub).trans_lt hn

/-- Norm domination preserves `IsBigOP`. -/
theorem isBigOP_of_norm_le [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → F}
    (hY : IsBigOP P Y) (hle : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) :
    IsBigOP P X := by
  intro ε hε
  obtain ⟨M, hM, hev⟩ := hY ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [hev, hle] with n hn hle_n
  have hsub : {ω | M < ‖X n ω‖} ⊆ {ω | M < ‖Y n ω‖} :=
    fun ω hω ↦ lt_of_lt_of_le hω (hle_n ω)
  exact (measureReal_mono hsub).trans_lt hn

/-- Sum of two `O_P(1)` sequences is `O_P(1)`. -/
theorem IsBigOP.add [SeminormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → E} (hX : IsBigOP P X) (hY : IsBigOP P Y) :
    IsBigOP P (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂
  have hsub : {ω | M₁ + M₂ < ‖X n ω + Y n ω‖} ⊆ {ω | M₁ < ‖X n ω‖} ∪ {ω | M₂ < ‖Y n ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hle
    linarith [norm_add_le (X n ω) (Y n ω), hle.1, hle.2]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Product of a real `o_P(1)` sequence and a real `O_P(1)` sequence is `o_P(1)`. -/
theorem IsLittleOP.mul_isBigOP {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} (hX : IsLittleOP P X) (hY : IsBigOP P Y) :
    IsLittleOP P (fun n ω ↦ X n ω * Y n ω) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM, hevY⟩ := hY (η / 2) (half_pos hη)
  have hevX := (hX (ε / M) (div_pos hε hM)).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hevX, hevY] with n hnX hnY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ ‖X n ω * Y n ω‖} ⊆ {ω | ε / M ≤ ‖X n ω‖} ∪ {ω | M < ‖Y n ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul] at hω ⊢
    by_contra! hlt
    have h1 : |X n ω| * |Y n ω| < (ε / M) * M := by
      have hmul1 : |X n ω| * |Y n ω| ≤ |X n ω| * M :=
        mul_le_mul_of_nonneg_left hlt.2 (abs_nonneg _)
      have hmul2 : |X n ω| * M < (ε / M) * M := mul_lt_mul_of_pos_right hlt.1 hM
      exact hmul1.trans_lt hmul2
    rw [div_mul_cancel₀ _ hM.ne'] at h1
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Product of two real sequences converging in probability to constants `a` and `b` converges
in probability to `a * b` (Slutsky's product lemma in probability). -/
theorem isLittleOP_mul_sub_mul {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : IsLittleOP P (fun n ω ↦ X n ω - a))
    (hY : IsLittleOP P (fun n ω ↦ Y n ω - b)) :
    IsLittleOP P (fun n ω ↦ X n ω * Y n ω - a * b) := by
  have hY_big : IsBigOP P Y := isBigOP_of_isLittleOP_sub_const hY
  have h1 : IsLittleOP P (fun n ω ↦ (X n ω - a) * Y n ω) := hX.mul_isBigOP hY_big
  have h2 : IsLittleOP P (fun n ω ↦ a * (Y n ω - b)) := hY.const_mul a
  exact IsLittleOP.congr' (h1.add h2) (Eventually.of_forall fun n ↦ by funext ω; ring)

/-- Quotient of two real sequences converging in probability to `a` and `b ≠ 0` converges in
probability to `a / b` (Slutsky's quotient lemma in probability). -/
theorem isLittleOP_div_sub_div {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hX : IsLittleOP P (fun n ω ↦ X n ω - a))
    (hY : IsLittleOP P (fun n ω ↦ Y n ω - b)) :
    IsLittleOP P (fun n ω ↦ X n ω / Y n ω - a / b) := by
  have hinv : IsLittleOP P (fun n ω ↦ (Y n ω)⁻¹ - b⁻¹) :=
    isLittleOP_sub_of_continuousAt (continuousAt_inv₀ hb) hY
  simpa only [div_eq_mul_inv] using isLittleOP_mul_sub_mul hX hinv

end LandauNotation

/-! ### 2. Preliminary Lemmas: `lambertlemma` (L2911) and `fraclemma` (L1563) -/

section PreliminaryLemmas

/-- **Lemma `lambertlemma`** (Appendix C.4, L2911–2913): for `a > 0`, `b ≥ 0`, and `c ∈ ℝ`,
the equation `e ^ x * (a * x + c) = b` holds if and only if
`x = Real.lambertW (b * Real.exp (c / a) / a) - c / a`. -/
theorem exp_mul_linear_eq_iff_lambertW {a b c x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.exp x * (a * x + c) = b ↔ x = Real.lambertW (b * Real.exp (c / a) / a) - c / a := by
  set y : ℝ := b * Real.exp (c / a) / a
  have hy_nn : 0 ≤ y := by positivity
  have hy_ge : -Real.exp (-1) ≤ y := by linarith [Real.exp_pos (-1 : ℝ)]
  have heq : Real.exp x * (a * x + c) = b ↔ (x + c / a) * Real.exp (x + c / a) = y := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hexp_pos : 0 < Real.exp (c / a) := Real.exp_pos (c / a)
    rw [Real.exp_add]
    constructor
    · intro h
      calc (x + c / a) * (Real.exp x * Real.exp (c / a))
          = (Real.exp x * (a * x + c)) * (Real.exp (c / a) / a) := by
              field_simp [ha_ne]
        _ = b * (Real.exp (c / a) / a) := by rw [h]
        _ = y := by dsimp [y]; ring
    · intro h
      have h1 : (Real.exp x * (a * x + c)) * (Real.exp (c / a) / a) =
          b * (Real.exp (c / a) / a) := by
        calc (Real.exp x * (a * x + c)) * (Real.exp (c / a) / a)
            = (x + c / a) * (Real.exp x * Real.exp (c / a)) := by
                field_simp [ha_ne]
          _ = y := h
          _ = b * (Real.exp (c / a) / a) := by dsimp [y]; ring
      exact mul_right_cancel₀ (div_pos hexp_pos ha).ne' h1
  rw [heq]
  constructor
  · intro hu
    have hu_nn : 0 ≤ x + c / a := by
      by_contra hlt
      have hneg : (x + c / a) * Real.exp (x + c / a) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hlt) (Real.exp_pos _)
      linarith
    have hW := (Real.lambertW_eq_iff hy_ge (by linarith : (-1 : ℝ) ≤ x + c / a)).mpr hu
    linarith
  · intro hx
    have hadd : x + c / a = Real.lambertW y := by linarith
    rw [hadd]
    exact Real.lambertW_mul_exp hy_ge

/-- Existence and uniqueness formulation of **Lemma `lambertlemma`** (L2911–2913). -/
theorem lambertW_exp_linear_unique {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃! x : ℝ, Real.exp x * (a * x + c) = b ∧
      x = Real.lambertW (b * Real.exp (c / a) / a) - c / a := by
  refine ⟨Real.lambertW (b * Real.exp (c / a) / a) - c / a,
    ⟨(exp_mul_linear_eq_iff_lambertW ha hb).mpr rfl, rfl⟩, ?_⟩
  rintro x ⟨hx, -⟩
  exact (exp_mul_linear_eq_iff_lambertW ha hb).mp hx

/-- **Lemma `fraclemma`** (Appendix A.2.2, L1563–1566): if `X = o_P(1)`, `Y ≥ 0`, `Z ≥ 0`, and
`c, d > 0`, then `X / (c * (d + Z) + Y) = o_P(1)`. -/
theorem isLittleOP_div_add_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y Z : ℕ → Ω → ℝ} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hX : IsLittleOP P X)
    (hY : ∀ n ω, 0 ≤ Y n ω) (hZ : ∀ n ω, 0 ≤ Z n ω) :
    IsLittleOP P (fun n ω ↦ X n ω / (c * (d + Z n ω) + Y n ω)) := by
  have hcd : 0 < c * d := mul_pos hc hd
  refine isLittleOP_of_norm_le (hX.const_mul (c * d)⁻¹) (Eventually.of_forall fun n ω ↦ ?_)
  have hden : c * d ≤ c * (d + Z n ω) + Y n ω := by
    have h1 : 0 ≤ c * Z n ω := mul_nonneg hc.le (hZ n ω)
    linarith [hY n ω]
  have hden_pos : 0 < c * (d + Z n ω) + Y n ω := hcd.trans_le hden
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos,
    abs_of_pos (inv_pos.mpr hcd), inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hcd hden

end PreliminaryLemmas

/-! ### 3. Matrix Derivatives & Optimal VL Covariance (`derivtrace`, `derivlog`, L406–409) -/

section MatrixCalculus

open scoped Matrix.Norms.Operator

/-- **Matrix trace derivative** (Eq. `derivtrace`, L2860): the Fréchet derivative of
`X ↦ (X * A).trace` at `X` applied to `H` is `(H * A).trace = (Aᵀ * Hᵀ).trace`. -/
theorem hasFDerivAt_trace_mul_left {ι : Type*} [Fintype ι] (A X : Matrix ι ι ℝ) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ (M * A).trace)
      ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip A)) X := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    (⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip A)
  have hfun : (fun M : Matrix ι ι ℝ ↦ (M * A).trace) = fun M ↦ L M := by
    ext M; rfl
  rw [hfun]
  exact L.hasFDerivAt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Log-determinant matrix derivative** (Eq. `derivlog`, L2868): for invertible `X`, the
Fréchet derivative of `M ↦ Real.log M.det` at `X` applied to `H` is `(X⁻¹ * H).trace`. -/
theorem hasFDerivAt_log_det_matrix {X : Matrix ι ι ℝ} (hX : X.det ≠ 0) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ Real.log M.det)
      ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) X⁻¹)) X :=
  Matrix.hasFDerivAt_log_det_of_det_ne_zero hX

/-- The covariance-dependent part of the Variational Laplace approximate ELBO (Eq. `approxelbo`,
L394 & L2267): `S ↦ (1/2) * tr(S * H) + (1/2) * log det(S)`. -/
noncomputable def approxElboCov (H S : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * (S * H).trace + 2⁻¹ * Real.log S.det

/-- Unfolding lemma for `approxElboCov`. -/
theorem approxElboCov_def (H S : Matrix ι ι ℝ) :
    approxElboCov H S = 2⁻¹ * (S * H).trace + 2⁻¹ * Real.log S.det :=
  rfl

/-- **First-order derivative of the approximate ELBO in `S`** (L406 & L2273): at any positive
definite `S`, the directional derivative of `approxElboCov H` in direction `Δ` is
`(1/2) * tr((H + S⁻¹) * Δ)`. -/
theorem hasFDerivAt_approxElboCov (H : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    HasFDerivAt (approxElboCov H)
      ((2⁻¹ : ℝ) •
        (((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip H)) +
          ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
            (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) S⁻¹)))) S := by
  have h1 := (hasFDerivAt_trace_mul_left H S).const_mul (2⁻¹ : ℝ)
  have h2 := (Matrix.hasFDerivAt_log_det_of_posDef hS).const_mul (2⁻¹ : ℝ)
  have hsum : HasFDerivAt (fun M : Matrix ι ι ℝ ↦ 2⁻¹ * (M * H).trace + 2⁻¹ * Real.log M.det) _ S :=
    h1.add h2
  rw [← smul_add] at hsum
  exact hsum

/-- **Global optimality of `S* = -H⁻¹`** (L409 & L2424): when `-H` is symmetric positive definite,
`S* = (-H)⁻¹` uniquely globally maximizes `approxElboCov H` over all positive definite matrices. -/
theorem approxElboCov_le_neg_inv {H S : Matrix ι ι ℝ} (hH : (-H).PosDef) (hS : S.PosDef) :
    approxElboCov H S ≤ approxElboCov H (-H)⁻¹ := by
  have hA : (-H)⁻¹.PosDef := hH.inv
  have hdet : Real.log S.det ≤ Real.log (-H)⁻¹.det + ((-H)⁻¹⁻¹ * (S - (-H)⁻¹)).trace :=
    Matrix.log_det_le_add_trace_mul_sub hA hS
  have hunit : IsUnit (-H).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hinv_inv : (-H)⁻¹⁻¹ = -H := Matrix.nonsing_inv_nonsing_inv (-H) hunit
  have htr : ((-H)⁻¹⁻¹ * (S - (-H)⁻¹)).trace = -(S * H).trace + ((-H)⁻¹ * H).trace := by
    rw [hinv_inv, Matrix.mul_sub, Matrix.trace_sub, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace_mul_comm H S, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm H (-H)⁻¹]
    ring
  rw [htr] at hdet
  simp only [approxElboCov]
  linarith

/-- Strict uniqueness characterization of the optimal covariance `S* = (-H)⁻¹` (L409, L2424). -/
theorem approxElboCov_eq_neg_inv_iff {H S : Matrix ι ι ℝ} (hH : (-H).PosDef) (hS : S.PosDef) :
    approxElboCov H S = approxElboCov H (-H)⁻¹ ↔ S = (-H)⁻¹ := by
  have hA : (-H)⁻¹.PosDef := hH.inv
  have hunit : IsUnit (-H).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hinv_inv : (-H)⁻¹⁻¹ = -H := Matrix.nonsing_inv_nonsing_inv (-H) hunit
  have htr : ((-H)⁻¹⁻¹ * (S - (-H)⁻¹)).trace = -(S * H).trace + ((-H)⁻¹ * H).trace := by
    rw [hinv_inv, Matrix.mul_sub, Matrix.trace_sub, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace_mul_comm H S, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm H (-H)⁻¹]
    ring
  have hiff := Matrix.log_det_eq_add_trace_mul_sub_iff hA hS
  rw [htr] at hiff
  simp only [approxElboCov]
  constructor
  · intro h
    exact (hiff.mp (by linarith)).symm
  · intro h
    rw [h]

end MatrixCalculus

/-! ### 4. Quadratic-Form Expectation, Taylor-ELBO & Gaussian Entropy (L2214, L2885, L2891) -/

section QuadraticAndEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Expectation of a quadratic form** (Eq. `expectquad`, L2885): if `μ` is a probability measure
on `EuclideanSpace ℝ ι` with finite second moment (`MemLp id 2 μ`), mean `m = ∫ x, x ∂μ`, and
covariance matrix `S = TauCeti.covMatrix μ`, and `A` is a symmetric matrix, then
`∫ x, ⟪x, A.toEuclideanLin x⟫ ∂μ = ⟪m, A.toEuclideanLin m⟫ + (A * S).trace`. -/
theorem integral_quadForm_eq_add_trace (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∫ x, ⟪x, A.toEuclideanLin x⟫ ∂μ =
      ⟪∫ y, y ∂μ, A.toEuclideanLin (∫ y, y ∂μ)⟫ + (A * TauCeti.covMatrix μ).trace := by
  have hAherm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  have h := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hμ hAherm 0
  simpa [sub_zero, add_comm] using h

/-- **Variational Laplace second-order Taylor-ELBO expectation identity** (Appendix B.1.1,
L2214–2268): integrating the second-order Taylor expansion of `L_y` at the mean `m = ∫ θ ∂q`
against a probability measure `q` with mean `m` and covariance `S = TauCeti.covMatrix q` yields
`L₀ + (1/2) * tr(H * S)`. -/
theorem integral_secondOrderTaylor_eq_add_half_trace (q : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure q] (hq : MemLp id 2 q) (L₀ : ℝ) (J : EuclideanSpace ℝ ι)
    (H : Matrix ι ι ℝ) :
    ∫ θ, (L₀ + ⟪J, θ - ∫ y, y ∂q⟫ +
        2⁻¹ * ⟪H.toEuclideanLin (θ - ∫ y, y ∂q), θ - ∫ y, y ∂q⟫) ∂q =
      L₀ + 2⁻¹ * (H * TauCeti.covMatrix q).trace := by
  set m : EuclideanSpace ℝ ι := ∫ y, y ∂q
  have hint_id : Integrable (fun θ : EuclideanSpace ℝ ι ↦ θ) q := hq.integrable one_le_two
  have hint_sub : Integrable (fun θ : EuclideanSpace ℝ ι ↦ θ - m) q :=
    hint_id.sub (integrable_const m)
  have hint_lin : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ⟪J, θ - m⟫) q :=
    hint_sub.const_inner J
  have hint_quad : Integrable (fun θ : EuclideanSpace ℝ ι ↦
      2⁻¹ * ⟪H.toEuclideanLin (θ - m), θ - m⟫) q := by
    have hq0 := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hq H m
    exact (hq0.congr (Eventually.of_forall fun θ ↦ real_inner_comm _ _)).const_mul 2⁻¹
  have hlin_zero : ∫ θ, ⟪J, θ - m⟫ ∂q = 0 := by
    rw [integral_inner hint_sub, integral_sub hint_id (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self, inner_zero_right]
  have hadd1 : Integrable (fun θ : EuclideanSpace ℝ ι ↦ L₀ + ⟪J, θ - m⟫) q :=
    (integrable_const L₀).add hint_lin
  rw [integral_add hadd1 hint_quad, integral_add (integrable_const L₀) hint_lin, integral_const,
    probReal_univ, one_smul, hlin_zero, add_zero, integral_const_mul,
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix q hq H]

/-- **Multivariate Gaussian differential entropy** (Eq. `Gaussianentropy`, L2891): for any mean
`m : EuclideanSpace ℝ ι` and symmetric positive definite covariance matrix `S : Matrix ι ι ℝ`,
the differential entropy relative to Lebesgue measure `volume` equals
`(1/2) * (log (det S) + p + p * log (2π))`. -/
theorem relDiffEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) (multivariateGaussian m S) =
      ((2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) +
        (Fintype.card ι : ℝ) * Real.log (2 * Real.pi)) : ℝ) : EReal) := by
  set μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian m S
  have hdens : μ = (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (TauCeti.Probability.multivariateGaussianPDF m S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have hac : μ ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
    rw [hdens]; exact withDensity_absolutelyContinuous _ _
  have hrn : μ.rnDeriv (volume : Measure (EuclideanSpace ℝ ι)) =ᵐ[volume]
      TauCeti.Probability.multivariateGaussianPDF m S :=
    TauCeti.Probability.rnDeriv_multivariateGaussian hS m
  have hdet_pos : 0 < S.det := hS.det_pos
  have hlog_pdf (x : EuclideanSpace ℝ ι) :
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) =
        -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log S.det -
          2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hdet_pos _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hdet_pos _).ne',
      Real.log_rpow h2pi, Real.log_rpow hdet_pos, Real.log_exp]
    ring
  have hμ_memLp : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hquad_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) μ :=
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hμ_memLp S⁻¹ m).const_mul
      2⁻¹
  have hint_log_μ : Integrable (fun x ↦ Real.log (μ.rnDeriv volume x).toReal) μ := by
    have hcongr : (fun x ↦ Real.log (μ.rnDeriv volume x).toReal) =ᵐ[μ]
        fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
      filter_upwards [hac hrn] with x hx
      rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]
    rw [integrable_congr hcongr]
    simp_rw [hlog_pdf]
    exact (integrable_const _).sub hquad_int
  have hμ_eq : (volume : Measure (EuclideanSpace ℝ ι)).withDensity (μ.rnDeriv volume) = μ := by
    rw [withDensity_congr_ae hrn, ← hdens]
  have hint_vol : Integrable (fun x ↦ (μ.rnDeriv volume x).toReal *
      Real.log (μ.rnDeriv volume x).toReal) (volume : Measure (EuclideanSpace ℝ ι)) := by
    have hwith := integrable_withDensity_iff_integrable_smul₀'
      (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (f := μ.rnDeriv volume) (Measure.measurable_rnDeriv μ volume).aemeasurable
      (Measure.rnDeriv_lt_top μ volume) (g := fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
    rw [hμ_eq] at hwith
    simpa [smul_eq_mul] using hwith.mp hint_log_μ
  rw [relDiffEntropy_of_integrable hac hint_vol]
  congr 1
  have hchange : ∫ x, (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal ∂volume =
      ∫ x, Real.log (μ.rnDeriv volume x).toReal ∂μ := by
    have h1 := integral_withDensity_eq_integral_toReal_smul₀
      (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (f := μ.rnDeriv volume) (Measure.measurable_rnDeriv μ volume).aemeasurable
      (Measure.rnDeriv_lt_top μ volume) (fun x ↦ Real.log (μ.rnDeriv volume x).toReal)
    rw [hμ_eq] at h1
    simpa [smul_eq_mul] using h1.symm
  rw [hchange]
  have hcongr : (fun x ↦ Real.log (μ.rnDeriv volume x).toReal) =ᵐ[μ]
      fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) := by
    filter_upwards [hac hrn] with x hx
    rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]
  rw [integral_congr_ae hcongr]
  simp_rw [hlog_pdf]
  rw [integral_sub (integrable_const _) hquad_int, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  have hinner_eq : ∀ x : EuclideanSpace ℝ ι,
      ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = ⟪S⁻¹.toEuclideanLin (x - m), x - m⟫ :=
    fun x ↦ real_inner_comm _ _
  simp_rw [hinner_eq]
  have hmean : ∫ y, y ∂μ = m := integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix μ = S :=
    TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef
  have hcent := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ
    hμ_memLp S⁻¹
  rw [hmean, hcov] at hcent
  rw [hcent, Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit),
    Matrix.trace_one]
  ring

end QuadraticAndEntropy

/-! ### 5. ELBO–KL Decomposition (`decomp`, L291 & L308) and Consistent Tests (`sec:bleiresults`) -/

section ElboAndTests

/-- **ELBO–KL decomposition** (Eq. `decomp`, L291): for a probability measure `q` absolutely
continuous with respect to a reference measure `ν`, a positive unnormalized joint density
`joint_dens : Θ → ℝ` with finite marginal evidence `Z = ∫ θ, joint_dens θ ∂ν > 0`, and posterior
measure `post = ν.withDensity (fun θ ↦ ENNReal.ofReal (joint_dens θ / Z))`, the log-evidence
equals `ELBO(q) + D_KL(q ‖ post)`. -/
theorem log_evidence_eq_elbo_add_klDiv {Θ : Type*} [MeasurableSpace Θ] {ν q : Measure Θ}
    [SigmaFinite ν] [IsProbabilityMeasure q] {joint_dens : Θ → ℝ} {Z : ℝ}
    (hZ_pos : 0 < Z) (hjoint_meas : Measurable joint_dens)
    (hjoint_pos : ∀ θ, 0 < joint_dens θ) (hZ_eq : ∫ θ, joint_dens θ ∂ν = Z)
    (hjoint_int : Integrable joint_dens ν)
    (hq_ac : q ≪ ν) (hq_log : Integrable (fun θ ↦ Real.log (q.rnDeriv ν θ).toReal) q)
    (hlogj_int : Integrable (fun θ ↦ Real.log (joint_dens θ)) q) :
    let post : Measure Θ := ν.withDensity fun θ ↦ ENNReal.ofReal (joint_dens θ / Z)
    let elbo : ℝ := ∫ θ, Real.log (joint_dens θ) ∂q - ∫ θ, Real.log (q.rnDeriv ν θ).toReal ∂q
    Real.log Z = elbo + (klDiv q post).toReal := by
  intro post elbo
  have hpost_prob : IsProbabilityMeasure post := by
    constructor
    dsimp only [post]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (hjoint_int.div_const Z)
      (Eventually.of_forall fun θ ↦ div_nonneg (hjoint_pos θ).le hZ_pos.le)]
    rw [integral_div, hZ_eq, div_self hZ_pos.ne', ENNReal.ofReal_one]
  have hpost_rn : post.rnDeriv ν =ᵐ[ν] fun θ ↦ ENNReal.ofReal (joint_dens θ / Z) :=
    Measure.rnDeriv_withDensity ν (hjoint_meas.div_const Z).ennreal_ofReal
  have hq_post_ac : q ≪ post := by
    refine hq_ac.trans ?_
    dsimp only [post]
    exact absolutelyContinuous_withDensity_ofReal (hjoint_meas.div_const Z).aemeasurable
      (Eventually.of_forall fun θ ↦ div_pos (hjoint_pos θ) hZ_pos)
  have hq_rn_pos : ∀ᵐ θ ∂q, 0 < (q.rnDeriv ν θ).toReal := by
    have hne0 := Measure.rnDeriv_pos hq_ac
    have hlt := hq_ac (Measure.rnDeriv_lt_top q ν)
    filter_upwards [hne0, hlt] with θ h0 htop
    exact ENNReal.toReal_pos h0.ne' htop.ne
  have hllr_ae : llr q post =ᵐ[q]
      fun θ ↦ Real.log (q.rnDeriv ν θ).toReal - Real.log (joint_dens θ) + Real.log Z := by
    have hchain := hq_ac (Measure.rnDeriv_mul_rnDeriv (μ := q) (ν := post) (κ := ν) hq_post_ac)
    have hpost_rn_q : post.rnDeriv ν =ᵐ[q] fun θ ↦ ENNReal.ofReal (joint_dens θ / Z) :=
      hq_ac hpost_rn
    have hlt_q : ∀ᵐ θ ∂q, q.rnDeriv ν θ < ⊤ := hq_ac (Measure.rnDeriv_lt_top q ν)
    have hlt_p : ∀ᵐ θ ∂q, q.rnDeriv post θ < ⊤ := hq_post_ac (Measure.rnDeriv_lt_top q post)
    filter_upwards [hchain, hpost_rn_q, hq_rn_pos, hlt_q, hlt_p] with θ hmul hp hpos _ _
    have hprod : (q.rnDeriv post θ).toReal * (joint_dens θ / Z) = (q.rnDeriv ν θ).toReal := by
      have h1 := congr_arg ENNReal.toReal hmul
      rw [Pi.mul_apply, ENNReal.toReal_mul, hp,
        ENNReal.toReal_ofReal (div_pos (hjoint_pos θ) hZ_pos).le] at h1
      exact h1
    have hqp_eq : (q.rnDeriv post θ).toReal = (q.rnDeriv ν θ).toReal / (joint_dens θ / Z) := by
      rw [eq_div_iff (div_pos (hjoint_pos θ) hZ_pos).ne']
      exact hprod
    rw [llr_def]
    dsimp only
    rw [hqp_eq, Real.log_div hpos.ne' (div_pos (hjoint_pos θ) hZ_pos).ne',
      Real.log_div (hjoint_pos θ).ne' hZ_pos.ne']
    ring
  rw [toReal_klDiv_of_measure_eq hq_post_ac (by simp), integral_congr_ae hllr_ae]
  have hsub_int : Integrable (fun θ ↦ Real.log (q.rnDeriv ν θ).toReal - Real.log (joint_dens θ))
      q := hq_log.sub hlogj_int
  rw [integral_add hsub_int (integrable_const _), integral_sub hq_log hlogj_int, integral_const,
    probReal_univ, one_smul]
  dsimp only [elbo]
  ring

/-- **Evidence lower bound inequality** (Eq. L308): under the hypotheses of
`log_evidence_eq_elbo_add_klDiv`, `ELBO(q) ≤ log Z`. -/
theorem elbo_le_log_evidence {Θ : Type*} [MeasurableSpace Θ] {ν q : Measure Θ}
    [SigmaFinite ν] [IsProbabilityMeasure q] {joint_dens : Θ → ℝ} {Z : ℝ}
    (hZ_pos : 0 < Z) (hjoint_meas : Measurable joint_dens)
    (hjoint_pos : ∀ θ, 0 < joint_dens θ) (hZ_eq : ∫ θ, joint_dens θ ∂ν = Z)
    (hjoint_int : Integrable joint_dens ν)
    (hq_ac : q ≪ ν) (hq_log : Integrable (fun θ ↦ Real.log (q.rnDeriv ν θ).toReal) q)
    (hlogj_int : Integrable (fun θ ↦ Real.log (joint_dens θ)) q) :
    ∫ θ, Real.log (joint_dens θ) ∂q - ∫ θ, Real.log (q.rnDeriv ν θ).toReal ∂q ≤ Real.log Z := by
  have hdecomp := log_evidence_eq_elbo_add_klDiv hZ_pos hjoint_meas hjoint_pos hZ_eq hjoint_int
    hq_ac hq_log hlogj_int
  dsimp only at hdecomp
  linarith [ENNReal.toReal_nonneg (a := klDiv q
    (ν.withDensity fun θ ↦ ENNReal.ofReal (joint_dens θ / Z)))]

/-- **Consistent testability from a uniformly consistent estimator** (Section `sec:bleiresults`,
L2548–2565): given a uniformly consistent estimator sequence `θ_hat`, the indicator tests
`φ_n = 1_{dist(θ_hat n, θ₀) ≥ ε / 2}` have type-I error tending to `0` at `θ₀` and uniform
type-II error tending to `0` over `{θ | dist θ θ₀ ≥ ε}`. -/
theorem consistent_tests_of_uniformly_consistent_estimator {Θ : Type*} [PseudoMetricSpace Θ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Θ → Measure (Ω n)) [∀ n θ, IsProbabilityMeasure (P n θ)]
    (θ_hat : (n : ℕ) → Ω n → Θ) (θ₀ : Θ)
    (h_unif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ ⨆ θ : Θ, (P n θ).real {ω | δ ≤ dist (θ_hat n ω) θ}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n θ₀).real {ω | ε / 2 ≤ dist (θ_hat n ω) θ₀}) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ⨆ (θ : {θ : Θ // ε ≤ dist θ θ₀}),
      (P n θ.1).real {ω | dist (θ_hat n ω) θ₀ < ε / 2}) atTop (𝓝 0) := by
  have hbd (n : ℕ) (δ : ℝ) : BddAbove (Set.range fun θ : Θ ↦
      (P n θ).real {ω | δ ≤ dist (θ_hat n ω) θ}) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact measureReal_le_one⟩
  constructor
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ le_ciSup (hbd n (ε / 2)) θ₀) (h_unif (ε / 2) (half_pos hε))
  · refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) (h_unif (ε / 2) (half_pos hε))
    · by_cases hne : Nonempty {θ : Θ // ε ≤ dist θ θ₀}
      · exact le_ciSup_of_le ⟨1, by rintro _ ⟨θ, rfl⟩; exact measureReal_le_one⟩
          hne.some measureReal_nonneg
      · have : IsEmpty {θ : Θ // ε ≤ dist θ θ₀} := not_nonempty_iff.mp hne
        rw [Real.iSup_of_isEmpty]
    · by_cases hne : Nonempty {θ : Θ // ε ≤ dist θ θ₀}
      · refine ciSup_le fun ⟨θ, hθ⟩ ↦ ?_
        have hsub : {ω : Ω n | dist (θ_hat n ω) θ₀ < ε / 2} ⊆
            {ω : Ω n | ε / 2 ≤ dist (θ_hat n ω) θ} := by
          intro ω hω
          change ε / 2 ≤ dist (θ_hat n ω) θ
          have htri := dist_triangle_left θ θ₀ (θ_hat n ω)
          linarith [show dist (θ_hat n ω) θ₀ < ε / 2 from hω]
        exact (measureReal_mono hsub).trans (le_ciSup (hbd n (ε / 2)) θ)
      · have : IsEmpty {θ : Θ // ε ≤ dist θ θ₀} := not_nonempty_iff.mp hne
        rw [Real.iSup_of_isEmpty]
        exact le_ciSup_of_le (hbd n (ε / 2)) θ₀ measureReal_nonneg

end ElboAndTests

end Papers.arxiv_2507_17697
