module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "The Asymptotic
   Equivalence of Level-Based and Share-Based Loss Functions", arXiv:2511.14812,
   https://arxiv.org/abs/2511.14812. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_14812/README.md.
-/

public import PaperLib.Probability.Tightness
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2511_14812.SmallSampleAndBenchmarks
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Exchangeability.L2.BlockAverages
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Convergence Rate of Empirical Sum Ratios under Exchangeability and Sparse Deviations

This module formalizes under standard Lean axioms the stochastic-boundedness (`O_p`) and
pathwise-boundedness (`O`) calculus, the exact sparse-deviation decomposition of the empirical
sum ratio $c_n = S_{xn} / S_{yn}$, and the $O_p(n^{-1/2})$ convergence rate for exchangeable
sequences with finite second moments for Charles D. Coleman, *The Asymptotic Equivalence of
Level-Based and Share-Based Loss Functions* (`arXiv:2511.14812v1`). Combined rate propositions and
stochastic benchmark instantiations appear in `Papers.arxiv_2511_14812.CombinedRateAndBenchmarks`,
and the heavy-tailed counterexample appears in
`Papers.arxiv_2511_14812.HeavyTailedCounterexample`.

## Main declarations

* Junk-free stochastic and pathwise boundedness and bridges to `ProbabilityTheory.IsTightFamily`:
  `IsBigOInProb`, `isBigOInProb_def`, `IsDeterministicBigO`, `isDeterministicBigO_def`,
  `isBigOInProb_zero_left`, `isBigOInProb_zero_right_iff`,
  `isBigOInProb_const_iff_isTightFamily`, `IsBigOInProb.add`, `IsBigOInProb.neg`,
  `IsBigOInProb.sub`, `IsBigOInProb.const_mul`, `IsBigOInProb.of_ae_abs_le`,
  `IsBigOInProb.mul_isTightFamily`, `IsDeterministicBigO.isBigOInProb`.
* Exact sparse-deviation identity and sparse-deviation rate:
  `propDev`, `goodDevSet`, `sumRatio_eq_inv_sub_sparse_decomp`,
  `sumRatio_sub_one_eq_sparse_decomp`, `abs_sumRatio_sub_one_le_sparse_decomp`,
  `sumRatio_sub_one_sparse_rate`, `isBigOInProb_sum_abs_propDev_of_ae_bdd`,
  `sumRatio_sub_one_sparse_rate_of_ae_bdd`.
* Exchangeable $O_p(n^{-1/2})$ convergence rate:
  `integral_sampleMean_sub_sq_le_of_exchangeable`,
  `isTightFamily_sqrt_sumRatio_sub_of_exchangeable`,
  `isBigOInProb_sumRatio_sub_of_exchangeable`.

## Source correspondence

* Section 3.2 (`prop:cn_speed` and `eq:cn_decomp`, `arXiv:2511.14812v1`, lines 432–546):
  `IsBigOInProb`, `IsDeterministicBigO`, `propDev`, `goodDevSet`,
  `sumRatio_eq_inv_sub_sparse_decomp`, `sumRatio_sub_one_sparse_rate`,
  `integral_sampleMean_sub_sq_le_of_exchangeable`,
  `isTightFamily_sqrt_sumRatio_sub_of_exchangeable`,
  `isBigOInProb_sumRatio_sub_of_exchangeable`.

## Formalization Notes

In Section 3.2 (`Asymptotic_Equivalence.tex:435–546`, `arXiv:2511.14812v1`, Proposition 1
`prop:cn_speed`):

1. At line 465, the proof invokes `(A1)` ($\mathbb{E}|X_i|^p < \infty$ and
   $\mathbb{E}|Y_i|^p < \infty$ for some $p > 0$) to assert finite second moments for the
   conditional central limit theorem and the $O_p(n^{-1/2})$ rate of $c_n - \mu_x / \mu_y$. When
   $0 < p < 2$ (including $p = 1$), `(A1)`–`(A4)` plus exchangeability and $X_i, Y_i \ge 1$ do not
   imply finite second moments or $\sqrt{n}(c_n - 1) = O_p(1)$ (see
   `Papers.arxiv_2511_14812.HeavyTailedCounterexample`); assuming finite second moments
   (`MemLp (X 0) 2 μ` and `MemLp (Y 0) 2 μ`) proves
   `isTightFamily_sqrt_sumRatio_sub_of_exchangeable` and
   `isBigOInProb_sumRatio_sub_of_exchangeable` for arbitrary exchangeable pairs.
2. In lines 507–545, Equation (2) (`eq:cn_decomp`) has $S_{yn} / S_{xn} = c_n^{-1}$ as its first
   right-hand term (`sumRatio_eq_inv_sub_sparse_decomp`), whereas line 538 substitutes the
   root-$n$ expansion of $c_n$; eliminating $c_n S_{xn}$ instead gives
   $c_n - 1 = -(S_{xn} + S_{yn})^{-1} \sum_{i < n} \delta_{i,n}$
   (`sumRatio_sub_one_eq_sparse_decomp`). Combined rigidity and perturbed-exchangeable rates are
   proved in `CombinedRateAndBenchmarks`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_14812

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

/-! ### Section 1: Junk-Free Stochastic Boundedness (`O_p`) and Tightness Bridge -/

section StochasticBigO

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Stochastic boundedness $Z_n = O_p(R_n)$ under `μ`, formulated multiplicatively as
`M * |R n ω| < |Z n ω|` so that vanishing scale realizations `R n ω = 0` never invoke division by
zero. -/
def IsBigOInProb (μ : Measure Ω) (Z R : ℕ → Ω → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n : ℕ in atTop, μ {ω | M * |R n ω| < |Z n ω|} ≤ ENNReal.ofReal η

/-- Definitional unfolding of `IsBigOInProb`. -/
theorem isBigOInProb_def (μ : Measure Ω) (Z R : ℕ → Ω → ℝ) :
    IsBigOInProb μ Z R ↔
      ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
        ∀ᶠ n : ℕ in atTop, μ {ω | M * |R n ω| < |Z n ω|} ≤ ENNReal.ofReal η :=
  Iff.rfl

/-- Almost-sure pathwise asymptotic boundedness $Z_n(\omega) = O(r_n)$ under `μ`. -/
def IsDeterministicBigO (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |Z n ω| ≤ C * |r n|

/-- Definitional unfolding of `IsDeterministicBigO`. -/
theorem isDeterministicBigO_def (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    IsDeterministicBigO μ Z r ↔
      ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |Z n ω| ≤ C * |r n| :=
  Iff.rfl

/-- The identically zero sequence satisfies `IsDeterministicBigO` for every rate `r`. -/
@[simp]
theorem isDeterministicBigO_zero_left (μ : Measure Ω) (r : ℕ → ℝ) :
    IsDeterministicBigO μ 0 r :=
  Eventually.of_forall fun _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩

/-- Sum closure of `IsDeterministicBigO`. -/
theorem IsDeterministicBigO.add {μ : Measure Ω} {Z₁ Z₂ : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h₁ : IsDeterministicBigO μ Z₁ r) (h₂ : IsDeterministicBigO μ Z₂ r) :
    IsDeterministicBigO μ (fun n ω ↦ Z₁ n ω + Z₂ n ω) r := by
  filter_upwards [h₁, h₂] with ω ⟨C₁, hC₁, hEv₁⟩ ⟨C₂, hC₂, hEv₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, (hEv₁.and hEv₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add hn₁ hn₂).trans_eq (by ring))

/-- Negation closure of `IsDeterministicBigO`. -/
theorem IsDeterministicBigO.neg {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h : IsDeterministicBigO μ Z r) : IsDeterministicBigO μ (fun n ω ↦ -Z n ω) r := by
  simpa only [isDeterministicBigO_def, abs_neg] using h

/-- Difference closure of `IsDeterministicBigO`. -/
theorem IsDeterministicBigO.sub {μ : Measure Ω} {Z₁ Z₂ : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h₁ : IsDeterministicBigO μ Z₁ r) (h₂ : IsDeterministicBigO μ Z₂ r) :
    IsDeterministicBigO μ (fun n ω ↦ Z₁ n ω - Z₂ n ω) r := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiplication preserves `IsDeterministicBigO`. -/
theorem IsDeterministicBigO.const_mul {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h : IsDeterministicBigO μ Z r) (c : ℝ) :
    IsDeterministicBigO μ (fun n ω ↦ c * Z n ω) r := by
  filter_upwards [h] with ω ⟨C, hC, hEv⟩
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, hEv.mono fun n hn ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg c)

/-- The identically zero sequence is $O_p(R_n)$ for every scale `R`. -/
@[simp]
theorem isBigOInProb_zero_left (μ : Measure Ω) (R : ℕ → Ω → ℝ) : IsBigOInProb μ 0 R :=
  fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩

/-- Because `IsBigOInProb` avoids division, $Z_n = O_p(0)$ holds if and only if
$\mu\{\omega : Z_n(\omega) \ne 0\} \to 0$ as $n \to \infty$. -/
theorem isBigOInProb_zero_right_iff (μ : Measure Ω) (Z : ℕ → Ω → ℝ) :
    IsBigOInProb μ Z 0 ↔ Tendsto (fun n ↦ μ {ω | Z n ω ≠ 0}) atTop (𝓝 0) := by
  rw [isBigOInProb_def, ENNReal.tendsto_nhds_zero]
  have hset : ∀ (M : ℝ) (n : ℕ), {ω | M * |(0 : ℕ → Ω → ℝ) n ω| < |Z n ω|} = {ω | Z n ω ≠ 0} :=
    fun M n ↦ by ext ω; simp [abs_pos]
  constructor
  · intro h ε hε
    by_cases htop : ε = ⊤
    · exact Eventually.of_forall fun _ ↦ htop ▸ le_top
    · obtain ⟨M, -, hEv⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' htop)
      simpa only [hset M, ENNReal.ofReal_toReal htop] using hEv
  · intro h η hη
    refine ⟨0, le_rfl, ?_⟩
    simpa only [hset 0] using h (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)

/-- When the deterministic scale sequence `r` is eventually strictly positive, `IsBigOInProb`
against `r` is equivalent to `ProbabilityTheory.IsTightFamily` of the rescaled sequence
`(r n)⁻¹ * Z n ω`. -/
theorem isBigOInProb_const_iff_isTightFamily {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hr : ∀ᶠ n : ℕ in atTop, 0 < r n) :
    IsBigOInProb μ Z (fun n _ ↦ r n) ↔
      ProbabilityTheory.IsTightFamily μ atTop (fun n ω ↦ (r n)⁻¹ * Z n ω) := by
  rw [isBigOInProb_def, ProbabilityTheory.isTightFamily_def]
  refine forall₂_congr fun η _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  have heq : ∀ᶠ n : ℕ in atTop,
      {ω | M * |r n| < |Z n ω|} = {ω | M < ‖(r n)⁻¹ * Z n ω‖} := by
    refine hr.mono fun n hn ↦ ?_
    ext ω
    simp only [Set.mem_ofPred_eq, abs_of_pos hn, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hn)]
    rw [mul_comm (r n)⁻¹, ← div_eq_mul_inv, lt_div_iff₀ hn]
  exact ⟨fun h ↦ (h.and heq).mono fun _ ⟨hn, hset⟩ ↦ hset ▸ hn,
    fun h ↦ (h.and heq).mono fun _ ⟨hn, hset⟩ ↦ hset.symm ▸ hn⟩

/-- Congruence of `IsBigOInProb` under eventual almost-everywhere equality. -/
theorem IsBigOInProb.congr_ae {μ : Measure Ω} {Z₁ Z₂ R : ℕ → Ω → ℝ}
    (hZ : IsBigOInProb μ Z₁ R) (heq : ∀ᶠ n : ℕ in atTop, Z₁ n =ᵐ[μ] Z₂ n) :
    IsBigOInProb μ Z₂ R := fun η hη ↦ by
  obtain ⟨M, hM, hEv⟩ := hZ η hη
  refine ⟨M, hM, (hEv.and heq).mono fun n ⟨hn, hae⟩ ↦ ?_⟩
  refine (measure_mono_ae (hae.mono fun ω hω hlt ↦ ?_)).trans hn
  simpa only [Set.mem_ofPred_eq, hω] using hlt

/-- Sum of two $O_p(R_n)$ sequences is $O_p(R_n)$. -/
theorem IsBigOInProb.add {μ : Measure Ω} {Z₁ Z₂ R : ℕ → Ω → ℝ}
    (h₁ : IsBigOInProb μ Z₁ R) (h₂ : IsBigOInProb μ Z₂ R) :
    IsBigOInProb μ (fun n ω ↦ Z₁ n ω + Z₂ n ω) R := fun η hη ↦ by
  obtain ⟨M₁, hM₁, hEv₁⟩ := h₁ (η / 2) (half_pos hη)
  obtain ⟨M₂, hM₂, hEv₂⟩ := h₂ (η / 2) (half_pos hη)
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, (hEv₁.and hEv₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hsub : {ω | (M₁ + M₂) * |R n ω| < |Z₁ n ω + Z₂ n ω|} ⊆
      {ω | M₁ * |R n ω| < |Z₁ n ω|} ∪ {ω | M₂ * |R n ω| < |Z₂ n ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (Z₁ n ω) (Z₂ n ω)]
  calc μ {ω | (M₁ + M₂) * |R n ω| < |Z₁ n ω + Z₂ n ω|}
      ≤ μ {ω | M₁ * |R n ω| < |Z₁ n ω|} + μ {ω | M₂ * |R n ω| < |Z₂ n ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hn₁ hn₂
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

/-- Negation preserves `IsBigOInProb`. -/
theorem IsBigOInProb.neg {μ : Measure Ω} {Z R : ℕ → Ω → ℝ}
    (h : IsBigOInProb μ Z R) : IsBigOInProb μ (fun n ω ↦ -Z n ω) R := by
  simpa only [isBigOInProb_def, abs_neg] using h

/-- Difference of two $O_p(R_n)$ sequences is $O_p(R_n)$. -/
theorem IsBigOInProb.sub {μ : Measure Ω} {Z₁ Z₂ R : ℕ → Ω → ℝ}
    (h₁ : IsBigOInProb μ Z₁ R) (h₂ : IsBigOInProb μ Z₂ R) :
    IsBigOInProb μ (fun n ω ↦ Z₁ n ω - Z₂ n ω) R := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiplication preserves `IsBigOInProb`. -/
theorem IsBigOInProb.const_mul {μ : Measure Ω} {Z R : ℕ → Ω → ℝ}
    (h : IsBigOInProb μ Z R) (c : ℝ) : IsBigOInProb μ (fun n ω ↦ c * Z n ω) R := fun η hη ↦ by
  obtain ⟨M, hM, hEv⟩ := h η hη
  refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, hEv.mono fun n hn ↦ ?_⟩
  refine (measure_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq, abs_mul, mul_assoc] at hω ⊢
  exact lt_of_mul_lt_mul_left hω (abs_nonneg c)

/-- Eventual almost-everywhere dominance `|Z n ω| ≤ C * |R n ω|` with `0 ≤ C` implies
`IsBigOInProb μ Z R`. -/
theorem IsBigOInProb.of_ae_abs_le {μ : Measure Ω} {Z R : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂μ, |Z n ω| ≤ C * |R n ω|) :
    IsBigOInProb μ Z R := fun η _ ↦ by
  refine ⟨C, hC, hle.mono fun n hn ↦ ?_⟩
  have hzero : μ {ω | C * |R n ω| < |Z n ω|} = 0 :=
    measure_mono_null (fun ω hω ↦ not_le_of_gt (Set.mem_ofPred_eq.mp hω)) (ae_iff.mp hn)
  rw [hzero]; exact bot_le

/-- Dominance of `IsBigOInProb`: if `Z₂ = O_p(R)` and `|Z₁ n ω| ≤ C * |Z₂ n ω|` a.e. eventually,
then `Z₁ = O_p(R)`. -/
theorem IsBigOInProb.mono_ae {μ : Measure Ω} {Z₁ Z₂ R : ℕ → Ω → ℝ}
    (hZ : IsBigOInProb μ Z₂ R) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂μ, |Z₁ n ω| ≤ C * |Z₂ n ω|) :
    IsBigOInProb μ Z₁ R := fun η hη ↦ by
  obtain ⟨M, hM, hEv⟩ := hZ.const_mul C η hη
  refine ⟨M, hM, (hEv.and hle).mono fun n ⟨hn, hae⟩ ↦ ?_⟩
  refine (measure_mono_ae (hae.mono fun ω hω hlt ↦ ?_)).trans hn
  simp only [Set.mem_ofPred_eq] at hlt ⊢
  rw [abs_mul, abs_of_nonneg hC]
  exact hlt.trans_le hω

/-- Rescaling both `Z` and `R` by a common eventually nonzero factor preserves `IsBigOInProb`. -/
theorem IsBigOInProb.div_natCast {μ : Measure Ω} {Z R : ℕ → Ω → ℝ} (h : IsBigOInProb μ Z R) :
    IsBigOInProb μ (fun n ω ↦ Z n ω / (n : ℝ)) (fun n ω ↦ R n ω / (n : ℝ)) := fun η hη ↦ by
  obtain ⟨M, hM, hEv⟩ := h η hη
  refine ⟨M, hM, (hEv.and (eventually_gt_atTop 0)).mono fun n ⟨hn, hpos⟩ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  refine (measure_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos hn_pos] at hω ⊢
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn_pos] at hω
  exact hω

/-- Product of a tight sequence `W` (`O_p(1)`) and an $O_p(R_n)$ sequence `Z` is $O_p(R_n)$. -/
theorem IsBigOInProb.mul_isTightFamily {μ : Measure Ω} {W Z R : ℕ → Ω → ℝ}
    (hW : ProbabilityTheory.IsTightFamily μ atTop W) (hZ : IsBigOInProb μ Z R) :
    IsBigOInProb μ (fun n ω ↦ W n ω * Z n ω) R := fun η hη ↦ by
  obtain ⟨M₁, hM₁, hEv₁⟩ :=
    (ProbabilityTheory.isTightFamily_def μ atTop W ▸ hW) (η / 2) (half_pos hη)
  obtain ⟨M₂, hM₂, hEv₂⟩ := hZ (η / 2) (half_pos hη)
  refine ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, (hEv₁.and hEv₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hsub : {ω | (M₁ * M₂) * |R n ω| < |W n ω * Z n ω|} ⊆
      {ω | M₁ < ‖W n ω‖} ∪ {ω | M₂ * |R n ω| < |Z n ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, abs_mul] at hω
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs, not_or, not_lt] at hmem
    have hprod : |W n ω| * |Z n ω| ≤ (M₁ * M₂) * |R n ω| := by
      calc |W n ω| * |Z n ω|
          ≤ M₁ * (M₂ * |R n ω|) := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) hM₁
        _ = (M₁ * M₂) * |R n ω| := (mul_assoc _ _ _).symm
    exact not_lt_of_ge hprod hω
  calc μ {ω | (M₁ * M₂) * |R n ω| < |W n ω * Z n ω|}
      ≤ μ {ω | M₁ < ‖W n ω‖} + μ {ω | M₂ * |R n ω| < |Z n ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hn₁ hn₂
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

/-- If `Z = O_p(R)` and `R` converges to `0` in `μ`-measure, then `Z` converges to `0` in
`μ`-measure. -/
theorem IsBigOInProb.tendstoInMeasure_zero {μ : Measure Ω} {Z R : ℕ → Ω → ℝ}
    (hZ : IsBigOInProb μ Z R) (hR : TendstoInMeasure μ R atTop 0) :
    TendstoInMeasure μ Z atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact Eventually.of_forall fun _ ↦ htop ▸ le_top
  set η : ℝ := ε.toReal
  have hη : 0 < η := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨M, hM, hEvZ⟩ := hZ (η / 2) (half_pos hη)
  have hM1 : 0 < M + 1 := by linarith
  have hEvR : ∀ᶠ n : ℕ in atTop,
      μ {ω | δ / (M + 1) ≤ ‖R n ω - 0‖} ≤ ENNReal.ofReal (η / 2) :=
    (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hR) (δ / (M + 1))
      (div_pos hδ hM1))) (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
  refine (hEvZ.and hEvR).mono fun n ⟨hnZ, hnR⟩ ↦ ?_
  have hsub : {ω | δ ≤ ‖Z n ω - (0 : Ω → ℝ) ω‖} ⊆
      {ω | M * |R n ω| < |Z n ω|} ∪ {ω | δ / (M + 1) ≤ ‖R n ω - 0‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω
    by_cases hlt : M * |R n ω| < |Z n ω|
    · exact Or.inl hlt
    · refine Or.inr ?_
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
      rw [div_le_iff₀ hM1]
      have hle : |Z n ω| ≤ M * |R n ω| := not_lt.mp hlt
      nlinarith [abs_nonneg (R n ω)]
  calc μ {ω | δ ≤ ‖Z n ω - (0 : Ω → ℝ) ω‖}
      ≤ μ {ω | M * |R n ω| < |Z n ω|} + μ {ω | δ / (M + 1) ≤ ‖R n ω - 0‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hnZ hnR
    _ = ε := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves,
          ENNReal.ofReal_toReal htop]

/-- On a finite measure space, almost-sure pathwise eventual linear dominance `|Z n ω| ≤ C(ω) *
|R n ω|` for a.e.-measurable sequences implies `IsBigOInProb μ Z R`. -/
theorem IsBigOInProb.of_ae_exists_eventually_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z R : ℕ → Ω → ℝ}
    (hZ_meas : ∀ᶠ n : ℕ in atTop, AEMeasurable (Z n) μ)
    (hR_meas : ∀ᶠ n : ℕ in atTop, AEMeasurable (R n) μ)
    (hdom : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |Z n ω| ≤ C * |R n ω|) :
    IsBigOInProb μ Z R := fun η hη ↦ by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hZ_meas.and hR_meas)
  let B : ℕ → Set Ω := fun k ↦
    ⋃ n : {m : ℕ // max k N₀ ≤ m}, {ω | (k : ℝ) * |R n.1 ω| < |Z n.1 ω|}
  have hB_meas : ∀ k : ℕ, NullMeasurableSet (B k) μ := fun k ↦ by
    refine NullMeasurableSet.iUnion fun n ↦ ?_
    rcases hN₀ n.1 ((le_max_right k N₀).trans n.2) with ⟨hmZ, hmR⟩
    have hm_lhs : AEMeasurable (fun ω ↦ (k : ℝ) * |R n.1 ω|) μ :=
      (continuous_const.mul continuous_abs).measurable.comp_aemeasurable hmR
    have hm_rhs : AEMeasurable (fun ω ↦ |Z n.1 ω|) μ :=
      continuous_abs.measurable.comp_aemeasurable hmZ
    exact nullMeasurableSet_lt hm_lhs hm_rhs
  have hB_anti : Antitone B := fun k₁ k₂ hk ω hω ↦ by
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨⟨n, hn⟩, hlt⟩
    refine ⟨⟨n, (max_le_max_right N₀ hk).trans hn⟩, ?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (abs_nonneg _)).trans_lt hlt
  have hB_inter : μ (⋂ k : ℕ, B k) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hdom)
    simp only [Set.mem_ofPred_eq]
    rintro ⟨C, _, hEv⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hEv
    obtain ⟨k, hk⟩ := exists_nat_ge (max C (N₁ : ℝ))
    have hkC : C ≤ (k : ℝ) := (le_max_left _ _).trans hk
    have hkN₁ : N₁ ≤ k := Nat.cast_le.mp ((le_max_right _ _).trans hk)
    have hmem := Set.mem_iInter.mp hω k
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨⟨n, hn⟩, hlt⟩
    have hn_le : |Z n ω| ≤ C * |R n ω| := hN₁ n (hkN₁.trans ((le_max_left k N₀).trans hn))
    have hC_le : C * |R n ω| ≤ (k : ℝ) * |R n ω| :=
      mul_le_mul_of_nonneg_right hkC (abs_nonneg _)
    exact not_lt_of_ge (hn_le.trans hC_le) hlt
  have htend : Tendsto (fun k : ℕ ↦ μ (B k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hB_inter] using
      tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top μ _⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη))
  refine ⟨(K : ℝ), Nat.cast_nonneg K, eventually_atTop.mpr ⟨max K N₀, fun n hn ↦ ?_⟩⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (hK K le_rfl)
  exact Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hω⟩

/-- On a finite measure space, almost-sure deterministic $O(r_n)$ boundedness of an eventually
a.e.-measurable sequence implies stochastic $O_p(r_n)$ boundedness. -/
theorem IsDeterministicBigO.isBigOInProb {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {r : ℕ → ℝ} (h : IsDeterministicBigO μ Z r)
    (hZ_meas : ∀ᶠ n : ℕ in atTop, AEMeasurable (Z n) μ) :
    IsBigOInProb μ Z (fun n _ ↦ r n) :=
  IsBigOInProb.of_ae_exists_eventually_le hZ_meas
    (Eventually.of_forall fun _ ↦ aemeasurable_const) h

end StochasticBigO

/-! ### Section 2: Exact Sparse-Deviation Identity (`eq:cn_decomp`) and Sparse-Deviation Rate -/

section SparseDeviationRate

variable {Ω : Type*}

/-- Unit proportional deviation $\delta_{i,n}(\omega) = Y_i(\omega) - c_n(\omega) X_i(\omega)$
at sample size `n`. -/
def propDev (X Y : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  Y i ω - sumRatio X Y n ω * X i ω

/-- Definitional unfolding of `propDev`. -/
theorem propDev_def (X Y : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) :
    propDev X Y n i ω = Y i ω - sumRatio X Y n ω * X i ω := rfl

/-- Complement $G_n(\omega) = \{0, \dots, n - 1\} \setminus B_n(\omega)$ of the sparse-deviation
index set `sparseDevSet`. -/
def goodDevSet (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) : Finset ℕ :=
  Finset.range n \ sparseDevSet X Y ε n ω

/-- Definitional unfolding of `goodDevSet`. -/
theorem goodDevSet_def (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    goodDevSet X Y ε n ω = Finset.range n \ sparseDevSet X Y ε n ω := rfl

@[simp, grind =]
theorem mem_goodDevSet {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n i : ℕ} {ω : Ω} :
    i ∈ goodDevSet X Y ε n ω ↔ i < n ∧ |propDev X Y n i ω| ≤ ε n := by
  rw [goodDevSet_def, Finset.mem_sdiff, Finset.mem_range, mem_sparseDevSet, propDev_def]
  constructor
  · rintro ⟨hi, hnot⟩
    exact ⟨hi, not_lt.mp fun hlt ↦ hnot ⟨hi, hlt⟩⟩
  · rintro ⟨hi, hle⟩
    exact ⟨hi, fun h ↦ not_lt_of_ge hle h.2⟩

/-- Every index in `goodDevSet` satisfies `|propDev X Y n i ω| ≤ ε n`. -/
theorem abs_propDev_le_of_mem_goodDevSet {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n i : ℕ} {ω : Ω}
    (hi : i ∈ goodDevSet X Y ε n ω) : |propDev X Y n i ω| ≤ ε n :=
  (mem_goodDevSet.mp hi).2

/-- The cardinality of `goodDevSet` is at most `n`. -/
theorem card_goodDevSet_le (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    (goodDevSet X Y ε n ω).card ≤ n :=
  (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range n)

/-- Splitting the total proportional deviation over `goodDevSet` and `sparseDevSet`. -/
theorem sum_goodDevSet_add_sum_sparseDevSet (X Y : ℕ → Ω → ℝ) (ε : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    (∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) +
      (∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω) =
        partialSum Y n ω - sumRatio X Y n ω * partialSum X n ω := by
  rw [goodDevSet_def, Finset.sum_sdiff (sparseDevSet_subset_range X Y ε n ω)]
  simp only [propDev_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← partialSum_def]

/-- **Exact Sparse-Deviation Decomposition** of the empirical sum ratio: when $S_{xn} \ne 0$,
$$c_n = \frac{S_{yn}}{S_{xn}} - \frac{1}{S_{xn}} \sum_{i \in G_n} \delta_{i,n}
  - \frac{1}{S_{xn}} \sum_{i \in B_n} \delta_{i,n}.$$ -/
theorem sumRatio_eq_inv_sub_sparse_decomp {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n : ℕ} {ω : Ω}
    (hSX : partialSum X n ω ≠ 0) :
    sumRatio X Y n ω =
      partialSum Y n ω / partialSum X n ω -
        (partialSum X n ω)⁻¹ * (∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) -
        (partialSum X n ω)⁻¹ * (∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω) := by
  have hsum := sum_goodDevSet_add_sum_sparseDevSet X Y ε n ω
  have hlin : (partialSum X n ω)⁻¹ * (∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) +
      (partialSum X n ω)⁻¹ * (∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω) =
        (partialSum X n ω)⁻¹ * (partialSum Y n ω - sumRatio X Y n ω * partialSum X n ω) := by
    rw [← mul_add, hsum]
  calc sumRatio X Y n ω
      = partialSum Y n ω / partialSum X n ω -
          (partialSum X n ω)⁻¹ * (partialSum Y n ω - sumRatio X Y n ω * partialSum X n ω) := by
        field_simp [hSX]; ring
    _ = partialSum Y n ω / partialSum X n ω -
          (partialSum X n ω)⁻¹ * (∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) -
          (partialSum X n ω)⁻¹ * (∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω) := by
        linarith

/-- Exact finite-sample sparse-deviation identity for $c_n - 1$: when $S_{yn} \ne 0$ and
$S_{xn} + S_{yn} \ne 0$,
$$c_n - 1 = -\frac{1}{S_{xn} + S_{yn}} \sum_{i \in G_n} \delta_{i,n}
  - \frac{1}{S_{xn} + S_{yn}} \sum_{i \in B_n} \delta_{i,n}.$$ -/
theorem sumRatio_sub_one_eq_sparse_decomp {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n : ℕ} {ω : Ω}
    (hSY : partialSum Y n ω ≠ 0) (hSXY : partialSum X n ω + partialSum Y n ω ≠ 0) :
    sumRatio X Y n ω - 1 =
      -(partialSum X n ω + partialSum Y n ω)⁻¹ *
          (∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) -
        (partialSum X n ω + partialSum Y n ω)⁻¹ *
          (∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω) := by
  have hsum := sum_goodDevSet_add_sum_sparseDevSet X Y ε n ω
  have htot : partialSum Y n ω - sumRatio X Y n ω * partialSum X n ω =
      -(sumRatio X Y n ω - 1) * (partialSum X n ω + partialSum Y n ω) := by
    rw [sumRatio_def]; field_simp [hSY]; ring
  calc sumRatio X Y n ω - 1
      = -(partialSum X n ω + partialSum Y n ω)⁻¹ *
          (-(sumRatio X Y n ω - 1) * (partialSum X n ω + partialSum Y n ω)) := by
        field_simp [hSXY]
    _ = -(partialSum X n ω + partialSum Y n ω)⁻¹ *
          ((∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) +
            (∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω)) := by
        rw [← htot, ← hsum]
    _ = -(partialSum X n ω + partialSum Y n ω)⁻¹ *
          (∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) -
        (partialSum X n ω + partialSum Y n ω)⁻¹ *
          (∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω) := by
        ring

/-- Bound on the `goodDevSet` sum: `|∑_{i ∈ G_n} δ_{i,n}| ≤ n * ε_n` whenever `0 ≤ ε n`. -/
theorem abs_sum_goodDevSet_le {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n : ℕ} {ω : Ω} (hε : 0 ≤ ε n) :
    |∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω| ≤ (n : ℝ) * ε n := by
  calc |∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω|
      ≤ ∑ i ∈ goodDevSet X Y ε n ω, |propDev X Y n i ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ goodDevSet X Y ε n ω, ε n :=
        Finset.sum_le_sum fun _ hi ↦ abs_propDev_le_of_mem_goodDevSet hi
    _ = ((goodDevSet X Y ε n ω).card : ℝ) * ε n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ε n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_goodDevSet_le X Y ε n ω)) hε

/-- Finite-sample bound on $|c_n - 1|$ into the alignment term $n \varepsilon_n / S_{xn}$ and the
sparse-deviation sum $S_{xn}^{-1} |\sum_{i \in B_n} \delta_{i,n}|$ when $S_{xn}, S_{yn} > 0$ and
$\varepsilon_n \ge 0$. -/
theorem abs_sumRatio_sub_one_le_sparse_decomp {X Y : ℕ → Ω → ℝ} {ε : ℕ → ℝ} {n : ℕ} {ω : Ω}
    (hSX : 0 < partialSum X n ω) (hSY : 0 < partialSum Y n ω) (hε : 0 ≤ ε n) :
    |sumRatio X Y n ω - 1| ≤
      ((n : ℝ) * ε n) / partialSum X n ω +
        (partialSum X n ω)⁻¹ * |∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω| := by
  have hSXY : 0 < partialSum X n ω + partialSum Y n ω := add_pos hSX hSY
  have hinv_le : (partialSum X n ω + partialSum Y n ω)⁻¹ ≤ (partialSum X n ω)⁻¹ :=
    inv_anti₀ hSX (by linarith)
  rw [sumRatio_sub_one_eq_sparse_decomp hSY.ne' hSXY.ne']
  set g := ∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω
  set b := ∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω
  have htri : |-(partialSum X n ω + partialSum Y n ω)⁻¹ * g -
      (partialSum X n ω + partialSum Y n ω)⁻¹ * b| ≤
        (partialSum X n ω + partialSum Y n ω)⁻¹ * (|g| + |b|) := by
    rw [show -(partialSum X n ω + partialSum Y n ω)⁻¹ * g -
      (partialSum X n ω + partialSum Y n ω)⁻¹ * b =
        -(partialSum X n ω + partialSum Y n ω)⁻¹ * (g + b) by ring,
      abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hSXY)]
    exact mul_le_mul_of_nonneg_left (abs_add_le g b) (inv_pos.mpr hSXY).le
  calc |-(partialSum X n ω + partialSum Y n ω)⁻¹ * g -
        (partialSum X n ω + partialSum Y n ω)⁻¹ * b|
      ≤ (partialSum X n ω + partialSum Y n ω)⁻¹ * (|g| + |b|) := htri
    _ ≤ (partialSum X n ω)⁻¹ * (|g| + |b|) :=
        mul_le_mul_of_nonneg_right hinv_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (partialSum X n ω)⁻¹ * ((n : ℝ) * ε n + |b|) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (abs_sum_goodDevSet_le hε) |b|)
          (inv_pos.mpr hSX).le
    _ = ((n : ℝ) * ε n) / partialSum X n ω + (partialSum X n ω)⁻¹ * |b| := by
        rw [mul_add, div_eq_inv_mul]

section MeasurableSparseHelpers

variable [MeasurableSpace Ω]

private lemma aemeasurable_finset_sum_fun {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
  rw [heq]
  exact Finset.aemeasurable_sum s hf

private lemma aemeasurable_partialSum {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, AEMeasurable (X i) μ) (n : ℕ) :
    AEMeasurable (fun ω ↦ partialSum X n ω) μ := by
  simp_rw [partialSum_def]
  exact aemeasurable_finset_sum_fun (Finset.range n) fun i _ ↦ hX i

private lemma aemeasurable_sumRatio {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, AEMeasurable (X i) μ) (hY : ∀ i : ℕ, AEMeasurable (Y i) μ) (n : ℕ) :
    AEMeasurable (fun ω ↦ sumRatio X Y n ω) μ := by
  simp_rw [sumRatio_def]
  exact (aemeasurable_partialSum hX n).div (aemeasurable_partialSum hY n)

private lemma aemeasurable_propDev {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, AEMeasurable (X i) μ) (hY : ∀ i : ℕ, AEMeasurable (Y i) μ) (n i : ℕ) :
    AEMeasurable (fun ω ↦ propDev X Y n i ω) μ :=
  (hY i).sub ((aemeasurable_sumRatio hX hY n).mul (hX i))

private lemma aemeasurable_card_sparseDevSet {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, AEMeasurable (X i) μ) (hY : ∀ i : ℕ, AEMeasurable (Y i) μ)
    (ε : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ)) μ := by
  have heq : (fun ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.range n,
        ({u : ℝ | ε n < |u|}.indicator (fun _ ↦ (1 : ℝ)) (propDev X Y n i ω)) := by
    ext ω
    rw [sparseDevSet_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : ε n < |propDev X Y n i ω|
    · have hlt' : ε n < |Y i ω - sumRatio X Y n ω * X i ω| := by simpa [propDev_def] using hlt
      simp only [hlt', ↓reduceIte, Nat.cast_one]
      have hmem : propDev X Y n i ω ∈ {u : ℝ | ε n < |u|} := Set.mem_ofPred_eq.mpr hlt
      exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).symm
    · have hlt' : ¬ ε n < |Y i ω - sumRatio X Y n ω * X i ω| := by simpa [propDev_def] using hlt
      simp only [hlt', ↓reduceIte, Nat.cast_zero]
      have hnmem : propDev X Y n i ω ∉ {u : ℝ | ε n < |u|} :=
        fun hmem ↦ hlt (Set.mem_ofPred_eq.mp hmem)
      exact (Set.indicator_of_notMem hnmem (fun _ ↦ (1 : ℝ))).symm
  rw [heq]
  exact aemeasurable_finset_sum_fun (Finset.range n) fun i _ ↦
    (measurable_const.indicator
      (isOpen_lt continuous_const continuous_abs).measurableSet).comp_aemeasurable
        (aemeasurable_propDev hX hY n i)

private lemma aemeasurable_sum_goodDevSet {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, AEMeasurable (X i) μ) (hY : ∀ i : ℕ, AEMeasurable (Y i) μ)
    (ε : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) μ := by
  have heq : (fun ω ↦ ∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω) =
      fun ω ↦ ∑ i ∈ Finset.range n,
        ({u : ℝ | |u| ≤ ε n}.indicator id (propDev X Y n i ω)) := by
    ext ω
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun i ↦ i ∈ goodDevSet X Y ε n ω)]
    have hs1 : (Finset.range n).filter (fun i ↦ i ∈ goodDevSet X Y ε n ω) =
        goodDevSet X Y ε n ω := by
      ext i; simp only [Finset.mem_filter, mem_goodDevSet, Finset.mem_range]; tauto
    have h1 : ∀ i ∈ (Finset.range n).filter (fun i ↦ i ∈ goodDevSet X Y ε n ω),
        {u : ℝ | |u| ≤ ε n}.indicator id (propDev X Y n i ω) = propDev X Y n i ω := fun i hi ↦
      Set.indicator_of_mem (abs_propDev_le_of_mem_goodDevSet (hs1 ▸ hi)) id
    have h2 : ∀ i ∈ (Finset.range n).filter (fun i ↦ ¬ i ∈ goodDevSet X Y ε n ω),
        {u : ℝ | |u| ≤ ε n}.indicator id (propDev X Y n i ω) = 0 := fun i hi ↦ by
      have hi' := Finset.mem_filter.mp hi
      have hnot : ¬ |propDev X Y n i ω| ≤ ε n := fun hle ↦
        hi'.2 (mem_goodDevSet.mpr ⟨Finset.mem_range.mp hi'.1, hle⟩)
      exact Set.indicator_of_notMem hnot id
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero, hs1]
  rw [heq]
  exact aemeasurable_finset_sum_fun (Finset.range n) fun i _ ↦
    (measurable_id.indicator
      (isClosed_le continuous_abs continuous_const).measurableSet).comp_aemeasurable
        (aemeasurable_propDev hX hY n i)

/-- Under `CesaroRegularityAssumptions` (or almost-sure sample-mean convergence and pathwise level
bounds), the sparse-deviation sum $\sum_{i \in B_n} |\delta_{i,n}|$ is automatically $O_p(|B_n|)$
whenever $(X_i, Y_i)$ is almost surely bounded across units. -/
theorem isBigOInProb_sum_abs_propDev_of_ae_bdd {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {μx μy : ℝ} {ε : ℕ → ℝ}
    (hXY_meas : ∀ i : ℕ, AEMeasurable (X i) μ ∧ AEMeasurable (Y i) μ)
    (hμy : 0 < μy)
    (hmeans : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy))
    (hbdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, 0 < B ∧ ∀ i : ℕ, |X i ω| ≤ B ∧ |Y i ω| ≤ B) :
    IsBigOInProb μ (fun n ω ↦ ∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω|)
      (fun n ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ)) := by
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hXY_meas i).1
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hXY_meas i).2
  have hZ_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ ∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω|) μ := fun n ↦ by
    have heq : (fun ω ↦ ∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω|) =
        fun ω ↦ ∑ i ∈ Finset.range n,
          ({u : ℝ | ε n < |u|}.indicator abs (propDev X Y n i ω)) := by
      ext ω
      rw [sparseDevSet_def, ← Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun i ↦ ε n < |Y i ω - sumRatio X Y n ω * X i ω|)]
      have h1 : ∀ i ∈ (Finset.range n).filter
          (fun i ↦ ε n < |Y i ω - sumRatio X Y n ω * X i ω|),
          {u : ℝ | ε n < |u|}.indicator abs (propDev X Y n i ω) = |propDev X Y n i ω| :=
        fun i hi ↦ Set.indicator_of_mem (Finset.mem_filter.mp hi).2 abs
      have h2 : ∀ i ∈ (Finset.range n).filter
          (fun i ↦ ¬ ε n < |Y i ω - sumRatio X Y n ω * X i ω|),
          {u : ℝ | ε n < |u|}.indicator abs (propDev X Y n i ω) = 0 :=
        fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 abs
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
    rw [heq]
    exact aemeasurable_finset_sum_fun (Finset.range n) fun i _ ↦
      (continuous_abs.measurable.indicator
        (isOpen_lt continuous_const continuous_abs).measurableSet).comp_aemeasurable
          (aemeasurable_propDev hX_meas hY_meas n i)
  refine IsBigOInProb.of_ae_exists_eventually_le
    (Eventually.of_forall hZ_meas)
    (Eventually.of_forall fun n ↦ aemeasurable_card_sparseDevSet hX_meas hY_meas ε n) ?_
  filter_upwards [hmeans, hbdd] with ω ⟨hx, hy⟩ ⟨B, hB, hb⟩
  have hcn : Tendsto (fun n : ℕ ↦ sumRatio X Y n ω) atTop (𝓝 (μx / μy)) :=
    tendsto_sumRatio_of_tendsto_means hx hy hμy.ne'
  have hcn_bdd : ∀ᶠ n : ℕ in atTop, |sumRatio X Y n ω| ≤ |μx / μy| + 1 :=
    (tendsto_order.mp hcn.abs).2 (|μx / μy| + 1) (lt_add_one _) |>.mono fun _ h ↦ h.le
  refine ⟨(|μx / μy| + 2) * B, by positivity, hcn_bdd.mono fun n hn ↦ ?_⟩
  have hsum_abs : |(∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω|)| =
      ∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω| :=
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hcard_abs : |((sparseDevSet X Y ε n ω).card : ℝ)| =
      ((sparseDevSet X Y ε n ω).card : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [hsum_abs, hcard_abs]
  calc ∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω|
      ≤ ∑ _ ∈ sparseDevSet X Y ε n ω, (|μx / μy| + 2) * B := Finset.sum_le_sum fun i _ ↦ by
        calc |propDev X Y n i ω|
            ≤ |Y i ω| + |sumRatio X Y n ω| * |X i ω| := by
              rw [propDev_def, ← abs_mul]; exact abs_sub _ _
          _ ≤ B + (|μx / μy| + 1) * B :=
              add_le_add (hb i).2 (mul_le_mul hn (hb i).1 (abs_nonneg _) (by positivity))
          _ = (|μx / μy| + 2) * B := by ring
    _ = ((|μx / μy| + 2) * B) * ((sparseDevSet X Y ε n ω).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Sparse-Deviation Rate Theorem**: under stable positive sample means $S_{xn}/n \to \mu_x > 0$
and $S_{yn}/n \to \mu_y > 0$, vanishing threshold $\varepsilon_n \ge 0$ with $\varepsilon_n \to 0$,
sparse deviations $|B_n|/n \to 0$ a.s., and $\sum_{i \in B_n} |\delta_{i,n}| = O_p(|B_n|)$ on a
nonzero finite measure space, the asymptotic scales agree ($\mu_x = \mu_y$) and $c_n - \mu_x/\mu_y$
decomposes eventually almost everywhere as $V_n + W_n$ with $V_n = O(\varepsilon_n)$ and
$W_n = O_p(|B_n| / n)$. -/
theorem sumRatio_sub_one_sparse_rate {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ]
    {X Y : ℕ → Ω → ℝ} {μx μy : ℝ} {ε : ℕ → ℝ}
    (hXY_meas : ∀ i : ℕ, AEMeasurable (X i) μ ∧ AEMeasurable (Y i) μ)
    (hμx : 0 < μx) (hμy : 0 < μy)
    (hmeans : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy))
    (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hsparse : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hsum_op : IsBigOInProb μ (fun n ω ↦ ∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω|)
      (fun n ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ))) :
    μx = μy ∧ ∃ V W : ℕ → Ω → ℝ,
      (∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sumRatio X Y n ω - μx / μy = V n ω + W n ω) ∧
      IsDeterministicBigO μ V ε ∧
      IsBigOInProb μ W (fun n ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ)) := by
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hXY_meas i).1
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hXY_meas i).2
  let posEvent : ℕ → Set Ω := fun n ↦ {ω | 0 < partialSum X n ω ∧ 0 < partialSum Y n ω}
  have hpos_meas : ∀ n : ℕ, NullMeasurableSet (posEvent n) μ := fun n ↦
    ((aemeasurable_partialSum hX_meas n).nullMeasurable measurableSet_Ioi).inter
      ((aemeasurable_partialSum hY_meas n).nullMeasurable measurableSet_Ioi)
  let V : ℕ → Ω → ℝ := fun n ω ↦
    (posEvent n).indicator
      (fun ω' ↦ -(partialSum X n ω' + partialSum Y n ω')⁻¹ *
        ∑ i ∈ goodDevSet X Y ε n ω', propDev X Y n i ω') ω
  let W : ℕ → Ω → ℝ := fun n ω ↦
    (posEvent n).indicator
      (fun ω' ↦ -(partialSum X n ω' + partialSum Y n ω')⁻¹ *
        ∑ i ∈ sparseDevSet X Y ε n ω', propDev X Y n i ω') ω
  let Q : ℕ → Ω → ℝ := fun n ω ↦
    (posEvent n).indicator
      (fun ω' ↦ (n : ℝ) / (partialSum X n ω' + partialSum Y n ω')) ω
  have hpos_ae : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ posEvent n := by
    filter_upwards [hmeans] with ω ⟨hx, hy⟩
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hx).1 0 hμx,
        (tendsto_order.mp hy).1 0 hμy] with n hn hx_pos hy_pos
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact ⟨(div_pos_iff_of_pos_right hn').mp hx_pos, (div_pos_iff_of_pos_right hn').mp hy_pos⟩
  have hdecomp_one : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sumRatio X Y n ω - 1 = V n ω + W n ω := by
    filter_upwards [hpos_ae] with ω hω
    filter_upwards [hω] with n hn
    simp only [V, W, Set.indicator_of_mem hn]
    have heq := sumRatio_sub_one_eq_sparse_decomp (ε := ε) hn.2.ne' (add_pos hn.1 hn.2).ne'
    linarith
  have hV_bigO : IsDeterministicBigO μ V ε := by
    filter_upwards [hmeans] with ω ⟨hx, hy⟩
    refine ⟨2 / μx, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hx).1 (μx / 2) (half_lt_self hμx),
        (tendsto_order.mp hy).1 0 hμy] with n hn hx_half hy_pos
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSX_ge : (μx / 2) * (n : ℝ) ≤ partialSum X n ω := (le_div_iff₀ hn').mp hx_half.le
    have hSX_pos : 0 < partialSum X n ω := lt_of_lt_of_le (by positivity) hSX_ge
    have hSY_pos : 0 < partialSum Y n ω := (div_pos_iff_of_pos_right hn').mp hy_pos
    have hmem : ω ∈ posEvent n := ⟨hSX_pos, hSY_pos⟩
    have hSXY_ge : (μx / 2) * (n : ℝ) ≤ partialSum X n ω + partialSum Y n ω := by linarith
    simp only [V, Set.indicator_of_mem hmem, abs_mul, abs_neg,
      abs_of_pos (inv_pos.mpr (add_pos hSX_pos hSY_pos)), abs_of_nonneg (hε_nn n)]
    calc (partialSum X n ω + partialSum Y n ω)⁻¹ *
          |∑ i ∈ goodDevSet X Y ε n ω, propDev X Y n i ω|
        ≤ ((μx / 2) * (n : ℝ))⁻¹ * ((n : ℝ) * ε n) :=
          mul_le_mul (inv_anti₀ (by positivity) hSXY_ge) (abs_sum_goodDevSet_le (hε_nn n))
            (abs_nonneg _) (by positivity)
      _ = (2 / μx) * ε n := by field_simp [hn'.ne', hμx.ne']
  have hQ_meas : ∀ n : ℕ, AEMeasurable (Q n) μ := fun n ↦
    (aemeasurable_const.div ((aemeasurable_partialSum hX_meas n).add
      (aemeasurable_partialSum hY_meas n))).indicator₀ (hpos_meas n)
  have hQ_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Q n ω) atTop (𝓝 ((μx + μy)⁻¹)) := by
    filter_upwards [hmeans, hpos_ae] with ω ⟨hx, hy⟩ hpos
    have hlim : Tendsto (fun n : ℕ ↦ 1 / (partialSum X n ω / (n : ℝ) +
        partialSum Y n ω / (n : ℝ))) atTop (𝓝 (1 / (μx + μy))) :=
      tendsto_const_nhds.div (hx.add hy) (add_pos hμx hμy).ne'
    rw [one_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hmem
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Q, Set.indicator_of_mem hmem]
    field_simp [hn0, (add_pos hmem.1 hmem.2).ne']
  have hQ_tight : ProbabilityTheory.IsTightFamily μ atTop Q :=
    ProbabilityTheory.IsTightFamily.of_tendstoInMeasure
      (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hQ_meas n).aestronglyMeasurable) hQ_ae)
      aemeasurable_const
  have hW_bigO : IsBigOInProb μ W
      (fun n ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ)) := by
    have hprod := hsum_op.div_natCast.mul_isTightFamily hQ_tight
    refine hprod.mono_ae (C := 1) zero_le_one ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun ω ↦ ?_
    rw [one_mul]
    by_cases hmem : ω ∈ posEvent n
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hSXY : 0 < partialSum X n ω + partialSum Y n ω := add_pos hmem.1 hmem.2
      simp only [W, Q, Set.indicator_of_mem hmem]
      have h1 : |-(partialSum X n ω + partialSum Y n ω)⁻¹ *
          ∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω| =
          (partialSum X n ω + partialSum Y n ω)⁻¹ *
            |∑ i ∈ sparseDevSet X Y ε n ω, propDev X Y n i ω| := by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hSXY)]
      have h2 : |((n : ℝ) / (partialSum X n ω + partialSum Y n ω)) *
          ((∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω|) / (n : ℝ))| =
          (partialSum X n ω + partialSum Y n ω)⁻¹ *
            ∑ i ∈ sparseDevSet X Y ε n ω, |propDev X Y n i ω| := by
        rw [abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg n) hSXY.le)
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg n)))]
        field_simp [hn0, hSXY.ne']
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hSXY).le
    · simp [W, Q, Set.indicator_of_notMem hmem]
  have hμ_eq : μx = μy := by
    have hV_zero_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ V n ω) atTop (𝓝 0) := by
      filter_upwards [hV_bigO] with ω ⟨C, _, hEv⟩
      refine squeeze_zero_norm' ?_ (by simpa using hε_zero.const_mul C)
      filter_upwards [hEv] with n hn
      simpa [Real.norm_eq_abs, abs_of_nonneg (hε_nn n)] using hn
    have hV_meas : ∀ n : ℕ, AEMeasurable (V n) μ := fun n ↦
      (((aemeasurable_partialSum hX_meas n).add
        (aemeasurable_partialSum hY_meas n)).inv.neg.mul
          (aemeasurable_sum_goodDevSet hX_meas hY_meas ε n)).indicator₀ (hpos_meas n)
    have hW_zero : TendstoInMeasure μ W atTop 0 :=
      hW_bigO.tendstoInMeasure_zero
        (tendstoInMeasure_of_tendsto_ae (fun n ↦
          ((aemeasurable_card_sparseDevSet hX_meas hY_meas ε n).div_const
            (n : ℝ)).aestronglyMeasurable) hsparse)
    have hV_zero : TendstoInMeasure μ V atTop 0 :=
      tendstoInMeasure_of_tendsto_ae (fun n ↦ (hV_meas n).aestronglyMeasurable) hV_zero_ae
    have hVW_zero : TendstoInMeasure μ (fun n ω ↦ V n ω + W n ω) atTop 0 := by
      rw [tendstoInMeasure_iff_norm]
      intro δ hδ
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      have hEvV := (ENNReal.tendsto_nhds_zero.mp
        ((tendstoInMeasure_iff_norm.mp hV_zero) (δ / 2) (half_pos hδ)))
          (η / 2) (ENNReal.div_pos hη.ne' (by simp))
      have hEvW := (ENNReal.tendsto_nhds_zero.mp
        ((tendstoInMeasure_iff_norm.mp hW_zero) (δ / 2) (half_pos hδ)))
          (η / 2) (ENNReal.div_pos hη.ne' (by simp))
      refine (hEvV.and hEvW).mono fun n ⟨hnV, hnW⟩ ↦ ?_
      have hsub : {ω | δ ≤ ‖V n ω + W n ω - (0 : Ω → ℝ) ω‖} ⊆
          {ω | δ / 2 ≤ ‖V n ω - (0 : Ω → ℝ) ω‖} ∪
            {ω | δ / 2 ≤ ‖W n ω - (0 : Ω → ℝ) ω‖} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω
        by_contra hmem
        simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
          not_or, not_le] at hmem
        linarith [abs_add_le (V n ω) (W n ω)]
      calc μ {ω | δ ≤ ‖V n ω + W n ω - (0 : Ω → ℝ) ω‖}
          ≤ μ {ω | δ / 2 ≤ ‖V n ω - (0 : Ω → ℝ) ω‖} +
              μ {ω | δ / 2 ≤ ‖W n ω - (0 : Ω → ℝ) ω‖} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ η / 2 + η / 2 := add_le_add hnV hnW
        _ = η := ENNReal.add_halves η
    obtain ⟨ns, hns, hVW_sub⟩ := hVW_zero.exists_seq_tendsto_ae
    have hbad : ∀ᵐ ω ∂μ, μx / μy - 1 = 0 := by
      filter_upwards [hmeans, hdecomp_one, hVW_sub] with ω ⟨hx, hy⟩ hdec hlim0
      have hlim1 : Tendsto (fun k : ℕ ↦ sumRatio X Y (ns k) ω - 1) atTop (𝓝 (μx / μy - 1)) :=
        ((tendsto_sumRatio_of_tendsto_means hx hy hμy.ne').sub_const 1).comp hns.tendsto_atTop
      have hlim2 : Tendsto (fun k : ℕ ↦ sumRatio X Y (ns k) ω - 1) atTop (𝓝 0) :=
        hlim0.congr' (hns.tendsto_atTop.eventually hdec |>.mono fun _ h ↦ h.symm)
      exact tendsto_nhds_unique hlim1 hlim2
    obtain ⟨ω, hω⟩ := hbad.exists
    exact (div_eq_one_iff_eq hμy.ne').mp (sub_eq_zero.mp hω)
  refine ⟨hμ_eq, V, W, ?_, hV_bigO, hW_bigO⟩
  simpa [hμ_eq, div_self hμy.ne'] using hdecomp_one

/-- Corollary of `sumRatio_sub_one_sparse_rate` when `(X_i, Y_i)` is almost surely bounded across
all units `i`. -/
theorem sumRatio_sub_one_sparse_rate_of_ae_bdd {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ]
    {X Y : ℕ → Ω → ℝ} {μx μy : ℝ} {ε : ℕ → ℝ}
    (hXY_meas : ∀ i : ℕ, AEMeasurable (X i) μ ∧ AEMeasurable (Y i) μ)
    (hμx : 0 < μx) (hμy : 0 < μy)
    (hmeans : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy))
    (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hsparse : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hbdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, 0 < B ∧ ∀ i : ℕ, |X i ω| ≤ B ∧ |Y i ω| ≤ B) :
    μx = μy ∧ ∃ V W : ℕ → Ω → ℝ,
      (∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, sumRatio X Y n ω - μx / μy = V n ω + W n ω) ∧
      IsDeterministicBigO μ V ε ∧
      IsBigOInProb μ W (fun n ω ↦ ((sparseDevSet X Y ε n ω).card : ℝ) / (n : ℝ)) :=
  sumRatio_sub_one_sparse_rate hXY_meas hμx hμy hmeans hε_nn hε_zero hsparse
    (isBigOInProb_sum_abs_propDev_of_ae_bdd hXY_meas hμy hmeans hbdd)

end MeasurableSparseHelpers

end SparseDeviationRate

/-! ### Section 3: Exchangeable $O_p(n^{-1/2})$ Convergence Rate -/

section ExchangeableRate

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_of_exchangeable_zero {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : TauCeti.Probability.Exchangeable μ X)
    (hX_meas : ∀ i : ℕ, AEMeasurable (X i) μ) (hX0 : MemLp (X 0) 2 μ) (i : ℕ) :
    MemLp (X i) 2 μ :=
  (hX.contractable hX_meas).memLp_comp hX_meas measurable_id hX0 i

/-- **Quadratic $L^2$ Rate for Exchangeable Sample Means**: if $X$ is exchangeable on a probability
space with $\mathbb{E}[X_0^2] < \infty$ and almost-sure Cesàro limit $S_{xn} / n \to \mu_x$, then
for every $m \ge 1$,
$$\int \left(\frac{S_{xm}}{m} - \mu_x\right)^2 d\mu \le \frac{2 \int X_0^2 \, d\mu}{m}.$$ -/
theorem integral_sampleMean_sub_sq_le_of_exchangeable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : TauCeti.Probability.Exchangeable μ X)
    (hX_meas : ∀ i : ℕ, AEMeasurable (X i) μ) (hX0 : MemLp (X 0) 2 μ) {μx : ℝ}
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx))
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, (partialSum X m ω / (m : ℝ) - μx) ^ 2 ∂μ ≤ (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ) := by
  have hX_L2 : ∀ i, MemLp (X i) 2 μ := memLp_of_exchangeable_zero hX hX_meas hX0
  have hcon : TauCeti.Probability.Contractable μ X := hX.contractable hX_meas
  have htwo_sub : ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (TauCeti.Probability.prefixAverage X m ω -
        TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω) ^ 2 ∂μ ≤
        (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ) + (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (k : ℝ) := by
    intro k hk
    have hident := hcon.integral_sq_blockAverage_sub_of_disjoint hX_L2 (n := m) (m := k) hm hk
      (fun i j hij ↦ Fin.ext hij)
      (fun i j hij ↦ Fin.ext (Nat.add_left_cancel hij))
      (fun i j ↦ ne_of_lt (lt_of_lt_of_le i.isLt (Nat.le_add_right m j.val)))
    have hvar_nonneg : 0 ≤ Var[X 0; μ] := variance_nonneg (X 0) μ
    have hv1 : Var[X 1; μ] = Var[X 0; μ] := hcon.variance_coord_eq (hX_meas 1) (hX_meas 0)
    have hcov_abs : |cov[X 0, X 1; μ]| ≤ Var[X 0; μ] := by
      rcases eq_or_lt_of_le hvar_nonneg with hvar0 | hvar_pos
      · have hvar0' : Var[X 0; μ] = 0 := hvar0.symm
        have hae0 := ae_eq_integral_of_variance_eq_zero (hX_L2 0) hvar0'
        have hcov0 : cov[X 0, X 1; μ] = 0 := by
          rw [covariance]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae0] with ω hω
          simp [hω]
        simp [hcov0, hvar0']
      · have hcs : |cov[X 0, X 1; μ]| ≤
            (∫ ω, (X 0 ω - μ[X 0]) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
              (∫ ω, (X 1 ω - μ[X 1]) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
          rw [covariance]
          calc |∫ ω, (X 0 ω - μ[X 0]) * (X 1 ω - μ[X 1]) ∂μ|
              ≤ ∫ ω, |(X 0 ω - μ[X 0]) * (X 1 ω - μ[X 1])| ∂μ :=
                abs_integral_le_integral_abs
            _ = ∫ ω, |X 0 ω - μ[X 0]| * |X 1 ω - μ[X 1]| ∂μ := by simp_rw [abs_mul]
            _ ≤ (∫ ω, |X 0 ω - μ[X 0]| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
                  (∫ ω, |X 1 ω - μ[X 1]| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
                integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
                  (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (((hX_L2 0).sub (memLp_const _)).abs.mono_exponent (by norm_num))
                  (((hX_L2 1).sub (memLp_const _)).abs.mono_exponent (by norm_num))
            _ = (∫ ω, (X 0 ω - μ[X 0]) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
                  (∫ ω, (X 1 ω - μ[X 1]) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
                simp_rw [Real.rpow_two, sq_abs]
        rw [← variance_eq_integral (hX_meas 0), ← variance_eq_integral (hX_meas 1), hv1,
          ← Real.rpow_add hvar_pos] at hcs
        norm_num at hcs
        exact hcs
    have hvar_le : Var[X 0; μ] ≤ ∫ ω, (X 0 ω) ^ 2 ∂μ := by
      have h := variance_le_expectation_sq (hX_L2 0).aestronglyMeasurable
      simpa [Pi.pow_apply] using h
    have hvc : Var[X 0; μ] - cov[X 0, X 1; μ] ≤ 2 * ∫ ω, (X 0 ω) ^ 2 ∂μ := by
      linarith [(abs_le.mp hcov_abs).1]
    rw [TauCeti.Probability.prefixAverage_def, hident]
    exact add_le_add (div_le_div_of_nonneg_right hvc (Nat.cast_nonneg m))
      (div_le_div_of_nonneg_right hvc (Nat.cast_nonneg k))
  have havg_eq : ∀ n : ℕ, 1 ≤ n → ∀ ω,
      partialSum X n ω / (n : ℝ) = TauCeti.Probability.prefixAverage X n ω := fun n _ ω ↦ by
    rw [TauCeti.Probability.prefixAverage_def, TauCeti.Probability.blockAverage_apply,
      partialSum_def, div_eq_inv_mul, Fin.sum_univ_eq_sum_range (fun j ↦ X j ω)]
  have hsplit_avg : ∀ k : ℕ, 1 ≤ k → ∀ ω,
      TauCeti.Probability.prefixAverage X (m + k) ω =
        ((m : ℝ) / ((m + k : ℕ) : ℝ)) * TauCeti.Probability.prefixAverage X m ω +
        ((k : ℝ) / ((m + k : ℕ) : ℝ)) *
          TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω := fun k hk ω ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left hm k)
    rw [← havg_eq (m + k) (Nat.le_add_right_of_le hm) ω, ← havg_eq m hm ω,
      TauCeti.Probability.blockAverage_apply, partialSum_def, partialSum_def,
      Finset.sum_range_add, Fin.sum_univ_eq_sum_range (fun i ↦ X (m + i) ω)]
    field_simp [hm_pos.ne', hk_pos.ne', hmk_pos.ne']
  have hdiff_id : ∀ k : ℕ, 1 ≤ k → ∀ ω,
      partialSum X m ω / (m : ℝ) - partialSum X (m + k) ω / ((m + k : ℕ) : ℝ) =
        ((k : ℝ) / ((m + k : ℕ) : ℝ)) *
          (TauCeti.Probability.prefixAverage X m ω -
            TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω) := fun k hk ω ↦ by
    rw [havg_eq m hm ω, havg_eq (m + k) (Nat.le_add_right_of_le hm) ω, hsplit_avg k hk ω]
    have hmk0 : ((m + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_pos_left hm k).ne'
    have hadd : (m : ℝ) / ((m + k : ℕ) : ℝ) + (k : ℝ) / ((m + k : ℕ) : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, div_self hmk0]
    calc TauCeti.Probability.prefixAverage X m ω -
          (((m : ℝ) / ((m + k : ℕ) : ℝ)) * TauCeti.Probability.prefixAverage X m ω +
            ((k : ℝ) / ((m + k : ℕ) : ℝ)) *
              TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω)
        = (1 - (m : ℝ) / ((m + k : ℕ) : ℝ)) * TauCeti.Probability.prefixAverage X m ω -
            ((k : ℝ) / ((m + k : ℕ) : ℝ)) *
              TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω := by ring
      _ = ((k : ℝ) / ((m + k : ℕ) : ℝ)) *
            (TauCeti.Probability.prefixAverage X m ω -
              TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω) := by
          rw [show 1 - (m : ℝ) / ((m + k : ℕ) : ℝ) = (k : ℝ) / ((m + k : ℕ) : ℝ) by linarith]; ring
  have hint_diff : ∀ k : ℕ, 1 ≤ k →
      Integrable (fun ω ↦ (partialSum X m ω / (m : ℝ) -
        partialSum X (m + k) ω / ((m + k : ℕ) : ℝ)) ^ 2) μ := fun k hk ↦ by
    have hm_lp : MemLp (TauCeti.Probability.prefixAverage X m) 2 μ :=
      TauCeti.Probability.memLp_prefixAverage m fun i ↦ hX_L2 i.val
    have hk_lp : MemLp (TauCeti.Probability.prefixAverage X (m + k)) 2 μ :=
      TauCeti.Probability.memLp_prefixAverage (m + k) fun i ↦ hX_L2 i.val
    have hsub_lp : MemLp (fun ω ↦ partialSum X m ω / (m : ℝ) -
        partialSum X (m + k) ω / ((m + k : ℕ) : ℝ)) 2 μ := by
      refine (hm_lp.sub hk_lp).ae_eq (Eventually.of_forall fun ω ↦ ?_)
      change TauCeti.Probability.prefixAverage X m ω -
          TauCeti.Probability.prefixAverage X (m + k) ω =
        partialSum X m ω / (m : ℝ) - partialSum X (m + k) ω / ((m + k : ℕ) : ℝ)
      rw [havg_eq m hm ω, havg_eq (m + k) (Nat.le_add_right_of_le hm) ω]
    exact (memLp_two_iff_integrable_sq hsub_lp.aestronglyMeasurable).mp hsub_lp
  have hbound_k : ∀ k : ℕ, 1 ≤ k →
      ∫⁻ ω, ENNReal.ofReal ((partialSum X m ω / (m : ℝ) -
        partialSum X (m + k) ω / ((m + k : ℕ) : ℝ)) ^ 2) ∂μ ≤
        ENNReal.ofReal ((2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ) +
          (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (k : ℝ)) := fun k hk ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_diff k hk)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_ratio_le : ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ 2 ≤ 1 := by
      have hnonneg : 0 ≤ (k : ℝ) / ((m + k : ℕ) : ℝ) := by positivity
      have hle1 : (k : ℝ) / ((m + k : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_left k m
      nlinarith
    have h_eq : ∫ ω, (partialSum X m ω / (m : ℝ) -
        partialSum X (m + k) ω / ((m + k : ℕ) : ℝ)) ^ 2 ∂μ =
        ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ 2 *
          ∫ ω, (TauCeti.Probability.prefixAverage X m ω -
            TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω) ^ 2 ∂μ := by
      simp_rw [hdiff_id k hk, mul_pow, integral_const_mul]
    rw [h_eq]
    have hint_nn : 0 ≤ ∫ ω, (TauCeti.Probability.prefixAverage X m ω -
        TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc ((k : ℝ) / ((m + k : ℕ) : ℝ)) ^ 2 *
          ∫ ω, (TauCeti.Probability.prefixAverage X m ω -
            TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω) ^ 2 ∂μ
        ≤ 1 * ∫ ω, (TauCeti.Probability.prefixAverage X m ω -
            TauCeti.Probability.blockAverage X (fun i : Fin k ↦ m + i.val) ω) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hk_ratio_le hint_nn
      _ ≤ (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ) + (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (k : ℝ) := by
          simpa only [one_mul] using htwo_sub k hk
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal ((partialSum X m ω / (m : ℝ) -
      partialSum X (m + (k + 1)) ω / ((m + (k + 1) : ℕ) : ℝ)) ^ 2)
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) μ := fun k ↦ by
    have hm1 : AEMeasurable (fun ω ↦ partialSum X m ω / (m : ℝ)) μ :=
      (aemeasurable_partialSum hX_meas m).div_const _
    have hm2 : AEMeasurable (fun ω ↦ partialSum X (m + (k + 1)) ω / ((m + (k + 1) : ℕ) : ℝ)) μ :=
      (aemeasurable_partialSum hX_meas (m + (k + 1))).div_const _
    exact ((hm1.sub hm2).pow_const 2).ennreal_ofReal
  have hfatou : ∫⁻ ω, liminf (fun k ↦ F k ω) atTop ∂μ ≤ liminf (fun k ↦ ∫⁻ ω, F k ω ∂μ) atTop :=
    lintegral_liminf_le' hF_meas
  have hF_lim : ∀ᵐ ω ∂μ,
      ENNReal.ofReal ((partialSum X m ω / (m : ℝ) - μx) ^ 2) ≤ liminf (fun k ↦ F k ω) atTop := by
    filter_upwards [hlim] with ω hω
    have hshift : Tendsto (fun k : ℕ ↦ partialSum X (m + (k + 1)) ω / ((m + (k + 1) : ℕ) : ℝ))
        atTop (𝓝 μx) :=
      hω.comp ((tendsto_add_atTop_nat (m + 1)).congr fun k ↦ by ring_nf)
    have htend : Tendsto (fun k : ℕ ↦ F k ω) atTop
        (𝓝 (ENNReal.ofReal ((partialSum X m ω / (m : ℝ) - μx) ^ 2))) :=
      ENNReal.tendsto_ofReal (((tendsto_const_nhds.sub hshift)).pow 2)
    exact htend.liminf_eq.ge
  have hliminf_le : liminf (fun k ↦ ∫⁻ ω, F k ω ∂μ) atTop ≤
      ENNReal.ofReal ((2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ)) := by
    let G : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal ((2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ) +
        (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / ((k + 1 : ℕ) : ℝ))
    have htend_rhs : Tendsto G atTop
        (𝓝 (ENNReal.ofReal ((2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ)))) := by
      refine ENNReal.tendsto_ofReal ?_
      simpa [G] using tendsto_const_nhds.add
        (tendsto_const_div_nat_add (2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) 1)
    have hle_liminf : liminf (fun k ↦ ∫⁻ ω, F k ω ∂μ) atTop ≤ liminf G atTop := by
      refine liminf_le_liminf ?_
      exact Eventually.of_forall fun k ↦ hbound_k (k + 1) (Nat.succ_pos k)
    exact hle_liminf.trans htend_rhs.liminf_eq.le
  have hlint_target : ∫⁻ ω, ENNReal.ofReal ((partialSum X m ω / (m : ℝ) - μx) ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * ∫ ω, (X 0 ω) ^ 2 ∂μ) / (m : ℝ)) :=
    (lintegral_mono_ae hF_lim).trans (hfatou.trans hliminf_le)
  have hm_lp_sub : MemLp (fun ω ↦ partialSum X m ω / (m : ℝ) - μx) 2 μ := by
    have hm_lp : MemLp (TauCeti.Probability.prefixAverage X m) 2 μ :=
      TauCeti.Probability.memLp_prefixAverage m fun i ↦ hX_L2 i.val
    exact (hm_lp.ae_eq (Eventually.of_forall fun ω ↦ (havg_eq m hm ω).symm)).sub (memLp_const μx)
  have hint_target : Integrable (fun ω ↦ (partialSum X m ω / (m : ℝ) - μx) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hm_lp_sub.aestronglyMeasurable).mp hm_lp_sub
  rw [← ofReal_integral_eq_lintegral_ofReal hint_target (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg two_pos.le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (Nat.cast_nonneg m))] at hlint_target
  exact hlint_target

private lemma isTightFamily_sqrt_sampleMean_sub_of_exchangeable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : TauCeti.Probability.Exchangeable μ X)
    (hX_meas : ∀ i : ℕ, AEMeasurable (X i) μ) (hX0 : MemLp (X 0) 2 μ) {μx : ℝ}
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx)) :
    ProbabilityTheory.IsTightFamily μ atTop
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (partialSum X n ω / (n : ℝ) - μx)) := by
  let C : ℝ := 2 * ∫ ω, (X 0 ω) ^ 2 ∂μ
  have hC_nn : 0 ≤ C := mul_nonneg two_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
  have htight := ProbabilityTheory.isTightFamily_inv_smul_of_lintegral_rpow_le (μ := μ)
    (l := atTop) (X := fun n ω ↦ partialSum X n ω / (n : ℝ) - μx)
    (φ := fun n ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) (r := 2) zero_lt_two
    ((eventually_gt_atTop 0).mono fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    ((eventually_gt_atTop 0).mono fun n _ ↦
      (((aemeasurable_partialSum hX_meas n).div_const _).sub_const _).eNorm)
    ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, (eventually_gt_atTop 0).mono fun n hn ↦ ?_⟩
  · refine htight.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    change ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (partialSum X n ω / (n : ℝ) - μx) =
      Real.sqrt (n : ℝ) * (partialSum X n ω / (n : ℝ) - μx)
    rw [Real.rpow_neg hn_pos.le, inv_inv, Real.sqrt_eq_rpow]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hX_L2 : ∀ i, MemLp (X i) 2 μ := memLp_of_exchangeable_zero hX hX_meas hX0
    have hmean_L2 : MemLp (fun ω ↦ partialSum X n ω / (n : ℝ) - μx) 2 μ := by
      have hm_lp : MemLp (TauCeti.Probability.prefixAverage X n) 2 μ :=
        TauCeti.Probability.memLp_prefixAverage n fun i ↦ hX_L2 i.val
      have heq : TauCeti.Probability.prefixAverage X n =ᵐ[μ]
          fun ω ↦ partialSum X n ω / (n : ℝ) := Eventually.of_forall fun ω ↦ by
        rw [TauCeti.Probability.prefixAverage_def, TauCeti.Probability.blockAverage_apply,
          Fin.sum_univ_eq_sum_range (fun j ↦ X j ω)]
        simp [partialSum_def, div_eq_inv_mul]
      exact (hm_lp.ae_eq heq).sub (memLp_const μx)
    have hint : Integrable (fun ω ↦ (partialSum X n ω / (n : ℝ) - μx) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hmean_L2.aestronglyMeasurable).mp hmean_L2
    have hlint : ∫⁻ ω, ‖partialSum X n ω / (n : ℝ) - μx‖ₑ ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (∫ ω, (partialSum X n ω / (n : ℝ) - μx) ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      congr 1; ext ω
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hrpow : ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) =
        ENNReal.ofReal ((n : ℝ)⁻¹) := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [hlint, hrpow, ← ENNReal.ofReal_mul hC_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv]
    exact integral_sampleMean_sub_sq_le_of_exchangeable hX hX_meas hX0 hlim hn

/-- **Exchangeable $O_p(n^{-1/2})$ Tightness Theorem**: for any bivariate exchangeable process
`(X, Y)` on a probability space with finite second moments (`MemLp (X 0) 2 μ` and `MemLp (Y 0) 2 μ`)
and almost-sure sample-mean limits $\mu_x, \mu_y$ with $\mu_y > 0$, the scaled deviation
$\sqrt{n} (c_n - \mu_x / \mu_y)$ is stochastically bounded (`IsTightFamily`). -/
theorem isTightFamily_sqrt_sumRatio_sub_of_exchangeable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} (hXY : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X i ω, Y i ω)))
    (hXY_meas : ∀ i : ℕ, AEMeasurable (X i) μ ∧ AEMeasurable (Y i) μ)
    (hX0 : MemLp (X 0) 2 μ) (hY0 : MemLp (Y 0) 2 μ) {μx μy : ℝ}
    (hμy : 0 < μy)
    (hmeans : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy)) :
    ProbabilityTheory.IsTightFamily μ atTop
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (sumRatio X Y n ω - μx / μy)) := by
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hXY_meas i).1
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hXY_meas i).2
  have hXY_aemeas : ∀ i, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) μ :=
    fun i ↦ (hX_meas i).prodMk (hY_meas i)
  have hX_ex : TauCeti.Probability.Exchangeable μ X :=
    hXY.map_values measurable_fst hXY_aemeas
  have hY_ex : TauCeti.Probability.Exchangeable μ Y :=
    hXY.map_values measurable_snd hXY_aemeas
  have htightX := isTightFamily_sqrt_sampleMean_sub_of_exchangeable hX_ex hX_meas hX0
    (hmeans.mono fun _ h ↦ h.1)
  have htightY := isTightFamily_sqrt_sampleMean_sub_of_exchangeable hY_ex hY_meas hY0
    (hmeans.mono fun _ h ↦ h.2)
  let ZY : ℕ → Ω → ℝ := fun n ω ↦
    ({ω' : Ω | partialSum Y n ω' = 0}).piecewise (fun _ ↦ (0 : ℝ))
      (fun ω' ↦ (partialSum Y n ω' / (n : ℝ))⁻¹) ω
  have hZY_meas : ∀ n : ℕ, AEStronglyMeasurable (ZY n) μ := fun n ↦ by
    have hSY_meas : AEMeasurable (fun ω ↦ partialSum Y n ω) μ := aemeasurable_partialSum hY_meas n
    have hset : NullMeasurableSet {ω | partialSum Y n ω = 0} μ :=
      hSY_meas.nullMeasurable (measurableSet_singleton 0)
    have hquot : AEMeasurable (fun ω ↦ (partialSum Y n ω / (n : ℝ))⁻¹) μ :=
      (hSY_meas.div_const _).inv
    have hm1 : AEMeasurable (({ω' : Ω | partialSum Y n ω' = 0}).indicator
        (fun _ ↦ (0 : ℝ))) μ :=
      (aemeasurable_const).indicator₀ hset
    have hm2 : AEMeasurable (({ω' : Ω | partialSum Y n ω' = 0}ᶜ).indicator
        (fun ω' ↦ (partialSum Y n ω' / (n : ℝ))⁻¹)) μ :=
      hquot.indicator₀ hset.compl
    have heq : ZY n = fun ω ↦ ({ω' : Ω | partialSum Y n ω' = 0}).indicator (fun _ ↦ (0 : ℝ)) ω +
        ({ω' : Ω | partialSum Y n ω' = 0}ᶜ).indicator
          (fun ω' ↦ (partialSum Y n ω' / (n : ℝ))⁻¹) ω := by
      ext ω; by_cases h : partialSum Y n ω = 0 <;> simp [ZY, Set.piecewise, h]
    rw [heq]
    exact (hm1.add hm2).aestronglyMeasurable
  have hZY_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ZY n ω) atTop (𝓝 μy⁻¹) := by
    filter_upwards [hmeans] with ω ⟨_, hy⟩
    have hy_inv : Tendsto (fun n : ℕ ↦ (partialSum Y n ω / (n : ℝ))⁻¹) atTop (𝓝 μy⁻¹) :=
      hy.inv₀ hμy.ne'
    refine hy_inv.congr' ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hy).1 0 hμy] with n hn hy_pos
    have hSY_pos : 0 < partialSum Y n ω :=
      (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hy_pos
    simp [ZY, Set.piecewise, hSY_pos.ne']
  have hZY_tight : ProbabilityTheory.IsTightFamily μ atTop ZY :=
    ProbabilityTheory.IsTightFamily.of_tendstoInMeasure
      (tendstoInMeasure_of_tendsto_ae hZY_meas hZY_ae) aemeasurable_const
  let diffX : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt (n : ℝ) * (partialSum X n ω / (n : ℝ) - μx)
  let diffY : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt (n : ℝ) * (partialSum Y n ω / (n : ℝ) - μy)
  have hnum_tight : ProbabilityTheory.IsTightFamily μ atTop
      (fun n ω ↦ diffX n ω - (μx / μy) * diffY n ω) :=
    htightX.sub (htightY.const_smul (μx / μy))
  have hnum_op : IsBigOInProb μ (fun n ω ↦ diffX n ω - (μx / μy) * diffY n ω)
      (fun _ _ ↦ (1 : ℝ)) :=
    (isBigOInProb_const_iff_isTightFamily (Eventually.of_forall fun _ ↦ zero_lt_one)).mpr
      (by simpa using hnum_tight)
  have hprod_op : IsBigOInProb μ
      (fun n ω ↦ ZY n ω * (diffX n ω - (μx / μy) * diffY n ω)) (fun _ _ ↦ (1 : ℝ)) :=
    hnum_op.mul_isTightFamily hZY_tight
  have hmain_tight : ProbabilityTheory.IsTightFamily μ atTop
      (fun n ω ↦ ZY n ω * (diffX n ω - (μx / μy) * diffY n ω)) := by
    have h := (isBigOInProb_const_iff_isTightFamily (Eventually.of_forall fun _ ↦ zero_lt_one)).mp
      hprod_op
    simpa using h
  let bad : ℕ → Ω → ℝ := fun n ω ↦
    if partialSum Y n ω = 0 then Real.sqrt (n : ℝ) * (sumRatio X Y n ω - μx / μy) else 0
  have hbad_tight : ProbabilityTheory.IsTightFamily μ atTop bad := by
    have hbad_zero : TendstoInMeasure μ bad atTop 0 := by
      rw [tendstoInMeasure_iff_norm]
      intro δ hδ
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      have hZY_ev : TendstoInMeasure μ (fun n ω ↦ partialSum Y n ω / (n : ℝ)) atTop (fun _ ↦ μy) :=
        tendstoInMeasure_of_tendsto_ae (fun n ↦
          ((aemeasurable_partialSum hY_meas n).div_const _).aestronglyMeasurable)
          (hmeans.mono fun _ h ↦ h.2)
      have hmeas_zero := (ENNReal.tendsto_nhds_zero.mp
        ((tendstoInMeasure_iff_norm.mp hZY_ev) μy hμy)) η hη
      refine (hmeas_zero.and (eventually_gt_atTop 0)).mono fun n ⟨hn, hpos⟩ ↦ ?_
      refine (measure_mono fun ω hω ↦ ?_).trans hn
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, bad] at hω ⊢
      by_cases hSY0 : partialSum Y n ω = 0
      · simp [hSY0, abs_of_pos hμy]
      · simp [hSY0] at hω
        linarith
    exact ProbabilityTheory.IsTightFamily.of_tendstoInMeasure hbad_zero
      (measurable_const.aemeasurable (f := fun _ : Ω ↦ ‖(0 : ℝ)‖))
  refine (hmain_tight.add hbad_tight).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases hSY0 : partialSum Y n ω = 0
  · simp [ZY, bad, Set.piecewise, hSY0]
  · simp only [ZY, diffX, diffY, bad, Set.piecewise, Set.mem_ofPred_eq, sumRatio_def]
    simp only [hSY0, ↓reduceIte, add_zero]
    field_simp [hn0, hSY0, hμy.ne']
    ring

/-- **Exchangeable $O_p(n^{-1/2})$ Rate in `IsBigOInProb`**: for any bivariate exchangeable
process `(X, Y)` on a probability space with finite second moments (`MemLp (X 0) 2 μ` and
`MemLp (Y 0) 2 μ`) and almost-sure sample-mean limits $\mu_x, \mu_y$ with $\mu_y > 0$,
`c_n - μx / μy = O_p(n^{-1/2})`. -/
theorem isBigOInProb_sumRatio_sub_of_exchangeable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} (hXY : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X i ω, Y i ω)))
    (hXY_meas : ∀ i : ℕ, AEMeasurable (X i) μ ∧ AEMeasurable (Y i) μ)
    (hX0 : MemLp (X 0) 2 μ) (hY0 : MemLp (Y 0) 2 μ) {μx μy : ℝ}
    (hμy : 0 < μy)
    (hmeans : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μx) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μy)) :
    IsBigOInProb μ (fun n ω ↦ sumRatio X Y n ω - μx / μy)
      (fun n _ ↦ ((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have htight := isTightFamily_sqrt_sumRatio_sub_of_exchangeable hXY hXY_meas hX0 hY0 hμy hmeans
  rw [isBigOInProb_const_iff_isTightFamily ((eventually_gt_atTop 0).mono fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)]
  refine htight.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn_pos.le, inv_inv, Real.sqrt_eq_rpow]

end ExchangeableRate

end Papers.arxiv_2511_14812
