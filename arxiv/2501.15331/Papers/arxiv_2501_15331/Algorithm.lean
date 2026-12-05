module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.KorobovSpace
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ShiftedLattice
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Median Lattice Approximation Algorithm and Weighted Hyperbolic Cross Bounds

This module formalizes information-based complexity `L_2`-approximation error criteria on weighted
Korobov spaces, coordinatewise real and complex sample medians with odd-sample majority counting
and Euclidean norm preservation, the randomized median rank-1 lattice algorithm, and weighted
hyperbolic cross cardinality bounds with partial-zeta derivative and localization analysis.

## Main declarations

- `Papers.arxiv_2501_15331.worstCaseApproxError`,
  `Papers.arxiv_2501_15331.randomizedApproxError`,
  `Papers.arxiv_2501_15331.IsEpsDeltaApprox`: deterministic, randomized root-mean-squared, and
  `(ε, δ)` `L_2`-approximation criteria on the closed unit ball of `QMC.KorobovSpace d α γ`.
- `Papers.arxiv_2501_15331.realSampleMedian`,
  `Papers.arxiv_2501_15331.complexSampleMedian`: real and complex sample medians with scalar
  homogeneity, measurability, odd-sample pigeonhole concentration
  (`card_lt_abs_sub_of_lt_abs_realSampleMedian_sub`), and disk preservation
  (`norm_complexSampleMedian_sq_le`).
- `Papers.arxiv_2501_15331.korobovProdFactor`, `Papers.arxiv_2501_15331.korobovNStar`,
  `Papers.arxiv_2501_15331.medianLatticeMeasure`,
  `Papers.arxiv_2501_15331.medianFourierEstimator`,
  `Papers.arxiv_2501_15331.medianLatticeApproxFun`,
  `Papers.arxiv_2501_15331.medianLatticeAlg`: parameters, `R`-fold product lattice-shift
  probability measure, median Fourier estimator, and `L_2` operator.
- `Papers.arxiv_2501_15331.card_korobovHyperbolicCross_le_korobovProdFactor`,
  `Papers.arxiv_2501_15331.card_korobovHyperbolicCross_le_sInf_zeta_and_prodFactor`,
  `Papers.arxiv_2501_15331.card_korobovHyperbolicCross_korobovNStar_le`: explicit `P_L(τ, d, γ)`
  and `N_*` cardinality bounds on `𝒜_d(L)`.
- `Papers.arxiv_2501_15331.partialZetaDeriv`,
  `Papers.arxiv_2501_15331.partialZetaDeriv2`,
  `Papers.arxiv_2501_15331.partialZeta_cauchy_schwarz_pos`,
  `Papers.arxiv_2501_15331.strictAntiOn_neg_partialZetaDeriv_div_partialZeta_Ici`,
  `Papers.arxiv_2501_15331.partialZetaObjective`,
  `Papers.arxiv_2501_15331.partialZetaWeight`,
  `Papers.arxiv_2501_15331.hasDerivAt_log_partialZetaObjective`,
  `Papers.arxiv_2501_15331.strictAntiOn_partialZetaLogDerivLHS`,
  `Papers.arxiv_2501_15331.strictMono_partialZetaObjective_of_dim_one`,
  `Papers.arxiv_2501_15331.isMinOn_partialZetaObjective_one_of_dim_one`,
  `Papers.arxiv_2501_15331.exists_nat_partialZeta_bound_one_add_half_tau_lt`,
  `Papers.arxiv_2501_15331.exists_isMinOn_partialZetaObjective_Ici_of_tau_pos`,
  `Papers.arxiv_2501_15331.exists_tau_isMinOn_partialZetaObjective_Ici`: partial-zeta derivatives,
  strict Cauchy–Schwarz convexity, critical-point monotonicity, univariate minimizer `q = 1`, and
  asymptotic global-minimizer localization on `[1, 1 + τ]`.

## Source correspondence

- `L2_approximation_median_lattice_v2.tex`:
  `\label{subsec:approximation}`,
  `\label{eqn:HNprime}`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set QMC

namespace Papers.arxiv_2501_15331

/-! ### 1. Information-based complexity `L_2`-approximation error metrics -/

/-- Deterministic worst-case `L_2` error over the unit ball of `KorobovSpace d α γ`. -/
noncomputable def worstCaseApproxError {d : ℕ} (α : ℝ) (γ : Fin d → ℝ)
    (A : KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) : ℝ :=
  sSup ((fun f : KorobovSpace d α γ ↦ ‖KorobovSpace.toL2 f - A f‖) '' Metric.closedBall 0 1)
lemma worstCaseApproxError_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ)
    (A : KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) :
    worstCaseApproxError α γ A = sSup ((fun f : KorobovSpace d α γ ↦ ‖KorobovSpace.toL2 f - A f‖) ''
      Metric.closedBall 0 1) := rfl
/-- Nonnegativity of `worstCaseApproxError`. -/
theorem worstCaseApproxError_nonneg {d : ℕ} (α : ℝ) (γ : Fin d → ℝ)
    (A : KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) :
    0 ≤ worstCaseApproxError α γ A := by
  rw [worstCaseApproxError_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
/-- Any unit-ball element `f` lower-bounds `worstCaseApproxError` when bounded above. -/
theorem le_worstCaseApproxError {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {A : KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))}
    (hBdd : BddAbove ((fun f ↦ ‖KorobovSpace.toL2 f - A f‖) '' Metric.closedBall 0 1))
    {f : KorobovSpace d α γ} (hf : ‖f‖ ≤ 1) :
    ‖KorobovSpace.toL2 f - A f‖ ≤ worstCaseApproxError α γ A :=
  le_csSup hBdd ⟨f, by simpa [Metric.mem_closedBall] using hf, rfl⟩
/-- Uniform upper bound criterion for `worstCaseApproxError` over `‖f‖ ≤ 1`. -/
theorem worstCaseApproxError_le_of_forall_le {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
    {A : KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))} {B : ℝ}
    (h : ∀ f, ‖f‖ ≤ 1 → ‖KorobovSpace.toL2 f - A f‖ ≤ B) : worstCaseApproxError α γ A ≤ B := by
  rw [worstCaseApproxError_def]; refine csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩; exact h f (by simpa [Metric.mem_closedBall] using hf)

/-- Randomized root-mean-squared `L_2`-approximation error over the unit ball of `KorobovSpace`. -/
noncomputable def randomizedApproxError {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (γ : Fin d → ℝ) (μ : Measure Ω)
    (A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) : ℝ :=
  sSup ((fun f ↦ Real.sqrt (∫ ω, ‖KorobovSpace.toL2 f - A ω f‖ ^ 2 ∂μ)) '' Metric.closedBall 0 1)
lemma randomizedApproxError_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (γ : Fin d → ℝ)
    (μ : Measure Ω) (A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) :
    randomizedApproxError α γ μ A = sSup ((fun f ↦
      Real.sqrt (∫ ω, ‖KorobovSpace.toL2 f - A ω f‖ ^ 2 ∂μ)) '' Metric.closedBall 0 1) := rfl
/-- Nonnegativity of `randomizedApproxError`. -/
theorem randomizedApproxError_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (γ : Fin d → ℝ) (μ : Measure Ω)
    (A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) :
    0 ≤ randomizedApproxError α γ μ A := by
  rw [randomizedApproxError_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩
  exact Real.sqrt_nonneg _
/-- Upper bound criterion for `randomizedApproxError` from a uniform mean-square bound `B^2`. -/
theorem randomizedApproxError_le_of_forall_sq_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {γ : Fin d → ℝ} {μ : Measure Ω}
    {A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ f, ‖f‖ ≤ 1 → ∫ ω, ‖KorobovSpace.toL2 f - A ω f‖ ^ 2 ∂μ ≤ B ^ 2) :
    randomizedApproxError α γ μ A ≤ B := by
  rw [randomizedApproxError_def]; refine csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_; rintro _ ⟨f, hf, rfl⟩
  exact Real.sqrt_le_iff.mpr ⟨hB, h f (by simpa [Metric.mem_closedBall] using hf)⟩

/-- Probabilistic `(ε, δ)`-approximation property on the unit ball of `KorobovSpace d α γ`. -/
def IsEpsDeltaApprox {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (γ : Fin d → ℝ) (μ : Measure Ω)
    (A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) (ε δ : ℝ) : Prop :=
  ∀ f : KorobovSpace d α γ, ‖f‖ ≤ 1 → μ.real {ω | ε < ‖KorobovSpace.toL2 f - A ω f‖} ≤ δ
lemma isEpsDeltaApprox_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (γ : Fin d → ℝ)
    (μ : Measure Ω) (A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))) (ε δ : ℝ) :
    IsEpsDeltaApprox α γ μ A ε δ ↔
      ∀ f, ‖f‖ ≤ 1 → μ.real {ω | ε < ‖KorobovSpace.toL2 f - A ω f‖} ≤ δ := Iff.rfl
@[simp, grind =] lemma isEpsDeltaApprox_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {γ : Fin d → ℝ} {μ : Measure Ω}
    {A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))} {ε δ : ℝ} :
    IsEpsDeltaApprox α γ μ A ε δ ↔
      ∀ f, ‖f‖ ≤ 1 → μ.real {ω | ε < ‖KorobovSpace.toL2 f - A ω f‖} ≤ δ := Iff.rfl
/-- Sufficient squared-error tail criterion for `IsEpsDeltaApprox` when `0 ≤ ε`. -/
theorem isEpsDeltaApprox_of_forall_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {γ : Fin d → ℝ} {μ : Measure Ω}
    {A : Ω → KorobovSpace d α γ → Lp ℂ 2 (volume.restrict (unitCube d))} {ε δ : ℝ} (hε : 0 ≤ ε)
    (h : ∀ f : KorobovSpace d α γ, ‖f‖ ≤ 1 →
      μ.real {ω | ε ^ 2 < ‖KorobovSpace.toL2 f - A ω f‖ ^ 2} ≤ δ) :
    IsEpsDeltaApprox α γ μ A ε δ := fun f hf ↦ by
  convert h f hf using 2; ext ω
  simp only [Set.mem_ofPred_eq, sq_lt_sq, abs_of_nonneg hε, abs_of_nonneg (norm_nonneg _)]

/-! ### 2. Real and complex sample medians -/

/-- Totalized real sample median on `Fin R → ℝ` (`centralSampleMedian` for `R > 0`, `0` at `0`). -/
noncomputable def realSampleMedian {R : ℕ} (X : Fin R → ℝ) : ℝ :=
  if h : 0 < R then @ProbabilityTheory.centralSampleMedian R ⟨h.ne'⟩ X else 0
lemma realSampleMedian_def {R : ℕ} (X : Fin R → ℝ) : realSampleMedian X =
    if h : 0 < R then @ProbabilityTheory.centralSampleMedian R ⟨h.ne'⟩ X else 0 := rfl
@[simp] lemma realSampleMedian_eq_centralSampleMedian {R : ℕ} [NeZero R] (X : Fin R → ℝ) :
    realSampleMedian X = ProbabilityTheory.centralSampleMedian X := by
  simp [realSampleMedian_def, NeZero.pos R]
@[simp] lemma realSampleMedian_zero_len (X : Fin 0 → ℝ) : realSampleMedian X = 0 := by
  simp [realSampleMedian_def]
/-- For `0 < R`, `realSampleMedian` preserves constant tuples. -/
theorem realSampleMedian_const {R : ℕ} (hR : 0 < R) (c : ℝ) :
    realSampleMedian (fun _ : Fin R ↦ c) = c := by let _ : NeZero R := ⟨hR.ne'⟩; simp
/-- Borel measurability of `realSampleMedian` on `Fin R → ℝ`. -/
@[fun_prop] theorem measurable_realSampleMedian {R : ℕ} :
    Measurable (realSampleMedian : (Fin R → ℝ) → ℝ) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · rw [show (realSampleMedian : (Fin 0 → ℝ) → ℝ) = fun _ ↦ 0 from funext realSampleMedian_zero_len]
    exact measurable_const
  · let _ : NeZero R := ⟨hR.ne'⟩
    rw [show (realSampleMedian : (Fin R → ℝ) → ℝ) = ProbabilityTheory.centralSampleMedian from
      funext realSampleMedian_eq_centralSampleMedian]
    exact ProbabilityTheory.measurable_centralSampleMedian
/-- Sign antisymmetry of `realSampleMedian` for all `R : ℕ`. -/
theorem realSampleMedian_neg {R : ℕ} (X : Fin R → ℝ) :
    realSampleMedian (fun r ↦ -X r) = -realSampleMedian X := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · let _ : NeZero R := ⟨hR.ne'⟩
    rw [show (fun r : Fin R ↦ -X r) = -X from rfl, realSampleMedian_eq_centralSampleMedian,
      realSampleMedian_eq_centralSampleMedian, ProbabilityTheory.centralSampleMedian_neg]
/-- Full real-scalar homogeneity of `realSampleMedian` for all `c : ℝ` and all `R : ℕ`. -/
theorem realSampleMedian_mul_left {R : ℕ} (c : ℝ) (X : Fin R → ℝ) :
    realSampleMedian (fun r ↦ c * X r) = c * realSampleMedian X := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · let _ : NeZero R := ⟨hR.ne'⟩; simp only [realSampleMedian_eq_centralSampleMedian]
    rcases le_or_gt 0 c with hc | hc
    · exact ProbabilityTheory.centralSampleMedian_smul hc X
    · rw [show (fun r : Fin R ↦ c * X r) = -(fun r : Fin R ↦ (-c) * X r) by ext r; simp,
        ProbabilityTheory.centralSampleMedian_neg,
        ProbabilityTheory.centralSampleMedian_smul (by linarith : 0 ≤ -c)]; ring
/-- Translation equivariance of `realSampleMedian` for `0 < R`. -/
theorem realSampleMedian_add_const {R : ℕ} (hR : 0 < R) (X : Fin R → ℝ) (b : ℝ) :
    realSampleMedian (fun r ↦ X r + b) = realSampleMedian X + b := by
  let _ : NeZero R := ⟨hR.ne'⟩; simpa using ProbabilityTheory.centralSampleMedian_add_const X b
/-- For odd `R`, `⌈(R : ℝ) / 2⌉₊ = (R + 1) / 2`. -/
theorem nat_ceil_div_two_of_odd {R : ℕ} (hR : Odd R) : ⌈(R : ℝ) / 2⌉₊ = (R + 1) / 2 := by
  obtain ⟨m, rfl⟩ := hR; rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.ceil_eq_iff (by omega)]
  push_cast; constructor <;> linarith
/-- Exact dyadic identity `2^R = (1 / 2) * 4^{⌈R / 2⌉₊}` for odd `R`. -/
theorem two_pow_eq_half_mul_four_pow_ceil_div_two {R : ℕ} (hR : Odd R) :
    (2 : ℝ) ^ R = (1 / 2 : ℝ) * (4 : ℝ) ^ ⌈(R : ℝ) / 2⌉₊ := by
  rw [nat_ceil_div_two_of_odd hR]; obtain ⟨m, rfl⟩ := hR
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
    show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ]; ring

private lemma card_filter_not_ge_of_le {m : ℕ} (p : Fin (2 * m + 1) → Prop) [DecidablePred p]
    (h : ¬ m < (Finset.univ.filter p).card) : m + 1 ≤ (Finset.univ.filter fun r ↦ ¬ p r).card := by
  have hc : (Finset.univ.filter p).card + (Finset.univ.filter fun r ↦ ¬ p r).card = 2 * m + 1 := by
    simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := p)
  omega
/-- Odd-sample pigeonhole concentration: if `R` is odd and `ε < |realSampleMedian X - c|`, then at
least `⌈R / 2⌉₊` sample coordinates satisfy `ε < |X r - c|`. -/
theorem card_lt_abs_sub_of_lt_abs_realSampleMedian_sub {R : ℕ} (hR : Odd R)
    {X : Fin R → ℝ} {c ε : ℝ} (hmed : ε < |realSampleMedian X - c|) :
    ⌈(R : ℝ) / 2⌉₊ ≤ (Finset.univ.filter (fun r : Fin R ↦ ε < |X r - c|)).card := by
  rw [nat_ceil_div_two_of_odd hR]; obtain ⟨m, rfl⟩ := hR
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  rw [realSampleMedian_eq_centralSampleMedian,
    ProbabilityTheory.centralSampleMedian_two_mul_add_one m X] at hmed
  rcases lt_abs.mp hmed with hgt | hlt
  · have hnot : ¬ TauCeti.orderStatistic ⟨m, by omega⟩ X ≤ c + ε := by linarith
    rw [TauCeti.orderStatistic_le_iff] at hnot; dsimp only at hnot
    refine (card_filter_not_ge_of_le _ hnot).trans (Finset.card_le_card fun r hr ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (by linarith : ε < X r - c).trans_le (le_abs_self _)
  · have hlt' : TauCeti.orderStatistic ⟨m, by omega⟩ X < c - ε := by linarith
    rw [TauCeti.orderStatistic_lt_iff] at hlt'; dsimp only at hlt'
    refine hlt'.trans_le (Finset.card_le_card (s := Finset.univ.filter fun r ↦ X r < c - ε)
      fun r hr ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (by linarith : ε < -(X r - c)).trans_le (neg_le_abs _)
/-- Squared-deviation form of odd-sample median concentration. -/
theorem card_sq_lt_sq_sub_of_lt_sq_realSampleMedian_sub {R : ℕ} (hR : Odd R)
    {X : Fin R → ℝ} {c ε : ℝ} (hmed : ε ^ 2 < |realSampleMedian X - c| ^ 2) :
    ⌈(R : ℝ) / 2⌉₊ ≤ (Finset.univ.filter (fun r : Fin R ↦ ε ^ 2 < |X r - c| ^ 2)).card := by
  have habs : |ε| < |realSampleMedian X - c| := by simpa [abs_abs] using sq_lt_sq.mp hmed
  rw [show (Finset.univ.filter fun r : Fin R ↦ ε ^ 2 < |X r - c| ^ 2) =
    Finset.univ.filter fun r : Fin R ↦ |ε| < |X r - c| by ext r; simp [sq_lt_sq]]
  exact card_lt_abs_sub_of_lt_abs_realSampleMedian_sub hR habs
/-- For odd `R`, at least `⌈R / 2⌉₊` coordinates satisfy `|realSampleMedian X| ≤ |X r|`. -/
theorem card_abs_realSampleMedian_le_abs {R : ℕ} (hR : Odd R) (X : Fin R → ℝ) :
    ⌈(R : ℝ) / 2⌉₊ ≤ (Finset.univ.filter (fun r : Fin R ↦ |realSampleMedian X| ≤ |X r|)).card := by
  rw [nat_ceil_div_two_of_odd hR]; obtain ⟨m, rfl⟩ := hR
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, realSampleMedian_eq_centralSampleMedian,
    ProbabilityTheory.centralSampleMedian_two_mul_add_one m X]
  let μ := TauCeti.orderStatistic ⟨m, by omega⟩ X
  change m + 1 ≤ (Finset.univ.filter fun r : Fin (2 * m + 1) ↦ |μ| ≤ |X r|).card
  rcases le_or_gt 0 μ with hμ | hμ
  · have hnot : ¬ TauCeti.orderStatistic ⟨m, by omega⟩ X < μ := lt_irrefl μ
    rw [TauCeti.orderStatistic_lt_iff] at hnot; dsimp only at hnot
    refine (card_filter_not_ge_of_le _ hnot).trans (Finset.card_le_card fun r hr ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr ⊢
    rw [abs_of_nonneg hμ]; exact hr.trans (le_abs_self _)
  · have hle_self : TauCeti.orderStatistic ⟨m, by omega⟩ X ≤ μ := le_rfl
    rw [TauCeti.orderStatistic_le_iff] at hle_self; dsimp only at hle_self
    refine hle_self.trans_le (Finset.card_le_card (s := Finset.univ.filter fun r ↦ X r ≤ μ)
      fun r hr ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [abs_of_neg hμ]; exact (neg_le_neg hr).trans (neg_le_abs _)

/-- Coordinatewise complex sample median `realSampleMedian (Re Z) + I * realSampleMedian (Im Z)`. -/
noncomputable def complexSampleMedian {R : ℕ} (Z : Fin R → ℂ) : ℂ :=
  (realSampleMedian (fun r ↦ (Z r).re) : ℂ) + (realSampleMedian (fun r ↦ (Z r).im) : ℂ) * Complex.I
lemma complexSampleMedian_def {R : ℕ} (Z : Fin R → ℂ) : complexSampleMedian Z =
    (realSampleMedian (fun r ↦ (Z r).re) : ℂ) +
      (realSampleMedian (fun r ↦ (Z r).im) : ℂ) * Complex.I := rfl
@[simp] lemma complexSampleMedian_re {R : ℕ} (Z : Fin R → ℂ) :
    (complexSampleMedian Z).re = realSampleMedian (fun r ↦ (Z r).re) := by
  simp [complexSampleMedian_def]
@[simp] lemma complexSampleMedian_im {R : ℕ} (Z : Fin R → ℂ) :
    (complexSampleMedian Z).im = realSampleMedian (fun r ↦ (Z r).im) := by
  simp [complexSampleMedian_def]
/-- For `0 < R`, `complexSampleMedian` preserves constant complex tuples. -/
theorem complexSampleMedian_const {R : ℕ} (hR : 0 < R) (w : ℂ) :
    complexSampleMedian (fun _ : Fin R ↦ w) = w := by
  apply Complex.ext <;> simp [realSampleMedian_const hR]
/-- Borel measurability of `complexSampleMedian` on `Fin R → ℂ`. -/
@[fun_prop] theorem measurable_complexSampleMedian {R : ℕ} :
    Measurable (complexSampleMedian : (Fin R → ℂ) → ℂ) := by
  unfold complexSampleMedian
  have hre : Measurable (fun Z : Fin R → ℂ ↦ fun r : Fin R ↦ (Z r).re) :=
    measurable_pi_iff.mpr fun r ↦ Complex.continuous_re.measurable.comp (measurable_pi_apply r)
  have him : Measurable (fun Z : Fin R → ℂ ↦ fun r : Fin R ↦ (Z r).im) :=
    measurable_pi_iff.mpr fun r ↦ Complex.continuous_im.measurable.comp (measurable_pi_apply r)
  exact (Complex.continuous_ofReal.measurable.comp (measurable_realSampleMedian.comp hre)).add
    ((Complex.continuous_ofReal.measurable.comp (measurable_realSampleMedian.comp him)).mul_const _)
/-- Real-scalar homogeneity of `complexSampleMedian` for all `c : ℝ` and all `R : ℕ`. -/
theorem complexSampleMedian_real_mul {R : ℕ} (c : ℝ) (Z : Fin R → ℂ) :
    complexSampleMedian (fun r ↦ (c : ℂ) * Z r) = (c : ℂ) * complexSampleMedian Z := by
  apply Complex.ext <;> simp [realSampleMedian_mul_left]
/-- Decomposition of `‖complexSampleMedian Z - w‖^2` into real and imaginary median deviations. -/
theorem norm_complexSampleMedian_sub_sq {R : ℕ} (Z : Fin R → ℂ) (w : ℂ) :
    ‖complexSampleMedian Z - w‖ ^ 2 = |realSampleMedian (fun r ↦ (Z r).re) - w.re| ^ 2 +
      |realSampleMedian (fun r ↦ (Z r).im) - w.im| ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
/-- For odd `R`, some sample index `r₀` satisfies `‖complexSampleMedian Z‖^2 ≤ ‖Z r₀‖^2`. -/
theorem exists_norm_complexSampleMedian_sq_le {R : ℕ} (hR : Odd R) (Z : Fin R → ℂ) :
    ∃ r₀ : Fin R, ‖complexSampleMedian Z‖ ^ 2 ≤ ‖Z r₀‖ ^ 2 := by
  classical
  set A := Finset.univ.filter fun r : Fin R ↦ |realSampleMedian (fun i ↦ (Z i).re)| ≤ |(Z r).re|
  set C := Finset.univ.filter fun r : Fin R ↦ |realSampleMedian (fun i ↦ (Z i).im)| ≤ |(Z r).im|
  have hA : (R + 1) / 2 ≤ A.card := by
    simpa [A, nat_ceil_div_two_of_odd hR] using card_abs_realSampleMedian_le_abs hR fun i ↦ (Z i).re
  have hC : (R + 1) / 2 ≤ C.card := by
    simpa [C, nat_ceil_div_two_of_odd hR] using card_abs_realSampleMedian_le_abs hR fun i ↦ (Z i).im
  obtain ⟨m, hmR⟩ := hR
  have hunion : (A ∪ C).card ≤ R := (Finset.card_le_univ (A ∪ C)).trans_eq (Fintype.card_fin R)
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by
    have := Finset.card_union_add_card_inter A C; omega : 0 < (A ∩ C).card)
  obtain ⟨hrA, hrC⟩ := Finset.mem_inter.mp hr₀
  have hre : (realSampleMedian (fun i ↦ (Z i).re)) ^ 2 ≤ (Z r₀).re ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Finset.mem_filter.mp hrA).2 2
  have him : (realSampleMedian (fun i ↦ (Z i).im)) ^ 2 ≤ (Z r₀).im ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Finset.mem_filter.mp hrC).2 2
  refine ⟨r₀, ?_⟩; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    complexSampleMedian_re, complexSampleMedian_im]
  simp only [sq] at hre him; linarith
/-- Odd-`R` disk preservation: `(∀ r, ‖Z r‖^2 ≤ B) → ‖complexSampleMedian Z‖^2 ≤ B`. -/
theorem norm_complexSampleMedian_sq_le {R : ℕ} (hR : Odd R) {Z : Fin R → ℂ} {B : ℝ}
    (hB : ∀ r, ‖Z r‖ ^ 2 ≤ B) : ‖complexSampleMedian Z‖ ^ 2 ≤ B := by
  obtain ⟨r₀, hr₀⟩ := exists_norm_complexSampleMedian_sq_le hR Z; exact hr₀.trans (hB r₀)

/-! ### 3. Median lattice-based `L_2`-approximation algorithm -/

/-- Korobov product factor `P_L(τ, d, γ) = ∏_{j = 1}^d (1 + 2 γ_j^{1 / (2α)} (1 + τ log L))`. -/
noncomputable def korobovProdFactor {d : ℕ} (τ α : ℝ) (γ : Fin d → ℝ) (L : ℝ) : ℝ :=
  ∏ j : Fin d, (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L))
lemma korobovProdFactor_def {d : ℕ} (τ α : ℝ) (γ : Fin d → ℝ) (L : ℝ) : korobovProdFactor τ α γ L =
    ∏ j : Fin d, (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L)) := rfl
/-- Lower bound `1 ≤ korobovProdFactor τ α γ L` for `0 ≤ τ`, `γ_j ≥ 0`, and `1 ≤ L`. -/
theorem one_le_korobovProdFactor {d : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} {L : ℝ}
    (hτ : 0 ≤ τ) (hγ : ∀ j, 0 ≤ γ j) (hL : 1 ≤ L) : 1 ≤ korobovProdFactor τ α γ L := by
  rw [korobovProdFactor_def]; refine Finset.one_le_prod₀ fun j _ ↦ ?_
  have := Real.log_nonneg hL; have := Real.rpow_nonneg (hγ j) (1 / (2 * α))
  linarith [show 0 ≤ 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L) by positivity]
/-- Strict positivity of `korobovProdFactor τ α γ L` for `0 ≤ τ`, `γ_j ≥ 0`, and `1 ≤ L`. -/
theorem korobovProdFactor_pos {d : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} {L : ℝ}
    (hτ : 0 ≤ τ) (hγ : ∀ j, 0 ≤ γ j) (hL : 1 ≤ L) : 0 < korobovProdFactor τ α γ L :=
  zero_lt_one.trans_le (one_le_korobovProdFactor hτ hγ hL)
/-- Monotonicity of `korobovProdFactor τ α γ L` in `L ≥ 1` when `0 ≤ τ` and `γ_j ≥ 0`. -/
theorem korobovProdFactor_mono_L {d : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} {L₁ L₂ : ℝ}
    (hτ : 0 ≤ τ) (hγ : ∀ j, 0 ≤ γ j) (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) :
    korobovProdFactor τ α γ L₁ ≤ korobovProdFactor τ α γ L₂ := by
  rw [korobovProdFactor_def, korobovProdFactor_def]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have := Real.log_nonneg hL₁; have := Real.rpow_nonneg (hγ j) (1 / (2 * α)); positivity
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le hL₁) hL) hτ) 1)
      (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j) _))) 1
private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) : 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := hu a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ u i := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hsum_nn := Finset.sum_nonneg ht; rw [Finset.sum_insert hat, Finset.prod_insert hat]
    exact (by nlinarith : 1 + (u a + ∑ i ∈ t, u i) ≤ (1 + u a) * (1 + ∑ i ∈ t, u i)).trans
      (mul_le_mul_of_nonneg_left (ih ht) (by linarith))
/-- Additive lower bound `1 + ∑_j 2 γ_j^{1/(2α)} (1 + τ log L) ≤ korobovProdFactor τ α γ L`. -/
theorem one_add_sum_le_korobovProdFactor {d : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} {L : ℝ}
    (hτ : 0 ≤ τ) (hγ : ∀ j, 0 ≤ γ j) (hL : 1 ≤ L) :
    1 + ∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L) ≤
      korobovProdFactor τ α γ L := by
  rw [korobovProdFactor_def]; refine one_add_sum_le_prod_one_add Finset.univ fun j _ ↦ ?_
  have := Real.log_nonneg hL; have := Real.rpow_nonneg (hγ j) (1 / (2 * α)); positivity
/-- Exponential upper bound `korobovProdFactor τ α γ L ≤ exp (∑_j 2 γ_j^{1/(2α)} (1 + τ log L))`. -/
theorem korobovProdFactor_le_exp_sum {d : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} {L : ℝ}
    (hτ : 0 ≤ τ) (hγ : ∀ j, 0 ≤ γ j) (hL : 1 ≤ L) :
    korobovProdFactor τ α γ L ≤
      Real.exp (∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L)) := by
  rw [korobovProdFactor_def, Real.exp_sum]; refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · have := Real.log_nonneg hL; have := Real.rpow_nonneg (hγ j) (1 / (2 * α)); positivity
  · linarith [Real.add_one_le_exp (2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L))]

/-- Hyperbolic-cross cutoff parameter `N_* = (N - 1) / (exp(τ⁻¹) P_N(τ, d, γ))`. -/
noncomputable def korobovNStar {d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ) : ℝ :=
  ((N : ℝ) - 1) / (Real.exp (τ⁻¹) * korobovProdFactor τ α γ (N : ℝ))
lemma korobovNStar_def {d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ) : korobovNStar N τ α γ =
    ((N : ℝ) - 1) / (Real.exp (τ⁻¹) * korobovProdFactor τ α γ (N : ℝ)) := rfl
/-- Strict positivity of `korobovNStar N τ α γ` for `2 ≤ N`, `0 < τ`, and `γ_j ≥ 0`. -/
theorem korobovNStar_pos {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} (hN : 2 ≤ N) (hτ : 0 < τ)
    (hγ : ∀ j, 0 ≤ γ j) : 0 < korobovNStar N τ α γ := by
  rw [korobovNStar_def]; have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (by linarith)
    (mul_pos (Real.exp_pos _) (korobovProdFactor_pos hτ.le hγ (by linarith)))
/-- Upper bound `korobovNStar N τ α γ ≤ N - 1` for `1 ≤ N`, `0 < τ`, and `γ_j ≥ 0`. -/
theorem korobovNStar_le_sub_one {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} (hN : 1 ≤ N) (hτ : 0 < τ)
    (hγ : ∀ j, 0 ≤ γ j) : korobovNStar N τ α γ ≤ (N : ℝ) - 1 := by
  rw [korobovNStar_def]; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_le_self (by linarith) (one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (inv_nonneg.mpr hτ.le)) (one_le_korobovProdFactor hτ.le hγ hN1))
/-- Strict upper bound `korobovNStar N τ α γ < N` for `1 ≤ N`, `0 < τ`, and `γ_j ≥ 0`. -/
theorem korobovNStar_lt_natCast {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} (hN : 1 ≤ N) (hτ : 0 < τ)
    (hγ : ∀ j, 0 ≤ γ j) : korobovNStar N τ α γ < (N : ℝ) :=
  (korobovNStar_le_sub_one hN hτ hγ).trans_lt (by linarith)
/-- Exact identity `τ⁻¹ + log N_* = log (N - 1) - log P_N(τ, d, γ)` for `2 ≤ N`, `0 < τ`. -/
theorem inv_add_log_korobovNStar {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} (hN : 2 ≤ N) (hτ : 0 < τ)
    (hγ : ∀ j, 0 ≤ γ j) : τ⁻¹ + Real.log (korobovNStar N τ α γ) =
      Real.log ((N : ℝ) - 1) - Real.log (korobovProdFactor τ α γ (N : ℝ)) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnum : 0 < (N : ℝ) - 1 := by linarith
  have hP := korobovProdFactor_pos (α := α) hτ.le hγ (L := (N : ℝ)) (by linarith)
  rw [korobovNStar_def, Real.log_div hnum.ne' (mul_pos (Real.exp_pos _) hP).ne',
    Real.log_mul (Real.exp_pos _).ne' hP.ne', Real.log_exp]; ring
/-- Upper bound `τ⁻¹ + log (korobovNStar N τ α γ) ≤ log (N - 1)` for `2 ≤ N`, `0 < τ`, `γ_j ≥ 0`. -/
theorem inv_add_log_korobovNStar_le {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} (hN : 2 ≤ N) (hτ : 0 < τ)
    (hγ : ∀ j, 0 ≤ γ j) : τ⁻¹ + Real.log (korobovNStar N τ α γ) ≤ Real.log ((N : ℝ) - 1) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  linarith [inv_add_log_korobovNStar (α := α) hN hτ hγ,
    Real.log_nonneg (one_le_korobovProdFactor (α := α) hτ.le hγ hN1)]
/-- Equivalence `1 ≤ N_* ↔ P_N(τ, d, γ) * exp(τ⁻¹) + 1 ≤ N` for `1 ≤ N`, `0 < τ`, and `γ_j ≥ 0`. -/
theorem one_le_korobovNStar_iff {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ} (hN : 1 ≤ N) (hτ : 0 < τ)
    (hγ : ∀ j, 0 ≤ γ j) :
    1 ≤ korobovNStar N τ α γ ↔ korobovProdFactor τ α γ (N : ℝ) * Real.exp (τ⁻¹) + 1 ≤ (N : ℝ) := by
  have hP := korobovProdFactor_pos (α := α) hτ.le hγ (L := (N : ℝ)) (by exact_mod_cast hN)
  rw [korobovNStar_def, one_le_div (mul_pos (Real.exp_pos _) hP)]
  constructor <;> intro h <;> linarith
/-- Whenever `0 < τ`, `γ_j ≥ 0`, and `1 ≤ korobovNStar N τ α γ`, necessarily `3 ≤ N`. -/
theorem three_le_of_one_le_korobovNStar {d N : ℕ} {τ α : ℝ} {γ : Fin d → ℝ}
    (hτ : 0 < τ) (hγ : ∀ j, 0 ≤ γ j) (hNstar : 1 ≤ korobovNStar N τ α γ) : 3 ≤ N := by
  have hN1 : 1 ≤ N := by
    by_contra hlt; obtain rfl : N = 0 := by omega
    have hP0 : 0 < korobovProdFactor τ α γ (0 : ℝ) := by
      rw [korobovProdFactor_def, Real.log_zero, mul_zero, add_zero]
      exact Finset.prod_pos fun j _ ↦ by linarith [Real.rpow_nonneg (hγ j) (1 / (2 * α))]
    linarith [show korobovNStar 0 τ α γ < 0 from by
      rw [korobovNStar_def, Nat.cast_zero, zero_sub]
      exact div_neg_of_neg_of_pos neg_one_lt_zero (mul_pos (Real.exp_pos _) hP0)]
  have hle := (one_le_korobovNStar_iff hN1 hτ hγ).mp hNstar
  have hP1 := one_le_korobovProdFactor (α := α) hτ.le hγ (L := (N : ℝ)) (by exact_mod_cast hN1)
  have hexp : 1 < Real.exp (τ⁻¹) := Real.one_lt_exp_iff.mpr (inv_pos.mpr hτ)
  have : 2 < N := by exact_mod_cast (by nlinarith : (2 : ℝ) < (N : ℝ))
  omega
/-- Product probability law `(singleLatticeMeasure N d)^R` of `R` independent shifted lattices. -/
noncomputable def medianLatticeMeasure (R N d : ℕ) : Measure (Fin R → (Fin d → ℕ) × (Fin d → ℝ)) :=
  Measure.pi fun _ : Fin R ↦ singleLatticeMeasure N d
lemma medianLatticeMeasure_def (R N d : ℕ) :
    medianLatticeMeasure R N d = Measure.pi fun _ : Fin R ↦ singleLatticeMeasure N d := rfl
/-- Whenever `2 ≤ N`, `medianLatticeMeasure R N d` is a probability measure. -/
theorem isProbabilityMeasure_medianLatticeMeasure {R N d : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (medianLatticeMeasure R N d) := by
  have := isProbabilityMeasure_singleLatticeMeasure (d := d) hN
  rw [medianLatticeMeasure_def]; infer_instance
/-- Automatic `IsProbabilityMeasure` synthesis on `medianLatticeMeasure R N d` for prime `N`. -/
scoped instance instIsProbabilityMeasureMedianLatticeMeasureOfFactPrime (R N d : ℕ)
    [hN : Fact (Nat.Prime N)] : IsProbabilityMeasure (medianLatticeMeasure R N d) :=
  isProbabilityMeasure_medianLatticeMeasure hN.out.two_le
/-- Single-repetition marginal identity for `medianLatticeMeasure R N d` (`2 ≤ N`). -/
theorem medianLatticeMeasure_real_eval_preimage {R N d : ℕ} (hN : 2 ≤ N) (r : Fin R)
    {E : Set ((Fin d → ℕ) × (Fin d → ℝ))} (hE : MeasurableSet E) :
    (medianLatticeMeasure R N d).real {ω | ω r ∈ E} = (singleLatticeMeasure N d).real E := by
  have := isProbabilityMeasure_singleLatticeMeasure (d := d) hN
  have hmp := measurePreserving_eval (fun _ : Fin R ↦ singleLatticeMeasure N d) r
  change (medianLatticeMeasure R N d).real ((Function.eval r) ⁻¹' E) = _
  simp only [Measure.real, medianLatticeMeasure_def, hmp.measure_preimage hE.nullMeasurableSet]
/-- Product-event identity under `medianLatticeMeasure R N d` (`2 ≤ N`) for `S : Finset (Fin R)`. -/
theorem medianLatticeMeasure_real_forall_mem_eq_pow {R N d : ℕ} (hN : 2 ≤ N)
    (S : Finset (Fin R)) (E : Set ((Fin d → ℕ) × (Fin d → ℝ))) :
    (medianLatticeMeasure R N d).real {ω | ∀ r ∈ S, ω r ∈ E} =
      ((singleLatticeMeasure N d).real E) ^ S.card := by
  classical
  have := isProbabilityMeasure_singleLatticeMeasure (d := d) hN
  have hset : {ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) | ∀ r ∈ S, ω r ∈ E} =
      univ.pi fun r : Fin R ↦ if r ∈ S then E else univ := by
    ext ω; simp only [mem_ofPred_eq, mem_univ_pi]
    refine ⟨fun h r ↦ ?_, fun h r hr ↦ by simpa [hr] using h r⟩
    by_cases hr : r ∈ S <;> simp [hr, h r]
  rw [Measure.real, hset, medianLatticeMeasure_def, Measure.pi_pi]
  have hprod : (∏ r : Fin R, singleLatticeMeasure N d (if r ∈ S then E else univ)) =
      (singleLatticeMeasure N d E) ^ S.card := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · rw [Finset.prod_congr rfl (g := fun _ ↦ singleLatticeMeasure N d E) fun r hr ↦ by simp [hr],
        Finset.prod_const]
    · intro r _ hr; simp [hr]
  rw [hprod, ENNReal.toReal_pow, Measure.real]
/-- Median-aggregated Fourier coefficient estimator across `R` shifted rank-1 lattice trials. -/
noncomputable def medianFourierEstimator {R d : ℕ} (N : ℕ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) : ℂ :=
  complexSampleMedian (fun r ↦ latticeFourierEstimator N (ω r).1 (ω r).2 f h)
lemma medianFourierEstimator_def {R d : ℕ} (N : ℕ) (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) : medianFourierEstimator N ω f h =
      complexSampleMedian (fun r ↦ latticeFourierEstimator N (ω r).1 (ω r).2 f h) := rfl
@[simp] lemma medianFourierEstimator_re {R d : ℕ} (N : ℕ) (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) : (medianFourierEstimator N ω f h).re =
      realSampleMedian (fun r ↦ (latticeFourierEstimator N (ω r).1 (ω r).2 f h).re) := by
  simp [medianFourierEstimator_def]
@[simp] lemma medianFourierEstimator_im {R d : ℕ} (N : ℕ) (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) : (medianFourierEstimator N ω f h).im =
      realSampleMedian (fun r ↦ (latticeFourierEstimator N (ω r).1 (ω r).2 f h).im) := by
  simp [medianFourierEstimator_def]
/-- Measurability of `ω ↦ medianFourierEstimator N ω f h` for Borel-measurable `f`. -/
theorem measurable_medianFourierEstimator {R d : ℕ} (N : ℕ) {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) (h : Fin d → ℤ) :
    Measurable fun ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) ↦ medianFourierEstimator N ω f h :=
  measurable_complexSampleMedian.comp <| measurable_pi_iff.mpr fun r ↦
    (measurable_latticeFourierEstimator N hf h).comp (measurable_pi_apply r)
/-- Real-scalar homogeneity of `medianFourierEstimator`. -/
theorem medianFourierEstimator_real_mul {R d : ℕ} (N : ℕ) (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ))
    (c : ℝ) (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) : medianFourierEstimator N ω
      (fun x ↦ (c : ℂ) * f x) h = (c : ℂ) * medianFourierEstimator N ω f h := by
  simp only [medianFourierEstimator_def, latticeFourierEstimator_const_mul,
    complexSampleMedian_real_mul]
/-- Pointwise trigonometric polynomial produced by the median lattice algorithm on `𝒜_d(N_*)`. -/
noncomputable def medianLatticeApproxFun {R d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  trigPoly (korobovHyperbolicCross α γ (korobovNStar N τ α γ)) (medianFourierEstimator N ω f)
lemma medianLatticeApproxFun_def {R d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) :
    medianLatticeApproxFun N τ α γ ω f =
      trigPoly (korobovHyperbolicCross α γ (korobovNStar N τ α γ))
        (medianFourierEstimator N ω f) := rfl
/-- Median rank-1 lattice `L_2`-approximation operator into `L^2([0, 1]^d)`. -/
noncomputable def medianLatticeAlg {R d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : KorobovSpace d α γ) :
    Lp ℂ 2 (volume.restrict (unitCube d)) :=
  trigPolyLp (korobovHyperbolicCross α γ (korobovNStar N τ α γ)) (medianFourierEstimator N ω f)
lemma medianLatticeAlg_def {R d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : KorobovSpace d α γ) :
    medianLatticeAlg N τ α γ ω f =
      trigPolyLp (korobovHyperbolicCross α γ (korobovNStar N τ α γ))
        (medianFourierEstimator N ω f) := rfl
/-- Almost-everywhere agreement on `unitCube d` with `medianLatticeApproxFun`. -/
theorem coeFn_medianLatticeAlg {R d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : KorobovSpace d α γ) :
    (medianLatticeAlg N τ α γ ω f : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (unitCube d)]
      medianLatticeApproxFun N τ α γ ω f := coeFn_trigPolyLp _ _
/-- Real-scalar homogeneity of `medianLatticeAlg` for `c : ℝ`. -/
theorem medianLatticeAlg_real_smul {R d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (c : ℝ) (f : KorobovSpace d α γ) :
    medianLatticeAlg N τ α γ ω ((c : ℂ) • f) = (c : ℂ) • medianLatticeAlg N τ α γ ω f := by
  rw [medianLatticeAlg_def, medianLatticeAlg_def, trigPolyLp_def, trigPolyLp_def, Finset.smul_sum]
  have hfn : (((c : ℂ) • f : KorobovSpace d α γ) : (Fin d → ℝ) → ℂ) = fun x ↦ (c : ℂ) * f x := by
    ext x; simp only [KorobovSpace.apply_eq_tsum, KorobovSpace.coeff_smul, mul_assoc]
    exact tsum_mul_left
  exact Finset.sum_congr rfl fun h _ ↦ by rw [hfn, medianFourierEstimator_real_mul, mul_smul]
/-- Exact Parseval `L_2` error identity for `medianLatticeAlg` in terms of `f.coeff`. -/
theorem norm_toL2_sub_medianLatticeAlg_sq {R d : ℕ} (N : ℕ) (τ α : ℝ) (γ : Fin d → ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : KorobovSpace d α γ) :
    ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 =
      (∑' h : {h // h ∉ korobovHyperbolicCross α γ (korobovNStar N τ α γ)}, ‖f.coeff h‖ ^ 2) +
      ∑ h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ),
        ‖medianFourierEstimator N ω f h - f.coeff h‖ ^ 2 :=
  KorobovSpace.norm_toL2_sub_trigPolyLp_sq f _ _
/-- Parseval `L_2` error identity for `medianLatticeAlg` via `fourierCoeffCube` (`1 / 2 < α`). -/
theorem norm_toL2_sub_medianLatticeAlg_sq_eq_fourierCoeffCube {R d : ℕ} (N : ℕ) (τ : ℝ)
    {α : ℝ} (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : KorobovSpace d α γ) :
    ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 =
      (∑' h : {h // h ∉ korobovHyperbolicCross α γ (korobovNStar N τ α γ)},
        ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h‖ ^ 2) +
      ∑ h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ),
        ‖medianFourierEstimator N ω f h - fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h‖ ^ 2 := by
  rw [norm_toL2_sub_medianLatticeAlg_sq]; simp_rw [KorobovSpace.fourierCoeffCube_eq_coeff hα hγ f]
/-- Borel measurability of `ω ↦ ‖toL2 f - medianLatticeAlg N τ α γ ω f‖^2` (`1 / 2 < α`). -/
theorem measurable_norm_toL2_sub_medianLatticeAlg_sq {R d : ℕ} (N : ℕ) (τ : ℝ) {α : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) :
    Measurable fun ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) ↦
      ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 := by
  simp_rw [norm_toL2_sub_medianLatticeAlg_sq]
  have hf_meas := (KorobovSpace.continuous_coeFn hα hγ f).measurable
  exact measurable_const.add <| Finset.measurable_sum _ fun h _ ↦
    (((measurable_medianFourierEstimator N hf_meas h).sub measurable_const).norm).pow_const 2
/-- Borel measurability of `ω ↦ ‖toL2 f - medianLatticeAlg N τ α γ ω f‖` (`1 / 2 < α`). -/
theorem measurable_norm_toL2_sub_medianLatticeAlg {R d : ℕ} (N : ℕ) (τ : ℝ) {α : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) :
    Measurable fun ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) ↦
      ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ := by
  rw [show (fun ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) ↦
      ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖) =
    fun ω ↦ Real.sqrt (‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2) from
    funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
  exact Real.continuous_sqrt.measurable.comp
    (measurable_norm_toL2_sub_medianLatticeAlg_sq N τ hα hγ f)

/-! ### 4. Weighted hyperbolic cross cardinality bounds and partial-zeta analysis -/

/-- Explicit hyperbolic cross cardinality bound in terms of `korobovProdFactor τ α γ L`. -/
theorem card_korobovHyperbolicCross_le_korobovProdFactor {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ : ℝ} (hτ : 0 < τ) {L : ℝ} (hL : 1 ≤ L) :
    ((korobovHyperbolicCross α γ L).card : ℝ) ≤
      1 + L * Real.exp (τ⁻¹) / (1 + τ * Real.log L) * korobovProdFactor τ α γ L := by
  rcases lt_or_eq_of_le hL with hL_gt | rfl
  · have hlog : 0 < Real.log L := Real.log_pos hL_gt
    let q : ℝ := 1 + 1 / (τ * Real.log L)
    have hq : 1 < q := by dsimp only [q]; linarith [one_div_pos.mpr (mul_pos hτ hlog)]
    have hLq : L ^ q = L * Real.exp (τ⁻¹) := by
      have hL_pos : 0 < L := zero_lt_one.trans hL_gt
      rw [Real.rpow_def_of_pos hL_pos, show Real.log L * q = Real.log L + τ⁻¹ by
        dsimp only [q]; field_simp [hlog.ne', hτ.ne'], Real.exp_add, Real.exp_log hL_pos]
    have hzeta : realZeta q ≤ 1 + τ * Real.log L :=
      (realZeta_le_one_add_inv_sub_one hq).trans_eq
        (by dsimp only [q]; rw [add_sub_cancel_left, one_div_one_div])
    have h1_pos : 0 < 1 + τ * Real.log L := by positivity
    have hsub := card_korobovHyperbolicCross_sub_one_le_sum_zeta hα hγ hL hq
    have hterm_le : ∀ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        (2 : ℝ) ^ u.card * L ^ q * (realZeta q) ^ (u.card - 1) * (∏ j ∈ u, (γ j) ^ (q / (2 * α))) ≤
        L * Real.exp (τ⁻¹) / (1 + τ * Real.log L) *
          ∏ j ∈ u, (2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L)) := fun u hu ↦ by
      have hu_ne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hu).1
      have hpow_z := pow_le_pow_left₀ (realZeta_pos hq).le hzeta (u.card - 1)
      have hprod_γ : (∏ j ∈ u, (γ j) ^ (q / (2 * α))) ≤ ∏ j ∈ u, (γ j) ^ (1 / (2 * α)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (hγ j).1.le _) fun j _ ↦
          Real.rpow_le_rpow_of_exponent_ge (hγ j).1 (hγ j).2
            (div_le_div_of_nonneg_right hq.le (by positivity))
      have hstep : (2 : ℝ) ^ u.card * L ^ q * (realZeta q) ^ (u.card - 1) *
            (∏ j ∈ u, (γ j) ^ (q / (2 * α))) ≤
          (2 : ℝ) ^ u.card * (L * Real.exp (τ⁻¹)) * (1 + τ * Real.log L) ^ (u.card - 1) *
            ∏ j ∈ u, (γ j) ^ (1 / (2 * α)) := by
        rw [hLq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_z (by positivity)) hprod_γ
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hγ j).1.le _) (by positivity)
      have hpow_split : (1 + τ * Real.log L) ^ (u.card - 1) * (1 + τ * Real.log L) =
          (1 + τ * Real.log L) ^ u.card := by
        rw [← pow_succ, Nat.sub_add_cancel (Finset.Nonempty.card_pos hu_ne)]
      have hprod_u : (∏ j ∈ u, (2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L))) =
          (2 : ℝ) ^ u.card * (∏ j ∈ u, (γ j) ^ (1 / (2 * α))) * (1 + τ * Real.log L) ^ u.card := by
        simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const]
      exact hstep.trans_eq
        (by rw [hprod_u, div_mul_eq_mul_div, eq_div_iff h1_pos.ne', ← hpow_split]; ring)
    have hexpand : korobovProdFactor τ α γ L = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
        ∏ j ∈ u, (2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L)) := by
      rw [korobovProdFactor_def]
      have h := Finset.prod_add (fun j : Fin d ↦ 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log L))
        (fun _ ↦ (1 : ℝ)) Finset.univ
      simp only [Finset.prod_const_one, mul_one] at h
      exact (Finset.prod_congr rfl fun j _ ↦ add_comm 1 _).trans h
    have hsum_le : (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        (2 : ℝ) ^ u.card * L ^ q * (realZeta q) ^ (u.card - 1) * ∏ j ∈ u, (γ j) ^ (q / (2 * α))) ≤
        L * Real.exp (τ⁻¹) / (1 + τ * Real.log L) * korobovProdFactor τ α γ L := by
      refine (Finset.sum_le_sum hterm_le).trans ?_; rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [hexpand]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun u _ _ ↦
        Finset.prod_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).1.le _)) h1_pos.le
    linarith
  · have h1 := card_korobovHyperbolicCross_le_partialZeta_of_one_le hα hγ le_rfl le_rfl
    simp only [Nat.floor_one, partialZeta_one, Real.one_rpow, div_one, one_mul, mul_one] at h1
    rw [show (∏ j : Fin d, (1 + 2 * (γ j) ^ (1 / (2 * α)))) = korobovProdFactor τ α γ 1 by
      simp [korobovProdFactor_def]] at h1
    have hexp : 1 ≤ Real.exp (τ⁻¹) := Real.one_le_exp (inv_nonneg.mpr hτ.le)
    have hP_nn := (korobovProdFactor_pos (α := α) hτ.le (fun j ↦ (hγ j).1.le) le_rfl).le
    simp only [Real.log_one, mul_zero, add_zero, div_one, one_mul]; nlinarith
/-- Combined infimum-over-`q` and `korobovProdFactor` bounds on `|𝒜_d(L)|`. -/
theorem card_korobovHyperbolicCross_le_sInf_zeta_and_prodFactor {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ : ℝ} (hτ : 0 < τ) {L : ℝ} (hL : 1 ≤ L) :
    ((korobovHyperbolicCross α γ L).card : ℝ) ≤
        1 + sInf ((fun q ↦ (L ^ q / realZeta q) *
          ∏ j, (1 + 2 * (γ j) ^ (q / (2 * α)) * realZeta q)) '' Ioi 1) ∧
      ((korobovHyperbolicCross α γ L).card : ℝ) ≤
        1 + L * Real.exp (τ⁻¹) / (1 + τ * Real.log L) * korobovProdFactor τ α γ L :=
  ⟨card_korobovHyperbolicCross_le_sInf_zeta hα hγ hL,
    card_korobovHyperbolicCross_le_korobovProdFactor hα hγ hτ hL⟩
/-- Hyperbolic cross cardinality bound at `N_*`: `|𝒜_d(N_*)| ≤ 1 + (N - 1) / (1 + τ log N_*)`. -/
theorem card_korobovHyperbolicCross_korobovNStar_le {d N : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ : ℝ} (hτ : 0 < τ)
    (hNstar : 1 ≤ korobovNStar N τ α γ) :
    ((korobovHyperbolicCross α γ (korobovNStar N τ α γ)).card : ℝ) ≤
      1 + ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ)) := by
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  have hN1 : 1 ≤ N := by have := three_le_of_one_le_korobovNStar hτ hγ_nn hNstar; omega
  have hPN_pos := korobovProdFactor_pos (α := α) hτ.le hγ_nn (L := (N : ℝ)) (by exact_mod_cast hN1)
  have hP_le := korobovProdFactor_mono_L (α := α) hτ.le hγ_nn hNstar
    (korobovNStar_lt_natCast (α := α) hN1 hτ hγ_nn).le
  have hdenom : 0 < 1 + τ * Real.log (korobovNStar N τ α γ) := by
    linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)]
  have hNstar_mul : korobovNStar N τ α γ * Real.exp (τ⁻¹) *
      korobovProdFactor τ α γ (N : ℝ) = (N : ℝ) - 1 := by
    rw [korobovNStar_def]; field_simp [(Real.exp_pos (τ⁻¹)).ne', hPN_pos.ne']
  refine (card_korobovHyperbolicCross_le_korobovProdFactor hα hγ hτ hNstar).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left hP_le
      (div_nonneg (mul_nonneg (zero_le_one.trans hNstar) (Real.exp_pos _).le) hdenom.le))
      1).trans_eq ?_)
  rw [div_mul_eq_mul_div, hNstar_mul]
/-- Consequence `|𝒜_d(N_*)| ≤ N` when `0 < α`, `γ_j ∈ (0, 1]`, `0 < τ`, and `1 ≤ N_*`. -/
theorem card_korobovHyperbolicCross_korobovNStar_le_natCast {d N : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ : ℝ} (hτ : 0 < τ)
    (hNstar : 1 ≤ korobovNStar N τ α γ) :
    ((korobovHyperbolicCross α γ (korobovNStar N τ α γ)).card : ℝ) ≤ (N : ℝ) := by
  have hN3 := three_le_of_one_le_korobovNStar hτ (fun j ↦ (hγ j).1.le) hNstar
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hdiv : ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ)) ≤ (N : ℝ) - 1 :=
    div_le_self (by linarith) (by linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)])
  linarith [card_korobovHyperbolicCross_korobovNStar_le hα hγ hτ hNstar]
/-- Partial-zeta upper-bound objective `(L^q / H_L(q)) * ∏_j (1 + 2 γ_j^{q/(2α)} H_L(q))`. -/
noncomputable def partialZetaObjective {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (L : ℕ) (q : ℝ) : ℝ :=
  ((L : ℝ) ^ q / partialZeta L q) * ∏ j, (1 + 2 * (γ j) ^ (q / (2 * α)) * partialZeta L q)
lemma partialZetaObjective_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (L : ℕ) (q : ℝ) :
    partialZetaObjective α γ L q =
      ((L : ℝ) ^ q / partialZeta L q) * ∏ j, (1 + 2 * (γ j) ^ (q / (2 * α)) * partialZeta L q) :=
  rfl
/-- Finer partial-zeta infimum bound on `|𝒜_d(L)| - 1` for integer `L ≥ 1`. -/
theorem card_korobovHyperbolicCross_nat_le_sInf_partialZeta {d L : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hL : 1 ≤ L) :
    ((korobovHyperbolicCross α γ (L : ℝ)).card : ℝ) - 1 ≤
      sInf (partialZetaObjective α γ L '' Ici 1) := by
  have h := card_korobovHyperbolicCross_le_sInf_partialZeta hα hγ (L := (L : ℝ))
    (by exact_mod_cast hL)
  rw [Nat.floor_natCast] at h; unfold partialZetaObjective; linarith

/-- First derivative `H'_L(q) = -∑_{n = 1}^L (log n) n^{-q}` of `QMC.partialZeta L`. -/
noncomputable def partialZetaDeriv (L : ℕ) (q : ℝ) : ℝ :=
  -∑ n ∈ Finset.Icc 1 L, Real.log (n : ℝ) * (n : ℝ) ^ (-q)
lemma partialZetaDeriv_def (L : ℕ) (q : ℝ) :
    partialZetaDeriv L q = -∑ n ∈ Finset.Icc 1 L, Real.log (n : ℝ) * (n : ℝ) ^ (-q) := rfl
/-- Second derivative `H''_L(q) = ∑_{n = 1}^L (log n)^2 n^{-q}` of `QMC.partialZeta L`. -/
noncomputable def partialZetaDeriv2 (L : ℕ) (q : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 L, (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-q)
lemma partialZetaDeriv2_def (L : ℕ) (q : ℝ) :
    partialZetaDeriv2 L q = ∑ n ∈ Finset.Icc 1 L, (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-q) := rfl
private lemma hasDerivAt_natCast_rpow_neg {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (n : ℝ) ^ (-x)) (-(Real.log (n : ℝ) * (n : ℝ) ^ (-q))) q :=
  ((hasDerivAt_neg' q).const_rpow (by exact_mod_cast hn : (0 : ℝ) < n)).congr_deriv (by ring)
/-- Exact first derivative `HasDerivAt (QMC.partialZeta L) (partialZetaDeriv L q) q`. -/
theorem hasDerivAt_partialZeta (L : ℕ) (q : ℝ) :
    HasDerivAt (QMC.partialZeta L) (partialZetaDeriv L q) q := by
  rw [show QMC.partialZeta L = fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 L, (n : ℝ) ^ (-x) from
    funext (QMC.partialZeta_def L), partialZetaDeriv_def, ← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum fun n hn ↦ hasDerivAt_natCast_rpow_neg (Finset.mem_Icc.mp hn).1 q
/-- Exact second derivative `HasDerivAt (partialZetaDeriv L) (partialZetaDeriv2 L q) q`. -/
theorem hasDerivAt_partialZetaDeriv (L : ℕ) (q : ℝ) :
    HasDerivAt (partialZetaDeriv L) (partialZetaDeriv2 L q) q := by
  rw [show partialZetaDeriv L = fun x : ℝ ↦
    (-1 : ℝ) * ∑ n ∈ Finset.Icc 1 L, Real.log (n : ℝ) * (n : ℝ) ^ (-x) from
    funext fun x ↦ by rw [partialZetaDeriv_def]; ring, partialZetaDeriv2_def]
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 L, Real.log (n : ℝ) * (n : ℝ) ^ (-x))
      (∑ n ∈ Finset.Icc 1 L, -(Real.log (n : ℝ) ^ 2 * (n : ℝ) ^ (-q))) q :=
    HasDerivAt.fun_sum fun n hn ↦ ((hasDerivAt_natCast_rpow_neg (Finset.mem_Icc.mp hn).1 q
      ).const_mul (Real.log (n : ℝ))).congr_deriv (by ring)
  exact (hsum.const_mul (-1 : ℝ)).congr_deriv (by rw [Finset.sum_neg_distrib]; ring)
/-- Strict negativity `H'_L(q) < 0` for `2 ≤ L` and all `q : ℝ`. -/
theorem partialZetaDeriv_lt_zero {L : ℕ} (hL : 2 ≤ L) (q : ℝ) : partialZetaDeriv L q < 0 := by
  rw [partialZetaDeriv_def, neg_lt_zero]
  refine Finset.sum_pos' (fun n hn ↦ mul_nonneg (Real.log_nonneg (by
    exact_mod_cast (Finset.mem_Icc.mp hn).1)) (Real.rpow_nonneg (by positivity) _))
    ⟨2, Finset.mem_Icc.mpr ⟨by omega, hL⟩,
      mul_pos (Real.log_pos one_lt_two) (Real.rpow_pos_of_pos two_pos _)⟩
/-- Strict antitonicity of `q ↦ QMC.partialZeta L q` on `ℝ` for `2 ≤ L`. -/
theorem strictAnti_partialZeta {L : ℕ} (hL : 2 ≤ L) : StrictAnti (QMC.partialZeta L) :=
  strictAnti_of_hasDerivAt_neg (hasDerivAt_partialZeta L) (partialZetaDeriv_lt_zero hL)
/-- Strict Cauchy–Schwarz inequality `H''_L(q) H_L(q) - (H'_L(q))^2 > 0` for `2 ≤ L`. -/
theorem partialZeta_cauchy_schwarz_pos {L : ℕ} (hL : 2 ≤ L) (q : ℝ) :
    0 < partialZetaDeriv2 L q * QMC.partialZeta L q - (partialZetaDeriv L q) ^ 2 := by
  have hH := QMC.partialZeta_pos (by omega : 1 ≤ L) q
  let t : ℝ := -partialZetaDeriv L q / QMC.partialZeta L q
  have hnn : ∀ n ∈ Finset.Icc 1 L, 0 ≤ (Real.log (n : ℝ) - t) ^ 2 * (n : ℝ) ^ (-q) :=
    fun n _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hsum_pos : 0 < ∑ n ∈ Finset.Icc 1 L, (Real.log (n : ℝ) - t) ^ 2 * (n : ℝ) ^ (-q) := by
    by_cases ht : t = 0
    · refine Finset.sum_pos' hnn ⟨2, Finset.mem_Icc.mpr ⟨by omega, hL⟩, ?_⟩
      simp only [ht, sub_zero, Nat.cast_ofNat]
      exact mul_pos (sq_pos_of_pos (Real.log_pos one_lt_two)) (Real.rpow_pos_of_pos two_pos _)
    · refine Finset.sum_pos' hnn ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      simpa using sq_pos_of_ne_zero ht
  have hid : QMC.partialZeta L q *
      (∑ n ∈ Finset.Icc 1 L, (Real.log (n : ℝ) - t) ^ 2 * (n : ℝ) ^ (-q)) =
      partialZetaDeriv2 L q * QMC.partialZeta L q - (partialZetaDeriv L q) ^ 2 := by
    have hexp : (∑ n ∈ Finset.Icc 1 L, (Real.log (n : ℝ) - t) ^ 2 * (n : ℝ) ^ (-q)) =
        partialZetaDeriv2 L q + 2 * t * partialZetaDeriv L q + t ^ 2 * QMC.partialZeta L q := by
      rw [partialZetaDeriv2_def, partialZetaDeriv_def, QMC.partialZeta_def, mul_neg,
        Finset.mul_sum, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hexp]; dsimp only [t]; field_simp [hH.ne']; ring
  linarith [mul_pos hH hsum_pos]
/-- Quotient-rule derivative of `q ↦ H'_L(q) / H_L(q)` for `1 ≤ L`. -/
theorem hasDerivAt_partialZetaDeriv_div_partialZeta {L : ℕ} (hL : 1 ≤ L) (q : ℝ) :
    HasDerivAt (fun x ↦ partialZetaDeriv L x / QMC.partialZeta L x)
      ((partialZetaDeriv2 L q * partialZeta L q - (partialZetaDeriv L q) ^ 2) /
        (partialZeta L q) ^ 2) q :=
  ((hasDerivAt_partialZetaDeriv L q).fun_div (hasDerivAt_partialZeta L q)
    (partialZeta_pos hL q).ne').congr_deriv (by ring)
/-- Strict monotonicity of `q ↦ H'_L(q) / H_L(q)` on `ℝ` for `2 ≤ L`. -/
theorem strictMono_partialZetaDeriv_div_partialZeta {L : ℕ} (hL : 2 ≤ L) :
    StrictMono (fun q ↦ partialZetaDeriv L q / partialZeta L q) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_partialZetaDeriv_div_partialZeta (by omega)) fun q ↦
    div_pos (partialZeta_cauchy_schwarz_pos hL q) (sq_pos_of_pos (partialZeta_pos (by omega) q))
/-- Strict antitonicity of `q ↦ -H'_L(q) / H_L(q)` on `[1, ∞)` for `2 ≤ L`. -/
theorem strictAntiOn_neg_partialZetaDeriv_div_partialZeta_Ici {L : ℕ} (hL : 2 ≤ L) :
    StrictAntiOn (fun q ↦ -partialZetaDeriv L q / partialZeta L q) (Ici 1) := by
  rw [show (fun q ↦ -partialZetaDeriv L q / partialZeta L q) =
    fun q ↦ -(partialZetaDeriv L q / partialZeta L q) from funext fun _ ↦ neg_div _ _]
  exact (strictMono_partialZetaDeriv_div_partialZeta hL).neg.strictAntiOn (Ici 1)
/-- Coordinate weight `w_j(q) = 2 γ_j^{q/(2α)} H_L(q) / (1 + 2 γ_j^{q/(2α)} H_L(q))`. -/
noncomputable def partialZetaWeight (α γj : ℝ) (L : ℕ) (q : ℝ) : ℝ :=
  2 * γj ^ (q / (2 * α)) * partialZeta L q / (1 + 2 * γj ^ (q / (2 * α)) * partialZeta L q)
lemma partialZetaWeight_def (α γj : ℝ) (L : ℕ) (q : ℝ) : partialZetaWeight α γj L q =
    2 * γj ^ (q / (2 * α)) * partialZeta L q / (1 + 2 * γj ^ (q / (2 * α)) * partialZeta L q) := rfl
/-- Strict antitonicity of `q ↦ partialZetaWeight α γj L q` for `0 < α`, `γj ∈ (0, 1]`, `2 ≤ L`. -/
theorem strictAnti_partialZetaWeight {α γj : ℝ} (hα : 0 < α) (hγj : γj ∈ Ioc 0 1) {L : ℕ}
    (hL : 2 ≤ L) : StrictAnti (partialZetaWeight α γj L) := fun q₁ q₂ hlt ↦ by
  let t : ℝ → ℝ := fun q ↦ 2 * γj ^ (q / (2 * α)) * partialZeta L q
  have ht_pos : ∀ q, 0 < t q := fun q ↦
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hγj.1 _)) (partialZeta_pos (by omega) q)
  have ht_lt : t q₂ < t q₁ :=
    (mul_lt_mul_of_pos_left (strictAnti_partialZeta hL hlt)
      (mul_pos two_pos (Real.rpow_pos_of_pos hγj.1 _))).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hγj.1 hγj.2
          (div_le_div_of_nonneg_right hlt.le (by positivity))) zero_le_two)
        (partialZeta_pos (by omega) q₁).le)
  rw [partialZetaWeight_def, partialZetaWeight_def]; change t q₂ / (1 + t q₂) < t q₁ / (1 + t q₁)
  rw [div_lt_div_iff₀ (by linarith [ht_pos q₂]) (by linarith [ht_pos q₁])]; linarith
/-- Exact logarithmic derivative of `partialZetaObjective`, whose zero gives the critical-point
equation `-(H'_L(q) / H_L(q)) * (∑_j w_j(q) - 1) - (1 / (2α)) ∑_j w_j(q) log γ_j = log L`. -/
theorem hasDerivAt_log_partialZetaObjective {d L : ℕ} {α : ℝ} (hα : 0 < α) {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (hL : 1 ≤ L) (q : ℝ) :
    HasDerivAt (fun x ↦ Real.log (partialZetaObjective α γ L x))
      (Real.log (L : ℝ) - (-partialZetaDeriv L q / partialZeta L q *
        ((∑ j, partialZetaWeight α (γ j) L q) - 1) -
          (1 / (2 * α)) * ∑ j, partialZetaWeight α (γ j) L q * Real.log (γ j))) q := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hH_pos : ∀ x, 0 < partialZeta L x := partialZeta_pos hL
  have hfac_pos : ∀ j x, 0 < 1 + 2 * (γ j) ^ (x / (2 * α)) * partialZeta L x := fun j x ↦
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).le _)) (hH_pos x).le)
  rw [show (fun x ↦ Real.log (partialZetaObjective α γ L x)) =
      fun x ↦ x * Real.log (L : ℝ) - Real.log (partialZeta L x) +
        ∑ j, Real.log (1 + 2 * (γ j) ^ (x / (2 * α)) * partialZeta L x) by
    ext x; rw [partialZetaObjective_def, Real.log_mul
      (div_pos (Real.rpow_pos_of_pos hL_pos x) (hH_pos x)).ne'
      (Finset.prod_pos fun j _ ↦ hfac_pos j x).ne',
      Real.log_div (Real.rpow_pos_of_pos hL_pos x).ne' (hH_pos x).ne',
      Real.log_rpow hL_pos, Real.log_prod fun j _ ↦ (hfac_pos j x).ne']]
  have hd1 : HasDerivAt (fun x ↦ x * Real.log (L : ℝ)) (Real.log (L : ℝ)) q := by
    simpa using (hasDerivAt_id' q).mul_const (Real.log (L : ℝ))
  have hd3 : HasDerivAt (fun x ↦ ∑ j, Real.log (1 + 2 * (γ j) ^ (x / (2 * α)) * partialZeta L x))
      (∑ j, partialZetaWeight α (γ j) L q *
        ((1 / (2 * α)) * Real.log (γ j) + partialZetaDeriv L q / partialZeta L q)) q := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hrpow : HasDerivAt (fun x ↦ (γ j) ^ (x / (2 * α)))
        ((1 / (2 * α)) * (γ j) ^ (q / (2 * α)) * Real.log (γ j)) q :=
      (((hasDerivAt_id' q).div_const (2 * α)).const_rpow (hγ j)).congr_deriv (by ring)
    have hinner : HasDerivAt (fun x ↦ 1 + 2 * (γ j) ^ (x / (2 * α)) * partialZeta L x)
        (2 * (((1 / (2 * α)) * (γ j) ^ (q / (2 * α)) * Real.log (γ j)) * partialZeta L q +
          (γ j) ^ (q / (2 * α)) * partialZetaDeriv L q)) q :=
      (((hrpow.const_mul 2).mul (hasDerivAt_partialZeta L q)).const_add 1).congr_deriv (by ring)
    refine (hinner.log (hfac_pos j q).ne').congr_deriv ?_
    rw [partialZetaWeight_def]; field_simp [(hH_pos q).ne', (hfac_pos j q).ne']
  refine ((hd1.sub ((hasDerivAt_partialZeta L q).log (hH_pos q).ne')).add hd3).congr_deriv ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc,
    mul_comm _ (1 / (2 * α)), mul_assoc, ← Finset.mul_sum]; ring
/-- For `2 ≤ d`, `0 < α`, and `γ_j ∈ (0, 1]`, there exists `τ₀ > 0` such that for every
`τ ∈ (0, τ₀)` there is a threshold `L₀ ≥ 1` above which `∑_j w_j(1 + τ) ≥ 1`. -/
theorem exists_tau_sum_partialZetaWeight_ge_one {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) : ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, 1 ≤ ∑ j, partialZetaWeight α (γ j) L (1 + τ) := by
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_fin]; omega)
  let c : ℝ := (Finset.univ.inf' huniv γ) ^ (1 / α)
  have hγmin_pos : 0 < Finset.univ.inf' huniv γ := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ (hγ j).1
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hγmin_pos _
  let L₀ : ℕ := ⌈Real.exp (c⁻¹)⌉₊ + 1
  have hlog_le_pz : ∀ M : ℕ, Real.log ((M : ℝ) + 1) ≤ partialZeta M 1 := fun M ↦ by
    induction M with
    | zero => simp
    | succ k ih =>
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [← Real.log_div hk2.ne' hk1.ne', Real.rpow_neg_one]
        exact (Real.log_le_sub_one_of_pos (div_pos hk2 hk1)).trans_eq
          (by field_simp [hk1.ne']; ring)
      rw [partialZeta_def, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ← partialZeta_def]; push_cast at hstep ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; linarith
  have hpz1_gt : (2 * c)⁻¹ < partialZeta L₀ 1 := by
    have hexp_le : Real.exp (c⁻¹) < (L₀ : ℝ) + 1 := by
      dsimp only [L₀]; push_cast; linarith [Nat.le_ceil (Real.exp (c⁻¹))]
    exact ((by rw [mul_inv]; linarith [inv_pos.mpr hc_pos] : (2 * c)⁻¹ < c⁻¹).trans
      (by simpa using Real.log_lt_log (Real.exp_pos _) hexp_le)).trans_le (hlog_le_pz L₀)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const
    (continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_partialZeta L₀ q).continuousAt)) 1 hpz1_gt
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun τ hτ ↦ ⟨L₀, by omega, fun L hL ↦ ?_⟩⟩
  have hmem_ball : 1 + τ ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 + τ - 1 = τ by ring, abs_of_pos hτ.1]
    exact hτ.2.trans_le (min_le_left _ _)
  have hpz_L := (hδ_sub hmem_ball).le.trans (partialZeta_mono_nat hL (1 + τ))
  have hw_ge_half : ∀ j, (1 / 2 : ℝ) ≤ partialZetaWeight α (γ j) L (1 + τ) := fun j ↦ by
    have hexp_le : (1 + τ) / (2 * α) ≤ 1 / α :=
      (div_le_div_of_nonneg_right (by linarith [hτ.2.le.trans (min_le_right δ 1)] : 1 + τ ≤ 2)
        (by positivity)).trans_eq (by field_simp [hα.ne'])
    have hrpow_ge : c ≤ (γ j) ^ ((1 + τ) / (2 * α)) :=
      (Real.rpow_le_rpow hγmin_pos.le (Finset.inf'_le γ (Finset.mem_univ j)) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_ge (hγ j).1 (hγ j).2 hexp_le)
    have ht_ge1 : 1 ≤ 2 * (γ j) ^ ((1 + τ) / (2 * α)) * partialZeta L (1 + τ) :=
      (mul_inv_cancel₀ (by positivity : (2 * c) ≠ 0)).symm.trans_le
        (mul_le_mul (by linarith) hpz_L (by positivity)
          (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).1.le _)))
    rw [partialZetaWeight_def, le_div_iff₀ (by linarith)]; linarith
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact (by linarith : (1 : ℝ) ≤ (d : ℝ) * (1 / 2)).trans <|
    (by simp : (d : ℝ) * (1 / 2) = ∑ _j : Fin d, (1 / 2 : ℝ)).trans_le <|
      Finset.sum_le_sum fun j _ ↦ hw_ge_half j
/-- Asymptotic localization of `partialZetaObjective` to `[1, 1 + τ]`: for large `L`, its value at
`q = 1 + τ / 2` strictly beats `L^{1 + τ} / (1 + log L)` and every `q ≥ 1 + τ`. -/
theorem exists_nat_partialZeta_bound_one_add_half_tau_lt {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∀ L ≥ L₁,
      partialZetaObjective α γ L (1 + τ / 2) < (L : ℝ) ^ (1 + τ) / (1 + Real.log (L : ℝ)) ∧
      ∀ q ≥ 1 + τ, partialZetaObjective α γ L (1 + τ / 2) < partialZetaObjective α γ L q := by
  let ε : ℝ := τ / (4 * ((d : ℝ) + 1)); have hε : 0 < ε := div_pos hτ (by positivity)
  let K : ℝ := 1 + ε⁻¹; let C : ℝ := K * (3 * K) ^ d
  have hC_pos : 0 < C := by dsimp only [C, K]; positivity
  refine ⟨⌊C ^ (4 / τ)⌋₊ + 2, by omega, fun L hL ↦ ?_⟩
  have hL_ge1 : 1 ≤ L := by omega
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  have hL_pos : (0 : ℝ) < (L : ℝ) := zero_lt_one.trans_le hL1
  have h1log_pos : 0 < 1 + Real.log (L : ℝ) := by linarith [Real.log_nonneg hL1]
  have hone : 1 ≤ (L : ℝ) ^ ε := Real.one_le_rpow hL1 hε.le
  have hlog_pow : 1 + Real.log (L : ℝ) ≤ K * (L : ℝ) ^ ε := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos ε)
    rw [Real.log_rpow hL_pos] at hlog
    have hdiv : Real.log (L : ℝ) ≤ ε⁻¹ * (L : ℝ) ^ ε := by
      rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]; linarith
    dsimp only [K]; linarith
  have hprod_bound : (∏ j, (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + Real.log (L : ℝ)))) ≤
      (3 * K) ^ d * (L : ℝ) ^ ((d : ℝ) * ε) := by
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ 3 * K * (L : ℝ) ^ ε) (fun j _ ↦ ?_)
        fun j _ ↦ ?_).trans_eq ?_
    · have := Real.rpow_nonneg (hγ j).1.le (1 / (2 * α)); positivity
    · have hmul_le := mul_le_of_le_one_left h1log_pos.le
        (Real.rpow_le_one (hγ j).1.le (hγ j).2 (by positivity : 0 ≤ 1 / (2 * α)))
      linarith [hlog_pow, Real.log_nonneg hL1]
    · rw [Finset.prod_const, Finset.card_fin, mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ ε),
        ← Real.rpow_mul hL_pos.le, mul_comm ε (d : ℝ)]
  have hC_lt : C < (L : ℝ) ^ (τ / 4) := by
    have hgt : C ^ (4 / τ) < (L : ℝ) := by
      have hL_cast : ((⌊C ^ (4 / τ)⌋₊ + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      push_cast at hL_cast; linarith [Nat.lt_floor_add_one (C ^ (4 / τ))]
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) hgt
      (div_pos hτ (by norm_num : (0 : ℝ) < 4))
    rwa [← Real.rpow_mul hC_pos.le, show 4 / τ * (τ / 4) = 1 by field_simp [hτ.ne'],
      Real.rpow_one] at hr
  have hhalf_le : partialZetaObjective α γ L (1 + τ / 2) ≤ (L : ℝ) ^ (1 + τ / 2) *
      ∏ j, (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + Real.log (L : ℝ))) := by
    rw [partialZetaObjective_def]
    have hH_ge1 := one_le_partialZeta hL_ge1 (1 + τ / 2)
    have hH_le := (partialZeta_anti_q (N := L) (by linarith : 1 ≤ 1 + τ / 2)).trans
      (partialZeta_one_le_one_add_log hL_ge1)
    have hfac_nn : ∀ j, 0 ≤ 1 + 2 * (γ j) ^ ((1 + τ / 2) / (2 * α)) *
        partialZeta L (1 + τ / 2) := fun j ↦ by
      have := Real.rpow_nonneg (hγ j).1.le ((1 + τ / 2) / (2 * α)); nlinarith
    have hprod : (∏ j, (1 + 2 * (γ j) ^ ((1 + τ / 2) / (2 * α)) * partialZeta L (1 + τ / 2))) ≤
        ∏ j, (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + Real.log (L : ℝ))) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ hfac_nn j) fun j _ ↦ ?_
      have hrpow := Real.rpow_le_rpow_of_exponent_ge (hγ j).1 (hγ j).2
        (div_le_div_of_nonneg_right (by linarith : 1 ≤ 1 + τ / 2) (by positivity : 0 ≤ 2 * α))
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hrpow zero_le_two) hH_le
        (zero_le_one.trans hH_ge1) (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).1.le _))]
    exact mul_le_mul (div_le_self (Real.rpow_nonneg hL_pos.le _) hH_ge1) hprod
      (Finset.prod_nonneg fun j _ ↦ hfac_nn j) (Real.rpow_nonneg hL_pos.le _)
  have hmain_lt : (L : ℝ) ^ (1 + τ / 2) *
      (∏ j, (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + Real.log (L : ℝ)))) <
      (L : ℝ) ^ (1 + τ) / (1 + Real.log (L : ℝ)) := by
    rw [lt_div_iff₀ h1log_pos]
    have hexp_sum : (1 + τ / 2) + ((d : ℝ) * ε + ε) = 1 + 3 * τ / 4 := by
      dsimp only [ε]; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]; ring
    have h1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hprod_bound (Real.rpow_nonneg hL_pos.le (1 + τ / 2)))
      hlog_pow h1log_pos.le (by dsimp only [K]; positivity)
    have h2 : (L : ℝ) ^ (1 + τ / 2) * ((3 * K) ^ d * (L : ℝ) ^ ((d : ℝ) * ε)) *
        (K * (L : ℝ) ^ ε) = C * (L : ℝ) ^ (1 + 3 * τ / 4) := by
      dsimp only [C]; rw [show (L : ℝ) ^ (1 + τ / 2) * ((3 * K) ^ d * (L : ℝ) ^ ((d : ℝ) * ε)) *
        (K * (L : ℝ) ^ ε) = K * (3 * K) ^ d * ((L : ℝ) ^ (1 + τ / 2) *
          ((L : ℝ) ^ ((d : ℝ) * ε) * (L : ℝ) ^ ε)) by ring,
        ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, hexp_sum]
    exact (h1.trans_eq h2).trans_lt ((mul_lt_mul_of_pos_right hC_lt
      (Real.rpow_pos_of_pos hL_pos _)).trans_eq
        ((Real.rpow_add hL_pos _ _).symm.trans (congrArg ((L : ℝ) ^ ·) (by ring))))
  have hlt1 := hhalf_le.trans_lt hmain_lt
  refine ⟨hlt1, fun q hq ↦ hlt1.trans_le ?_⟩; rw [partialZetaObjective_def]
  have hH_pos := partialZeta_pos hL_ge1 q
  have hH_le := (partialZeta_anti_q (N := L) (by linarith : 1 ≤ q)).trans
    (partialZeta_one_le_one_add_log hL_ge1)
  have hprod_ge1 : 1 ≤ ∏ j, (1 + 2 * (γ j) ^ (q / (2 * α)) * partialZeta L q) :=
    Finset.one_le_prod₀ fun j _ ↦ by
      have := Real.rpow_nonneg (hγ j).1.le (q / (2 * α)); nlinarith
  exact (div_le_div₀ (Real.rpow_nonneg hL_pos.le _) (Real.rpow_le_rpow_of_exponent_le hL1 hq)
    hH_pos hH_le).trans (le_mul_of_one_le_right
      (div_nonneg (Real.rpow_nonneg hL_pos.le _) hH_pos.le) hprod_ge1)

/-- Strict antitonicity of the critical-point left-hand side
`-(H'_L(q) / H_L(q)) * (∑_j w_j(q) - 1) - (1 / (2α)) ∑_j w_j(q) log γ_j` on
`{q | 1 ≤ q ∧ 1 ≤ ∑_j w_j(q)}` for `1 ≤ d`, `2 ≤ L`, `0 < α`, and `γ_j ∈ (0, 1]`. -/
theorem strictAntiOn_partialZetaLogDerivLHS {d L : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L) {α : ℝ}
    (hα : 0 < α) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) :
    StrictAntiOn
      (fun q ↦ -partialZetaDeriv L q / partialZeta L q *
          ((∑ j, partialZetaWeight α (γ j) L q) - 1) -
        (1 / (2 * α)) * ∑ j, partialZetaWeight α (γ j) L q * Real.log (γ j))
      {q : ℝ | 1 ≤ q ∧ 1 ≤ ∑ j, partialZetaWeight α (γ j) L q} := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hA_lt := strictAntiOn_neg_partialZetaDeriv_div_partialZeta_Ici hL hq₁.1 hq₂.1 hlt
  have hA_pos₁ : 0 < -partialZetaDeriv L q₁ / partialZeta L q₁ :=
    div_pos (neg_pos.mpr (partialZetaDeriv_lt_zero hL q₁)) (partialZeta_pos (by omega) q₁)
  have hw_lt : ∀ j, partialZetaWeight α (γ j) L q₂ < partialZetaWeight α (γ j) L q₁ :=
    fun j ↦ strictAnti_partialZetaWeight hα (hγ j) hL hlt
  have hsum_lt : (∑ j, partialZetaWeight α (γ j) L q₂) < ∑ j, partialZetaWeight α (γ j) L q₁ :=
    Finset.sum_lt_sum (fun j _ ↦ (hw_lt j).le) ⟨⟨0, hd⟩, Finset.mem_univ _, hw_lt ⟨0, hd⟩⟩
  have hterm1 : -partialZetaDeriv L q₂ / partialZeta L q₂ *
        ((∑ j, partialZetaWeight α (γ j) L q₂) - 1) <
      -partialZetaDeriv L q₁ / partialZeta L q₁ *
        ((∑ j, partialZetaWeight α (γ j) L q₁) - 1) :=
    (mul_le_mul_of_nonneg_right hA_lt.le (sub_nonneg.mpr hq₂.2)).trans_lt
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hsum_lt 1) hA_pos₁)
  have hlog_sum : (∑ j, partialZetaWeight α (γ j) L q₁ * Real.log (γ j)) ≤
      ∑ j, partialZetaWeight α (γ j) L q₂ * Real.log (γ j) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonpos_right (hw_lt j).le (Real.log_nonpos (hγ j).1.le (hγ j).2)
  have hterm2 := mul_le_mul_of_nonneg_left hlog_sum (by positivity : 0 ≤ 1 / (2 * α))
  linarith

/-- In dimension `d = 1`, `partialZetaObjective α γ L` is strictly increasing on `[1, ∞)` whenever
`1 ≤ L`, `0 < α`, `0 < γ 0`, and `1 < (γ 0)^{1/(2α)} L`. -/
theorem strictMono_partialZetaObjective_of_dim_one {L : ℕ} (hL : 1 ≤ L) {α : ℝ} (hα : 0 < α)
    {γ : Fin 1 → ℝ} (hγ : 0 < γ 0) (hgt : 1 < (γ 0) ^ (1 / (2 * α)) * (L : ℝ)) :
    StrictMonoOn (partialZetaObjective α γ L) (Set.Ici 1) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := zero_le_one.trans hL1
  have h2α : (2 * α) ≠ 0 := (mul_pos two_pos hα).ne'
  have hdecomp : ∀ q : ℝ, partialZetaObjective α γ L q =
      (L : ℝ) ^ q / partialZeta L q + 2 * ((γ 0) ^ (1 / (2 * α)) * (L : ℝ)) ^ q := fun q ↦ by
    have hH : partialZeta L q ≠ 0 := (partialZeta_pos hL q).ne'
    have hexp : 1 / (2 * α) * q = q / (2 * α) :=
      (eq_div_iff h2α).mpr (by rw [mul_right_comm, one_div_mul_cancel h2α, one_mul])
    have hpow : ((γ 0) ^ (1 / (2 * α)) * (L : ℝ)) ^ q = (γ 0) ^ (q / (2 * α)) * (L : ℝ) ^ q := by
      rw [Real.mul_rpow (Real.rpow_nonneg hγ.le _) hL0, ← Real.rpow_mul hγ.le, hexp]
    rw [partialZetaObjective_def, Fin.prod_univ_one]
    field_simp [hH]; rw [hpow]; ring
  intro q₁ _ q₂ _ hlt
  rw [hdecomp q₁, hdecomp q₂]
  have hterm1 : (L : ℝ) ^ q₁ / partialZeta L q₁ ≤ (L : ℝ) ^ q₂ / partialZeta L q₂ :=
    div_le_div₀ (Real.rpow_nonneg hL0 q₂) (Real.rpow_le_rpow_of_exponent_le hL1 hlt.le)
      (partialZeta_pos hL q₂) (partialZeta_anti_q hlt.le)
  have hterm2 : 2 * ((γ 0) ^ (1 / (2 * α)) * (L : ℝ)) ^ q₁ <
      2 * ((γ 0) ^ (1 / (2 * α)) * (L : ℝ)) ^ q₂ :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hgt hlt) two_pos
  linarith

/-- In dimension `d = 1`, `q = 1` is the global minimizer of `partialZetaObjective α γ L` over
`[1, ∞)` whenever `1 ≤ L`, `0 < α`, `0 < γ 0`, and `1 < (γ 0)^{1/(2α)} L`. -/
theorem isMinOn_partialZetaObjective_one_of_dim_one {L : ℕ} (hL : 1 ≤ L) {α : ℝ} (hα : 0 < α)
    {γ : Fin 1 → ℝ} (hγ : 0 < γ 0) (hgt : 1 < (γ 0) ^ (1 / (2 * α)) * (L : ℝ)) :
    IsMinOn (partialZetaObjective α γ L) (Set.Ici 1) 1 :=
  isMinOn_iff.mpr fun _ hq ↦ (strictMono_partialZetaObjective_of_dim_one hL hα hγ hgt).monotoneOn
    (mem_Ici.mpr le_rfl) hq hq

/-- For any `0 < α`, `γ_j ∈ (0, 1]`, and `0 < τ`, there exists `L₁ ≥ 1` such that for all `L ≥ L₁`,
`partialZetaObjective α γ L` attains its global minimum over `[1, ∞)` at some `q_star ∈ [1, 1 + τ]`.
-/
theorem exists_isMinOn_partialZetaObjective_Ici_of_tau_pos {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∀ L ≥ L₁,
      ∃ q_star ∈ Set.Icc 1 (1 + τ), IsMinOn (partialZetaObjective α γ L) (Set.Ici 1) q_star := by
  obtain ⟨L₁, hL₁, htail⟩ := exists_nat_partialZeta_bound_one_add_half_tau_lt hα hγ hτ
  refine ⟨L₁, hL₁, fun L hL ↦ ?_⟩
  have hL_ge1 : 1 ≤ L := hL₁.trans hL
  have hobj_pos : ∀ x, 0 < partialZetaObjective α γ L x := fun x ↦ by
    rw [partialZetaObjective_def]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hL_ge1) x)
      (partialZeta_pos hL_ge1 x)) (Finset.prod_pos fun j _ ↦ add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).1.le _))
          (partialZeta_pos hL_ge1 x).le))
  have hcont : Continuous (partialZetaObjective α γ L) := by
    rw [show partialZetaObjective α γ L =
        fun x ↦ Real.exp (Real.log (partialZetaObjective α γ L x)) from
      funext fun x ↦ (Real.exp_log (hobj_pos x)).symm]
    exact Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_log_partialZetaObjective hα (fun j ↦ (hγ j).1) hL_ge1 x).continuousAt)
  obtain ⟨q_star, hq_mem, hq_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : (1 : ℝ) ≤ 1 + τ)) hcont.continuousOn
  refine ⟨q_star, hq_mem, isMinOn_iff.mpr fun q hq ↦ ?_⟩
  rcases le_or_gt q (1 + τ) with hq_le | hq_gt
  · exact isMinOn_iff.mp hq_min q ⟨hq, hq_le⟩
  · exact (isMinOn_iff.mp hq_min (1 + τ / 2) ⟨by linarith, by linarith⟩).trans
      ((htail L hL).2 q hq_gt.le).le

/-- For `2 ≤ d`, `0 < α`, and `γ_j ∈ (0, 1]`, there exists `τ₀ > 0` such that for every
`τ ∈ (0, τ₀)` and all sufficiently large `L ≥ 1`, both `1 ≤ ∑_j w_j(1 + τ)` holds and
`partialZetaObjective α γ L` attains a global minimizer over `[1, ∞)` inside `[1, 1 + τ]`. -/
theorem exists_tau_isMinOn_partialZetaObjective_Ici {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) :
    ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (1 ≤ ∑ j, partialZetaWeight α (γ j) L (1 + τ)) ∧
      ∃ q_star ∈ Set.Icc 1 (1 + τ), IsMinOn (partialZetaObjective α γ L) (Set.Ici 1) q_star := by
  obtain ⟨τ₀, hτ₀, hw⟩ := exists_tau_sum_partialZetaWeight_ge_one hd hα hγ
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨L₁, hL₁, hw₁⟩ := hw τ hτ
  obtain ⟨L₂, -, hmin₂⟩ := exists_isMinOn_partialZetaObjective_Ici_of_tau_pos hα hγ hτ.1
  exact ⟨max L₁ L₂, hL₁.trans (le_max_left _ _),
    fun L hL ↦ ⟨hw₁ L ((le_max_left _ _).trans hL), hmin₂ L ((le_max_right _ _).trans hL)⟩⟩

end Papers.arxiv_2501_15331
