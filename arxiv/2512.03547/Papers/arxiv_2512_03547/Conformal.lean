module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Clarke, Bartolomeo Stellato,
   "Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization", arXiv:2512.03547,
   https://arxiv.org/abs/2512.03547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03547.Setup
public import PaperLib.Probability.Independence.IIDSample
public import PaperLib.Statistics.Resampling.ConformalPrediction
public import TauCeti.Probability.Exchangeability.Basic
public import TauCeti.Probability.Exchangeability.IID
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conformal Prediction Suboptimality Bounds and Evaluation Metrics

Formalizes Section 4 (`\label{sec:lowerbounds}`, empirical risk
`\eqref{eq:approxempiricalrisk}`, conformal training loss `\eqref{eq:confloss}`,
`Lemma 4.1`, `Theorem 4.1`, `Algorithm 1`, and `\mathrm{artanh}` score scaling) together with the
regret and bound-quality evaluation metrics from Section 5 of Clarke and
Stellato (`arXiv:2512.03547`).

## Main declarations

- `empiricalRisk`, `conformalTrainLoss`, `conformalTrainLoss_eq_zero_of_exact`: empirical surrogate
  training risk (`\eqref{eq:approxempiricalrisk}`) and conformal squared-error loss
  (`\eqref{eq:confloss}`).
- `absRegret`, `normalizedRegret`, `relBoundGapPos`, `relBoundViolationNeg`,
  `boundViolationRate`: test-set suboptimality regret and conformal bound quality metrics.
- `omitCoord`, `card_filter_le_orderStatistic_omitCoord`,
  `card_filter_le_orderStatistic_omitCoord_eq`, `rank_prob_ge_of_exchangeable`,
  `rank_prob_ge_of_exchangeableAt`, `rank_prob_eq_of_isIIDSample`: exchangeable and i.i.d.
  leave-one-out order-statistic coverage guarantees.
- `lemma_rvorder_repaired_ge`, `lemma_rvorder_repaired`, `counterexample_lemma_rvorder`,
  `counterexample_lemma_rvorder_ennreal`: repaired rank lemma and counterexamples to the source
  quantile index.
- `conformalScore`, `conformalQuantile`, `thm_conformal_repaired_ge`, `thm_conformal_repaired`,
  `counterexample_thm_conformal`, `counterexample_thm_conformal_discrete`: repaired conformal
  coverage theorem and counterexamples to both the inverted quantile and missing atomlessness.
- `mem_splitConformalRegion_iff_le_orderStatistic`,
  `splitConformalPValue_gt_alpha_iff_le_conformalQuantile`, `splitConformal_rank_prob_ge`,
  `thm_conformal_repaired_ge_splitConformal`: equivalence and coverage bridge to
  `PaperLib.Statistics.Resampling.ConformalPrediction`.
- `artanhScale`, `artanhScaleENN`, `artanhScaleInv`, `artanhScale_bijOn`, `conformalLowerBound`,
  `conformalLowerBound_le_of_score_le`, `conformalLowerBound_le_of_conformalScore_le`,
  `alg1_conformalLowerBound_prob_ge`, `counterexample_alg1_mul`: explicit `\mathrm{artanh}`
  scaling bijection, extended-real scaling, repaired bound extraction, and counterexample to the
  multiplicative formula.

## Source correspondence

Read against `main_arxiv.tex` (`arXiv:2512.03547`):
- Section 4 (`\label{sec:lowerbounds}`, lines 897–1120): `\eqref{eq:approxempiricalrisk}` (line
  921), `Theorem 4.1` (`\label{thm:conformal}`, lines 995–1010), `Lemma 4.1`
  (`\label{lemma:rvorder}`, lines 1013–1034), `\eqref{eq:confloss}` (line 1070), `Algorithm 1`
  (`\label{alg:hierarchical-mip-solution-conformal}`, lines 1082–1106).
- Section 5 (`\label{sec:computation}`, lines 1139–1165): `\eqref{eq:absgap}` (line 1143),
  normalized regret (line 1148), `\hat{r}_{\mathrm{rel}}^+`, `\hat{r}_{\mathrm{rel}}^-`,
  `\hat{r}_{\%}` (lines 1156–1158).

## Formalization Notes

1. `Lemma 4.1` (`\label{lemma:rvorder}`, lines 1013–1034): taking the `\lceil n \alpha \rceil / n`
   quantile (the `\lceil n \alpha \rceil`-th smallest order statistic) gives
   `\mathbf{P}(X_{n+1} \le Q) = \lceil n \alpha \rceil / (n + 1)` rather than
   `1 - \lceil n \alpha \rceil / (n + 1)` (the proof also shifts rank indices by one when
   defining the event `E` and confuses bottom and top ranks). Using the
   `(n + 1 - \lceil n \alpha \rceil)`-th smallest order statistic yields
   `1 - \lceil n \alpha \rceil / (n + 1)`.
2. `Theorem 4.1` (`\label{thm:conformal}`, lines 995–1010): uses `q_\alpha =
   \Phi_{[\lceil M\alpha\rceil]}` (giving coverage `\lceil M\alpha \rceil / (M + 1)` instead of
   `1 - \lceil M\alpha \rceil / (M + 1)`) and asserts equality without assuming the score law is
   atomless (`NullSingletonClass`). Even with the repaired index `M - \lceil M\alpha \rceil`,
   constant `h = l` gives coverage `1` rather than `1 - \lceil M\alpha \rceil / (M + 1)`, while
   the lower bound `\ge` holds unconditionally.
3. `Algorithm 1`, line 1091: computes
   `\omega(\theta) = \phi^{-1}_{l,u}(q \cdot \phi_{l,u}(h(\theta)))` instead of
   `\phi^{-1}_{l,u}(\phi_{l,u}(h(\theta)) / q)`. Since `\phi(h) / \phi(z) \le q` rearranges to
   `\phi(h) / q \le \phi(z)` (not `q \cdot \phi(h) \le \phi(z)`), multiplying by `q > 1` can
   violate `\omega(\theta) \le z(\theta)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_03547

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

/-! ### Empirical Risk and Bound-Quality Evaluation Metrics -/

section Metrics

/-- Empirical approximation of the suboptimality risk over a finite training sample of size `N`. -/
def empiricalRisk {Θ n₁ : Type*} {N : ℕ} (loss : Θ → (n₁ → ℝ) → ℝ)
    (θTrain : Fin N → Θ) (cHat : Θ → n₁ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, loss (θTrain i) (cHat (θTrain i))

/-- Unfolding lemma for `empiricalRisk`. -/
lemma empiricalRisk_def {Θ n₁ : Type*} {N : ℕ} (loss : Θ → (n₁ → ℝ) → ℝ)
    (θTrain : Fin N → Θ) (cHat : Θ → n₁ → ℝ) : empiricalRisk loss θTrain cHat =
      (1 / (N : ℝ)) * ∑ i : Fin N, loss (θTrain i) (cHat (θTrain i)) := rfl

/-- `empiricalRisk` is nonnegative whenever the surrogate loss is nonnegative on the sample. -/
theorem empiricalRisk_nonneg {Θ n₁ : Type*} {N : ℕ} {loss : Θ → (n₁ → ℝ) → ℝ}
    {θTrain : Fin N → Θ} {cHat : Θ → n₁ → ℝ}
    (hnonneg : ∀ i : Fin N, 0 ≤ loss (θTrain i) (cHat (θTrain i))) :
    0 ≤ empiricalRisk loss θTrain cHat :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hnonneg i)

/-- Empirical squared-error loss used to train the conformal value predictor over an evaluation
dataset of size `E`. -/
def conformalTrainLoss {Θ n₁ n₂ : Type*} {E : ℕ} (z : Θ → ℝ)
    (ψ : Θ → (n₁ → ℝ) → (n₂ → ℝ) → ℝ → ℝ → ℝ)
    (xHat : Θ → n₁ → ℝ) (yHat : Θ → n₂ → ℝ) (l u : Θ → ℝ) (θEval : Fin E → Θ) : ℝ :=
  (1 / (E : ℝ)) * ∑ i : Fin E,
    (z (θEval i) -
      ψ (θEval i) (xHat (θEval i)) (yHat (θEval i)) (l (θEval i)) (u (θEval i))) ^ 2

/-- Unfolding lemma for `conformalTrainLoss`. -/
lemma conformalTrainLoss_def {Θ n₁ n₂ : Type*} {E : ℕ} (z : Θ → ℝ)
    (ψ : Θ → (n₁ → ℝ) → (n₂ → ℝ) → ℝ → ℝ → ℝ)
    (xHat : Θ → n₁ → ℝ) (yHat : Θ → n₂ → ℝ) (l u : Θ → ℝ) (θEval : Fin E → Θ) :
    conformalTrainLoss z ψ xHat yHat l u θEval = (1 / (E : ℝ)) * ∑ i : Fin E, (z (θEval i) -
      ψ (θEval i) (xHat (θEval i)) (yHat (θEval i)) (l (θEval i)) (u (θEval i))) ^ 2 := rfl

/-- `conformalTrainLoss` is always nonnegative. -/
theorem conformalTrainLoss_nonneg {Θ n₁ n₂ : Type*} {E : ℕ} (z : Θ → ℝ)
    (ψ : Θ → (n₁ → ℝ) → (n₂ → ℝ) → ℝ → ℝ → ℝ)
    (xHat : Θ → n₁ → ℝ) (yHat : Θ → n₂ → ℝ) (l u : Θ → ℝ) (θEval : Fin E → Θ) :
    0 ≤ conformalTrainLoss z ψ xHat yHat l u θEval :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `conformalTrainLoss` vanishes whenever `ψ` matches `z` on every evaluation point. -/
theorem conformalTrainLoss_eq_zero_of_exact {Θ n₁ n₂ : Type*} {E : ℕ} {z : Θ → ℝ}
    {ψ : Θ → (n₁ → ℝ) → (n₂ → ℝ) → ℝ → ℝ → ℝ}
    {xHat : Θ → n₁ → ℝ} {yHat : Θ → n₂ → ℝ} {l u : Θ → ℝ} {θEval : Fin E → Θ}
    (hexact : ∀ i : Fin E,
      ψ (θEval i) (xHat (θEval i)) (yHat (θEval i)) (l (θEval i)) (u (θEval i)) =
        z (θEval i)) :
    conformalTrainLoss z ψ xHat yHat l u θEval = 0 := by
  rw [conformalTrainLoss_def]; simp [hexact]

/-- Average absolute suboptimality regret across a test set of size `T`. -/
def absRegret {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {T : ℕ}
    (P : HierarchicalProgram Θ n₁ n₂) (xHat xStar : Θ → n₁ → ℝ) (θTest : Fin T → Θ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T,
    (P.trueCost (θTest i) (xHat (θTest i)) - P.trueCost (θTest i) (xStar (θTest i)))

/-- Unfolding lemma for `absRegret`. -/
lemma absRegret_def {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {T : ℕ}
    (P : HierarchicalProgram Θ n₁ n₂) (xHat xStar : Θ → n₁ → ℝ) (θTest : Fin T → Θ) :
    absRegret P xHat xStar θTest = (1 / (T : ℝ)) * ∑ i : Fin T,
      (P.trueCost (θTest i) (xHat (θTest i)) - P.trueCost (θTest i) (xStar (θTest i))) := rfl

/-- `absRegret` is nonnegative whenever `xHat` is feasible and `xStar` minimizes `trueCost`. -/
theorem absRegret_nonneg_of_isMinOn {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {T : ℕ}
    (P : HierarchicalProgram Θ n₁ n₂) {xHat xStar : Θ → n₁ → ℝ} {θTest : Fin T → Θ}
    (hfeas : ∀ i : Fin T, xHat (θTest i) ∈ P.X (θTest i))
    (hmin : ∀ i : Fin T, IsMinOn (P.trueCost (θTest i)) (P.X (θTest i)) (xStar (θTest i))) :
    0 ≤ absRegret P xHat xStar θTest :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hmin i (hfeas i)))

/-- Average normalized suboptimality regret across a test set of size `T`. -/
def normalizedRegret {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {T : ℕ}
    (P : HierarchicalProgram Θ n₁ n₂) (xHat xStar : Θ → n₁ → ℝ) (θTest : Fin T → Θ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T,
    (P.trueCost (θTest i) (xHat (θTest i)) - P.trueCost (θTest i) (xStar (θTest i))) /
      P.trueCost (θTest i) (xStar (θTest i))

/-- Unfolding lemma for `normalizedRegret`. -/
lemma normalizedRegret_def {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {T : ℕ}
    (P : HierarchicalProgram Θ n₁ n₂) (xHat xStar : Θ → n₁ → ℝ) (θTest : Fin T → Θ) :
    normalizedRegret P xHat xStar θTest = (1 / (T : ℝ)) * ∑ i : Fin T,
      (P.trueCost (θTest i) (xHat (θTest i)) - P.trueCost (θTest i) (xStar (θTest i))) /
        P.trueCost (θTest i) (xStar (θTest i)) := rfl

/-- Average relative optimality gap on test instances where `ω(θᵢ) ≤ z(θᵢ)`. -/
def relBoundGapPos {Θ : Type*} {T : ℕ} (z ω ωRel : Θ → ℝ) (θTest : Fin T → Θ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T, (Set.Ici (0 : ℝ)).indicator
    (fun _ ↦ (z (θTest i) - ω (θTest i)) / (z (θTest i) - ωRel (θTest i)))
    (z (θTest i) - ω (θTest i))

/-- Unfolding lemma for `relBoundGapPos`. -/
lemma relBoundGapPos_def {Θ : Type*} {T : ℕ} (z ω ωRel : Θ → ℝ) (θTest : Fin T → Θ) :
    relBoundGapPos z ω ωRel θTest = (1 / (T : ℝ)) * ∑ i : Fin T, (Set.Ici (0 : ℝ)).indicator
      (fun _ ↦ (z (θTest i) - ω (θTest i)) / (z (θTest i) - ωRel (θTest i)))
      (z (θTest i) - ω (θTest i)) := rfl

/-- Average relative violation on test instances where `z(θᵢ) ≤ ω(θᵢ)`. -/
def relBoundViolationNeg {Θ : Type*} {T : ℕ} (z ω ωRel : Θ → ℝ) (θTest : Fin T → Θ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T, (Set.Iic (0 : ℝ)).indicator
    (fun _ ↦ (-z (θTest i) + ω (θTest i)) / (z (θTest i) - ωRel (θTest i)))
    (z (θTest i) - ω (θTest i))

/-- Unfolding lemma for `relBoundViolationNeg`. -/
lemma relBoundViolationNeg_def {Θ : Type*} {T : ℕ} (z ω ωRel : Θ → ℝ) (θTest : Fin T → Θ) :
    relBoundViolationNeg z ω ωRel θTest = (1 / (T : ℝ)) * ∑ i : Fin T,
      (Set.Iic (0 : ℝ)).indicator
        (fun _ ↦ (-z (θTest i) + ω (θTest i)) / (z (θTest i) - ωRel (θTest i)))
        (z (θTest i) - ω (θTest i)) := rfl

/-- Empirical fraction of test instances satisfying `z(θᵢ) ≤ ω(θᵢ)`. -/
def boundViolationRate {Θ : Type*} {T : ℕ} (z ω : Θ → ℝ) (θTest : Fin T → Θ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T,
    (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (z (θTest i) - ω (θTest i))

/-- Unfolding lemma for `boundViolationRate`. -/
lemma boundViolationRate_def {Θ : Type*} {T : ℕ} (z ω : Θ → ℝ) (θTest : Fin T → Θ) :
    boundViolationRate z ω θTest = (1 / (T : ℝ)) * ∑ i : Fin T,
      (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (z (θTest i) - ω (θTest i)) := rfl

/-- `relBoundGapPos` is nonnegative whenever the relaxation bound satisfies `ωRel ≤ z`. -/
theorem relBoundGapPos_nonneg {Θ : Type*} {T : ℕ} {z ω ωRel : Θ → ℝ} {θTest : Fin T → Θ}
    (hrel : ∀ i : Fin T, ωRel (θTest i) ≤ z (θTest i)) :
    0 ≤ relBoundGapPos z ω ωRel θTest := by
  rw [relBoundGapPos_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases hi : 0 ≤ z (θTest i) - ω (θTest i)
  · rw [Set.indicator_of_mem hi]; exact div_nonneg hi (sub_nonneg.mpr (hrel i))
  · rw [Set.indicator_of_notMem hi]

/-- `relBoundViolationNeg` is nonnegative whenever `ωRel ≤ z`. -/
theorem relBoundViolationNeg_nonneg {Θ : Type*} {T : ℕ} {z ω ωRel : Θ → ℝ} {θTest : Fin T → Θ}
    (hrel : ∀ i : Fin T, ωRel (θTest i) ≤ z (θTest i)) :
    0 ≤ relBoundViolationNeg z ω ωRel θTest := by
  rw [relBoundViolationNeg_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases hi : z (θTest i) - ω (θTest i) ≤ 0
  · rw [Set.indicator_of_mem hi]; exact div_nonneg (by linarith) (sub_nonneg.mpr (hrel i))
  · rw [Set.indicator_of_notMem hi]

/-- `boundViolationRate` always lies in `[0, 1]`. -/
theorem boundViolationRate_mem_Icc {Θ : Type*} {T : ℕ} (z ω : Θ → ℝ) (θTest : Fin T → Θ) :
    boundViolationRate z ω θTest ∈ Set.Icc (0 : ℝ) 1 := by
  rw [boundViolationRate_def]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_), ?_⟩
  · by_cases hi : z (θTest i) - ω (θTest i) ≤ 0
    · rw [Set.indicator_of_mem hi]; norm_num
    · rw [Set.indicator_of_notMem hi]
  · have hsum : ∑ i : Fin T,
        (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (z (θTest i) - ω (θTest i)) ≤ (T : ℝ) := by
      calc ∑ i : Fin T, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (z (θTest i) - ω (θTest i))
        _ ≤ ∑ _i : Fin T, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            by_cases hi : z (θTest i) - ω (θTest i) ≤ 0
            · rw [Set.indicator_of_mem hi]
            · rw [Set.indicator_of_notMem hi]; norm_num
        _ = (T : ℝ) := by simp
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (one_div_mul_cancel (Nat.cast_pos.mpr hT).ne')

end Metrics

/-! ### Exchangeable Order-Statistic Rank Guarantees -/

section RankLemma

/-- Drop coordinate `j` from a tuple `x : Fin (n + 1) → β`, returning the remaining `n`
coordinates in order via `Fin.succAbove`. -/
def omitCoord {n : ℕ} {β : Type*} (j : Fin (n + 1)) (x : Fin (n + 1) → β) : Fin n → β :=
  fun i ↦ x (j.succAbove i)

/-- Unfolding lemma for `omitCoord`. -/
lemma omitCoord_def {n : ℕ} {β : Type*} (j : Fin (n + 1)) (x : Fin (n + 1) → β) :
    omitCoord j x = fun i ↦ x (j.succAbove i) := rfl

/-- Coordinate evaluation of `omitCoord`. -/
@[simp, grind =]
lemma omitCoord_apply {n : ℕ} {β : Type*} (j : Fin (n + 1)) (x : Fin (n + 1) → β) (i : Fin n) :
    omitCoord j x i = x (j.succAbove i) := rfl

/-- Dropping the last coordinate `Fin.last n` restricts `x` along `Fin.castSucc`. -/
@[simp]
lemma omitCoord_last {n : ℕ} {β : Type*} (x : Fin (n + 1) → β) :
    omitCoord (Fin.last n) x = fun i : Fin n ↦ x i.castSucc := by
  ext i; simp [Fin.succAbove_last]

/-- Swapping coordinate `j` with `Fin.last n` preserves the `k`-th order statistic of the
remaining `n` entries. -/
lemma orderStatistic_omitCoord_swap {n : ℕ} {β : Type*} [LinearOrder β]
    (k : Fin n) (j : Fin (n + 1)) (x : Fin (n + 1) → β) :
    TauCeti.orderStatistic k (omitCoord (Fin.last n) (x ∘ Equiv.swap j (Fin.last n))) =
      TauCeti.orderStatistic k (omitCoord j x) := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff, TauCeti.orderStatistic_le_iff]
  let σ := Equiv.swap j (Fin.last n)
  let f₁ : Fin n → Fin (n + 1) := fun i ↦ σ i.castSucc
  have hf₁ : Function.Injective f₁ := fun _ _ h ↦ Fin.castSucc_injective n (σ.injective h)
  have himg₁ : (Finset.univ.filter fun i : Fin n ↦ x (σ i.castSucc) ≤ t).image f₁ =
      (Finset.univ.erase j).filter fun m : Fin (n + 1) ↦ x m ≤ t := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, f₁]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨fun h ↦ Fin.castSucc_ne_last i
        (σ.injective (h.trans (Equiv.swap_apply_right j (Fin.last n)).symm)), trivial⟩, hi⟩
    · rintro ⟨⟨hmne, -⟩, hmle⟩
      have hσne : σ m ≠ Fin.last n := fun h ↦ hmne (by simpa [σ] using congrArg σ h)
      exact ⟨(σ m).castPred hσne, by simpa [σ] using hmle, by simp [σ]⟩
  have himg₂ : (Finset.univ.filter fun i : Fin n ↦ x (j.succAbove i) ≤ t).image j.succAbove =
      (Finset.univ.erase j).filter fun m : Fin (n + 1) ↦ x m ≤ t := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨Fin.succAbove_ne j i, trivial⟩, hi⟩
    · rintro ⟨⟨hmne, -⟩, hmle⟩
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hmne
      exact ⟨i, hi ▸ hmle, hi⟩
  have hc₁ := Finset.card_image_of_injective
    (Finset.univ.filter fun i : Fin n ↦ x (σ i.castSucc) ≤ t) hf₁
  have hc₂ := Finset.card_image_of_injective
    (Finset.univ.filter fun i : Fin n ↦ x (j.succAbove i) ≤ t)
    (Fin.succAbove_right_injective (p := j))
  have hlhs : (Finset.univ.filter fun i : Fin n ↦
      omitCoord (Fin.last n) (x ∘ Equiv.swap j (Fin.last n)) i ≤ t).card =
      (Finset.univ.filter fun i : Fin n ↦ x (σ i.castSucc) ≤ t).card := by simp [σ]
  have heq : (Finset.univ.filter fun i : Fin n ↦
      omitCoord (Fin.last n) (x ∘ Equiv.swap j (Fin.last n)) i ≤ t).card =
      (Finset.univ.filter fun i : Fin n ↦ omitCoord j x i ≤ t).card := by
    change _ = (Finset.univ.filter fun i : Fin n ↦ x (j.succAbove i) ≤ t).card
    rw [hlhs, ← hc₁, ← hc₂, himg₁, himg₂]
  rw [heq]

/-- Unconditional deterministic counting lower bound: for every tuple `x : Fin (n + 1) → β` and
rank `k : Fin n`, at least `k + 1` coordinates `j` satisfy
`x j ≤ TauCeti.orderStatistic k (omitCoord j x)`. -/
theorem card_filter_le_orderStatistic_omitCoord {n : ℕ} {β : Type*} [LinearOrder β]
    (k : Fin n) (x : Fin (n + 1) → β) :
    (k : ℕ) + 1 ≤
      (Finset.univ.filter fun j : Fin (n + 1) ↦
        x j ≤ TauCeti.orderStatistic k (omitCoord j x)).card := by
  let s : β := TauCeti.orderStatistic k.castSucc x
  have hcard : (k : ℕ) + 1 ≤ (Finset.univ.filter fun j : Fin (n + 1) ↦ x j ≤ s).card := by
    have h := Fintype.card_filter_le_orderStatistic
      (k.castSucc.cast (Fintype.card_fin (n + 1)).symm) x
    rw [Fintype.orderStatistic_fin] at h; simpa using h
  refine hcard.trans (Finset.card_le_card fun j hj ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_contra hlt
  rw [not_le, TauCeti.orderStatistic_lt_iff] at hlt
  have hnot : ¬ (k : ℕ) < (Finset.univ.filter fun m : Fin (n + 1) ↦ x m < s).card :=
    fun hlt' ↦ lt_irrefl s
      ((TauCeti.orderStatistic_lt_iff k.castSucc x s).mpr (by simpa using hlt'))
  have hsub : ((Finset.univ.filter fun i : Fin n ↦ omitCoord j x i < x j).image j.succAbove) ⊆
      Finset.univ.filter fun m : Fin (n + 1) ↦ x m < s := by
    intro m hm; rw [Finset.mem_image] at hm; obtain ⟨i, hi, rfl⟩ := hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.1 hi).2 hj⟩
  have hlecard : (Finset.univ.filter fun i : Fin n ↦ omitCoord j x i < x j).card ≤
      (Finset.univ.filter fun m : Fin (n + 1) ↦ x m < s).card := by
    rw [← Finset.card_image_of_injective _ (Fin.succAbove_right_injective (p := j))]
    exact Finset.card_le_card hsub
  omega

/-- Exact deterministic counting equality under pairwise distinctness: if all entries of `x` are
distinct, exactly `k + 1` coordinates `j` satisfy
`x j ≤ TauCeti.orderStatistic k (omitCoord j x)`. -/
theorem card_filter_le_orderStatistic_omitCoord_eq {n : ℕ} {β : Type*} [LinearOrder β]
    (k : Fin n) {x : Fin (n + 1) → β} (hpw : Pairwise (fun i j ↦ x i ≠ x j)) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦
        x j ≤ TauCeti.orderStatistic k (omitCoord j x)).card = (k : ℕ) + 1 := by
  refine le_antisymm ?_ (card_filter_le_orderStatistic_omitCoord k x)
  let s : β := TauCeti.orderStatistic k.castSucc x
  have hlt_le : (Finset.univ.filter fun m : Fin (n + 1) ↦ x m < s).card ≤ (k : ℕ) := by
    by_contra h
    exact lt_irrefl s ((TauCeti.orderStatistic_lt_iff k.castSucc x s).mpr (by simp; omega))
  have hle_eq : (Finset.univ.filter fun m : Fin (n + 1) ↦ x m ≤ s).card = (k : ℕ) + 1 := by
    refine le_antisymm ?_ ?_
    · have hsub : Finset.univ.filter (fun m : Fin (n + 1) ↦ x m ≤ s) ⊆
          (Finset.univ.filter fun m : Fin (n + 1) ↦ x m < s) ∪
            (Finset.univ.filter fun m : Fin (n + 1) ↦ x m = s) := fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and] at hm ⊢
        exact lt_or_eq_of_le hm
      have hcard_eq : (Finset.univ.filter fun m : Fin (n + 1) ↦ x m = s).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        by_contra hne; exact hpw hne (ha.trans hb.symm)
      have hunion := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
      omega
    · have hge := Fintype.card_filter_le_orderStatistic
        (k.castSucc.cast (Fintype.card_fin (n + 1)).symm) x
      rw [Fintype.orderStatistic_fin] at hge; simpa using hge
  have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦
        x j ≤ TauCeti.orderStatistic k (omitCoord j x)) ⊆
      Finset.univ.filter fun m : Fin (n + 1) ↦ x m ≤ s := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hs; rw [not_le] at hs
    have himg : (Finset.univ.filter fun m : Fin (n + 1) ↦ x m ≤ s) ⊆
        (Finset.univ.filter fun i : Fin n ↦ omitCoord j x i ≤ s).image j.succAbove := by
      intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hne : m ≠ j := fun hmj ↦ absurd (hm.trans_lt hs) (hmj ▸ lt_irrefl _)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, by simpa [omitCoord_apply, hi] using hm⟩, hi⟩
    have hcard_omit :
        (k : ℕ) + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ omitCoord j x i ≤ s).card := by
      calc (k : ℕ) + 1 = (Finset.univ.filter fun m : Fin (n + 1) ↦ x m ≤ s).card := hle_eq.symm
        _ ≤ ((Finset.univ.filter fun i : Fin n ↦ omitCoord j x i ≤ s).image j.succAbove).card :=
            Finset.card_le_card himg
        _ = (Finset.univ.filter fun i : Fin n ↦ omitCoord j x i ≤ s).card :=
            Finset.card_image_of_injective _ (Fin.succAbove_right_injective (p := j))
    exact absurd (hj.trans ((TauCeti.orderStatistic_le_iff k (omitCoord j x) s).mpr (by omega)))
      (not_le_of_gt hs)
  exact (Finset.card_le_card hsub).trans_eq hle_eq

private lemma measurableSet_last_le_orderStatistic {n : ℕ} {β : Type*} [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β] (k : Fin n) :
    MeasurableSet
      {x : Fin (n + 1) → β |
        x (Fin.last n) ≤ TauCeti.orderStatistic k (omitCoord (Fin.last n) x)} := by
  let f : (Fin (n + 1) → β) → β := fun x ↦ x (Fin.last n)
  let g : (Fin (n + 1) → β) → β := fun x ↦ TauCeti.orderStatistic k (omitCoord (Fin.last n) x)
  have hf : Measurable f := measurable_pi_apply (Fin.last n)
  have hg : Measurable g := (TauCeti.measurable_orderStatistic k).comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply ((Fin.last n).succAbove i))
  have heq : {x : Fin (n + 1) → β | f x ≤ g x} = {x | (f x ⊓ g x) = f x} := by
    ext x; simp [inf_eq_left]
  change MeasurableSet {x : Fin (n + 1) → β | f x ≤ g x}
  rw [heq]; exact measurableSet_eq_fun (hf.inf hg) hf

private lemma rank_events_sum_eq_integral {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin (n + 1) → Ω → β}
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ σ : Equiv.Perm (Fin (n + 1)),
      μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω))
    (k : Fin n) :
    ((n : ℝ) + 1) *
        μ.real {ω | X (Fin.last n) ω ≤
          TauCeti.orderStatistic k (fun i : Fin n ↦ X i.castSucc ω)} =
      ∫ ω, (∑ j : Fin (n + 1),
        {ω | X j ω ≤ TauCeti.orderStatistic k (omitCoord j (fun i ↦ X i ω))}.indicator
          (1 : Ω → ℝ) ω) ∂μ ∧
      ∀ j : Fin (n + 1),
        Integrable ({ω | X j ω ≤ TauCeti.orderStatistic k (omitCoord j (fun i ↦ X i ω))}.indicator
          (1 : Ω → ℝ)) μ := by
  let S : Set (Fin (n + 1) → β) :=
    {x | x (Fin.last n) ≤ TauCeti.orderStatistic k (omitCoord (Fin.last n) x)}
  have hS := measurableSet_last_le_orderStatistic (β := β) k
  let E : Fin (n + 1) → Set Ω :=
    fun j ↦ {ω | X j ω ≤ TauCeti.orderStatistic k (omitCoord j (fun i ↦ X i ω))}
  have hE_eq : ∀ j : Fin (n + 1),
      E j = (fun ω i ↦ X (Equiv.swap j (Fin.last n) i) ω) ⁻¹' S := fun j ↦ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, E]
    have hswap : X (Equiv.swap j (Fin.last n) (Fin.last n)) ω = X j ω := by simp
    have hos := orderStatistic_omitCoord_swap k j (fun i ↦ X i ω)
    change X j ω ≤ TauCeti.orderStatistic k (omitCoord j (fun i ↦ X i ω)) ↔
      X (Equiv.swap j (Fin.last n) (Fin.last n)) ω ≤ TauCeti.orderStatistic k
        (omitCoord (Fin.last n) (fun i ↦ X (Equiv.swap j (Fin.last n) i) ω))
    rw [hswap, ← hos]; rfl
  have hE_meas : ∀ j : Fin (n + 1), MeasurableSet (E j) := fun j ↦
    (hE_eq j) ▸ hS.preimage (Measurable.of_eval fun i ↦ hX _)
  have hE_int : ∀ j : Fin (n + 1), Integrable ((E j).indicator (1 : Ω → ℝ)) μ := fun j ↦
    (integrableOn_const (C := (1 : ℝ)) (hs := (measure_lt_top μ (E j)).ne)).integrable_indicator
      (hE_meas j)
  have hE_prob : ∀ j : Fin (n + 1), μ.real (E j) = μ.real (E (Fin.last n)) := fun j ↦ by
    rw [measureReal_def, measureReal_def]; congr 1
    rw [hE_eq j, hE_eq (Fin.last n), ← Measure.map_apply (Measurable.of_eval fun i ↦ hX _) hS,
      ← Measure.map_apply (Measurable.of_eval fun i ↦ hX _) hS,
      hexch (Equiv.swap j (Fin.last n)), Equiv.swap_self]
    simp
  have hlast : E (Fin.last n) =
      {ω | X (Fin.last n) ω ≤ TauCeti.orderStatistic k (fun i : Fin n ↦ X i.castSucc ω)} := by
    ext ω; simp [E, omitCoord_last]
  refine ⟨?_, hE_int⟩
  calc ((n : ℝ) + 1) * μ.real {ω | X (Fin.last n) ω ≤
        TauCeti.orderStatistic k (fun i : Fin n ↦ X i.castSucc ω)}
    _ = ((n : ℝ) + 1) * μ.real (E (Fin.last n)) := by rw [← hlast]
    _ = ∑ j : Fin (n + 1), μ.real (E j) := by
        simp_rw [hE_prob, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
    _ = ∑ j : Fin (n + 1), ∫ ω, (E j).indicator (1 : Ω → ℝ) ω ∂μ :=
        Finset.sum_congr rfl fun j _ ↦ (integral_indicator_one (hE_meas j)).symm
    _ = ∫ ω, (∑ j : Fin (n + 1), (E j).indicator (1 : Ω → ℝ) ω) ∂μ :=
        (integral_finsetSum Finset.univ fun j _ ↦ hE_int j).symm

/-- Exchangeable rank lower bound: for any permutation-invariant family `X : Fin (n + 1) → Ω → β`
on a probability space, the probability that `X (Fin.last n)` does not exceed the `k`-th order
statistic of the first `n` entries is at least `(k + 1) / (n + 1)`. -/
theorem rank_prob_ge_of_exchangeable {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin (n + 1) → Ω → β}
    (hX : ∀ i, Measurable (X i))
    (hexch : ∀ σ : Equiv.Perm (Fin (n + 1)),
      μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω))
    (k : Fin n) :
    ((k : ℕ) + 1 : ℝ) / (n + 1) ≤
      μ.real {ω | X (Fin.last n) ω ≤
        TauCeti.orderStatistic k (fun i : Fin n ↦ X i.castSucc ω)} := by
  obtain ⟨hsum, hint⟩ := rank_events_sum_eq_integral hX hexch k
  let E : Fin (n + 1) → Set Ω :=
    fun j ↦ {ω | X j ω ≤ TauCeti.orderStatistic k (omitCoord j (fun i ↦ X i ω))}
  have hpoint : ∀ ω : Ω,
      ((k : ℕ) + 1 : ℝ) ≤ ∑ j : Fin (n + 1), (E j).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    have hcard : ((k : ℕ) + 1 : ℝ) ≤
        ((Finset.univ.filter fun j : Fin (n + 1) ↦ ω ∈ E j).card : ℝ) := by
      exact_mod_cast card_filter_le_orderStatistic_omitCoord k (fun i ↦ X i ω)
    refine hcard.trans_eq ?_; classical simp [E, Set.indicator_apply, Finset.sum_boole]
  have hconst : ((k : ℕ) + 1 : ℝ) ≤
      ∫ ω, (∑ j : Fin (n + 1), (E j).indicator (1 : Ω → ℝ) ω) ∂μ :=
    (by simp [integral_const] : ∫ _ : Ω, ((k : ℕ) + 1 : ℝ) ∂μ = ((k : ℕ) + 1 : ℝ)) ▸
      integral_mono (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hint j) hpoint
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith

/-- Sequence-level exchangeable rank lower bound phrased directly on
`TauCeti.Probability.ExchangeableAt`. -/
theorem rank_prob_ge_of_exchangeableAt {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → β}
    (hX : ∀ i : Fin (n + 1), Measurable (X i.val))
    (hexch : TauCeti.Probability.ExchangeableAt μ X (n + 1)) (k : Fin n) :
    ((k : ℕ) + 1 : ℝ) / (n + 1) ≤
      μ.real {ω | X n ω ≤ TauCeti.orderStatistic k (fun i : Fin n ↦ X i.val ω)} := by
  let Xfin : Fin (n + 1) → Ω → β := fun i ω ↦ X i.val ω
  have hexchFin : ∀ σ : Equiv.Perm (Fin (n + 1)),
      μ.map (fun ω i ↦ Xfin (σ i) ω) = μ.map (fun ω i ↦ Xfin i ω) := fun σ ↦ by
    simpa [Xfin, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using hexch σ
  simpa [Xfin] using rank_prob_ge_of_exchangeable hX hexchFin k

/-- Sequence-level i.i.d. rank lower bound connecting `iIndepFun` and `IdentDistrib` via
`TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib`. -/
theorem rank_prob_ge_of_iIndepFun_identDistrib {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β]
    {n : ℕ} {μ : Measure Ω} {X : ℕ → Ω → β}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (k : Fin n) :
    ((k : ℕ) + 1 : ℝ) / (n + 1) ≤
      μ.real {ω | X n ω ≤ TauCeti.orderStatistic k (fun i : Fin n ↦ X i.val ω)} :=
  @rank_prob_ge_of_exchangeableAt Ω β _ _ _ _ _ _ n μ hindep.isProbabilityMeasure X
    (fun i ↦ hX i.val)
    ((TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib hindep hident).exchangeableAt
      (n + 1))
    k

/-- Every finite `IsIIDSample` family is exchangeable under permutations of `Fin (n + 1)`. -/
theorem isIIDSample_exchangeable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {n : ℕ} {X : Fin (n + 1) → Ω → β} {ν : Measure β} {μ : Measure Ω}
    (h : ProbabilityTheory.IsIIDSample X ν μ) (σ : Equiv.Perm (Fin (n + 1))) :
    μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω) := by
  have hperm := h.comp_injective σ.injective
  rw [hperm.iIndepFun.map_fun_eq_pi_map (fun i ↦ (hperm.measurable i).aemeasurable),
    h.iIndepFun.map_fun_eq_pi_map (fun i ↦ (h.measurable i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i ↦ (hperm.map_eq i).trans (h.map_eq i).symm)

/-- Under an i.i.d. sample with an atomless marginal law (`NullSingletonClass ν`), all `n + 1`
coordinates are almost surely pairwise distinct. -/
theorem ae_pairwise_ne_of_isIIDSample {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableEq β] {n : ℕ} {X : Fin (n + 1) → Ω → β} {ν : Measure β} {μ : Measure Ω}
    (h : ProbabilityTheory.IsIIDSample X ν μ) [NullSingletonClass ν] :
    ∀ᵐ ω ∂μ, Pairwise (fun i j ↦ X i ω ≠ X j ω) := by
  have hμ : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have hν : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  let Φ : Ω → (Fin (n + 1) → β) := fun ω i ↦ X i ω
  have hmap : μ.map Φ = Measure.infinitePi (fun _ : Fin (n + 1) ↦ ν) := by
    rw [h.iIndepFun.map_fun_eq_pi_map (fun i ↦ (h.measurable i).aemeasurable),
      congrArg Measure.pi (funext h.map_eq),
      (Measure.infinitePi_eq_pi (fun _ : Fin (n + 1) ↦ ν)).symm]
  have hpair : ∀ i j : Fin (n + 1), i ≠ j → ∀ᵐ ω ∂μ, X i ω ≠ X j ω := fun i j hij ↦ by
    have hae := TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : Fin (n + 1) ↦ ν) hij
    rw [ae_iff] at hae ⊢
    have hdiag : MeasurableSet {x : Fin (n + 1) → β | ¬ x i ≠ x j} := by
      simpa only [not_not] using
        measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    rw [show {ω | ¬ X i ω ≠ X j ω} = Φ ⁻¹' {x : Fin (n + 1) → β | ¬ x i ≠ x j} from rfl,
      ← Measure.map_apply (Measurable.of_eval h.measurable) hdiag, hmap]
    exact hae
  have hall : ∀ᵐ ω ∂μ, ∀ i j : Fin (n + 1), i ≠ j → X i ω ≠ X j ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      by_cases hij : i = j
      · exact ae_of_all μ fun _ hne ↦ absurd hij hne
      · filter_upwards [hpair i j hij] with ω hω _ using hω
  exact hall.mono fun ω hω i j hij ↦ hω i j hij

/-- Exact rank coverage equality for an i.i.d. sample with an atomless marginal law. -/
theorem rank_prob_eq_of_isIIDSample {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β]
    {n : ℕ} {X : Fin (n + 1) → Ω → β} {ν : Measure β} {μ : Measure Ω}
    (h : ProbabilityTheory.IsIIDSample X ν μ) [NullSingletonClass ν] (k : Fin n) :
    μ.real {ω | X (Fin.last n) ω ≤
        TauCeti.orderStatistic k (fun i : Fin n ↦ X i.castSucc ω)} =
      ((k : ℕ) + 1 : ℝ) / (n + 1) := by
  have hμ : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  obtain ⟨hsum, _⟩ := rank_events_sum_eq_integral h.measurable (isIIDSample_exchangeable h) k
  let E : Fin (n + 1) → Set Ω :=
    fun j ↦ {ω | X j ω ≤ TauCeti.orderStatistic k (omitCoord j (fun i ↦ X i ω))}
  have hae : (fun ω ↦ ∑ j : Fin (n + 1), (E j).indicator (1 : Ω → ℝ) ω) =ᵐ[μ]
      fun _ ↦ ((k : ℕ) + 1 : ℝ) := by
    filter_upwards [ae_pairwise_ne_of_isIIDSample h] with ω hpw
    have hcard : ((Finset.univ.filter fun j : Fin (n + 1) ↦ ω ∈ E j).card : ℝ) =
        ((k : ℕ) + 1 : ℝ) :=
      by exact_mod_cast card_filter_le_orderStatistic_omitCoord_eq k hpw
    rw [← hcard]; classical simp [E, Set.indicator_apply, Finset.sum_boole]
  have hint :
      ∫ ω, (∑ j : Fin (n + 1), (E j).indicator (1 : Ω → ℝ) ω) ∂μ = ((k : ℕ) + 1 : ℝ) := by
    rw [integral_congr_ae hae, integral_const]; simp
  rw [eq_div_iff (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']
  linarith

private lemma rank_prob_repaired_formula {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    (((⟨n - q, by omega⟩ : Fin n) : ℕ) + 1 : ℝ) / (n + 1) = 1 - (q : ℝ) / (n + 1) := by
  have hnat : n - q + 1 + q = n + 1 := by omega
  have hreal : ((n - q + 1 : ℕ) : ℝ) + q = n + 1 := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change ((n - q : ℕ) + 1 : ℝ) / (n + 1) = 1 - (q : ℝ) / (n + 1)
  rw [show ((n - q : ℕ) : ℝ) + 1 = ((n - q + 1 : ℕ) : ℝ) by push_cast; rfl]
  field_simp; linarith

/-- Unconditional repaired rank coverage guarantee: taking the `(n + 1 - ⌈n * α⌉₊)`-th smallest
order statistic gives coverage at least `1 - ⌈n * α⌉₊ / (n + 1)` without assuming continuity. -/
theorem lemma_rvorder_repaired_ge {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β]
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {X : Fin (n + 1) → Ω → β} {ν : Measure β} {μ : Measure Ω}
    (h : ProbabilityTheory.IsIIDSample X ν μ) :
    let q := ⌈(n : ℝ) * α⌉₊
    1 - (q : ℝ) / (n + 1) ≤
      μ.real {ω | X (Fin.last n) ω ≤
        TauCeti.orderStatistic
          ⟨n - q, Nat.sub_lt hn (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα₀))⟩
          (fun i : Fin n ↦ X i.castSucc ω)} := by
  intro q
  have hμ : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have hq1 : 1 ≤ q := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα₀)
  have hqn : q ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hα₁.le)
  simpa only [rank_prob_repaired_formula hq1 hqn] using
    rank_prob_ge_of_exchangeable h.measurable (isIIDSample_exchangeable h)
      ⟨n - q, Nat.sub_lt hn hq1⟩

/-- Repaired rank lemma under an atomless marginal law (`NullSingletonClass ν`): taking the
`(n + 1 - ⌈n * α⌉₊)`-th smallest order statistic gives exact probability
`1 - ⌈n * α⌉₊ / (n + 1)`. -/
theorem lemma_rvorder_repaired {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]
    [MeasurableSpace β] [MeasurableInf₂ β] [MeasurableSup₂ β] [MeasurableEq β]
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {X : Fin (n + 1) → Ω → β} {ν : Measure β} {μ : Measure Ω}
    (h : ProbabilityTheory.IsIIDSample X ν μ) [NullSingletonClass ν] :
    let q := ⌈(n : ℝ) * α⌉₊
    μ.real {ω | X (Fin.last n) ω ≤
      TauCeti.orderStatistic
        ⟨n - q, Nat.sub_lt hn (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα₀))⟩
        (fun i : Fin n ↦ X i.castSucc ω)} =
      1 - (q : ℝ) / (n + 1) := by
  intro q
  have hq1 : 1 ≤ q := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα₀)
  have hqn : q ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hα₁.le)
  rw [rank_prob_eq_of_isIIDSample h ⟨n - q, Nat.sub_lt hn hq1⟩,
    rank_prob_repaired_formula hq1 hqn]

private lemma nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

private lemma isIIDSample_uniform3 :
    ProbabilityTheory.IsIIDSample (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i)
      (TauCeti.Probability.uniformMeasure 0 1)
      (Measure.pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
  rw [(Measure.infinitePi_eq_pi (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1)).symm]
  exact ProbabilityTheory.isIIDSample_eval_infinitePi (TauCeti.Probability.uniformMeasure 0 1)

private lemma nullSingletonClass_map_ofReal_uniformMeasure :
    NullSingletonClass (Measure.map ENNReal.ofReal (TauCeti.Probability.uniformMeasure 0 1)) := by
  have hnull := nullSingletonClass_uniformMeasure 0 1
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton y)]
  rcases eq_or_ne y 0 with rfl | hy0
  · have hinter : (ENNReal.ofReal ⁻¹' {(0 : ℝ≥0∞)}) ∩ Set.Ioc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        ENNReal.ofReal_eq_zero, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx0 hxpos; linarith
    rw [TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero]
  · rcases eq_or_ne y ⊤ with rfl | hyTop
    · have hpre : ENNReal.ofReal ⁻¹' {(⊤ : ℝ≥0∞)} = ∅ := by ext x; simp
      rw [hpre, measure_empty]
    · have hpre : ENNReal.ofReal ⁻¹' {y} = {y.toReal} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.ofReal_toReal hyTop]⟩
        have hx : 0 < x := by
          by_contra hxle; rw [not_lt, ← ENNReal.ofReal_eq_zero] at hxle
          exact hy0 (h.symm.trans hxle)
        rw [← h, ENNReal.toReal_ofReal hx.le]
      rw [hpre, hnull.measure_singleton]

private lemma ceil_two_mul_quarter : ⌈(2 : ℝ) * (1 / 4)⌉₊ = 1 :=
  (Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0)).mpr ⟨by norm_num, by norm_num⟩

/-- Counterexample to the un-repaired quantile index on `ℝ`: with `n = 2`, `α = 1 / 4`, and i.i.d.
`Uniform(0, 1)` draws, the `⌈2 * (1/4)⌉₊ = 1`-st smallest order statistic (`k = 0`) gives
coverage `1 / 3 ≠ 2 / 3 = 1 - ⌈2 * (1/4)⌉₊ / (2 + 1)`. -/
theorem counterexample_lemma_rvorder :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ν : Measure ℝ) (X : Fin 3 → Ω → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
        ProbabilityTheory.IsIIDSample X ν μ ∧
        (⌈(2 : ℝ) * (1 / 4)⌉₊ = 1) ∧
        μ.real {ω | X (Fin.last 2) ω ≤
          TauCeti.orderStatistic ⟨0, by decide⟩ (fun i : Fin 2 ↦ X i.castSucc ω)} = 1 / 3 ∧
        1 - (⌈(2 : ℝ) * (1 / 4)⌉₊ : ℝ) / (2 + 1) = 2 / 3 ∧
        (1 / 3 : ℝ) ≠ 2 / 3 := by
  let ν := TauCeti.Probability.uniformMeasure 0 1
  let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
  have hiid := isIIDSample_uniform3
  have hnull := nullSingletonClass_uniformMeasure 0 1
  have hcov : μ.real {ω : Fin 3 → ℝ | ω (Fin.last 2) ≤
      TauCeti.orderStatistic ⟨0, by decide⟩ (fun i : Fin 2 ↦ ω i.castSucc)} = 1 / 3 :=
    (@rank_prob_eq_of_isIIDSample _ _ _ _ _ _ _ _ _ _ _ _ hiid hnull ⟨0, by decide⟩).trans
      (by norm_num)
  exact ⟨Fin 3 → ℝ, inferInstance, μ, ν, fun i ω ↦ ω i, hiid.isProbabilityMeasure_left,
    hiid.isProbabilityMeasure_right, hnull, hiid, ceil_two_mul_quarter, hcov,
    by rw [ceil_two_mul_quarter]; norm_num, by norm_num⟩

/-- Counterexample to the un-repaired quantile index in `[0, ∞]` (`ℝ≥0∞`): with `n = 2`,
`α = 1 / 4`, and i.i.d. `Uniform(0, 1)` draws pushed into `ℝ≥0∞`, the `⌈2 * (1/4)⌉₊ = 1`-st
smallest order statistic gives probability `1 / 3 ≠ 2 / 3`. -/
theorem counterexample_lemma_rvorder_ennreal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ν : Measure ℝ≥0∞)
      (X : Fin 3 → Ω → ℝ≥0∞),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
        ProbabilityTheory.IsIIDSample X ν μ ∧
        μ.real {ω | X (Fin.last 2) ω ≤
          TauCeti.orderStatistic ⟨0, by decide⟩ (fun i : Fin 2 ↦ X i.castSucc ω)} = 1 / 3 ∧
        1 - (⌈(2 : ℝ) * (1 / 4)⌉₊ : ℝ) / (2 + 1) = 2 / 3 ∧
        (1 / 3 : ℝ) ≠ 2 / 3 := by
  let ν₀ := TauCeti.Probability.uniformMeasure 0 1
  let μ := Measure.pi (fun _ : Fin 3 ↦ ν₀)
  have hiid := isIIDSample_uniform3.comp_measurable ENNReal.measurable_ofReal
  have hnull := nullSingletonClass_map_ofReal_uniformMeasure
  have hcov : μ.real {ω : Fin 3 → ℝ | ENNReal.ofReal (ω (Fin.last 2)) ≤
      TauCeti.orderStatistic ⟨0, by decide⟩ (fun i : Fin 2 ↦ ENNReal.ofReal (ω i.castSucc))} =
      1 / 3 :=
    (@rank_prob_eq_of_isIIDSample _ _ _ _ _ _ _ _ _ _ _ _ hiid hnull ⟨0, by decide⟩).trans
      (by norm_num)
  exact ⟨Fin 3 → ℝ, inferInstance, μ, Measure.map ENNReal.ofReal ν₀,
    fun i ω ↦ ENNReal.ofReal (ω i), hiid.isProbabilityMeasure_left, hiid.isProbabilityMeasure_right,
    hnull, hiid, hcov, by rw [ceil_two_mul_quarter]; norm_num, by norm_num⟩

end RankLemma

/-! ### Conformal Scores and Coverage Guarantees -/

section ConformalTheorem

/-- Nonconformity score `\Phi` taking values in `[0, \infty]` (`ℝ≥0∞`) for an extended-real
scaling `\phi_{l, u} : ℝ → ℝ → ℝ → ℝ≥0∞`, assigning `⊤` when `\phi_{l, u}(z) = 0`. -/
def conformalScore (l u : ℝ) (φ : ℝ → ℝ → ℝ → ℝ≥0∞) (h z : ℝ) : ℝ≥0∞ :=
  if φ l u z = 0 then ⊤ else φ l u h / φ l u z

/-- Unfolding lemma for `conformalScore`. -/
lemma conformalScore_def (l u : ℝ) (φ : ℝ → ℝ → ℝ → ℝ≥0∞) (h z : ℝ) :
    conformalScore l u φ h z =
      if φ l u z = 0 then ⊤ else φ l u h / φ l u z := rfl

/-- When `\phi_{l, u}(z) = 0`, `conformalScore` equals `⊤`. -/
@[simp]
lemma conformalScore_eq_top_of_zero {l u : ℝ} {φ : ℝ → ℝ → ℝ → ℝ≥0∞} {h z : ℝ}
    (hz : φ l u z = 0) :
    conformalScore l u φ h z = ⊤ :=
  ite_eq_left_iff.mpr fun hne ↦ absurd hz hne

/-- When `\phi_{l, u}(z) ≠ 0`, `conformalScore` equals the `ℝ≥0∞` quotient. -/
@[simp]
lemma conformalScore_of_ne_zero {l u : ℝ} {φ : ℝ → ℝ → ℝ → ℝ≥0∞} {h z : ℝ}
    (hz : φ l u z ≠ 0) :
    conformalScore l u φ h z = φ l u h / φ l u z :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq hz

/-- Measurability of the composite conformal score map on `Θ`. -/
lemma measurable_conformalScore {Θ : Type*} [MeasurableSpace Θ] {l u h z : Θ → ℝ}
    {φ : ℝ → ℝ → ℝ → ℝ≥0∞} (hl : Measurable l) (hu : Measurable u) (hh : Measurable h)
    (hz : Measurable z) (hφ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2)) :
    Measurable (fun θ ↦ conformalScore (l θ) (u θ) φ (h θ) (z θ)) := by
  have hφh : Measurable (fun θ ↦ φ (l θ) (u θ) (h θ)) :=
    hφ.comp ((hl.prodMk hu).prodMk hh)
  have hφz : Measurable (fun θ ↦ φ (l θ) (u θ) (z θ)) :=
    hφ.comp ((hl.prodMk hu).prodMk hz)
  have hset : MeasurableSet {θ : Θ | φ (l θ) (u θ) (z θ) = 0} :=
    measurableSet_eq_fun hφz measurable_const
  change Measurable fun θ ↦
    if φ (l θ) (u θ) (z θ) = 0 then ⊤
    else φ (l θ) (u θ) (h θ) / φ (l θ) (u θ) (z θ)
  exact Measurable.ite hset measurable_const (hφh.div hφz)

/-- Repaired conformal threshold `q_\alpha` at the `(M + 1 - ⌈M * α⌉₊)`-th smallest calibration
score. -/
def conformalQuantile {Ω : Type*} (M : ℕ) (α : ℝ) (hM : 0 < M) (hα₀ : 0 < α)
    (Φ : Fin M → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  TauCeti.orderStatistic
    ⟨M - ⌈(M : ℝ) * α⌉₊,
      Nat.sub_lt hM (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hM) hα₀))⟩
    (fun i : Fin M ↦ Φ i ω)

/-- Unfolding lemma for `conformalQuantile`. -/
lemma conformalQuantile_def {Ω : Type*} (M : ℕ) (α : ℝ) (hM : 0 < M) (hα₀ : 0 < α)
    (Φ : Fin M → Ω → ℝ≥0∞) (ω : Ω) :
    conformalQuantile M α hM hα₀ Φ ω =
      TauCeti.orderStatistic
        ⟨M - ⌈(M : ℝ) * α⌉₊,
          Nat.sub_lt hM (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hM) hα₀))⟩
        (fun i : Fin M ↦ Φ i ω) := rfl

/-- Unconditional repaired conformal coverage lower bound: for any measurable scaling `φ` and
i.i.d. draws `θRV`, using `conformalQuantile` guarantees coverage at least
`1 - ⌈M * α⌉₊ / (M + 1)` without requiring atomlessness of the score law. -/
theorem thm_conformal_repaired_ge {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {θRV : Fin (M + 1) → Ω → Θ} {ν : Measure Θ} {μ : Measure Ω}
    (hθ : ProbabilityTheory.IsIIDSample θRV ν μ)
    {l u h z : Θ → ℝ} (hl : Measurable l) (hu : Measurable u) (hh : Measurable h)
    (hz : Measurable z) {φ : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hφ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2)) :
    let Φ : Fin (M + 1) → Ω → ℝ≥0∞ :=
      fun i ω ↦ conformalScore (l (θRV i ω)) (u (θRV i ω)) φ (h (θRV i ω)) (z (θRV i ω))
    1 - (⌈(M : ℝ) * α⌉₊ : ℝ) / (M + 1) ≤
      μ.real {ω | Φ (Fin.last M) ω ≤
        conformalQuantile M α hM hα₀ (fun i : Fin M ↦ Φ i.castSucc) ω} := by
  intro Φ
  have hΦ : ProbabilityTheory.IsIIDSample Φ
      (Measure.map (fun θ ↦ conformalScore (l θ) (u θ) φ (h θ) (z θ)) ν) μ :=
    hθ.comp_measurable (measurable_conformalScore hl hu hh hz hφ)
  simpa only [conformalQuantile_def] using lemma_rvorder_repaired_ge hM hα₀ hα₁ hΦ

/-- Repaired conformal prediction coverage equality under an atomless conformal score law. -/
theorem thm_conformal_repaired {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {θRV : Fin (M + 1) → Ω → Θ} {ν : Measure Θ} {μ : Measure Ω}
    (hθ : ProbabilityTheory.IsIIDSample θRV ν μ)
    {l u h z : Θ → ℝ} (hl : Measurable l) (hu : Measurable u) (hh : Measurable h)
    (hz : Measurable z) {φ : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hφ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2))
    [hnull : NullSingletonClass
      (Measure.map (fun θ ↦ conformalScore (l θ) (u θ) φ (h θ) (z θ)) ν)] :
    let Φ : Fin (M + 1) → Ω → ℝ≥0∞ :=
      fun i ω ↦ conformalScore (l (θRV i ω)) (u (θRV i ω)) φ (h (θRV i ω)) (z (θRV i ω))
    μ.real {ω | Φ (Fin.last M) ω ≤
        conformalQuantile M α hM hα₀ (fun i : Fin M ↦ Φ i.castSucc) ω} =
      1 - (⌈(M : ℝ) * α⌉₊ : ℝ) / (M + 1) := by
  intro Φ
  have hΦ : ProbabilityTheory.IsIIDSample Φ
      (Measure.map (fun θ ↦ conformalScore (l θ) (u θ) φ (h θ) (z θ)) ν) μ :=
    hθ.comp_measurable (measurable_conformalScore hl hu hh hz hφ)
  simpa only [conformalQuantile_def] using lemma_rvorder_repaired hM hα₀ hα₁ hΦ

end ConformalTheorem

/-! ### Bridge to `PaperLib.Statistics.Resampling.ConformalPrediction` -/

section SplitConformalBridge

private lemma floor_mul_add_one_le_ceil {M : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊ ≤ ⌈(M : ℝ) * α⌉₊ := by
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  refine Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_nonneg hα₀ hpos.le)).mpr ?_)
  have hceil : (M : ℝ) * α ≤ (⌈(M : ℝ) * α⌉₊ : ℝ) := Nat.le_ceil _
  push_cast; linarith

private lemma le_orderStatistic_toReal_iff {M : ℕ} (k : Fin M) {x : Fin (M + 1) → ℝ≥0∞}
    (hx : ∀ i, x i ≠ ⊤) :
    x (Fin.last M) ≤ TauCeti.orderStatistic k (fun i : Fin M ↦ x i.castSucc) ↔
      (x (Fin.last M)).toReal ≤
        TauCeti.orderStatistic k (fun i : Fin M ↦ (x i.castSucc).toReal) := by
  have h1 : x (Fin.last M) = ENNReal.ofReal (x (Fin.last M)).toReal :=
    (ENNReal.ofReal_toReal (hx (Fin.last M))).symm
  have h2 : TauCeti.orderStatistic k (fun i : Fin M ↦ x i.castSucc) =
      ENNReal.ofReal (TauCeti.orderStatistic k (fun i : Fin M ↦ (x i.castSucc).toReal)) := by
    rw [← TauCeti.orderStatistic_comp_of_monotone ENNReal.ofReal
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)]
    congr 1; ext i; exact (ENNReal.ofReal_toReal (hx i.castSucc)).symm
  conv_lhs => rw [h1, h2]
  rw [TauCeti.orderStatistic_def]
  exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg

/-- Membership in `ProbabilityTheory.splitConformalRegion` is equivalent to the test score not
exceeding the `(M + 1 - ⌊α * (M + 1)⌋₊)`-th smallest calibration score. -/
theorem mem_splitConformalRegion_iff_le_orderStatistic
    {X Y U : Type*} {M : ℕ} (hM : 0 < M) (s : Y → U → ℝ) (f_hat : X → U)
    (D_cal : Fin M → X × Y) (x_new : X) (y : Y)
    {α : ℝ} (hα_low : 1 / ((M + 1 : ℕ) : ℝ) ≤ α) (hα₁ : α < 1) :
    y ∈ ProbabilityTheory.splitConformalRegion s f_hat D_cal x_new α ↔
      s y (f_hat x_new) ≤
        TauCeti.orderStatistic
          ⟨M - ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊, Nat.lt_of_not_ge fun h ↦ by
            have h1 : α * ((M + 1 : ℕ) : ℝ) < 1 := Nat.floor_eq_zero.mp (by omega)
            have h2 : (1 : ℝ) ≤ α * ((M + 1 : ℕ) : ℝ) := (div_le_iff₀ (by positivity)).mp hα_low
            linarith⟩
          (fun i : Fin M ↦ s (D_cal i).2 (f_hat (D_cal i).1)) := by
  classical
  let r : Fin M → ℝ := fun i ↦ s (D_cal i).2 (f_hat (D_cal i).1)
  let rNew : ℝ := s y (f_hat x_new)
  let c : ℕ := (Finset.univ.filter fun i : Fin M ↦ rNew ≤ r i).card
  let m : ℕ := ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hα0 : 0 ≤ α := le_trans (by positivity) hα_low
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using (div_le_iff₀ hpos).mp hα_low)
  have hmM : m ≤ M := Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_nonneg hα0 hpos.le)).mpr
    (by exact_mod_cast (mul_lt_iff_lt_one_left hpos).mpr hα₁))
  have hpart : (Finset.univ.filter fun i : Fin M ↦ r i < rNew).card + c = M := by
    simpa [r, rNew, c, not_lt] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin M ↦ r i < rNew)
  rw [ProbabilityTheory.mem_splitConformalRegion_iff, ProbabilityTheory.splitConformalPValue_def]
  have hlhs : α < ((1 : ℝ) + (c : ℝ)) / ((M + 1 : ℕ) : ℝ) ↔ m < 1 + c := by
    rw [lt_div_iff₀ hpos, show (1 : ℝ) + (c : ℝ) = ((1 + c : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_lt (mul_nonneg hα0 hpos.le)]
  have hrhs : rNew ≤ TauCeti.orderStatistic ⟨M - m, Nat.sub_lt hM hm1⟩ r ↔
      ¬ ((M - m : ℕ) < (Finset.univ.filter fun i : Fin M ↦ r i < rNew).card) := by
    rw [← not_lt, TauCeti.orderStatistic_lt_iff]
  change α < ((1 : ℝ) + (c : ℝ)) / ((M + 1 : ℕ) : ℝ) ↔
    rNew ≤ TauCeti.orderStatistic ⟨M - m, Nat.sub_lt hM hm1⟩ r
  rw [hlhs, hrhs]; omega

/-- Exact equivalence between `ProbabilityTheory.splitConformalPValue` exceeding `α` and
`conformalScore` not exceeding `conformalQuantile` when scores are finite and
`(M : ℝ) * α ≤ ⌊α * (M + 1)⌋₊`. -/
theorem splitConformalPValue_gt_alpha_iff_le_conformalQuantile
    {Ω Θ : Type*} {M : ℕ} (hM : 0 < M) {α : ℝ}
    (hα_low : 1 / ((M + 1 : ℕ) : ℝ) ≤ α) (hα₁ : α < 1)
    (hgrid : (M : ℝ) * α ≤ ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊)
    (θRV : Fin (M + 1) → Ω → Θ) (l u h z : Θ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ≥0∞) (ω : Ω)
    (hfin : ∀ i : Fin (M + 1),
      conformalScore (l (θRV i ω)) (u (θRV i ω)) φ (h (θRV i ω)) (z (θRV i ω)) ≠ ⊤) :
    let Φ : Fin (M + 1) → Ω → ℝ≥0∞ :=
      fun i ω' ↦ conformalScore (l (θRV i ω')) (u (θRV i ω')) φ (h (θRV i ω')) (z (θRV i ω'))
    let scoreReal : Θ → ℝ := fun θ ↦ (conformalScore (l θ) (u θ) φ (h θ) (z θ)).toReal
    α < ProbabilityTheory.splitConformalPValue (fun (_ : Unit) (v : ℝ) ↦ v) scoreReal
        (fun i : Fin M ↦ (θRV i.castSucc ω, ())) (θRV (Fin.last M) ω) () ↔
      Φ (Fin.last M) ω ≤
        conformalQuantile M α hM (lt_of_lt_of_le (by positivity) hα_low)
          (fun i : Fin M ↦ Φ i.castSucc) ω := by
  intro Φ scoreReal
  have hα₀ : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have heq : ⌊α * ((M : ℝ) + 1)⌋₊ = ⌈(M : ℝ) * α⌉₊ := by
    exact_mod_cast le_antisymm (floor_mul_add_one_le_ceil hα₀.le hα₁) (Nat.ceil_le.mpr hgrid)
  rw [← ProbabilityTheory.mem_splitConformalRegion_iff,
    mem_splitConformalRegion_iff_le_orderStatistic hM _ _ _ _ _ hα_low hα₁,
    conformalQuantile_def, le_orderStatistic_toReal_iff _ hfin]
  exact iff_of_eq (congrArg (fun k ↦ scoreReal (θRV (Fin.last M) ω) ≤
    TauCeti.orderStatistic k (fun i : Fin M ↦ scoreReal (θRV i.castSucc ω)))
    (Fin.ext (by simp [heq])))

/-- Split conformal coverage lower bound derived directly from `rank_prob_ge_of_exchangeable`. -/
theorem splitConformal_rank_prob_ge {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα_low : 1 / ((M + 1 : ℕ) : ℝ) ≤ α) (hα₁ : α < 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θRV : Fin (M + 1) → Ω → Θ}
    (hθ : ∀ i, Measurable (θRV i))
    (hexch : ∀ σ : Equiv.Perm (Fin (M + 1)),
      μ.map (fun ω i ↦ θRV (σ i) ω) = μ.map (fun ω i ↦ θRV i ω))
    {score : Θ → ℝ} (hscore : Measurable score) :
    1 - (⌊α * ((M + 1 : ℕ) : ℝ)⌋₊ : ℝ) / (M + 1) ≤
      μ.real {ω | () ∈ ProbabilityTheory.splitConformalRegion
        (fun (_ : Unit) (v : ℝ) ↦ v) score
        (fun i : Fin M ↦ (θRV i.castSucc ω, ())) (θRV (Fin.last M) ω) α} := by
  have hα₀ : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hm1 : 1 ≤ ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊ :=
    Nat.le_floor (by simpa using (div_le_iff₀ hpos).mp hα_low)
  have hmM : ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊ ≤ M := Nat.lt_succ_iff.mp
    ((Nat.floor_lt (mul_nonneg hα₀.le hpos.le)).mpr
      (by exact_mod_cast (mul_lt_iff_lt_one_left hpos).mpr hα₁))
  let k : Fin M := ⟨M - ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊, Nat.sub_lt hM hm1⟩
  have hexchS : ∀ σ : Equiv.Perm (Fin (M + 1)),
      μ.map (fun ω i ↦ score (θRV (σ i) ω)) = μ.map (fun ω i ↦ score (θRV i ω)) := fun σ ↦ by
    have h1 : μ.map (fun ω i ↦ score (θRV (σ i) ω)) =
        Measure.map (fun x : Fin (M + 1) → Θ ↦ score ∘ x) (μ.map (fun ω i ↦ θRV (σ i) ω)) :=
      (Measure.map_map (Measurable.of_eval fun i ↦ hscore.comp (measurable_pi_apply i))
        (Measurable.of_eval fun i ↦ hθ (σ i))).symm
    have h2 : μ.map (fun ω i ↦ score (θRV i ω)) =
        Measure.map (fun x : Fin (M + 1) → Θ ↦ score ∘ x) (μ.map (fun ω i ↦ θRV i ω)) :=
      (Measure.map_map (Measurable.of_eval fun i ↦ hscore.comp (measurable_pi_apply i))
        (Measurable.of_eval hθ)).symm
    rw [h1, h2, hexch σ]
  have hrank := rank_prob_ge_of_exchangeable (fun i ↦ hscore.comp (hθ i)) hexchS k
  rw [rank_prob_repaired_formula hm1 hmM] at hrank
  have hev : {ω | score (θRV (Fin.last M) ω) ≤
        TauCeti.orderStatistic k (fun i : Fin M ↦ score (θRV i.castSucc ω))} =
      {ω | () ∈ ProbabilityTheory.splitConformalRegion (fun (_ : Unit) (v : ℝ) ↦ v) score
        (fun i : Fin M ↦ (θRV i.castSucc ω, ())) (θRV (Fin.last M) ω) α} := by
    ext ω
    exact (mem_splitConformalRegion_iff_le_orderStatistic hM (fun (_ : Unit) (v : ℝ) ↦ v) score
      (fun i : Fin M ↦ (θRV i.castSucc ω, ())) (θRV (Fin.last M) ω) () hα_low hα₁).symm
  rwa [← hev]

/-- Bridging `thm_conformal_repaired_ge` to `ProbabilityTheory.splitConformalPValue` for finite
extended-real conformal scores. -/
theorem thm_conformal_repaired_ge_splitConformal
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα_low : 1 / ((M + 1 : ℕ) : ℝ) ≤ α) (hα₁ : α < 1)
    {θRV : Fin (M + 1) → Ω → Θ} {ν : Measure Θ} {μ : Measure Ω}
    (hθ : ProbabilityTheory.IsIIDSample θRV ν μ)
    {l u h z : Θ → ℝ} (hl : Measurable l) (hu : Measurable u) (hh : Measurable h)
    (hz : Measurable z) {φ : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hφ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2))
    (hfin : ∀ θ, conformalScore (l θ) (u θ) φ (h θ) (z θ) ≠ ⊤) :
    let scoreReal : Θ → ℝ := fun θ ↦ (conformalScore (l θ) (u θ) φ (h θ) (z θ)).toReal
    1 - (⌈(M : ℝ) * α⌉₊ : ℝ) / (M + 1) ≤
      μ.real {ω | α < ProbabilityTheory.splitConformalPValue
        (fun (_ : Unit) (v : ℝ) ↦ v) scoreReal
        (fun i : Fin M ↦ (θRV i.castSucc ω, ())) (θRV (Fin.last M) ω) ()} := by
  intro scoreReal
  have hμ : IsProbabilityMeasure μ := hθ.isProbabilityMeasure_left
  have hα₀ : 0 < α := lt_of_lt_of_le (by positivity) hα_low
  have hle : ⌊α * ((M + 1 : ℕ) : ℝ)⌋₊ ≤ ⌈(M : ℝ) * α⌉₊ :=
    floor_mul_add_one_le_ceil hα₀.le hα₁
  have hcov := thm_conformal_repaired_ge hM hα₀ hα₁ hθ hl hu hh hz hφ
  refine hcov.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← ProbabilityTheory.mem_splitConformalRegion_iff,
    mem_splitConformalRegion_iff_le_orderStatistic hM _ _ _ _ _ hα_low hα₁,
    ← le_orderStatistic_toReal_iff _ (fun i ↦ hfin (θRV i ω)),
    TauCeti.orderStatistic_def]
  rw [conformalQuantile_def, TauCeti.orderStatistic_def] at hω
  exact hω.trans (Tuple.monotone_sort (fun i : Fin M ↦
    conformalScore (l (θRV i.castSucc ω)) (u (θRV i.castSucc ω)) φ
      (h (θRV i.castSucc ω)) (z (θRV i.castSucc ω)))
    (Fin.mk_le_mk.mpr (Nat.sub_le_sub_left hle M)))

end SplitConformalBridge

/-! ### Explicit `artanh` Scaling and Repaired Bound Extraction -/

section ArtanhScaling

/-- Scaling bijection `\phi_{l, u}(x) = \mathrm{artanh}((x - l) / (u - l))` mapping `[l, u)` onto
`[0, \infty)`. -/
def artanhScale (l u x : ℝ) : ℝ :=
  Real.artanh ((x - l) / (u - l))

/-- Unfolding lemma for `artanhScale`. -/
lemma artanhScale_def (l u x : ℝ) : artanhScale l u x = Real.artanh ((x - l) / (u - l)) := rfl

/-- Inverse scaling `\phi_{l, u}^{-1}(y) = l + (u - l) \tanh(y)` mapping `[0, \infty)` onto
`[l, u)`. -/
def artanhScaleInv (l u y : ℝ) : ℝ :=
  l + (u - l) * Real.tanh y

/-- Unfolding lemma for `artanhScaleInv`. -/
lemma artanhScaleInv_def (l u y : ℝ) : artanhScaleInv l u y = l + (u - l) * Real.tanh y := rfl

/-- `artanhScale` vanishes at the lower endpoint `l`. -/
@[simp]
lemma artanhScale_left (l u : ℝ) : artanhScale l u l = 0 := by
  simp [artanhScale_def]

/-- `artanhScale l u x` is nonnegative whenever `l ≤ x` and `l < u`. -/
lemma artanhScale_nonneg {l u x : ℝ} (hl : l ≤ x) (hu : l < u) : 0 ≤ artanhScale l u x :=
  Real.artanh_nonneg (div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hu).le)

/-- `artanhScale l u x` is strictly positive whenever `l < x < u`. -/
lemma artanhScale_pos {l u x : ℝ} (hl : l < x) (hx : x < u) : 0 < artanhScale l u x := by
  have hlu : 0 < u - l := sub_pos.mpr (hl.trans hx)
  exact Real.artanh_pos ⟨div_pos (sub_pos.mpr hl) hlu, (div_lt_one hlu).mpr (by linarith)⟩

private lemma div_sub_mem_Ioo_of_mem_Ico {l u x : ℝ} (hlu : l < u) (hx : x ∈ Set.Ico l u) :
    (x - l) / (u - l) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hpos : 0 < u - l := sub_pos.mpr hlu
  exact ⟨by linarith [div_nonneg (sub_nonneg.mpr hx.1) hpos.le],
    (div_lt_one hpos).mpr (by linarith [hx.2])⟩

/-- `artanhScale l u` is strictly increasing on `[l, u)` whenever `l < u`. -/
theorem artanhScale_strictMonoOn {l u : ℝ} (hlu : l < u) :
    StrictMonoOn (artanhScale l u) (Set.Ico l u) := fun _ hx _ hy hxy ↦
  Real.strictMonoOn_artanh (div_sub_mem_Ioo_of_mem_Ico hlu hx)
    (div_sub_mem_Ioo_of_mem_Ico hlu hy) (div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hlu))

/-- `artanhScaleInv l u` is strictly increasing on all of `ℝ` whenever `l < u`. -/
theorem artanhScaleInv_strictMono {l u : ℝ} (hlu : l < u) : StrictMono (artanhScaleInv l u) := by
  intro a b hab
  rw [artanhScaleInv_def, artanhScaleInv_def]
  linarith [mul_lt_mul_of_pos_left (Real.tanh_strictMono hab) (sub_pos.mpr hlu)]

/-- `artanhScaleInv l u` maps `[0, \infty)` into `[l, u)` when `l < u`. -/
lemma artanhScaleInv_mem_Ico {l u y : ℝ} (hlu : l < u) (hy : 0 ≤ y) :
    artanhScaleInv l u y ∈ Set.Ico l u := by
  have hpos : 0 < u - l := sub_pos.mpr hlu
  rw [artanhScaleInv_def]
  exact ⟨by linarith [mul_nonneg hpos.le (Real.tanh_nonneg hy)],
    by linarith [mul_lt_mul_of_pos_left (Real.tanh_lt_one y) hpos]⟩

/-- `artanhScaleInv l u` is a left inverse to `artanhScale l u` on `[l, u)`. -/
theorem artanhScaleInv_artanhScale {l u x : ℝ} (hlu : l < u) (hx : x ∈ Set.Ico l u) :
    artanhScaleInv l u (artanhScale l u x) = x := by
  have hpos : 0 < u - l := sub_pos.mpr hlu
  rw [artanhScaleInv_def, artanhScale_def, Real.tanh_artanh (div_sub_mem_Ioo_of_mem_Ico hlu hx)]
  field_simp; ring

/-- `artanhScale l u` is a left inverse to `artanhScaleInv l u` on all of `ℝ`. -/
@[simp]
theorem artanhScale_artanhScaleInv {l u y : ℝ} (hlu : l < u) :
    artanhScale l u (artanhScaleInv l u y) = y := by
  have hpos : 0 < u - l := sub_pos.mpr hlu
  rw [artanhScale_def, artanhScaleInv_def]
  have hsimp : (l + (u - l) * Real.tanh y - l) / (u - l) = Real.tanh y := by field_simp; ring
  rw [hsimp, Real.artanh_tanh]

/-- `artanhScale l u` restricts to a bijection between `[l, u)` and `[0, \infty)`. -/
theorem artanhScale_bijOn {l u : ℝ} (hlu : l < u) :
    Set.BijOn (artanhScale l u) (Set.Ico l u) (Set.Ici 0) :=
  ⟨fun _ hx ↦ artanhScale_nonneg hx.1 hlu, (artanhScale_strictMonoOn hlu).injOn,
    fun y hy ↦ ⟨artanhScaleInv l u y, artanhScaleInv_mem_Ico hlu hy,
      artanhScale_artanhScaleInv hlu⟩⟩

private lemma measurable_artanh : Measurable Real.artanh := by
  have heq : Real.artanh = (Set.Ioo (-1 : ℝ) 1).piecewise Real.artanh 0 := by
    ext x; by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp [hx]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, Pi.zero_apply, Real.artanh_eq_zero_iff,
        Set.mem_Ioo, not_and, not_lt] at hx ⊢
      rcases le_or_gt x (-1) with h1 | h1 <;> [exact Or.inl h1; exact Or.inr (Or.inr (hx h1))]
  rw [heq]; exact Real.continuousOn_artanh.measurable_piecewise continuousOn_const measurableSet_Ioo

/-- Joint measurability of `artanhScale` in `(l, u, x)`. -/
lemma measurable_artanhScale : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ artanhScale q.1.1 q.1.2 q.2) := by
  simp only [artanhScale_def]
  exact measurable_artanh.comp
    ((measurable_snd.sub measurable_fst.fst).div (measurable_fst.snd.sub measurable_fst.fst))

/-- Extended-real `\mathrm{artanh}` scaling mapping `(-∞, l]` to `0`, `(l, u)` to
`ENNReal.ofReal (artanhScale l u x)`, and `[u, ∞)` (when `l < u`) to `⊤`, avoiding the
`Real.artanh 1 = 0` collapse at `x = u`. -/
def artanhScaleENN (l u x : ℝ) : ℝ≥0∞ :=
  if x ≤ l then 0 else if x < u then ENNReal.ofReal (artanhScale l u x) else ⊤

/-- Unfolding lemma for `artanhScaleENN`. -/
lemma artanhScaleENN_def (l u x : ℝ) :
    artanhScaleENN l u x =
      if x ≤ l then 0 else if x < u then ENNReal.ofReal (artanhScale l u x) else ⊤ := rfl

/-- `artanhScaleENN` vanishes for `x ≤ l`. -/
@[simp]
lemma artanhScaleENN_of_le (l u : ℝ) {x : ℝ} (hx : x ≤ l) : artanhScaleENN l u x = 0 :=
  by simp [artanhScaleENN_def, hx]

/-- `artanhScaleENN` equals `⊤` at and above `u` when `l < u`. -/
lemma artanhScaleENN_of_ge {l u x : ℝ} (hlu : l < u) (hx : u ≤ x) :
    artanhScaleENN l u x = ⊤ :=
  by simp [artanhScaleENN_def, (hlu.trans_le hx).not_ge, hx.not_gt]

/-- On `[l, u)`, `artanhScaleENN l u x` agrees with `ENNReal.ofReal (artanhScale l u x)`. -/
lemma artanhScaleENN_eq_ofReal_of_mem_Ico {l u x : ℝ} (hx : x ∈ Set.Ico l u) :
    artanhScaleENN l u x = ENNReal.ofReal (artanhScale l u x) := by
  rw [artanhScaleENN_def]
  rcases eq_or_lt_of_le hx.1 with rfl | hlx
  · simp
  · simp [hlx.not_ge, hx.2]

/-- Joint measurability of `artanhScaleENN` in `(l, u, x)`. -/
lemma measurable_artanhScaleENN :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ artanhScaleENN q.1.1 q.1.2 q.2) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst.snd)
      (ENNReal.measurable_ofReal.comp measurable_artanhScale) measurable_const)

/-- Repaired lower-bound extraction formula handling extended-real quantiles `q : ℝ≥0∞`
explicitly without relying on `x / 0 = 0` or `ENNReal.toReal ⊤ = 0`. -/
def conformalLowerBound (l u : ℝ) (φInv φ : ℝ → ℝ → ℝ → ℝ) (h : ℝ) (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then l
  else if q = 0 then (if φ l u h ≤ 0 then l else u)
  else φInv l u (φ l u h / q.toReal)

/-- Unfolding lemma for `conformalLowerBound`. -/
lemma conformalLowerBound_def (l u : ℝ) (φInv φ : ℝ → ℝ → ℝ → ℝ) (h : ℝ) (q : ℝ≥0∞) :
    conformalLowerBound l u φInv φ h q =
      if q = ⊤ then l
      else if q = 0 then (if φ l u h ≤ 0 then l else u)
      else φInv l u (φ l u h / q.toReal) := rfl

/-- At `q = ⊤`, `conformalLowerBound` evaluates to the lower bound `l`. -/
@[simp]
lemma conformalLowerBound_top (l u : ℝ) (φInv φ : ℝ → ℝ → ℝ → ℝ) (h : ℝ) :
    conformalLowerBound l u φInv φ h ⊤ = l := by simp [conformalLowerBound_def]

/-- At `q = 0`, `conformalLowerBound` returns `l` when `\phi_{l, u}(h) ≤ 0` and `u` otherwise. -/
@[simp]
lemma conformalLowerBound_zero (l u : ℝ) (φInv φ : ℝ → ℝ → ℝ → ℝ) (h : ℝ) :
    conformalLowerBound l u φInv φ h 0 = if φ l u h ≤ 0 then l else u :=
  by simp [conformalLowerBound_def]

/-- For `0 < q < ⊤`, `conformalLowerBound` evaluates `\phi_{l, u}^{-1}(\phi_{l, u}(h) / q.toReal)`.
-/
lemma conformalLowerBound_of_pos_ne_top {l u : ℝ} (φInv φ : ℝ → ℝ → ℝ → ℝ) (h : ℝ)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqTop : q ≠ ⊤) :
    conformalLowerBound l u φInv φ h q = φInv l u (φ l u h / q.toReal) :=
  by simp [conformalLowerBound_def, hqTop, hq0]

/-- On positive real thresholds `q > 0`, `conformalLowerBound` at `ENNReal.ofReal q` reduces
to `\phi_{l, u}^{-1}(\phi_{l, u}(h) / q)`. -/
lemma conformalLowerBound_ofReal_of_pos {l u : ℝ} (φInv φ : ℝ → ℝ → ℝ → ℝ) (h : ℝ)
    {q : ℝ} (hq : 0 < q) :
    conformalLowerBound l u φInv φ h (ENNReal.ofReal q) = φInv l u (φ l u h / q) := by
  rw [conformalLowerBound_of_pos_ne_top φInv φ h (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]

/-- Repaired deterministic lower-bound soundness for `artanhScale`: whenever
`artanhScale l u h / artanhScale l u z ≤ q` with `0 < q`, `l ≤ h < u`, and `l < z < u`, the
extracted bound `conformalLowerBound l u artanhScaleInv artanhScale h (ENNReal.ofReal q)` is at
most `z`. -/
theorem conformalLowerBound_le_of_score_le {l u h z q : ℝ}
    (hlh : l ≤ h) (hhu : h < u) (hlz : l < z) (hzu : z < u) (hq : 0 < q)
    (hscore : artanhScale l u h / artanhScale l u z ≤ q) :
    conformalLowerBound l u artanhScaleInv artanhScale h (ENNReal.ofReal q) ≤ z := by
  have hlu : l < u := hlh.trans_lt hhu
  have hdiv : artanhScale l u h / q ≤ artanhScale l u z := by
    rwa [div_le_iff₀ hq, ← div_le_iff₀' (artanhScale_pos hlz hzu)]
  rw [conformalLowerBound_ofReal_of_pos artanhScaleInv artanhScale h hq]
  exact ((artanhScaleInv_strictMono hlu).monotone hdiv).trans_eq
    (artanhScaleInv_artanhScale hlu ⟨hlz.le, hzu⟩)

/-- Extended-real lower-bound soundness handling `q = 0`, `q = ⊤`, `z = l`, and `z = u` without
relying on `Real.artanh 1 = 0`, `x / 0 = 0`, or `ENNReal.toReal ⊤ = 0`. -/
theorem conformalLowerBound_le_of_conformalScore_le {l u h z : ℝ} {q : ℝ≥0∞}
    (hlh : l ≤ h) (hhu : h < u) (hlz : l ≤ z) (hzu : z ≤ u)
    (hscore : conformalScore l u artanhScaleENN h z ≤ q) :
    conformalLowerBound l u artanhScaleInv artanhScale h q ≤ z := by
  have hlu : l < u := hlh.trans_lt hhu
  rcases eq_or_ne q ⊤ with rfl | hqTop
  · simpa using hlz
  · have hzl : l < z := by
      rcases eq_or_lt_of_le hlz with hzl_eq | hlt
      · have htop : conformalScore l u artanhScaleENN h z = ⊤ :=
          conformalScore_eq_top_of_zero (artanhScaleENN_of_le l u hzl_eq.symm.le)
        rw [htop, top_le_iff] at hscore; exact absurd hscore hqTop
      · exact hlt
    rcases eq_or_lt_of_le hzu with hzu_eq | hz_lt
    · rw [hzu_eq]
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [conformalLowerBound_zero]; split_ifs <;> linarith
      · rw [conformalLowerBound_of_pos_ne_top artanhScaleInv artanhScale h hq0 hqTop,
          artanhScaleInv_def]
        linarith [mul_lt_mul_of_pos_left (Real.tanh_lt_one (artanhScale l u h / q.toReal))
          (sub_pos.mpr hlu)]
    · have hφz_pos : 0 < artanhScale l u z := artanhScale_pos hzl hz_lt
      have hφz_enn := artanhScaleENN_eq_ofReal_of_mem_Ico ⟨hlz, hz_lt⟩
      have hφh_enn := artanhScaleENN_eq_ofReal_of_mem_Ico ⟨hlh, hhu⟩
      have hφz_ne0 : artanhScaleENN l u z ≠ 0 :=
        hφz_enn ▸ (ENNReal.ofReal_pos.mpr hφz_pos).ne'
      rw [conformalScore_of_ne_zero hφz_ne0, hφh_enn, hφz_enn] at hscore
      rcases eq_or_ne q 0 with rfl | hq0
      · have hzero := le_antisymm hscore bot_le
        rw [ENNReal.div_eq_zero_iff] at hzero
        simp [ENNReal.ofReal_eq_zero.mp (hzero.resolve_right ENNReal.ofReal_ne_top), hlz]
      · have hqPos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
        have hreal : artanhScale l u h / artanhScale l u z ≤ q.toReal :=
          (ENNReal.ofReal_le_ofReal_iff hqPos.le).mp (by
            rwa [ENNReal.ofReal_div_of_pos hφz_pos, ENNReal.ofReal_toReal hqTop])
        have hle := conformalLowerBound_le_of_score_le hlh hhu hzl hz_lt hqPos hreal
        rwa [ENNReal.ofReal_toReal hqTop] at hle

/-- Probabilistic lower-bound validity of the repaired bound extraction using `artanhScaleENN`:
with probability at least `1 - ⌈M * α⌉₊ / (M + 1)`, the extracted bound `ω(θ)` satisfies
`ω(θ) ≤ z(θ)`. -/
theorem alg1_conformalLowerBound_prob_ge {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {M : ℕ} (hM : 0 < M) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {θRV : Fin (M + 1) → Ω → Θ} {ν : Measure Θ} {μ : Measure Ω}
    (hθ : ProbabilityTheory.IsIIDSample θRV ν μ)
    {l u h z : Θ → ℝ} (hl : Measurable l) (hu : Measurable u) (hh : Measurable h)
    (hz : Measurable z) (hlh : ∀ θ, l θ ≤ h θ) (hhu : ∀ θ, h θ < u θ)
    (hlz : ∀ θ, l θ ≤ z θ) (hzu : ∀ θ, z θ ≤ u θ) :
    let Φ : Fin (M + 1) → Ω → ℝ≥0∞ :=
      fun i ω ↦ conformalScore (l (θRV i ω)) (u (θRV i ω)) artanhScaleENN
        (h (θRV i ω)) (z (θRV i ω))
    let qAlpha : Ω → ℝ≥0∞ := conformalQuantile M α hM hα₀ (fun i : Fin M ↦ Φ i.castSucc)
    1 - (⌈(M : ℝ) * α⌉₊ : ℝ) / (M + 1) ≤
      μ.real {ω | conformalLowerBound (l (θRV (Fin.last M) ω)) (u (θRV (Fin.last M) ω))
        artanhScaleInv artanhScale (h (θRV (Fin.last M) ω)) (qAlpha ω) ≤
        z (θRV (Fin.last M) ω)} := by
  intro Φ qAlpha
  have hμ : IsProbabilityMeasure μ := hθ.isProbabilityMeasure_left
  exact (thm_conformal_repaired_ge hM hα₀ hα₁ hθ hl hu hh hz measurable_artanhScaleENN).trans
    (measureReal_mono (fun ω hω ↦ conformalLowerBound_le_of_conformalScore_le
      (hlh (θRV (Fin.last M) ω)) (hhu (θRV (Fin.last M) ω))
      (hlz (θRV (Fin.last M) ω)) (hzu (θRV (Fin.last M) ω)) hω) (measure_ne_top μ _))

end ArtanhScaling

/-! ### Counterexamples to Un-repaired Conformal Thresholds and Algorithm 1 -/

section Counterexamples

/-- Counterexample to the un-repaired quantile index in `Theorem 4.1`: with `M = 2`, `α = 1 / 4`,
i.i.d. `Uniform(0, 1)` parameters, `l = 0`, `u = 2`, `z = 1`, `φ = artanhScaleENN`, and
`h(θ) = 2 * tanh(clamp_{[0, 1]}(θ) * artanh(1/2))`, the conformal score law is atomless
(`NullSingletonClass`), yet the un-repaired `⌈M α⌉`-th smallest threshold gives coverage
`1 / 3 ≠ 2 / 3`. -/
theorem counterexample_thm_conformal :
    ∃ (Ω Θ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Θ)
      (μ : Measure Ω) (ν : Measure Θ) (θRV : Fin 3 → Ω → Θ) (l u h z : Θ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ProbabilityTheory.IsIIDSample θRV ν μ ∧
        Measurable l ∧ Measurable u ∧ Measurable h ∧ Measurable z ∧
        (∀ θ, l θ < u θ) ∧ (∀ θ, l θ ≤ h θ ∧ h θ < u θ) ∧ (∀ θ, l θ < z θ ∧ z θ < u θ) ∧
        NullSingletonClass
          (Measure.map (fun θ ↦ conformalScore (l θ) (u θ) artanhScaleENN (h θ) (z θ)) ν) ∧
        (let Φ : Fin 3 → Ω → ℝ≥0∞ := fun i ω ↦
          conformalScore (l (θRV i ω)) (u (θRV i ω)) artanhScaleENN (h (θRV i ω)) (z (θRV i ω))
        μ.real {ω | Φ (Fin.last 2) ω ≤
          TauCeti.orderStatistic ⟨0, by decide⟩ (fun i : Fin 2 ↦ Φ i.castSucc ω)} = 1 / 3) ∧
        1 - (⌈(2 : ℝ) * (1 / 4)⌉₊ : ℝ) / (2 + 1) = 2 / 3 ∧
        (1 / 3 : ℝ) ≠ 2 / 3 := by
  let ν := TauCeti.Probability.uniformMeasure 0 1
  let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
  have hiid := isIIDSample_uniform3
  let l : ℝ → ℝ := fun _ ↦ 0
  let u : ℝ → ℝ := fun _ ↦ 2
  let z : ℝ → ℝ := fun _ ↦ 1
  let h : ℝ → ℝ := fun θ ↦ 2 * Real.tanh (max 0 (min 1 θ) * Real.artanh (1 / 2))
  have hh_m : Measurable h := measurable_const.mul (Real.continuous_tanh.measurable.comp
    ((measurable_const.max (measurable_const.min measurable_id)).mul measurable_const))
  have hh_mem : ∀ θ, l θ ≤ h θ ∧ h θ < u θ := fun θ ↦ by
    have h1 : 0 ≤ max 0 (min 1 θ) * Real.artanh (1 / 2) :=
      mul_nonneg (le_max_left _ _) (Real.artanh_nonneg (by norm_num))
    exact ⟨mul_nonneg (by norm_num) (Real.tanh_nonneg h1),
      by linarith [Real.tanh_lt_one (max 0 (min 1 θ) * Real.artanh (1 / 2))]⟩
  have hae_score :
      (fun θ ↦ conformalScore (l θ) (u θ) artanhScaleENN (h θ) (z θ)) =ᵐ[ν] ENNReal.ofReal := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with θ hθ
    have hclamp : max 0 (min 1 θ) = θ := by rw [min_eq_right hθ.2, max_eq_right hθ.1.le]
    have hφz_pos : 0 < artanhScale (l θ) (u θ) (z θ) := by
      simpa [l, u, z, artanhScale_def] using Real.artanh_pos (x := (1 / 2 : ℝ)) (by norm_num)
    have hφh_val : artanhScale (l θ) (u θ) (h θ) = θ * Real.artanh (1 / 2) := by
      simp only [l, u, h, artanhScale_def, sub_zero, hclamp]
      rw [show 2 * Real.tanh (θ * Real.artanh (1 / 2)) / 2 =
        Real.tanh (θ * Real.artanh (1 / 2)) by ring, Real.artanh_tanh]
    have hφz_enn := artanhScaleENN_eq_ofReal_of_mem_Ico
      (⟨by norm_num [l, z], by norm_num [z, u]⟩ : z θ ∈ Set.Ico (l θ) (u θ))
    have hφh_enn := artanhScaleENN_eq_ofReal_of_mem_Ico (hh_mem θ)
    have hφz_ne0 : artanhScaleENN (l θ) (u θ) (z θ) ≠ 0 :=
      hφz_enn ▸ (ENNReal.ofReal_pos.mpr hφz_pos).ne'
    rw [conformalScore_of_ne_zero hφz_ne0, hφh_enn, hφz_enn, hφh_val,
      show artanhScale (l θ) (u θ) (z θ) = Real.artanh (1 / 2) by simp [l, u, z, artanhScale_def],
      ENNReal.ofReal_mul hθ.1.le, ENNReal.mul_div_cancel_right]
    · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by simpa [l, u, z, artanhScale_def] using hφz_pos))
    · exact ENNReal.ofReal_ne_top
  have hscore_meas : Measurable (fun θ ↦ conformalScore (l θ) (u θ) artanhScaleENN (h θ) (z θ)) :=
    measurable_conformalScore measurable_const measurable_const hh_m
      measurable_const measurable_artanhScaleENN
  have hnull : NullSingletonClass
      (Measure.map (fun θ ↦ conformalScore (l θ) (u θ) artanhScaleENN (h θ) (z θ)) ν) := by
    rw [Measure.map_congr hae_score]; exact nullSingletonClass_map_ofReal_uniformMeasure
  let Φ : Fin 3 → (Fin 3 → ℝ) → ℝ≥0∞ :=
    fun i ω ↦ conformalScore (l (ω i)) (u (ω i)) artanhScaleENN (h (ω i)) (z (ω i))
  have hcov : μ.real {ω | Φ (Fin.last 2) ω ≤
      TauCeti.orderStatistic ⟨0, by decide⟩ (fun i : Fin 2 ↦ Φ i.castSucc ω)} = 1 / 3 :=
    (@rank_prob_eq_of_isIIDSample _ _ _ _ _ _ _ _ _ _ _ _ (hiid.comp_measurable hscore_meas)
      hnull ⟨0, by decide⟩).trans (by norm_num)
  exact ⟨Fin 3 → ℝ, ℝ, inferInstance, inferInstance, μ, ν, fun i ω ↦ ω i, l, u, h, z,
    hiid.isProbabilityMeasure_left, hiid.isProbabilityMeasure_right, hiid, measurable_const,
    measurable_const, hh_m, measurable_const, fun _ ↦ by norm_num [l, u], hh_mem,
    fun _ ↦ by norm_num [l, z, u], hnull, hcov, by rw [ceil_two_mul_quarter]; norm_num, by norm_num⟩

/-- Counterexample showing atomlessness of the score law is necessary for equality in
`Theorem 4.1`: even at the repaired index `M - ⌈M α⌉₊` (`M = 2`, `α = 1 / 4`) and with
continuous `Uniform(0, 1)` parameters, setting `h = l` makes every score `0`, giving coverage
`1 ≠ 2 / 3`. -/
theorem counterexample_thm_conformal_discrete :
    ∃ (Ω Θ : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Θ)
      (μ : Measure Ω) (ν : Measure Θ) (θRV : Fin 3 → Ω → Θ) (l u h z : Θ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        NullSingletonClass ν ∧ ProbabilityTheory.IsIIDSample θRV ν μ ∧
        Measurable l ∧ Measurable u ∧ Measurable h ∧ Measurable z ∧
        (∀ θ, l θ < u θ) ∧ (∀ θ, l θ ≤ h θ ∧ h θ < u θ) ∧ (∀ θ, l θ < z θ ∧ z θ < u θ) ∧
        (let Φ : Fin 3 → Ω → ℝ≥0∞ := fun i ω ↦
          conformalScore (l (θRV i ω)) (u (θRV i ω)) artanhScaleENN (h (θRV i ω)) (z (θRV i ω))
        μ.real {ω | Φ (Fin.last 2) ω ≤
          conformalQuantile 2 (1 / 4) (by norm_num) (by norm_num)
            (fun i : Fin 2 ↦ Φ i.castSucc) ω} = 1) ∧
        1 - (⌈(2 : ℝ) * (1 / 4)⌉₊ : ℝ) / (2 + 1) = 2 / 3 ∧
        (1 : ℝ) ≠ 2 / 3 := by
  let ν := TauCeti.Probability.uniformMeasure 0 1
  let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
  have hiid := isIIDSample_uniform3
  have hnull := nullSingletonClass_uniformMeasure 0 1
  let l : ℝ → ℝ := fun _ ↦ 0
  let u : ℝ → ℝ := fun _ ↦ 2
  let h : ℝ → ℝ := fun _ ↦ 0
  let z : ℝ → ℝ := fun _ ↦ 1
  let Φ : Fin 3 → (Fin 3 → ℝ) → ℝ≥0∞ :=
    fun i ω ↦ conformalScore (l (ω i)) (u (ω i)) artanhScaleENN (h (ω i)) (z (ω i))
  have hΦ_zero : ∀ i ω, Φ i ω = 0 := fun i ω ↦ by
    have hφz_ne0 : artanhScaleENN 0 2 1 ≠ 0 := by
      rw [artanhScaleENN_eq_ofReal_of_mem_Ico (by norm_num)]
      exact (ENNReal.ofReal_pos.mpr (artanhScale_pos (by norm_num) (by norm_num))).ne'
    simp [Φ, l, u, h, z, conformalScore_of_ne_zero hφz_ne0]
  have hcov : μ.real {ω : Fin 3 → ℝ | Φ (Fin.last 2) ω ≤
      conformalQuantile 2 (1 / 4) (by norm_num) (by norm_num)
        (fun i : Fin 2 ↦ Φ i.castSucc) ω} = 1 := by
    have hprob := hiid.isProbabilityMeasure_left
    rw [show {ω : Fin 3 → ℝ | Φ (Fin.last 2) ω ≤ conformalQuantile 2 (1 / 4)
      (by norm_num) (by norm_num) (fun i : Fin 2 ↦ Φ i.castSucc) ω} = Set.univ from by
        ext ω; simp [conformalQuantile_def, hΦ_zero], probReal_univ]
  exact ⟨Fin 3 → ℝ, ℝ, inferInstance, inferInstance, μ, ν, fun i ω ↦ ω i, l, u, h, z,
    hiid.isProbabilityMeasure_left, hiid.isProbabilityMeasure_right, hnull, hiid, measurable_const,
    measurable_const, measurable_const, measurable_const, fun _ ↦ by norm_num [l, u],
    fun _ ↦ by norm_num [l, h, u], fun _ ↦ by norm_num [l, z, u], hcov,
    by rw [ceil_two_mul_quarter]; norm_num, by norm_num⟩

/-- Counterexample to the multiplicative formula in un-repaired `Algorithm 1`: at
`l = 0, u = 10, h = 5, z = 2, q = 3`, `artanhScale 0 10 5 / artanhScale 0 10 2 ≤ 3`, yet
`artanhScaleInv 0 10 (3 * artanhScale 0 10 5) > 2 = z`. -/
theorem counterexample_alg1_mul :
    let l : ℝ := 0
    let u : ℝ := 10
    let h : ℝ := 5
    let z : ℝ := 2
    let q : ℝ := 3
    l ≤ h ∧ h < u ∧ l < z ∧ z < u ∧ 0 < q ∧
      artanhScale l u h / artanhScale l u z ≤ q ∧
      z < artanhScaleInv l u (q * artanhScale l u h) := by
  intro l u h z q
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have h5 : artanhScale 0 10 5 = 1 / 2 * Real.log 3 := by
      rw [artanhScale_def, show ((5 : ℝ) - 0) / (10 - 0) = 1 / 2 by norm_num,
        Real.artanh_eq_half_log (by norm_num)]; norm_num
    have h2 : artanhScale 0 10 2 = 1 / 2 * Real.log (3 / 2) := by
      rw [artanhScale_def, show ((2 : ℝ) - 0) / (10 - 0) = 1 / 5 by norm_num,
        Real.artanh_eq_half_log (by norm_num)]; norm_num
    rw [div_le_iff₀ (artanhScale_pos (by norm_num) (by norm_num)), h5, h2]
    have hlog : Real.log 3 ≤ 3 * Real.log (3 / 2) :=
      (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ (3 / 2) ^ 3)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    linarith
  · have hlu : (0 : ℝ) < 10 := by norm_num
    have hpos5 : 0 < artanhScale 0 10 5 := artanhScale_pos (by norm_num) (by norm_num)
    exact lt_trans (by norm_num : (2 : ℝ) < 5)
      ((artanhScaleInv_artanhScale hlu (by norm_num)).symm.trans_lt
        (artanhScaleInv_strictMono hlu (by linarith)))

end Counterexamples

end Papers.arxiv_2512_03547
