module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Y. Chen, "Rate-Distortion Limits for
   Multimodal Retrieval: Theory, Optimal Codes, and Finite-Sample Guarantees", arXiv:2509.11054
   (v1), https://arxiv.org/abs/2509.11054v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Fin.Tuple.Sort
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Multimodal Retrieval Rate-Distortion Theory

Canonical definitions for reciprocal-rank distortion, randomised multimodal retrieval encoders and
decoders, the single-letter retrieval rate-distortion function $R(D)$, marginal modality entropies,
cross-modal redundancy, the modality-skew coefficient $\kappa$, ranking Fano functions, entropy-
based bit allocation, adaptive temperatures, and score-sorting retrieval decoders.

## Main declarations

- `Papers.arxiv_2509_11054.reciprocalRank`, `Papers.arxiv_2509_11054.rankingDistortion`,
  `Papers.arxiv_2509_11054.rankingDistortion_nonneg`,
  `Papers.arxiv_2509_11054.rankingDistortion_le_one_sub_inv`,
  `Papers.arxiv_2509_11054.rankingDistortion_lt_one`,
  `Papers.arxiv_2509_11054.rankingDistortion_eq_zero_iff`.
- `Papers.arxiv_2509_11054.retrievalExpectedDistortion`,
  `Papers.arxiv_2509_11054.retrievalEncoderMutualInfo`,
  `Papers.arxiv_2509_11054.retrievalFeasibleDistortions`,
  `Papers.arxiv_2509_11054.retrievalRateDistortion`.
- `Papers.arxiv_2509_11054.modalityMarginalEntropy`,
  `Papers.arxiv_2509_11054.balancedEntropy`, `Papers.arxiv_2509_11054.entropyImbalance`,
  `Papers.arxiv_2509_11054.crossModalRedundancy`, `Papers.arxiv_2509_11054.redundancyRatio`,
  `Papers.arxiv_2509_11054.modalitySkewCoeff`.
- `Papers.arxiv_2509_11054.rankingFanoBound`,
  `Papers.arxiv_2509_11054.repairedRankingFanoBound`,
  `Papers.arxiv_2509_11054.entropyBitAllocation`,
  `Papers.arxiv_2509_11054.adaptiveTemperature`,
  `Papers.arxiv_2509_11054.regularizedTemperature`,
  `Papers.arxiv_2509_11054.scoreRankingPerm`,
  `Papers.arxiv_2509_11054.adaptiveDecoderScore`,
  `Papers.arxiv_2509_11054.adaptiveRankingDecoder`.

## Source correspondence

Corresponds to `sec/1_intro.tex` and
`sec/2_formatting.tex`.

## Formalization notes

See `Papers/arxiv_2509_11054/README.md` (`## Formalization Notes`) for discrepancies in the
paper's unguarded ranking Fano converse, the $[0, 1]$ range and $M = 1$ claims for $\kappa$, and
the bit-allocation ceiling sum.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2509_11054

/-! ### Reciprocal rank and ranking distortion -/

section RankingDistortion

variable {N : ℕ}

/-- Reciprocal rank $\mathrm{RR}(\pi; y) = 1 / \mathrm{rank}_\pi(y)$ of corpus index
`y : Fin N` under permutation `π : Equiv.Perm (Fin N)`, where `0`-based index `(π y).val` has
$1$-based rank `(π y).val + 1`. -/
def reciprocalRank (π : Equiv.Perm (Fin N)) (y : Fin N) : ℝ :=
  1 / ((π y : ℕ) + 1 : ℝ)

/-- Definitional unfolding of `reciprocalRank`. -/
lemma reciprocalRank_def (π : Equiv.Perm (Fin N)) (y : Fin N) :
    reciprocalRank π y = 1 / ((π y : ℕ) + 1 : ℝ) := by rw [reciprocalRank]

/-- Position-sensitive ranking distortion $d((x, y), \pi) = 1 - \mathrm{RR}(\pi; y)$. -/
def rankingDistortion (π : Equiv.Perm (Fin N)) (y : Fin N) : ℝ :=
  1 - reciprocalRank π y

/-- Definitional unfolding of `rankingDistortion`. -/
lemma rankingDistortion_def (π : Equiv.Perm (Fin N)) (y : Fin N) :
    rankingDistortion π y = 1 - reciprocalRank π y := by rw [rankingDistortion]

/-- Reciprocal rank is strictly positive for every permutation and corpus index. -/
theorem reciprocalRank_pos (π : Equiv.Perm (Fin N)) (y : Fin N) :
    0 < reciprocalRank π y := by
  rw [reciprocalRank_def]
  positivity

/-- Reciprocal rank is bounded below by `1 / N` on a corpus of size `N`. -/
theorem inv_le_reciprocalRank (π : Equiv.Perm (Fin N)) (y : Fin N) :
    1 / (N : ℝ) ≤ reciprocalRank π y := by
  rw [reciprocalRank_def]
  have hlt : (π y : ℕ) + 1 ≤ N := (π y).isLt
  have hpos : (0 : ℝ) < ((π y : ℕ) + 1 : ℝ) := by positivity
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hlt)

/-- Reciprocal rank never exceeds `1`. -/
theorem reciprocalRank_le_one (π : Equiv.Perm (Fin N)) (y : Fin N) :
    reciprocalRank π y ≤ 1 := by
  rw [reciprocalRank_def, div_le_one (by positivity)]
  norm_cast
  omega

/-- Ranking distortion is always nonnegative: `0 ≤ rankingDistortion π y`. -/
theorem rankingDistortion_nonneg (π : Equiv.Perm (Fin N)) (y : Fin N) :
    0 ≤ rankingDistortion π y := by
  rw [rankingDistortion_def]
  linarith [reciprocalRank_le_one π y]

/-- Ranking distortion is at most `1 - 1 / N`. -/
theorem rankingDistortion_le_one_sub_inv (π : Equiv.Perm (Fin N)) (y : Fin N) :
    rankingDistortion π y ≤ 1 - 1 / (N : ℝ) := by
  rw [rankingDistortion_def]
  linarith [inv_le_reciprocalRank π y]

/-- Ranking distortion is strictly less than `1`. -/
theorem rankingDistortion_lt_one (π : Equiv.Perm (Fin N)) (y : Fin N) :
    rankingDistortion π y < 1 := by
  rw [rankingDistortion_def]
  linarith [reciprocalRank_pos π y]

/-- Ranking distortion is at most `1`. -/
theorem rankingDistortion_le_one (π : Equiv.Perm (Fin N)) (y : Fin N) :
    rankingDistortion π y ≤ 1 :=
  (rankingDistortion_lt_one π y).le

/-- Ranking distortion vanishes if and only if `y` is ranked first (`(π y).val = 0`). -/
@[simp, grind =]
theorem rankingDistortion_eq_zero_iff (π : Equiv.Perm (Fin N)) (y : Fin N) :
    rankingDistortion π y = 0 ↔ (π y : ℕ) = 0 := by
  rw [rankingDistortion_def, reciprocalRank_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq
    (by positivity)]
  norm_cast
  omega

/-- When `y` is not ranked first, `rankingDistortion π y ≥ 1 / 2`. -/
theorem half_le_rankingDistortion_of_ne_zero {π : Equiv.Perm (Fin N)} {y : Fin N}
    (hy : (π y : ℕ) ≠ 0) : (1 : ℝ) / 2 ≤ rankingDistortion π y := by
  rw [rankingDistortion_def, reciprocalRank_def]
  have hge : (2 : ℝ) ≤ ((π y : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show 2 ≤ (π y : ℕ) + 1 by omega)
  have hle : 1 / ((π y : ℕ) + 1 : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hge
  linarith

end RankingDistortion

/-! ### Randomised encoders, decoders, and retrieval rate-distortion function -/

section RateDistortionModel

variable {𝒳 : Type*} {N : ℕ}

/-- Expected ranking distortion $\mathbb{E}_{P_{XCY}}[d((X, Y), g(C))]$ of a randomised encoder
`f : 𝒳 → PMF C` and deterministic decoder `g : C → Equiv.Perm (Fin N)` under joint query-document
law `P : Measure (𝒳 × Fin N)`. -/
def retrievalExpectedDistortion [MeasurableSpace 𝒳] {C : Type*} [Fintype C]
    (P : Measure (𝒳 × Fin N)) (f : 𝒳 → PMF C) (g : C → Equiv.Perm (Fin N)) : ℝ :=
  ∫ z : 𝒳 × Fin N, ∑ c : C, (f z.1 c).toReal * rankingDistortion (g c) z.2 ∂P

/-- Definitional unfolding of `retrievalExpectedDistortion`. -/
lemma retrievalExpectedDistortion_def [MeasurableSpace 𝒳] {C : Type*} [Fintype C]
    (P : Measure (𝒳 × Fin N)) (f : 𝒳 → PMF C) (g : C → Equiv.Perm (Fin N)) :
    retrievalExpectedDistortion P f g =
      ∫ z : 𝒳 × Fin N, ∑ c : C, (f z.1 c).toReal * rankingDistortion (g c) z.2 ∂P := by
  rw [retrievalExpectedDistortion]

/-- Mutual information $I(X; C)$ (in nats) induced by query marginal `P.fst` and randomised encoder
`f : 𝒳 → PMF C` on a finite query space `𝒳`. -/
def retrievalEncoderMutualInfo [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {C : Type*} [Fintype C]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] (f : 𝒳 → PMF C) : ℝ :=
  channelMutualInfoNat P.fst.toPMF f

/-- Definitional unfolding of `retrievalEncoderMutualInfo`. -/
lemma retrievalEncoderMutualInfo_def [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {C : Type*} [Fintype C]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] (f : 𝒳 → PMF C) :
    retrievalEncoderMutualInfo P f = channelMutualInfoNat P.fst.toPMF f := by
  rw [retrievalEncoderMutualInfo]

/-- Predicate asserting that distortion level `D` is achievable by some finite-codebook
measurable encoder-decoder pair `(f, g)` on `Fin (k + 1)`. -/
@[expose] def IsRetrievalDistortionFeasible [MeasurableSpace 𝒳] (P : Measure (𝒳 × Fin N)) (D : ℝ)
  : Prop :=
  ∃ (k : ℕ) (f : 𝒳 → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N)),
    (∀ c : Fin (k + 1), Measurable (fun x ↦ (f x c).toReal)) ∧
      retrievalExpectedDistortion P f g ≤ D

/-- Definitional unfolding of `IsRetrievalDistortionFeasible`. -/
lemma isRetrievalDistortionFeasible_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × Fin N)) (D : ℝ) :
    IsRetrievalDistortionFeasible P D ↔
      ∃ (k : ℕ) (f : 𝒳 → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N)),
        (∀ c : Fin (k + 1), Measurable (fun x ↦ (f x c).toReal)) ∧
          retrievalExpectedDistortion P f g ≤ D := by
  rw [IsRetrievalDistortionFeasible]

/-- Set of feasible target distortion levels `D` for `P`. -/
@[expose] def retrievalFeasibleDistortions [MeasurableSpace 𝒳] (P : Measure (𝒳 × Fin N)) : Set ℝ :=
  {D : ℝ | IsRetrievalDistortionFeasible P D}

/-- Definitional unfolding of `retrievalFeasibleDistortions`. -/
lemma retrievalFeasibleDistortions_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × Fin N)) :
    retrievalFeasibleDistortions P = {D : ℝ | IsRetrievalDistortionFeasible P D} := by
  rw [retrievalFeasibleDistortions]

/-- Membership characterization for `retrievalFeasibleDistortions`. -/
@[simp, grind =]
theorem mem_retrievalFeasibleDistortions_iff [MeasurableSpace 𝒳] {P : Measure (𝒳 × Fin N)}
    {D : ℝ} : D ∈ retrievalFeasibleDistortions P ↔ IsRetrievalDistortionFeasible P D := by
  rw [retrievalFeasibleDistortions_def]
  rfl

/-- Single-letter multimodal retrieval rate-distortion function
$R(D) = \inf \{ I(X; C) \mid \mathbb{E}[d((X, Y), g(C))] \le D \}$ over all finite-codebook
randomised encoders and permutation decoders. -/
def retrievalRateDistortion [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] (D : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (k : ℕ) (f : 𝒳 → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N)),
    retrievalExpectedDistortion P f g ≤ D ∧ r = retrievalEncoderMutualInfo P f}

/-- Definitional unfolding of `retrievalRateDistortion`. -/
lemma retrievalRateDistortion_def [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] (D : ℝ) :
    retrievalRateDistortion P D =
      sInf {r : ℝ | ∃ (k : ℕ) (f : 𝒳 → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N)),
        retrievalExpectedDistortion P f g ≤ D ∧ r = retrievalEncoderMutualInfo P f} := by
  rw [retrievalRateDistortion]

end RateDistortionModel

/-! ### Modality entropies, cross-modal redundancy, and skew coefficient -/

section ModalitySkew

variable {M : ℕ} {𝒳 : Fin M → Type*} [∀ m, MeasurableSpace (𝒳 m)]

/-- Total cross-modal mutual-information redundancy
$I_{\mathrm{cross}} = \sum_{m \neq m'} I(X_m; X_{m'})$. -/
def crossModalRedundancy (PX : Measure (∀ m, 𝒳 m)) : ℝ :=
  ∑ m : Fin M, ∑ m' : Fin M,
    if m ≠ m' then (mutualInfoRV (fun x : ∀ j, 𝒳 j ↦ x m) (fun x : ∀ j, 𝒳 j ↦ x m') PX).toReal
    else 0

/-- Definitional unfolding of `crossModalRedundancy`. -/
lemma crossModalRedundancy_def (PX : Measure (∀ m, 𝒳 m)) :
    crossModalRedundancy PX =
      ∑ m : Fin M, ∑ m' : Fin M,
        if m ≠ m' then
          (mutualInfoRV (fun x : ∀ j, 𝒳 j ↦ x m) (fun x : ∀ j, 𝒳 j ↦ x m') PX).toReal
        else 0 := by
  rw [crossModalRedundancy]

section FiniteModality

variable [∀ m, Fintype (𝒳 m)]

/-- Marginal Shannon entropy $H_m = H(X_m)$ (in nats) of modality `m` under joint query law `PX`. -/
def modalityMarginalEntropy (PX : Measure (∀ m, 𝒳 m)) (m : Fin M) : ℝ :=
  shannonEntropyRVReal (fun x : ∀ j, 𝒳 j ↦ x m) PX

/-- Definitional unfolding of `modalityMarginalEntropy`. -/
lemma modalityMarginalEntropy_def (PX : Measure (∀ m, 𝒳 m)) (m : Fin M) :
    modalityMarginalEntropy PX m = shannonEntropyRVReal (fun x : ∀ j, 𝒳 j ↦ x m) PX := by
  rw [modalityMarginalEntropy]

/-- Balanced marginal entropy $\overline{H} = \frac{1}{M} \sum_{m=1}^M H_m$. -/
def balancedEntropy (PX : Measure (∀ m, 𝒳 m)) : ℝ :=
  (∑ m : Fin M, modalityMarginalEntropy PX m) / (M : ℝ)

/-- Definitional unfolding of `balancedEntropy`. -/
lemma balancedEntropy_def (PX : Measure (∀ m, 𝒳 m)) :
    balancedEntropy PX = (∑ m : Fin M, modalityMarginalEntropy PX m) / (M : ℝ) := by
  rw [balancedEntropy]

/-- Total marginal entropy imbalance $\Delta H = \sum_{m=1}^M |H_m - \overline{H}|$. -/
def entropyImbalance (PX : Measure (∀ m, 𝒳 m)) : ℝ :=
  ∑ m : Fin M, |modalityMarginalEntropy PX m - balancedEntropy PX|

/-- Definitional unfolding of `entropyImbalance`. -/
lemma entropyImbalance_def (PX : Measure (∀ m, 𝒳 m)) :
    entropyImbalance PX = ∑ m : Fin M, |modalityMarginalEntropy PX m - balancedEntropy PX| := by
  rw [entropyImbalance]

/-- Cross-modal redundancy ratio $\varrho = I_{\mathrm{cross}} / \sum_{m=1}^M H_m$. -/
def redundancyRatio (PX : Measure (∀ m, 𝒳 m)) : ℝ :=
  crossModalRedundancy PX / ∑ m : Fin M, modalityMarginalEntropy PX m

/-- Definitional unfolding of `redundancyRatio`. -/
lemma redundancyRatio_def (PX : Measure (∀ m, 𝒳 m)) :
    redundancyRatio PX =
      crossModalRedundancy PX / ∑ m : Fin M, modalityMarginalEntropy PX m := by
  rw [redundancyRatio]

/-- Modality-skew coefficient $\kappa = (1 - \varrho) / (M - 1)$. -/
def modalitySkewCoeff (PX : Measure (∀ m, 𝒳 m)) : ℝ :=
  (1 - redundancyRatio PX) / ((M : ℝ) - 1)

/-- Definitional unfolding of `modalitySkewCoeff`. -/
lemma modalitySkewCoeff_def (PX : Measure (∀ m, 𝒳 m)) :
    modalitySkewCoeff PX = (1 - redundancyRatio PX) / ((M : ℝ) - 1) := by
  rw [modalitySkewCoeff]

end FiniteModality

end ModalitySkew

/-! ### Ranking Fano functions, bit allocation, and adaptive temperatures -/

section SchedulesAndFano

/-- Paper's ranking Fano expression $R_{\mathrm{rank}}(D) = \log N - h(D) - (1 - D)\log(N - 1)$. -/
def rankingFanoBound (N : ℕ) (D : ℝ) : ℝ :=
  Real.log N - Real.binEntropy D - (1 - D) * Real.log ((N : ℝ) - 1)

/-- Definitional unfolding of `rankingFanoBound`. -/
lemma rankingFanoBound_def (N : ℕ) (D : ℝ) :
    rankingFanoBound N D = Real.log N - Real.binEntropy D - (1 - D) * Real.log ((N : ℝ) - 1) := by
  rw [rankingFanoBound]

/-- Corrected Fano lower bound $H(Y) - h(2D) - 2D\log(N - 1)$ for expected ranking distortion
$D \le (N - 1) / (2N)$. -/
def repairedRankingFanoBound (N : ℕ) (HY D : ℝ) : ℝ :=
  HY - Real.binEntropy (2 * D) - (2 * D) * Real.log ((N : ℝ) - 1)

/-- Definitional unfolding of `repairedRankingFanoBound`. -/
lemma repairedRankingFanoBound_def (N : ℕ) (HY D : ℝ) :
    repairedRankingFanoBound N HY D =
      HY - Real.binEntropy (2 * D) - (2 * D) * Real.log ((N : ℝ) - 1) := by
  rw [repairedRankingFanoBound]

/-- Entropy-proportional bit allocation $R_m = \lceil (H_m / \sum_j H_j) R \rceil$. -/
def entropyBitAllocation {M : ℕ} (H : Fin M → ℝ) (R : ℝ) (m : Fin M) : ℤ :=
  ⌈(H m / ∑ j : Fin M, H j) * R⌉

/-- Definitional unfolding of `entropyBitAllocation`. -/
lemma entropyBitAllocation_def {M : ℕ} (H : Fin M → ℝ) (R : ℝ) (m : Fin M) :
    entropyBitAllocation H R m = ⌈(H m / ∑ j : Fin M, H j) * R⌉ := by
  rw [entropyBitAllocation]

/-- Blahut-Arimoto fixed-point adaptive temperature
$\tau_m^\star = \sqrt{\sum_j H_j / (M H_m)}$. -/
def adaptiveTemperature {M : ℕ} (H : Fin M → ℝ) (m : Fin M) : ℝ :=
  Real.sqrt ((∑ j : Fin M, H j) / ((M : ℝ) * H m))

/-- Definitional unfolding of `adaptiveTemperature`. -/
lemma adaptiveTemperature_def {M : ℕ} (H : Fin M → ℝ) (m : Fin M) :
    adaptiveTemperature H m = Real.sqrt ((∑ j : Fin M, H j) / ((M : ℝ) * H m)) := by
  rw [adaptiveTemperature]

/-- Regularised entropy-weighted square-root temperature schedule
$\tau_m = \gamma \sqrt{|H_m - \overline{H}| + \epsilon}$. -/
def regularizedTemperature {M : ℕ} (H : Fin M → ℝ) (γ ε : ℝ) (m : Fin M) : ℝ :=
  γ * Real.sqrt (|H m - (∑ j : Fin M, H j) / (M : ℝ)| + ε)

/-- Definitional unfolding of `regularizedTemperature`. -/
lemma regularizedTemperature_def {M : ℕ} (H : Fin M → ℝ) (γ ε : ℝ) (m : Fin M) :
    regularizedTemperature H γ ε m =
      γ * Real.sqrt (|H m - (∑ j : Fin M, H j) / (M : ℝ)| + ε) := by
  rw [regularizedTemperature]

end SchedulesAndFano

/-! ### Score-sorting retrieval decoders -/

section ScoreDecoders

/-- Descending score-sorting permutation `scoreRankingPerm score : Equiv.Perm (Fin N)` mapping
each corpus document index `y : Fin N` to its `0`-based descending rank under `score` (with
stable tie-breaking via Mathlib's `Tuple.sortDesc`). -/
@[expose] def scoreRankingPerm {N : ℕ} (score : Fin N → ℝ) : Equiv.Perm (Fin N) :=
  (Tuple.sortDesc score).symm

/-- Constant zero scores induce the identity permutation `(1 : Equiv.Perm (Fin N))`. -/
@[simp]
theorem scoreRankingPerm_zero {N : ℕ} :
    scoreRankingPerm (fun _ : Fin N ↦ (0 : ℝ)) = 1 := by
  have hsort : (1 : Equiv.Perm (Fin N)) = Tuple.sortDesc (fun _ : Fin N ↦ (0 : ℝ)) := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ h _ ↦ h⟩
  rw [scoreRankingPerm, ← hsort]
  rfl

/-- Score vectors inducing the same pairwise ordering induce the exact same ranking permutation. -/
theorem scoreRankingPerm_eq_of_order_iff {N : ℕ} {score₁ score₂ : Fin N → ℝ}
    (hord : ∀ j k : Fin N, score₁ j ≤ score₁ k ↔ score₂ j ≤ score₂ k) :
    scoreRankingPerm score₂ = scoreRankingPerm score₁ := by
  have heq : ∀ j k : Fin N, score₁ j = score₁ k ↔ score₂ j = score₂ k := fun j k ↦ by
    simp only [le_antisymm_iff]
    exact and_congr (hord j k) (hord k j)
  have hsort : Tuple.sortDesc score₂ = Tuple.sortDesc score₁ := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun i j hij ↦ (hord _ _).2 (Tuple.antitone_sortDesc score₂ hij), fun i j hij h ↦ ?_⟩
    exact Tuple.isStable_sortDesc score₂ hij ((heq _ _).1 h)
  simp [scoreRankingPerm, hsort]

/-- Any perturbation of size at most `η` preserves the ranking permutation whenever distinct
documents have score gap strictly greater than `2 * η`. -/
theorem scoreRankingPerm_eq_of_margin {N : ℕ} {score₁ score₂ : Fin N → ℝ} {η : ℝ}
    (hgap : ∀ j k : Fin N, j ≠ k → 2 * η < |score₁ j - score₁ k|)
    (hpert : ∀ k : Fin N, |score₂ k - score₁ k| ≤ η) :
    scoreRankingPerm score₂ = scoreRankingPerm score₁ := by
  refine scoreRankingPerm_eq_of_order_iff fun j k ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp
  · obtain ⟨hlo_j, hhi_j⟩ := abs_le.mp (hpert j)
    obtain ⟨hlo_k, hhi_k⟩ := abs_le.mp (hpert k)
    have hgt := hgap j k hjk
    have hne : score₁ j ≠ score₁ k := fun h ↦ by
      rw [h, sub_self, abs_zero] at hgt
      linarith
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : score₁ k - score₁ j > 2 * η := by
        rwa [abs_of_neg (sub_neg.mpr h1), neg_sub] at hgt
      have h2' : score₂ j < score₂ k := by linarith
      exact iff_of_true h1.le h2'.le
    · have h2 : score₁ j - score₁ k > 2 * η := by
        rwa [abs_of_pos (sub_pos.mpr h1)] at hgt
      have h2' : score₂ k < score₂ j := by linarith
      exact iff_of_false (not_le_of_gt h1) (not_le_of_gt h2')

/-- On two documents, when `score 1 < score 0`, `scoreRankingPerm score = 1`. -/
theorem scoreRankingPerm_fin_two_of_gt {score : Fin 2 → ℝ} (h : score 1 < score 0) :
    scoreRankingPerm score = 1 := by
  have hsort : (1 : Equiv.Perm (Fin 2)) = Tuple.sortDesc score := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [h.le]
    · fin_cases i <;> fin_cases j <;> simp_all [h.ne']
  rw [scoreRankingPerm, ← hsort]
  rfl

/-- On two documents, when `score 0 < score 1`, `scoreRankingPerm score = Equiv.swap 0 1`. -/
theorem scoreRankingPerm_fin_two_of_lt {score : Fin 2 → ℝ} (h : score 0 < score 1) :
    scoreRankingPerm score = Equiv.swap 0 1 := by
  have hsort : Equiv.swap (0 : Fin 2) 1 = Tuple.sortDesc score := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [h.le]
    · fin_cases i <;> fin_cases j <;> simp_all
  rw [scoreRankingPerm, ← hsort]
  simp

/-- Adaptive-temperature inner-product similarity score
$\langle c, E(Y^{(k)}) \rangle / \tau_{m(k)}$. -/
@[expose] def adaptiveDecoderScore {M N d : ℕ} (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) (τ : Fin M → ℝ) (c : Fin d → ℝ) (k : Fin N) : ℝ :=
  (∑ i : Fin d, c i * E k i) / τ (modOf k)

/-- Adaptive-temperature ranking decoder
$g_{\boldsymbol{\tau}}(c) = \mathrm{arg\,sort}_k \langle c, E(Y^{(k)}) \rangle / \tau_{m(k)}$. -/
@[expose] def adaptiveRankingDecoder {M N d : ℕ} (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) (τ : Fin M → ℝ) (c : Fin d → ℝ) : Equiv.Perm (Fin N) :=
  scoreRankingPerm (adaptiveDecoderScore E modOf τ c)

/-- Under identically zero corpus embeddings `E ≡ 0`, the adaptive ranking decoder returns the
constant tie-breaking permutation `1`, independent of the codeword `c` and temperatures `τ`. -/
@[simp]
theorem adaptiveRankingDecoder_zero_embed {M N d : ℕ} (modOf : Fin N → Fin M) (τ : Fin M → ℝ)
    (c : Fin d → ℝ) :
    adaptiveRankingDecoder (fun _ _ ↦ (0 : ℝ)) modOf τ c = 1 := by
  rw [adaptiveRankingDecoder]
  have h0 : adaptiveDecoderScore (fun _ _ ↦ (0 : ℝ)) modOf τ c = fun _ ↦ 0 := by
    ext k
    simp [adaptiveDecoderScore]
  rw [h0, scoreRankingPerm_zero]

end ScoreDecoders

end Papers.arxiv_2509_11054

end
