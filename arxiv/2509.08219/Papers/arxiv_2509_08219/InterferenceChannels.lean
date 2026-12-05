module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Jiyoung
   Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae, "Enhancing Sum Capacity via Quantum and
   No-Signaling Cooperation Between Transmitters", arXiv:2509.08219v3,
   https://arxiv.org/abs/2509.08219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08219.Cooperation
public import Papers.arxiv_2509_08219.GameChannels

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Memoryless Interference and Multiple-Access Channels with Cooperation

Communication models, capacity regions, sum capacities, classical-cooperation equivalence, and
product-input MAC upper bounds from Sections II-A (`Remark 1`), II-B, III-B1, and III-C1
(`Lemma 2`) of Nam, Park, Yun, Rai, Lee, and Bae (`arXiv:2509.08219v3`):

1. **DM-IC and DM-MAC codes (`Sections II-A, II-B, Remark 1`)**: deterministic block codes
   `ICBlockCode` and `MACBlockCode`, cooperative block codes `CoopICBlockCode` and
   `CoopMACBlockCode` with encoders in `cooperationSet r`, joint average block error probabilities
   `icAvgBlockError` and `macAvgBlockError`, achievable rate tuples, capacity regions
   `icCapacityRegion` / `coopICCapacityRegion` / `macCapacityRegion` / `coopMACCapacityRegion`,
   and sum capacities `icSumCapacity` / `coopICSumCapacity` / `macSumCapacity` /
   `coopMACSumCapacity`, together with the IC-to-MAC embedding (`Remark 1`).
2. **Classical cooperation equivalence (`Section III-C1`, `Lemma 2`)**:
   `coopICCapacityRegion_classical_eq` ($\mathcal{C}^{\mathrm{C}}(W) = \mathcal{C}(W)$),
   `coopICSumCapacity_classical_eq` ($\mathcal{C}_s^{\mathrm{C}}(W) = \mathcal{C}_s(W)$), and the
   corresponding MAC identities.
3. **Single-letter Fano bound and MAC product upper bound (`Section III-C1`)**:
   multi-letter Fano inequality `one_sub_macAvgBlockError_mul_sum_logb_le` on product-encoded
   inputs, product-input MAC sum capacity `macProductSumCapacity` ($\overline{\mathcal{C}_s}$),
   and `icSumCapacity_le_macProductSumCapacity`, plus closed-form `maxWinSumRate` formulas
   for the Section III-B1 binary uniform-noise channels.

## Main declarations

- `Papers.arxiv_2509_08219.ICBlockCode`,
  `Papers.arxiv_2509_08219.CoopICBlockCode`,
  `Papers.arxiv_2509_08219.icAvgBlockError`,
  `Papers.arxiv_2509_08219.IsAchievableICRate`,
  `Papers.arxiv_2509_08219.IsAchievableCoopICRate`,
  `Papers.arxiv_2509_08219.icCapacityRegion`,
  `Papers.arxiv_2509_08219.coopICCapacityRegion`,
  `Papers.arxiv_2509_08219.icSumCapacity`,
  `Papers.arxiv_2509_08219.coopICSumCapacity`.
- `Papers.arxiv_2509_08219.MACBlockCode`,
  `Papers.arxiv_2509_08219.CoopMACBlockCode`,
  `Papers.arxiv_2509_08219.macAvgBlockError`,
  `Papers.arxiv_2509_08219.macCapacityRegion`,
  `Papers.arxiv_2509_08219.coopMACCapacityRegion`,
  `Papers.arxiv_2509_08219.macSumCapacity`,
  `Papers.arxiv_2509_08219.coopMACSumCapacity`,
  `Papers.arxiv_2509_08219.icSumCapacity_le_macSumCapacity`,
  `Papers.arxiv_2509_08219.coopICSumCapacity_le_coopMACSumCapacity`.
- `Papers.arxiv_2509_08219.coopICCapacityRegion_classical_eq`,
  `Papers.arxiv_2509_08219.coopICSumCapacity_classical_eq`,
  `Papers.arxiv_2509_08219.coopMACCapacityRegion_classical_eq`,
  `Papers.arxiv_2509_08219.coopMACSumCapacity_classical_eq`.
- `Papers.arxiv_2509_08219.one_sub_macAvgBlockError_mul_sum_logb_le`,
  `Papers.arxiv_2509_08219.macProductSumCapacity`,
  `Papers.arxiv_2509_08219.icSumCapacity_le_macProductSumCapacity`,
  `Papers.arxiv_2509_08219.uniformNoiseGameChannel_binary_maxWinSumRate`,
  `Papers.arxiv_2509_08219.noiselessUniformGameChannel_binary_maxWinSumRate`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section II-A (DM-IC block codes, average error, capacity region, sum capacity, and Remark 1
  IC-to-MAC identification): `ICBlockCode`, `icAvgBlockError`, `IsAchievableICRate`,
  `icCapacityRegion`, `icSumCapacity`, `MACBlockCode`, `CoopMACBlockCode`, `macAvgBlockError`,
  `macCapacityRegion`, `coopMACCapacityRegion`, `macSumCapacity`, `coopMACSumCapacity`,
  `icSumCapacity_le_macSumCapacity`, `coopICSumCapacity_le_coopMACSumCapacity`.
- Section II-B (cooperative block codes, $r$-capacity region, $r$-sum capacity):
  `CoopICBlockCode`, `IsAchievableCoopICRate`, `coopICCapacityRegion`, `coopICSumCapacity`.
- Section III-C1, Lemma 2: `coopICCapacityRegion_classical_eq`,
  `coopICSumCapacity_classical_eq`, `coopMACCapacityRegion_classical_eq`,
  `coopMACSumCapacity_classical_eq`.
- Section III-C1 (product-input MAC upper bound used in Proposition 1) and Section III-B1
  (binary uniform-noise channel winning sum rates): `macProductSumCapacity`,
  `icSumCapacity_le_macProductSumCapacity`, `uniformNoiseGameChannel_binary_maxWinSumRate`,
  `noiselessUniformGameChannel_binary_maxWinSumRate`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2509_08219

/-! ### 1. Deterministic and cooperative block codes for DM-ICs and DM-MACs -/

section CodesAndCapacities

/-- Deterministic `(n, M)` block code for a $K$-party discrete memoryless interference channel
from `∀ i : ι, X i` to `∀ i : ι, Y i`, with local encoders `Fin (M i) → (Fin n → X i)` and local
decoders `(Fin n → Y i) → Option (Fin (M i))` (`none` represents the error symbol $e$). -/
@[ext]
structure ICBlockCode {ι : Type*} (X Y : ι → Type*) (n : ℕ) (M : ι → ℕ) where
  /-- Local deterministic encoder at transmitter `i`. -/
  encoder : ∀ i : ι, Fin (M i) → (Fin n → X i)
  /-- Local decoder at receiver `i`, returning `some m_i` or `none` (error symbol). -/
  decoder : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))

/-- Cooperative `(n, M, r)` block code for a $K$-party DM-IC, where the joint stochastic encoder
belongs to `cooperationSet r` and receivers use local decoders. -/
@[ext]
structure CoopICBlockCode {ι : Type*} [Fintype ι] [DecidableEq ι] (r : CooperationType)
    (X Y : ι → Type*) [∀ i, Fintype (X i)] (n : ℕ) (M : ι → ℕ) where
  /-- Joint cooperative stochastic encoder mapping message tuples to codeword tuples. -/
  encoder : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i)
  /-- Membership of the joint encoder in the cooperation class `cooperationSet r`. -/
  encoder_mem : encoder ∈ cooperationSet r
  /-- Local decoder at receiver `i`. -/
  decoder : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))

/-- Every deterministic `ICBlockCode` defines a classical cooperative `CoopICBlockCode`. -/
def ICBlockCode.toCoopClassical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] {n : ℕ} {M : ι → ℕ} (C : ICBlockCode X Y n M) :
    CoopICBlockCode .classical X Y n M where
  encoder := deterministicStrategy C.encoder
  encoder_mem := isClassicalCooperation_of_deterministic C.encoder
  decoder := C.decoder

/-- Deterministic `(n, M)` block code for a $K$-party discrete memoryless multiple-access channel
from `∀ i : ι, X i` to `Ytilde`, with local encoders and a single joint decoder. -/
@[ext]
structure MACBlockCode {ι : Type*} (X : ι → Type*) (Ytilde : Type*) (n : ℕ) (M : ι → ℕ) where
  /-- Local deterministic encoder at transmitter `i`. -/
  encoder : ∀ i : ι, Fin (M i) → (Fin n → X i)
  /-- Joint decoder at the common receiver. -/
  decoder : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))

/-- Cooperative `(n, M, r)` block code for a $K$-party DM-MAC with cooperative encoder in
`cooperationSet r` and a single joint decoder. -/
@[ext]
structure CoopMACBlockCode {ι : Type*} [Fintype ι] [DecidableEq ι] (r : CooperationType)
    (X : ι → Type*) [∀ i, Fintype (X i)] (Ytilde : Type*) (n : ℕ) (M : ι → ℕ) where
  /-- Joint cooperative stochastic encoder. -/
  encoder : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i)
  /-- Membership of the joint encoder in `cooperationSet r`. -/
  encoder_mem : encoder ∈ cooperationSet r
  /-- Joint decoder at the common receiver. -/
  decoder : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))

/-- Every deterministic `MACBlockCode` defines a classical cooperative `CoopMACBlockCode`. -/
def MACBlockCode.toCoopClassical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {Ytilde : Type*} {n : ℕ} {M : ι → ℕ}
    (C : MACBlockCode X Ytilde n M) :
    CoopMACBlockCode .classical X Ytilde n M where
  encoder := deterministicStrategy C.encoder
  encoder_mem := isClassicalCooperation_of_deterministic C.encoder
  decoder := C.decoder

/-- Joint decoder on `Fin n → ∀ i, Y i` induced by a family of local IC decoders. -/
def macDecoderOfIC {ι : Type*} {Y : ι → Type*} {n : ℕ} {M : ι → ℕ}
    (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i)))
    (y : Fin n → ∀ i : ι, Y i) : Option (∀ i : ι, Fin (M i)) := by
  classical
  exact if h : ∀ i : ι, (dec i (fun j ↦ y j i)).isSome then
    some (fun i ↦ (dec i (fun j ↦ y j i)).get (h i))
  else none

/-- `macDecoderOfIC dec y ≠ some m` holds if and only if at least one local decoder errs. -/
theorem macDecoderOfIC_ne_some_iff {ι : Type*} {Y : ι → Type*} {n : ℕ}
    {M : ι → ℕ} (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i)))
    (y : Fin n → ∀ i : ι, Y i) (m : ∀ i : ι, Fin (M i)) :
    macDecoderOfIC dec y ≠ some m ↔ ∃ i : ι, dec i (fun j ↦ y j i) ≠ some (m i) := by
  classical
  dsimp [macDecoderOfIC]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ Option.get_of_eq_some (h i) (hall i))
    · rintro ⟨i, hi⟩ heq
      exact hi ((Option.some_get (h i)).symm.trans (congrArg some (congrFun heq i)))
  · push Not at h
    rcases h with ⟨i, hi⟩
    have hnone : dec i (fun j ↦ y j i) = none := Option.not_isSome_iff_eq_none.mp hi
    simp only [not_false_eq_true, true_iff]
    exact ⟨i, by simp [hnone]⟩

section ErrorAndAchievability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Uniform-message average joint block decoding error probability $\Pr(M_{[K]} \neq \hat{M}_{[K]})$
for a DM-MAC `W` under cooperative encoder `enc` and joint decoder `dec`. -/
def macAvgBlockError {Ytilde : Type*} [Fintype Ytilde] {n : ℕ} {M : ι → ℕ}
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde)
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) : ℝ :=
  (∑ m : ∀ i, Fin (M i), ∑ x : ∀ i, Fin n → X i, ∑ y : Fin n → Ytilde,
    @ite ℝ (dec y ≠ some m) (Classical.propDecidable _)
      ((enc m x).toReal * (dmcExtend n W (fun j i ↦ x i j) y).toReal) 0) /
    (Fintype.card (∀ i, Fin (M i)) : ℝ)

/-- Definitional expansion of `macAvgBlockError`. -/
theorem macAvgBlockError_def {Ytilde : Type*} [Fintype Ytilde] {n : ℕ} {M : ι → ℕ}
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde)
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) :
    macAvgBlockError W enc dec =
      (∑ m : ∀ i, Fin (M i), ∑ x : ∀ i, Fin n → X i, ∑ y : Fin n → Ytilde,
        @ite ℝ (dec y ≠ some m) (Classical.propDecidable _)
          ((enc m x).toReal * (dmcExtend n W (fun j i ↦ x i j) y).toReal) 0) /
        (Fintype.card (∀ i, Fin (M i)) : ℝ) := rfl

/-- Uniform-message average joint block decoding error probability $\Pr(M_{[K]} \neq \hat{M}_{[K]})$
for a DM-IC `W` under cooperative encoder `enc` and local decoders `dec`. -/
def icAvgBlockError {Y : ι → Type*} [∀ i, Fintype (Y i)] {n : ℕ} {M : ι → ℕ}
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))) : ℝ :=
  (∑ m : ∀ i, Fin (M i), ∑ x : ∀ i, Fin n → X i, ∑ y : Fin n → ∀ i, Y i,
    @ite ℝ (∃ i : ι, dec i (fun j ↦ y j i) ≠ some (m i)) (Classical.propDecidable _)
      ((enc m x).toReal * (dmcExtend n W (fun j i ↦ x i j) y).toReal) 0) /
    (Fintype.card (∀ i, Fin (M i)) : ℝ)

/-- Definitional expansion of `icAvgBlockError`. -/
theorem icAvgBlockError_def {Y : ι → Type*} [∀ i, Fintype (Y i)] {n : ℕ} {M : ι → ℕ}
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))) :
    icAvgBlockError W enc dec =
      (∑ m : ∀ i, Fin (M i), ∑ x : ∀ i, Fin n → X i, ∑ y : Fin n → ∀ i, Y i,
        @ite ℝ (∃ i : ι, dec i (fun j ↦ y j i) ≠ some (m i)) (Classical.propDecidable _)
          ((enc m x).toReal * (dmcExtend n W (fun j i ↦ x i j) y).toReal) 0) /
        (Fintype.card (∀ i, Fin (M i)) : ℝ) := rfl

/-- `icAvgBlockError W enc dec` coincides with `macAvgBlockError W enc (macDecoderOfIC dec)`. -/
theorem icAvgBlockError_eq_macAvgBlockError {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {n : ℕ} {M : ι → ℕ}
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))) :
    icAvgBlockError W enc dec = macAvgBlockError W enc (macDecoderOfIC dec) := by
  rw [icAvgBlockError, macAvgBlockError]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff := macDecoderOfIC_ne_some_iff dec y m
  by_cases h : macDecoderOfIC dec y ≠ some m
  · have h' : ∃ i : ι, dec i (fun j ↦ y j i) ≠ some (m i) := hiff.mp h
    simp [h, h']
  · have h' : ¬ ∃ i : ι, dec i (fun j ↦ y j i) ≠ some (m i) := fun hx ↦ h (hiff.mpr hx)
    simp [h, h']

/-- `macAvgBlockError` is always nonnegative. -/
theorem macAvgBlockError_nonneg {Ytilde : Type*} [Fintype Ytilde] {n : ℕ} {M : ι → ℕ}
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde)
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) :
    0 ≤ macAvgBlockError W enc dec := by
  rw [macAvgBlockError]
  refine div_nonneg (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs <;> positivity

/-- `icAvgBlockError` is always nonnegative. -/
theorem icAvgBlockError_nonneg {Y : ι → Type*} [∀ i, Fintype (Y i)] {n : ℕ} {M : ι → ℕ}
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))) :
    0 ≤ icAvgBlockError W enc dec := by
  rw [icAvgBlockError_eq_macAvgBlockError]; exact macAvgBlockError_nonneg W enc _

/-- When `∀ i, 0 < M i`, `macAvgBlockError W enc dec ≤ 1`. -/
theorem macAvgBlockError_le_one {Ytilde : Type*} [Fintype Ytilde] {n : ℕ} {M : ι → ℕ}
    (hM : ∀ i, 0 < M i) (W : DiscreteChannel (∀ i : ι, X i) Ytilde)
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) :
    macAvgBlockError W enc dec ≤ 1 := by
  have _ : ∀ i, Nonempty (Fin (M i)) := fun i ↦ ⟨0, hM i⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (∀ i, Fin (M i)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [macAvgBlockError, div_le_one hcard_pos]
  calc (∑ m : ∀ i, Fin (M i), ∑ x : ∀ i, Fin n → X i, ∑ y : Fin n → Ytilde,
        @ite ℝ (dec y ≠ some m) (Classical.propDecidable _)
          ((enc m x).toReal * (dmcExtend n W (fun j i ↦ x i j) y).toReal) 0)
      ≤ ∑ m : ∀ i, Fin (M i), ∑ x : ∀ i, Fin n → X i, ∑ y : Fin n → Ytilde,
          (enc m x).toReal * (dmcExtend n W (fun j i ↦ x i j) y).toReal :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          split_ifs <;> [exact le_rfl; positivity]
    _ = (Fintype.card (∀ i, Fin (M i)) : ℝ) := by
        have hy_sum : ∀ m : ∀ i, Fin (M i), ∀ x : ∀ i, Fin n → X i,
            (∑ y : Fin n → Ytilde, (enc m x).toReal * (dmcExtend n W (fun j i ↦ x i j) y).toReal) =
              (enc m x).toReal := fun m x ↦ by
          rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        simp_rw [hy_sum, PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one]

/-- When `∀ i, 0 < M i`, `icAvgBlockError W enc dec ≤ 1`. -/
theorem icAvgBlockError_le_one {Y : ι → Type*} [∀ i, Fintype (Y i)] {n : ℕ} {M : ι → ℕ}
    (hM : ∀ i, 0 < M i) (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (enc : DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → X i))
    (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))) :
    icAvgBlockError W enc dec ≤ 1 := by
  rw [icAvgBlockError_eq_macAvgBlockError]; exact macAvgBlockError_le_one hM W enc _

/-- Simplification of `macAvgBlockError` under a deterministic product encoder
`deterministicStrategy f`. -/
theorem macAvgBlockError_deterministicStrategy {Ytilde : Type*} [Fintype Ytilde] {n : ℕ}
    {M : ι → ℕ} (W : DiscreteChannel (∀ i : ι, X i) Ytilde)
    (f : ∀ i : ι, Fin (M i) → (Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) :
    macAvgBlockError W (deterministicStrategy f) dec =
      (∑ m : ∀ i, Fin (M i), ∑ y : Fin n → Ytilde,
        @ite ℝ (dec y ≠ some m) (Classical.propDecidable _)
          (dmcExtend n W (fun j i ↦ f i (m i) j) y).toReal 0) /
        (Fintype.card (∀ i, Fin (M i)) : ℝ) := by
  rw [macAvgBlockError]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single (fun i ↦ f i (m i))]
  · simp only [deterministicStrategy_apply, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
      one_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> rfl
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs <;> simp [deterministicStrategy_apply, PMF.pure_apply, hx]
  · intro hx; exact False.elim (hx (Finset.mem_univ _))

/-- Simplification of `icAvgBlockError` under a deterministic product encoder
`deterministicStrategy f`. -/
theorem icAvgBlockError_deterministicStrategy {Y : ι → Type*} [∀ i, Fintype (Y i)] {n : ℕ}
    {M : ι → ℕ} (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (f : ∀ i : ι, Fin (M i) → (Fin n → X i))
    (dec : ∀ i : ι, (Fin n → Y i) → Option (Fin (M i))) :
    icAvgBlockError W (deterministicStrategy f) dec =
      (∑ m : ∀ i, Fin (M i), ∑ y : Fin n → ∀ i, Y i,
        @ite ℝ (∃ i : ι, dec i (fun j ↦ y j i) ≠ some (m i)) (Classical.propDecidable _)
          (dmcExtend n W (fun j i ↦ f i (m i) j) y).toReal 0) /
        (Fintype.card (∀ i, Fin (M i)) : ℝ) := by
  rw [icAvgBlockError_eq_macAvgBlockError, macAvgBlockError_deterministicStrategy]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff := macDecoderOfIC_ne_some_iff dec y m
  by_cases h : macDecoderOfIC dec y ≠ some m
  · have h' := hiff.mp h; simp [h, h']
  · have h' : ¬ ∃ i : ι, dec i (fun j ↦ y j i) ≠ some (m i) := fun hx ↦ h (hiff.mpr hx)
    simp [h, h']

/-- A nonnegative rate tuple `R : ι → ℝ` is achievable over DM-IC `W` without cooperation. -/
def IsAchievableICRate {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) (R : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ R i) ∧
    ∃ (M : ℕ → ι → ℕ) (C : ∀ n, ICBlockCode X Y n (M n)),
      (∀ n, 1 ≤ n → ∀ i, 1 ≤ M n i ∧ R i ≤ Real.logb 2 (M n i) / (n : ℝ)) ∧
        Filter.Tendsto
          (fun n ↦ icAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder)
          Filter.atTop (nhds 0)

/-- A nonnegative rate tuple `R : ι → ℝ` is `r`-achievable over DM-IC `W` with cooperation
class `r`. -/
def IsAchievableCoopICRate {Y : ι → Type*} [∀ i, Fintype (Y i)] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) (R : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ R i) ∧
    ∃ (M : ℕ → ι → ℕ) (C : ∀ n, CoopICBlockCode r X Y n (M n)),
      (∀ n, 1 ≤ n → ∀ i, 1 ≤ M n i ∧ R i ≤ Real.logb 2 (M n i) / (n : ℝ)) ∧
        Filter.Tendsto
          (fun n ↦ icAvgBlockError W (C n).encoder (C n).decoder)
          Filter.atTop (nhds 0)

/-- Capacity region $\mathcal{C}(W)$ of a DM-IC `W` without transmitter cooperation. -/
def icCapacityRegion {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) : Set (ι → ℝ) :=
  closure {R : ι → ℝ | IsAchievableICRate W R}

/-- Cooperative `r`-capacity region $\mathcal{C}^r(W)$ of a DM-IC `W`. -/
def coopICCapacityRegion {Y : ι → Type*} [∀ i, Fintype (Y i)] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) : Set (ι → ℝ) :=
  closure {R : ι → ℝ | IsAchievableCoopICRate r W R}

/-- Sum capacity $\mathcal{C}_s(W) = \sup \{\sum_i R_i : R \in \mathcal{C}(W)\}$ of a DM-IC `W`. -/
def icSumCapacity {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) : ℝ :=
  sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' icCapacityRegion W)

/-- Cooperative `r`-sum capacity $\mathcal{C}_s^r(W)$ of a DM-IC `W`. -/
def coopICSumCapacity {Y : ι → Type*} [∀ i, Fintype (Y i)] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) : ℝ :=
  sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopICCapacityRegion r W)

/-- A nonnegative rate tuple `R : ι → ℝ` is achievable over DM-MAC `W` without cooperation. -/
def IsAchievableMACRate {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) (R : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ R i) ∧
    ∃ (M : ℕ → ι → ℕ) (C : ∀ n, MACBlockCode X Ytilde n (M n)),
      (∀ n, 1 ≤ n → ∀ i, 1 ≤ M n i ∧ R i ≤ Real.logb 2 (M n i) / (n : ℝ)) ∧
        Filter.Tendsto
          (fun n ↦ macAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder)
          Filter.atTop (nhds 0)

/-- A nonnegative rate tuple `R : ι → ℝ` is `r`-achievable over DM-MAC `W` with cooperation class
`r`. -/
def IsAchievableCoopMACRate {Ytilde : Type*} [Fintype Ytilde] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) (R : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ R i) ∧
    ∃ (M : ℕ → ι → ℕ) (C : ∀ n, CoopMACBlockCode r X Ytilde n (M n)),
      (∀ n, 1 ≤ n → ∀ i, 1 ≤ M n i ∧ R i ≤ Real.logb 2 (M n i) / (n : ℝ)) ∧
        Filter.Tendsto
          (fun n ↦ macAvgBlockError W (C n).encoder (C n).decoder)
          Filter.atTop (nhds 0)

/-- Capacity region $\mathcal{C}^{\mathrm{MAC}}(W)$ of a DM-MAC `W`. -/
def macCapacityRegion {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) : Set (ι → ℝ) :=
  closure {R : ι → ℝ | IsAchievableMACRate W R}

/-- Cooperative `r`-capacity region $\mathcal{C}^{\mathrm{MAC}, r}(W)$ of a DM-MAC `W`. -/
def coopMACCapacityRegion {Ytilde : Type*} [Fintype Ytilde] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) : Set (ι → ℝ) :=
  closure {R : ι → ℝ | IsAchievableCoopMACRate r W R}

/-- Sum capacity $\mathcal{C}_s^{\mathrm{MAC}}(W)$ of a DM-MAC `W`. -/
def macSumCapacity {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) : ℝ :=
  sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' macCapacityRegion W)

/-- Cooperative `r`-sum capacity $\mathcal{C}_s^{\mathrm{MAC}, r}(W)$ of a DM-MAC `W`. -/
def coopMACSumCapacity {Ytilde : Type*} [Fintype Ytilde] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) : ℝ :=
  sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopMACCapacityRegion r W)

/-- Definitional expansion of `icCapacityRegion`. -/
theorem icCapacityRegion_def {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    icCapacityRegion W = closure {R : ι → ℝ | IsAchievableICRate W R} := rfl

/-- Definitional expansion of `coopICCapacityRegion`. -/
theorem coopICCapacityRegion_def {Y : ι → Type*} [∀ i, Fintype (Y i)] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    coopICCapacityRegion r W = closure {R : ι → ℝ | IsAchievableCoopICRate r W R} := rfl

/-- Definitional expansion of `icSumCapacity`. -/
theorem icSumCapacity_def {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    icSumCapacity W = sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' icCapacityRegion W) := rfl

/-- Definitional expansion of `coopICSumCapacity`. -/
theorem coopICSumCapacity_def {Y : ι → Type*} [∀ i, Fintype (Y i)] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    coopICSumCapacity r W = sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopICCapacityRegion r W) := rfl

/-- Definitional expansion of `macCapacityRegion`. -/
theorem macCapacityRegion_def {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    macCapacityRegion W = closure {R : ι → ℝ | IsAchievableMACRate W R} := rfl

/-- Definitional expansion of `coopMACCapacityRegion`. -/
theorem coopMACCapacityRegion_def {Ytilde : Type*} [Fintype Ytilde] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    coopMACCapacityRegion r W = closure {R : ι → ℝ | IsAchievableCoopMACRate r W R} := rfl

/-- Definitional expansion of `macSumCapacity`. -/
theorem macSumCapacity_def {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    macSumCapacity W = sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' macCapacityRegion W) := rfl

/-- Definitional expansion of `coopMACSumCapacity`. -/
theorem coopMACSumCapacity_def {Ytilde : Type*} [Fintype Ytilde] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    coopMACSumCapacity r W =
      sSup ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopMACCapacityRegion r W) := rfl

/-- Zero rate tuple is achievable over any DM-IC with nonempty input alphabets. -/
theorem isAchievableICRate_zero {Y : ι → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    IsAchievableICRate W 0 := by
  classical
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ 1, fun n ↦
    ⟨fun i _ _ ↦ Classical.arbitrary (X i), fun _ _ ↦ some 0⟩, fun n _ i ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have hzero : ∀ n, icAvgBlockError W
      (deterministicStrategy (fun i (_ : Fin 1) (_ : Fin n) ↦ Classical.arbitrary (X i)))
      (fun _ _ ↦ some 0) = 0 := fun n ↦ by
    rw [icAvgBlockError_deterministicStrategy]
    have hnum : (∑ m : ∀ _ : ι, Fin 1, ∑ y : Fin n → ∀ i, Y i,
        @ite ℝ (∃ i : ι, (some (0 : Fin 1) : Option (Fin 1)) ≠ some (m i))
          (Classical.propDecidable _)
          (dmcExtend n W (fun (_ : Fin n) (i : ι) ↦
            Classical.arbitrary (X i)) y).toReal 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hno : ¬ ∃ i : ι, (some (0 : Fin 1) : Option (Fin 1)) ≠ some (m i) := by
        push Not; intro i; exact congrArg some (Subsingleton.elim 0 (m i))
      exact (@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦
        absurd h hno
    rw [hnum, zero_div]
  simp_rw [hzero]
  exact tendsto_const_nhds

/-- Zero rate tuple is `r`-achievable over any DM-IC with nonempty input alphabets. -/
theorem isAchievableCoopICRate_zero {Y : ι → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
    (r : CooperationType) (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    IsAchievableCoopICRate r W 0 := by
  obtain ⟨h0, M, C, hM, ht⟩ := isAchievableICRate_zero W
  refine ⟨h0, M, fun n ↦ {
    encoder := deterministicStrategy (C n).encoder
    encoder_mem := cooperationSet_mono (a := .classical) (b := r) (by cases r <;> decide)
      (isClassicalCooperation_of_deterministic (C n).encoder)
    decoder := (C n).decoder
  }, hM, ht⟩

/-- Zero rate tuple is achievable over any DM-MAC with nonempty input alphabets. -/
theorem isAchievableMACRate_zero {Ytilde : Type*} [Fintype Ytilde] [∀ i, Nonempty (X i)]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    IsAchievableMACRate W 0 := by
  classical
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ 1, fun n ↦
    { encoder := fun i (_ : Fin 1) (_ : Fin n) ↦ Classical.arbitrary (X i)
      decoder := fun _ ↦ some 0 }, fun n _ i ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have hzero : ∀ n, macAvgBlockError W
      (deterministicStrategy (fun i (_ : Fin 1) (_ : Fin n) ↦ Classical.arbitrary (X i)))
      (fun _ ↦ some 0) = 0 := fun n ↦ by
    rw [macAvgBlockError_deterministicStrategy]
    have hnum : (∑ m : ∀ _ : ι, Fin 1, ∑ y : Fin n → Ytilde,
        @ite ℝ ((some (0 : ∀ _ : ι, Fin 1) : Option (∀ _ : ι, Fin 1)) ≠ some m)
          (Classical.propDecidable _)
          (dmcExtend n W (fun (_ : Fin n) (i : ι) ↦
            Classical.arbitrary (X i)) y).toReal 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hno : ¬ ((some (0 : ∀ _ : ι, Fin 1) : Option (∀ _ : ι, Fin 1)) ≠ some m) := by
        push Not; exact congrArg some (Subsingleton.elim _ _)
      exact (@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦
        absurd h hno
    rw [hnum, zero_div]
  simp_rw [hzero]
  exact tendsto_const_nhds

/-- Zero rate tuple is `r`-achievable over any DM-MAC with nonempty input alphabets. -/
theorem isAchievableCoopMACRate_zero {Ytilde : Type*} [Fintype Ytilde] [∀ i, Nonempty (X i)]
    (r : CooperationType) (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    IsAchievableCoopMACRate r W 0 := by
  obtain ⟨h0, M, C, hM, ht⟩ := isAchievableMACRate_zero W
  refine ⟨h0, M, fun n ↦
    { encoder := deterministicStrategy (C n).encoder
      encoder_mem := cooperationSet_mono (a := .classical) (b := r) (by cases r <;> decide)
        (isClassicalCooperation_of_deterministic (C n).encoder)
      decoder := (C n).decoder }, hM, ht⟩

/-- Monotonicity of `IsAchievableCoopICRate` in the cooperation class `r`. -/
theorem IsAchievableCoopICRate.mono {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {r₁ r₂ : CooperationType} (hr : r₁ ≤ r₂)
    {W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)} {R : ι → ℝ}
    (hR : IsAchievableCoopICRate r₁ W R) : IsAchievableCoopICRate r₂ W R := by
  obtain ⟨h0, M, C, hM, ht⟩ := hR
  exact ⟨h0, M, fun n ↦ {
    encoder := (C n).encoder
    encoder_mem := cooperationSet_mono hr (C n).encoder_mem
    decoder := (C n).decoder
  }, hM, ht⟩

/-- Monotonicity of `coopICCapacityRegion` in `r`. -/
theorem coopICCapacityRegion_mono {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {r₁ r₂ : CooperationType} (hr : r₁ ≤ r₂)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    coopICCapacityRegion r₁ W ⊆ coopICCapacityRegion r₂ W :=
  closure_mono fun _ hR ↦ hR.mono hr

/-- Monotonicity of `coopICSumCapacity` in `r` when `coopICCapacityRegion r₂ W` is sum-bounded. -/
theorem coopICSumCapacity_mono {Y : ι → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
    {r₁ r₂ : CooperationType} (hr : r₁ ≤ r₂)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (hbdd : BddAbove ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopICCapacityRegion r₂ W)) :
    coopICSumCapacity r₁ W ≤ coopICSumCapacity r₂ W :=
  csSup_le_csSup hbdd
    ⟨0, ⟨0, subset_closure (isAchievableCoopICRate_zero r₁ W), by simp⟩⟩
    (Set.image_mono (coopICCapacityRegion_mono hr W))

/-! ### 2. Remark 1: Embedding DM-ICs into DM-MACs -/

/-- Every achievable rate tuple for DM-IC `W` is achievable for `W` viewed as a DM-MAC. -/
theorem IsAchievableICRate.isAchievableMACRate {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)} {R : ι → ℝ}
    (hR : IsAchievableICRate W R) : IsAchievableMACRate W R := by
  obtain ⟨h0, M, C, hM, ht⟩ := hR
  refine ⟨h0, M, fun n ↦ {
    encoder := (C n).encoder
    decoder := macDecoderOfIC (C n).decoder
  }, hM, ?_⟩
  simpa only [icAvgBlockError_eq_macAvgBlockError] using ht

/-- Every `r`-achievable rate tuple for DM-IC `W` is `r`-achievable for `W` viewed as a DM-MAC. -/
theorem IsAchievableCoopICRate.isAchievableCoopMACRate {Y : ι → Type*} [∀ i, Fintype (Y i)]
    {r : CooperationType} {W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)} {R : ι → ℝ}
    (hR : IsAchievableCoopICRate r W R) : IsAchievableCoopMACRate r W R := by
  obtain ⟨h0, M, C, hM, ht⟩ := hR
  refine ⟨h0, M, fun n ↦ {
    encoder := (C n).encoder
    encoder_mem := (C n).encoder_mem
    decoder := macDecoderOfIC (C n).decoder
  }, hM, ?_⟩
  simpa only [icAvgBlockError_eq_macAvgBlockError] using ht

/-- `icCapacityRegion W ⊆ macCapacityRegion W`. -/
theorem icCapacityRegion_subset_macCapacityRegion {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    icCapacityRegion W ⊆ macCapacityRegion W :=
  closure_mono fun _ hR ↦ hR.isAchievableMACRate

/-- `coopICCapacityRegion r W ⊆ coopMACCapacityRegion r W`. -/
theorem coopICCapacityRegion_subset_coopMACCapacityRegion {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (r : CooperationType) (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    coopICCapacityRegion r W ⊆ coopMACCapacityRegion r W :=
  closure_mono fun _ hR ↦ hR.isAchievableCoopMACRate

/-- `icSumCapacity W ≤ macSumCapacity W` whenever `macCapacityRegion W` has bounded sum rates. -/
theorem icSumCapacity_le_macSumCapacity {Y : ι → Type*} [∀ i, Fintype (Y i)] [∀ i, Nonempty (X i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (hbdd : BddAbove ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' macCapacityRegion W)) :
    icSumCapacity W ≤ macSumCapacity W :=
  csSup_le_csSup hbdd
    ⟨0, ⟨0, subset_closure (isAchievableICRate_zero W), by simp⟩⟩
    (Set.image_mono (icCapacityRegion_subset_macCapacityRegion W))

/-- `coopICSumCapacity r W ≤ coopMACSumCapacity r W` whenever `coopMACCapacityRegion r W` has
bounded sum rates. -/
theorem coopICSumCapacity_le_coopMACSumCapacity {Y : ι → Type*} [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] (r : CooperationType)
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i))
    (hbdd : BddAbove ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopMACCapacityRegion r W)) :
    coopICSumCapacity r W ≤ coopMACSumCapacity r W :=
  csSup_le_csSup hbdd
    ⟨0, ⟨0, subset_closure (isAchievableCoopICRate_zero r W), by simp⟩⟩
    (Set.image_mono (coopICCapacityRegion_subset_coopMACCapacityRegion r W))

/-! ### 3. Lemma 2: Classical cooperation does not enlarge the capacity region -/

/-- **Lemma 2 (DM-IC achievability)**: a rate tuple is `.classical`-achievable over DM-IC `W` if
and only if it is achievable without cooperation. -/
theorem isAchievableCoopICRate_classical_iff {Y : ι → Type*}
    [∀ i, Fintype (Y i)] (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) (R : ι → ℝ) :
    IsAchievableCoopICRate .classical W R ↔ IsAchievableICRate W R := by
  constructor
  · rintro ⟨h0, M, C, hM, ht⟩
    have hex_det : ∀ n : ℕ, ∃ f : ∀ i : ι, Fin (M n i) → (Fin n → X i),
        icAvgBlockError W (deterministicStrategy f) (C n).decoder ≤
          icAvgBlockError W (C n).encoder (C n).decoder := fun n ↦ by
      let c : (∀ i, Fin (M n i)) → (∀ i, Fin n → X i) → ℝ := fun m x ↦
        (∑ y : Fin n → ∀ i, Y i,
          @ite ℝ (∃ i : ι, (C n).decoder i (fun j ↦ y j i) ≠ some (m i))
            (Classical.propDecidable _)
            (dmcExtend n W (fun j i ↦ x i j) y).toReal 0) /
          (Fintype.card (∀ i, Fin (M n i)) : ℝ)
      obtain ⟨f, hf⟩ := exists_deterministic_le_of_isClassicalCooperation (C n).encoder_mem c
      refine ⟨f, ?_⟩
      have hlhs : (∑ m, c m (fun i ↦ f i (m i))) =
          icAvgBlockError W (deterministicStrategy f) (C n).decoder := by
        rw [icAvgBlockError_deterministicStrategy, Finset.sum_div]
      have hrhs : (∑ m, ∑ x, ((C n).encoder m x).toReal * c m x) =
          icAvgBlockError W (C n).encoder (C n).decoder := by
        rw [icAvgBlockError, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [c]; rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      rw [← hlhs, ← hrhs]
      exact hf
    choose f hf using hex_det
    refine ⟨h0, M, fun n ↦ { encoder := f n, decoder := (C n).decoder }, hM, ?_⟩
    exact squeeze_zero (fun n ↦ icAvgBlockError_nonneg W _ _) hf ht
  · rintro ⟨h0, M, C, hM, ht⟩
    exact ⟨h0, M, fun n ↦ (C n).toCoopClassical, hM, ht⟩

/-- **Lemma 2 (DM-IC capacity region)**: $\mathcal{C}^{\mathrm{C}}(W) = \mathcal{C}(W)$. -/
theorem coopICCapacityRegion_classical_eq {Y : ι → Type*}
    [∀ i, Fintype (Y i)] (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    coopICCapacityRegion .classical W = icCapacityRegion W := by
  simp only [coopICCapacityRegion, icCapacityRegion, isAchievableCoopICRate_classical_iff]

/-- **Lemma 2 (DM-IC sum capacity)**: $\mathcal{C}_s^{\mathrm{C}}(W) = \mathcal{C}_s(W)$. -/
theorem coopICSumCapacity_classical_eq {Y : ι → Type*}
    [∀ i, Fintype (Y i)] (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    coopICSumCapacity .classical W = icSumCapacity W := by
  simp only [coopICSumCapacity, icSumCapacity, coopICCapacityRegion_classical_eq]

/-- **Lemma 2 (DM-MAC achievability)**: a rate tuple is `.classical`-achievable over DM-MAC `W` if
and only if it is achievable without cooperation. -/
theorem isAchievableCoopMACRate_classical_iff {Ytilde : Type*}
    [Fintype Ytilde] (W : DiscreteChannel (∀ i : ι, X i) Ytilde) (R : ι → ℝ) :
    IsAchievableCoopMACRate .classical W R ↔ IsAchievableMACRate W R := by
  constructor
  · rintro ⟨h0, M, C, hM, ht⟩
    have hex_det : ∀ n : ℕ, ∃ f : ∀ i : ι, Fin (M n i) → (Fin n → X i),
        macAvgBlockError W (deterministicStrategy f) (C n).decoder ≤
          macAvgBlockError W (C n).encoder (C n).decoder := fun n ↦ by
      let c : (∀ i, Fin (M n i)) → (∀ i, Fin n → X i) → ℝ := fun m x ↦
        (∑ y : Fin n → Ytilde,
          @ite ℝ ((C n).decoder y ≠ some m) (Classical.propDecidable _)
            (dmcExtend n W (fun j i ↦ x i j) y).toReal 0) /
          (Fintype.card (∀ i, Fin (M n i)) : ℝ)
      obtain ⟨f, hf⟩ := exists_deterministic_le_of_isClassicalCooperation (C n).encoder_mem c
      refine ⟨f, ?_⟩
      have hlhs : (∑ m, c m (fun i ↦ f i (m i))) =
          macAvgBlockError W (deterministicStrategy f) (C n).decoder := by
        rw [macAvgBlockError_deterministicStrategy, Finset.sum_div]
      have hrhs : (∑ m, ∑ x, ((C n).encoder m x).toReal * c m x) =
          macAvgBlockError W (C n).encoder (C n).decoder := by
        rw [macAvgBlockError, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [c]; rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      rw [← hlhs, ← hrhs]
      exact hf
    choose f hf using hex_det
    refine ⟨h0, M, fun n ↦ { encoder := f n, decoder := (C n).decoder }, hM, ?_⟩
    exact squeeze_zero (fun n ↦ macAvgBlockError_nonneg W _ _) hf ht
  · rintro ⟨h0, M, C, hM, ht⟩
    exact ⟨h0, M, fun n ↦ (C n).toCoopClassical, hM, ht⟩

/-- **Lemma 2 (DM-MAC capacity region)**:
$\mathcal{C}^{\mathrm{MAC}, \mathrm{C}}(W) = \mathcal{C}^{\mathrm{MAC}}(W)$. -/
theorem coopMACCapacityRegion_classical_eq {Ytilde : Type*}
    [Fintype Ytilde] (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    coopMACCapacityRegion .classical W = macCapacityRegion W := by
  simp only [coopMACCapacityRegion, macCapacityRegion, isAchievableCoopMACRate_classical_iff]

/-- **Lemma 2 (DM-MAC sum capacity)**:
$\mathcal{C}_s^{\mathrm{MAC}, \mathrm{C}}(W) = \mathcal{C}_s^{\mathrm{MAC}}(W)$. -/
theorem coopMACSumCapacity_classical_eq {Ytilde : Type*}
    [Fintype Ytilde] (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    coopMACSumCapacity .classical W = macSumCapacity W := by
  simp only [coopMACSumCapacity, macSumCapacity, coopMACCapacityRegion_classical_eq]

/-! ### 4. Multi-letter Fano bound on product-encoded inputs and MAC product upper bound -/

/-- **Multi-letter Fano converse inequality for deterministic product encoders**: for any
`M : ι → ℕ` with `∀ i, 1 ≤ M i`, any deterministic local encoders `f`, and any joint decoder
`dec`,
`(1 - macAvgBlockError W (deterministicStrategy f) dec) * ∑ i, log₂ (M i) ≤ ∑ j, I₂(X_j; Y_j) + 1`,
where at each slot `j : Fin n`, `X_j` has the independent product distribution of the `j`-th
encoder outputs under uniform messages. -/
theorem one_sub_macAvgBlockError_mul_sum_logb_le {Ytilde : Type*}
    [Fintype Ytilde] {n : ℕ} {M : ι → ℕ} [∀ i, Nonempty (Fin (M i))] (hM : ∀ i, 1 ≤ M i)
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde)
    (f : ∀ i : ι, Fin (M i) → (Fin n → X i))
    (dec : (Fin n → Ytilde) → Option (∀ i : ι, Fin (M i))) :
    (1 - macAvgBlockError W (deterministicStrategy f) dec) *
        (∑ i : ι, Real.logb 2 (M i)) ≤
      (∑ j : Fin n, channelMutualInfo
        (PMF.pi fun i : ι ↦
          (PMF.uniformFintype (Fin (M i))).map (fun m_i ↦ f i m_i j)) W) + 1 := by
  classical
  let Msg := ∀ i : ι, Fin (M i)
  let pX : Fin n → ∀ i : ι, PMF (X i) := fun j i ↦
    (PMF.uniformFintype (Fin (M i))).map (fun m_i ↦ f i m_i j)
  have hlog_sum : (∑ i : ι, Real.logb 2 (M i)) = Real.logb 2 (Fintype.card Msg) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.logb,
      Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (by rw [Fintype.card_fin]; have := hM i; omega),
      Finset.sum_div]
    simp [Real.logb]
  rw [hlog_sum]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := Msg))) with hcard1 | hcard2
  · rw [← hcard1, Nat.cast_one, Real.logb_one, mul_zero]
    have hnonneg : 0 ≤ ∑ j : Fin n, channelMutualInfo (PMF.pi (pX j)) W :=
      Finset.sum_nonneg fun j _ ↦ channelMutualInfo_nonneg (PMF.pi (pX j)) W
    linarith
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let _ : MeasurableSpace Msg := ⊤
    let _ : MeasurableSpace (Fin n → Ytilde) := ⊤
    have _ : DiscreteMeasurableSpace Msg := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace (Fin n → Ytilde) := ⟨fun _ ↦ trivial⟩
    let u : PMF Msg := PMF.uniformFintype Msg
    let encJoint : Msg → (Fin n → ∀ i : ι, X i) := fun m j i ↦ f i (m i) j
    let V : DiscreteChannel Msg (Fin n → Ytilde) := dmcExtend n W ∘ encJoint
    let q : PMF (Msg × (Fin n → Ytilde)) := channelJointPMF u V
    let P : Measure (Msg × (Fin n → Ytilde)) := q.toMeasure
    let m₀ : Msg := Classical.arbitrary Msg
    let dec' : (Fin n → Ytilde) → Msg := fun y ↦ (dec y).getD m₀
    have hmap_fst : P.map Prod.fst = u.toMeasure := by
      dsimp [P, q]
      rw [PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
    have hent_U : shannonEntropyRVReal Prod.fst P = Real.log (Fintype.card Msg) := by
      rw [shannonEntropyRVReal_def, hmap_fst, shannonEntropyReal_toMeasure,
        (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl]
    have hmi_eq : (mutualInfoRV Prod.fst Prod.snd P).toReal =
        Real.log 2 * channelMutualInfo u V := by
      have hid : P.map (fun ω : Msg × (Fin n → Ytilde) ↦ (ω.1, ω.2)) = P := Measure.map_id
      rw [mutualInfoRV_def, hid]
      have hbr := toReal_mutualInfo_channelJointPMF u V
      dsimp [P, q]
      linarith [(div_eq_iff hlog2.ne').mp hbr]
    have hmarg_j : ∀ j : Fin n, (u.map encJoint).map (fun x ↦ x j) = PMF.pi (pX j) := fun j ↦ by
      ext x_j
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype, PMF.pi_apply]
      have hprod_eval : ∀ m : Msg,
          (if x_j = encJoint m j then u m else 0) =
            ∏ i : ι, if x_j i = f i (m i) j then PMF.uniformFintype (Fin (M i)) (m i) else 0 :=
        fun m ↦ by
          by_cases hm : x_j = encJoint m j
          · subst hm
            simp only [↓reduceIte, u, PMF.uniformFintype_apply, encJoint]
            dsimp [Msg]
            rw [Fintype.card_pi, Nat.cast_prod, ENNReal.prod_inv_distrib]
            exact fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)
          · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
            exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [encJoint, hi₀])).symm
      dsimp only [Function.comp]
      rw [Finset.sum_congr rfl (fun m _ ↦ by convert hprod_eval m)]
      dsimp only [Msg]
      rw [(Fintype.prod_sum (fun i (m_i : Fin (M i)) ↦
        if x_j i = f i m_i j then PMF.uniformFintype (Fin (M i)) m_i else 0)).symm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype]
    have hmi_le : (mutualInfoRV Prod.fst Prod.snd P).toReal ≤
        Real.log 2 * (∑ j : Fin n, channelMutualInfo (PMF.pi (pX j)) W) := by
      rw [hmi_eq]; dsimp [V]
      rw [channelMutualInfo_comp_left]
      refine mul_le_mul_of_nonneg_left ?_ hlog2.le
      exact (channelMutualInfo_dmcExtend_le_sum n W (u.map encJoint)).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ by rw [hmarg_j j])
    have herr_le : P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} ≤
        macAvgBlockError W (deterministicStrategy f) dec := by
      let S : Finset (Msg × (Fin n → Ytilde)) :=
        Finset.univ.filter fun ω ↦ dec' ω.2 ≠ ω.1
      have hS : ({ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} :
          Set (Msg × (Fin n → Ytilde))) = (S : Set (Msg × (Fin n → Ytilde))) := by
        ext ω; simp [S]
      rw [hS, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
      have hsing : ∀ ω : Msg × (Fin n → Ytilde),
          (P {ω}).toReal =
            (∏ i : ι, (M i : ℝ))⁻¹ * (dmcExtend n W (encJoint ω.1) ω.2).toReal :=
        fun ⟨m, y⟩ ↦ by
          dsimp [P, q, u, V]
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            channelJointPMF_apply, PMF.uniformFintype_apply, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_pi, Nat.cast_prod]
          simp only [Fintype.card_fin]; rfl
      simp_rw [hsing, Fintype.sum_prod_type]
      rw [macAvgBlockError_deterministicStrategy, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases h1 : dec' y ≠ m
      · have h2 : dec y ≠ some m := fun heq ↦ h1 (by simp [dec', heq])
        simp [h1, h2, encJoint]
      · simp only [h1, ↓reduceIte]
        split_ifs <;> positivity
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P) (gHat := dec') hcard2
      measurable_fst.aemeasurable measurable_snd.aemeasurable Measurable.of_discrete
    have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := P) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [hent_U] at hcond_eq
    have hcard_ge2 : (2 : ℝ) ≤ Fintype.card Msg := by exact_mod_cast hcard2
    have hlog_mono : Real.log ((Fintype.card Msg : ℝ) - 1) ≤ Real.log (Fintype.card Msg) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpe_nn : 0 ≤ P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} := measureReal_nonneg
    have hmul_log : P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} *
        Real.log ((Fintype.card Msg : ℝ) - 1) ≤
        P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1} * Real.log (Fintype.card Msg) :=
      mul_le_mul_of_nonneg_left hlog_mono hpe_nn
    have hmain : (1 - P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1}) *
        Real.log (Fintype.card Msg) ≤
        Real.log 2 * ((∑ j : Fin n, channelMutualInfo (PMF.pi (pX j)) W) + 1) := by linarith
    have hstep : (1 - macAvgBlockError W (deterministicStrategy f) dec) *
        Real.log (Fintype.card Msg) ≤
        (1 - P.real {ω : Msg × (Fin n → Ytilde) | dec' ω.2 ≠ ω.1}) *
          Real.log (Fintype.card Msg) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2]
    linarith

end ErrorAndAchievability

section ProductUpperBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Product-input MAC sum capacity upper bound $\overline{\mathcal{C}_s}(W) =
\sup_{P_{X_1}\cdots P_{X_K}} I_2(X_{[K]}; Y_{[K]})$ used in the strict classical converse of
Proposition 1 (`Section III-C1`). -/
def macProductSumCapacity {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) : ℝ :=
  sSup (Set.range fun pX : ∀ i : ι, PMF (X i) ↦ channelMutualInfo (PMF.pi pX) W)

/-- Definitional expansion of `macProductSumCapacity`. -/
theorem macProductSumCapacity_def {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    macProductSumCapacity W =
      sSup (Set.range fun pX : ∀ i : ι, PMF (X i) ↦ channelMutualInfo (PMF.pi pX) W) := rfl

/-- `Set.range (fun pX ↦ channelMutualInfo (PMF.pi pX) W)` is bounded above by
`Real.logb 2 (Fintype.card Ytilde)`. -/
theorem bddAbove_range_macProductMutualInfo {Ytilde : Type*} [Fintype Ytilde]
    (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    BddAbove (Set.range fun pX : ∀ i : ι, PMF (X i) ↦ channelMutualInfo (PMF.pi pX) W) :=
  ⟨Real.logb 2 (Fintype.card Ytilde), by
    rintro _ ⟨pX, rfl⟩; exact channelMutualInfo_le_logb_card_right (PMF.pi pX) W⟩

/-- Every product input distribution `pX` satisfies
`channelMutualInfo (PMF.pi pX) W ≤ macProductSumCapacity W`. -/
theorem channelMutualInfo_pi_le_macProductSumCapacity {Ytilde : Type*}
    [Fintype Ytilde] (W : DiscreteChannel (∀ i : ι, X i) Ytilde) (pX : ∀ i : ι, PMF (X i)) :
    channelMutualInfo (PMF.pi pX) W ≤ macProductSumCapacity W :=
  le_csSup (bddAbove_range_macProductMutualInfo W) ⟨pX, rfl⟩

/-- `macProductSumCapacity W ≤ Real.logb 2 (Fintype.card Ytilde)` on nonempty input alphabets. -/
theorem macProductSumCapacity_le_logb_card_right [∀ i, Nonempty (X i)]
    {Ytilde : Type*} [Fintype Ytilde] (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    macProductSumCapacity W ≤ Real.logb 2 (Fintype.card Ytilde) := by
  rw [macProductSumCapacity_def]
  exact csSup_le ⟨channelMutualInfo (PMF.pi fun i ↦ PMF.uniformFintype (X i)) W,
      ⟨fun i ↦ PMF.uniformFintype (X i), rfl⟩⟩
    fun _ ⟨pX, hp⟩ ↦ hp ▸ channelMutualInfo_le_logb_card_right (PMF.pi pX) W

/-- Every achievable DM-MAC rate tuple satisfies `∑ i, R i ≤ macProductSumCapacity W`. -/
theorem IsAchievableMACRate.sum_le_macProductSumCapacity
    {Ytilde : Type*} [Fintype Ytilde] {W : DiscreteChannel (∀ i : ι, X i) Ytilde}
    {R : ι → ℝ} (hR : IsAchievableMACRate W R) :
    (∑ i : ι, R i) ≤ macProductSumCapacity W := by
  obtain ⟨_, M, C, hM, herr⟩ := hR
  have hev : ∀ᶠ n in Filter.atTop,
      (1 - macAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder) *
        (∑ i : ι, R i) ≤ macProductSumCapacity W + 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hM1 : ∀ i, 1 ≤ M n i := fun i ↦ (hM n hn1 i).1
    have _ : ∀ i, Nonempty (Fin (M n i)) := fun i ↦ Fin.pos_iff_nonempty.mp (hM1 i)
    have hpe_le : macAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder ≤ 1 :=
      macAvgBlockError_le_one hM1 W _ _
    have hfano := one_sub_macAvgBlockError_mul_sum_logb_le hM1 W (C n).encoder (C n).decoder
    have hsumR : (∑ i : ι, R i) ≤ (∑ i : ι, Real.logb 2 (M n i)) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2 : R i ≤ Real.logb 2 (M n i) / (n : ℝ) := (hM n hn1 i).2
      exact (le_div_iff₀ hn_pos).mp h2
    have hmi_sum : (∑ j : Fin n, channelMutualInfo
        (PMF.pi fun i : ι ↦
          (PMF.uniformFintype (Fin (M n i))).map (fun m_i ↦ (C n).encoder i m_i j)) W) ≤
        (n : ℝ) * macProductSumCapacity W := by
      calc (∑ j : Fin n, _) ≤ ∑ _j : Fin n, macProductSumCapacity W :=
            Finset.sum_le_sum fun j _ ↦ channelMutualInfo_pi_le_macProductSumCapacity W _
        _ = (n : ℝ) * macProductSumCapacity W := by simp
    calc (1 - macAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder) *
            (∑ i : ι, R i)
        ≤ (1 - macAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder) *
            ((∑ i : ι, Real.logb 2 (M n i)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumR (sub_nonneg.mpr hpe_le)
      _ = ((1 - macAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder) *
            (∑ i : ι, Real.logb 2 (M n i))) / (n : ℝ) := (mul_div_assoc _ _ _).symm
      _ ≤ ((n : ℝ) * macProductSumCapacity W + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = macProductSumCapacity W + 1 / (n : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have hlhs : Filter.Tendsto
      (fun n ↦ (1 - macAvgBlockError W (deterministicStrategy (C n).encoder) (C n).decoder) *
        (∑ i : ι, R i)) Filter.atTop (nhds (∑ i : ι, R i)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const (∑ i : ι, R i)
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ macProductSumCapacity W + 1 / (n : ℝ))
      Filter.atTop (nhds (macProductSumCapacity W)) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := macProductSumCapacity W)).add tendsto_one_div_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- Every point `R ∈ macCapacityRegion W` satisfies `∑ i, R i ≤ macProductSumCapacity W`. -/
theorem sum_le_macProductSumCapacity_of_mem_macCapacityRegion
    {Ytilde : Type*} [Fintype Ytilde]
    {W : DiscreteChannel (∀ i : ι, X i) Ytilde} {R : ι → ℝ}
    (hR : R ∈ macCapacityRegion W) :
    (∑ i : ι, R i) ≤ macProductSumCapacity W := by
  have hclosed : IsClosed {R' : ι → ℝ | (∑ i : ι, R' i) ≤ macProductSumCapacity W} :=
    isClosed_le (by fun_prop) continuous_const
  exact closure_minimal (fun _ hA ↦ IsAchievableMACRate.sum_le_macProductSumCapacity hA)
    hclosed hR

/-- `macSumCapacity W ≤ macProductSumCapacity W`. -/
theorem macSumCapacity_le_macProductSumCapacity [∀ i, Nonempty (X i)]
    {Ytilde : Type*} [Fintype Ytilde] (W : DiscreteChannel (∀ i : ι, X i) Ytilde) :
    macSumCapacity W ≤ macProductSumCapacity W := by
  rw [macSumCapacity]
  exact csSup_le
    ⟨0, ⟨0, subset_closure (isAchievableMACRate_zero W), by simp⟩⟩
    fun _ ⟨R, hR, hsum⟩ ↦ hsum ▸ sum_le_macProductSumCapacity_of_mem_macCapacityRegion hR

/-- **Product-input MAC upper bound (`Section III-C1`)**:
$\mathcal{C}_s(W) \le \overline{\mathcal{C}_s}(W)$ for every DM-IC `W`. -/
theorem icSumCapacity_le_macProductSumCapacity [∀ i, Nonempty (X i)]
    {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    icSumCapacity W ≤ macProductSumCapacity W := by
  rw [icSumCapacity]
  refine csSup_le ⟨0, ⟨0, subset_closure (isAchievableICRate_zero W), by simp⟩⟩ ?_
  rintro _ ⟨R, hR, rfl⟩
  exact sum_le_macProductSumCapacity_of_mem_macCapacityRegion
    (icCapacityRegion_subset_macCapacityRegion W hR)

/-- Classical cooperative sum capacity is bounded by $\overline{\mathcal{C}_s}(W)$. -/
theorem coopICSumCapacity_classical_le_macProductSumCapacity
    [∀ i, Nonempty (X i)] {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (W : DiscreteChannel (∀ i : ι, X i) (∀ i : ι, Y i)) :
    coopICSumCapacity .classical W ≤ macProductSumCapacity W := by
  rw [coopICSumCapacity_classical_eq]
  exact icSumCapacity_le_macProductSumCapacity W

end ProductUpperBound

end CodesAndCapacities

/-! ### 5. Closed-form winning sum-rate formulas for uniform-noise channels (`Section III-B1`) -/

section SectionIIICExamples

/-- Closed-form winning sum rate $\mathcal{C}_s^r$ of `uniformNoiseGameChannel` with
$\eta_w = 1 - \eta$ and $\eta_l = \eta$ for $\eta \in [0, 1/2)$ on $K$ binary-question parties
(`CHSH` for $K = 2$, $3$-PP for $K = 3$, $4$-PP for $K = 4$):
$K \cdot (1 - H_2((1 - \eta) + \eta/2))$. -/
theorem uniformNoiseGameChannel_binary_maxWinSumRate {K : ℕ} [NeZero K]
    (Wset : Set ((Fin K → Fin 2) × (Fin K → Fin 2)))
    {η : ℝ} (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) :
    (uniformNoiseGameChannel Wset (fun _ ↦ by decide : ∀ _ : Fin K, 2 ≤ Fintype.card (Fin 2))
      (1 - η) η hη0 (by linarith) (by linarith)).maxWinSumRate =
      (K : ℝ) * (1 - pmfEntropyBase 2
        (depolarizingSubchannel (Fin 2) (1 - η) (by linarith) (by linarith) 0)) := by
  rw [GameChannel.maxWinSumRate_def]; simp_rw [GameChannel.winSubchannelEntropy_def]
  simp only [uniformNoiseGameChannel_subchannel, Fintype.card_fin, Nat.cast_ofNat]
  rw [Real.logb_self_eq_one (by norm_num)]
  have hent : ∀ i : Fin K, pmfEntropyBase 2
      (depolarizingSubchannel (Fin 2) (1 - η) (by linarith) (by linarith)
        (Classical.arbitrary (Fin 2))) =
      pmfEntropyBase 2
        (depolarizingSubchannel (Fin 2) (1 - η) (by linarith) (by linarith) 0) :=
    fun _ ↦ (isWeaklySymmetric_depolarizingSubchannel (Fin 2) (1 - η) (by linarith) (by linarith))
      |>.pmfEntropyBase_eq 2 _ 0
  rw [hent 0]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- At $\eta = 0$ ($\eta_w = 1, \eta_l = 0$), `noiselessUniformGameChannel` on $K$ binary-question
parties achieves winning sum rate $K$ (`2` for CHSH, `3` for 3-PP, `4` for 4-PP). -/
theorem noiselessUniformGameChannel_binary_maxWinSumRate {K : ℕ} [NeZero K]
    (Wset : Set ((Fin K → Fin 2) × (Fin K → Fin 2))) :
    (noiselessUniformGameChannel Wset
      (fun _ ↦ by decide : ∀ _ : Fin K, 2 ≤ Fintype.card (Fin 2))).maxWinSumRate = (K : ℝ) := by
  rw [GameChannel.maxWinSumRate_def, noiselessUniformGameChannel_def]
  simp_rw [GameChannel.winSubchannelEntropy_def]
  simp only [uniformNoiseGameChannel_subchannel, Fintype.card_fin, Nat.cast_ofNat]
  rw [Real.logb_self_eq_one (by norm_num)]
  have hent0 : pmfEntropyBase 2 (depolarizingSubchannel (Fin 2) 1 zero_le_one le_rfl
      (Classical.arbitrary (Fin 2))) = 0 := by
    have hpure : depolarizingSubchannel (Fin 2) 1 zero_le_one le_rfl
        (Classical.arbitrary (Fin 2)) = PMF.pure (Classical.arbitrary (Fin 2)) := by
      ext y
      simp only [depolarizingSubchannel_apply, PMF.pure_apply, Fintype.card_fin, sub_self,
        zero_div, add_zero]
      split_ifs <;> simp
    rw [hpure, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_pure, zero_div]
  simp [hent0]

end SectionIIICExamples

end Papers.arxiv_2509_08219

end
