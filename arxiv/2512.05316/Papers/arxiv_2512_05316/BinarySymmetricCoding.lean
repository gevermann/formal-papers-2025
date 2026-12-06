module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Essaid Mohamed,
   "Foundations of information theory for coding theory", arXiv:2512.05316 (v1),
   https://arxiv.org/abs/2512.05316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2512_05316.EntropyAndChannel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Symmetric Channel Capacity, Maximum Likelihood Decoding, and Shannon Coding

Formalization of the binary symmetric channel example, general and block maximum likelihood
decoding rules, Hamming-metric characterizations of maximum likelihood decoding, and Shannon's
noisy-channel coding theorem from Section 2 of El Mahdi Mouloua and Essaid Mohamed,
*Foundations of information theory for coding theory* (`arXiv:2512.05316v1`).

## Main declarations

- `Papers.arxiv_2512_05316.bsc_infoCapacity`,
  `Papers.arxiv_2512_05316.bsc_infoCapacity_logb_form`,
  `Papers.arxiv_2512_05316.bsc_channelCapacityBase_two`,
  `Papers.arxiv_2512_05316.bsc_uniform_mutualInfo_eq_capacity`: capacity of the binary symmetric
  channel $C = 1 - H_2(p) = 1 + p \log_2 p + (1 - p) \log_2 (1 - p)$ and attainment by the
  uniform binary input distribution for all $p \in [0, 1]$.
- `Papers.arxiv_2512_05316.isMLDecoder_iff_toReal`,
  `Papers.arxiv_2512_05316.isMLDecoder_dmcExtend_iff_toReal`,
  `Papers.arxiv_2512_05316.mlDecoder`,
  `Papers.arxiv_2512_05316.isMLDecoder_mlDecoder`: real-valued characterizations of
  `InformationTheory.IsMLDecoder` and canonical maximum likelihood decoder construction for any
  channel `W : α → PMF β` and nonempty codebook `c : Fin M → α`.
- `Papers.arxiv_2512_05316.channelDecodingProb`,
  `Papers.arxiv_2512_05316.channelDecodingProb_eq_sum_joint`,
  `Papers.arxiv_2512_05316.isMLDecoder_le_channelDecodingProb_uniform`,
  `Papers.arxiv_2512_05316.correctDecodingProb`,
  `Papers.arxiv_2512_05316.correctDecodingProb_eq_one_sub_avgBlockError`,
  `Papers.arxiv_2512_05316.correctDecodingProb_eq_sum_posterior`,
  `Papers.arxiv_2512_05316.correctDecodingProb_eq_channelDecodingProb`,
  `Papers.arxiv_2512_05316.isMLDecoder_le_correctDecodingProb`,
  `Papers.arxiv_2512_05316.isMLDecoder_avgBlockError_le`: general channel decoding probability
  $P_{\mathcal{D}} = \sum_j \varphi_j \varphi_{\sigma(j), j}$, block-code correct decoding
  probability, and optimality of maximum likelihood decoding.
- `Papers.arxiv_2512_05316.toReal_dmcExtend_bsc_apply`,
  `Papers.arxiv_2512_05316.isMLDecoder_bsc_iff_min_hammingDist`,
  `Papers.arxiv_2512_05316.isMLDecoder_bsc_finset_iff_min_hammingDist`,
  `Papers.arxiv_2512_05316.isMLDecoder_bsc_iff_max_hammingDist`,
  `Papers.arxiv_2512_05316.isMLDecoder_bsc_of_max_hammingDist`: $n$-letter BSC transition law
  $(1 - p)^{n - d_H(u, v)} p^{d_H(u, v)}$ and Hamming-distance characterizations of maximum
  likelihood decoding for $0 < p < 1/2$ (nearest codeword) and $1/2 < p < 1$ (farthest codeword).
- `Papers.arxiv_2512_05316.shannon_noisyChannel_coding_ml`,
  `Papers.arxiv_2512_05316.shannon_noisyChannel_coding_bsc_ml`,
  `Papers.arxiv_2512_05316.shannon_noisyChannel_coding_bsc_ml_base2`,
  `Papers.arxiv_2512_05316.bsc_quarter_coding_hypotheses_nonvacuous`,
  `Papers.arxiv_2512_05316.bsc_three_quarters_coding_hypotheses_nonvacuous`: Shannon's
  noisy-channel coding theorem with injective encoders and maximum likelihood decoders for general
  channels and for $\mathrm{BSC}(p)$ across all $p \in [0, 1]$, with concrete positive-rate
  witnesses at $p = 1/4$ and $p = 3/4$.

## Source correspondence

In `Lecture_note.tex` (`arXiv:2512.05316v1`):
- Section 2, Example (lines 123–132) and `deso.jpg`: `bsc_infoCapacity`,
  `bsc_infoCapacity_logb_form`, `bsc_channelCapacityBase_two`, `bsc_uniform_mutualInfo_eq_capacity`.
- Section 2, decoder $\mathcal{D}$, correct decoding probability $P_{\mathcal{D}}$, and maximum
  likelihood condition (lines 133–142): `channelDecodingProb`, `channelDecodingProb_eq_sum_joint`,
  `isMLDecoder_le_channelDecodingProb_uniform`, `correctDecodingProb`,
  `correctDecodingProb_eq_one_sub_avgBlockError`, `correctDecodingProb_eq_sum_posterior`,
  `correctDecodingProb_eq_channelDecodingProb`, `mlDecoder`, `isMLDecoder_mlDecoder`,
  `isMLDecoder_le_correctDecodingProb`, `isMLDecoder_avgBlockError_le`.
- Section 2, Proposition (lines 143–145): `toReal_dmcExtend_bsc_apply`,
  `isMLDecoder_bsc_iff_min_hammingDist`, `isMLDecoder_bsc_finset_iff_min_hammingDist`,
  `isMLDecoder_bsc_iff_max_hammingDist`, `isMLDecoder_bsc_of_max_hammingDist`.
- Section 2, Theorem (lines 147–149): `shannon_noisyChannel_coding_ml`,
  `shannon_noisyChannel_coding_bsc_ml`, `shannon_noisyChannel_coding_bsc_ml_base2`,
  `bsc_quarter_coding_hypotheses_nonvacuous`, `bsc_three_quarters_coding_hypotheses_nonvacuous`.

## Formalization notes

3. Section 2 (`Lecture_note.tex:143-145`) states that maximum likelihood decoding on a binary
   symmetric channel selects a codeword closest in the Hamming metric without restricting the
   crossover probability to $0 < p < 1/2$; for $1/2 < p < 1$, likelihood strictly increases with
   Hamming distance and maximum likelihood decoding selects the farthest codeword instead (while at
   $p = 0$, $p = 1/2$, and $p = 1$, ties occur among zero-likelihood or equal-likelihood codewords).
4. Section 2 (`Lecture_note.tex:147-149`) asks for a code of length $n$ and "rate $R$" for all
   sufficiently large $n$; for discrete $(n, M)$ block codes, exact equality $\log_2(M)/n = R$
   fails whenever $2^{nR} \notin \mathbb{N}$ (see `ErrataCounterexamples.lean`), so
   `shannon_noisyChannel_coding_ml` and `shannon_noisyChannel_coding_bsc_ml` use the standard
   discrete block-code rate inequality `R ≤ Real.logb 2 M / (n : ℝ)`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set InformationTheory

namespace Papers.arxiv_2512_05316

/-! ### Binary Symmetric Channel Capacity -/

section BSCCapacity

/-- **Binary symmetric channel capacity**: for crossover probability `p ∈ [0, 1]`, the capacity
of `binarySymmetricChannel p hp0 hp1` equals `1 - Real.qaryEntropyBase 2 p`. -/
theorem bsc_infoCapacity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    infoCapacity (binarySymmetricChannel p hp0 hp1) = 1 - Real.qaryEntropyBase 2 p :=
  infoCapacity_binarySymmetricChannel p hp0 hp1

/-- Expanded logarithmic capacity formula for the binary symmetric channel:
$C(\mathrm{BSC}(p)) = 1 + p \log_2(p) + (1 - p) \log_2(1 - p)$. -/
theorem bsc_infoCapacity_logb_form (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    infoCapacity (binarySymmetricChannel p hp0 hp1) =
      1 + p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p) := by
  rw [bsc_infoCapacity, Real.qaryEntropyBase_eq_logb]
  simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one, mul_zero, zero_sub]
  ring

/-- Base-`2` channel capacity `channelCapacityBase 2` of the binary symmetric channel:
$C_2(\mathrm{BSC}(p)) = 1 + p \log_2(p) + (1 - p) \log_2(1 - p)$. -/
theorem bsc_channelCapacityBase_two (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelCapacityBase 2 (binarySymmetricChannel p hp0 hp1) =
      1 + p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p) := by
  rw [channelCapacityBase_two_eq_infoCapacity, bsc_infoCapacity_logb_form]

/-- Uniform binary input `PMF.uniformFintype Bool` attains the capacity of
`binarySymmetricChannel p hp0 hp1` for every `p ∈ [0, 1]`. -/
theorem bsc_uniform_mutualInfo_eq_capacity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelMutualInfo (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      1 + p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p) := by
  rw [channelMutualInfo_uniformFintype_binarySymmetricChannel, ← bsc_infoCapacity p hp0 hp1,
    bsc_infoCapacity_logb_form]

end BSCCapacity

/-! ### Average Correct Decoding Probability and Maximum Likelihood Decoding -/

section GeneralMLDecoder

/-- Real-valued likelihood-maximality characterization of `InformationTheory.IsMLDecoder`. -/
theorem isMLDecoder_iff_toReal {α β : Type*} {M : ℕ} (W : α → PMF β) (c : Fin M → α)
    (g : β → Fin M) :
    InformationTheory.IsMLDecoder W c g ↔
      ∀ (y : β) (m : Fin M), (W (c m) y).toReal ≤ (W (c (g y)) y).toReal := by
  rw [InformationTheory.isMLDecoder_iff]
  refine forall₂_congr fun y m ↦ ?_
  exact (ENNReal.toReal_le_toReal ((W (c m)).apply_ne_top y)
    ((W (c (g y))).apply_ne_top y)).symm

/-- Canonical maximum likelihood decoder selecting, for each received symbol `y`, a message index
maximizing `(W (c m) y).toReal`. -/
def mlDecoder {α β : Type*} (W : α → PMF β) {M : ℕ} [NeZero M]
    (c : Fin M → α) (y : β) : Fin M :=
  Classical.choose
    (Finset.exists_max_image Finset.univ
      (fun m : Fin M ↦ (W (c m) y).toReal) Finset.univ_nonempty)

/-- The canonical `mlDecoder W c` satisfies `InformationTheory.IsMLDecoder W c`. -/
theorem isMLDecoder_mlDecoder {α β : Type*} (W : α → PMF β) {M : ℕ} [NeZero M]
    (c : Fin M → α) :
    InformationTheory.IsMLDecoder W c (mlDecoder W c) := by
  rw [isMLDecoder_iff_toReal]
  intro y m
  exact (Classical.choose_spec
    (Finset.exists_max_image Finset.univ
      (fun m' : Fin M ↦ (W (c m') y).toReal) Finset.univ_nonempty)).2
    m (Finset.mem_univ m)

end GeneralMLDecoder

section MaximumLikelihoodDecoding

variable {I O : Type*}

/-- Real-valued likelihood-maximality characterization of `InformationTheory.IsMLDecoder` for an
`n`-fold memoryless channel extension `dmcExtend n W`. -/
theorem isMLDecoder_dmcExtend_iff_toReal (W : DiscreteChannel I O) {n M : ℕ}
    (enc : Fin M → (Fin n → I)) (dec : (Fin n → O) → Fin M) :
    InformationTheory.IsMLDecoder (dmcExtend n W) enc dec ↔
      ∀ (y : Fin n → O) (m : Fin M),
        (dmcExtend n W (enc m) y).toReal ≤ (dmcExtend n W (enc (dec y)) y).toReal :=
  isMLDecoder_iff_toReal (dmcExtend n W) enc dec

/-- General correct decoding probability $P_{\mathcal{D}} = \sum_{y \in O} \varphi(y)
\varphi_{\sigma(y), y}$ for a channel `W : DiscreteChannel I O`, input prior `ϕ : PMF I`,
codebook `s : Fin M → I`, and decoding map `σ : O → Fin M`. -/
@[expose] def channelDecodingProb [Fintype I] [Fintype O] (ϕ : PMF I)
    (W : DiscreteChannel I O) {M : ℕ} (s : Fin M → I) (σ : O → Fin M) : ℝ :=
  ∑ y : O, (channelOutputPMF ϕ W y).toReal * (backwardChannel ϕ W y (s (σ y))).toReal

/-- Definitional unfolding of `channelDecodingProb`. -/
lemma channelDecodingProb_def [Fintype I] [Fintype O] (ϕ : PMF I)
    (W : DiscreteChannel I O) {M : ℕ} (s : Fin M → I) (σ : O → Fin M) :
    channelDecodingProb ϕ W s σ =
      ∑ y : O, (channelOutputPMF ϕ W y).toReal *
        (backwardChannel ϕ W y (s (σ y))).toReal := rfl

/-- Joint-probability expansion of `channelDecodingProb`:
$P_{\mathcal{D}} = \sum_{y \in O} \phi(s(\sigma(y))) \, W(s(\sigma(y)))(y)$. -/
theorem channelDecodingProb_eq_sum_joint [Fintype I] [Fintype O] (ϕ : PMF I)
    (W : DiscreteChannel I O) {M : ℕ} (s : Fin M → I) (σ : O → Fin M) :
    channelDecodingProb ϕ W s σ =
      ∑ y : O, (ϕ (s (σ y))).toReal * (W (s (σ y)) y).toReal := by
  rw [channelDecodingProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← ENNReal.toReal_mul, channelOutput_mul_backwardChannel, channelJointPMF_apply,
    ENNReal.toReal_mul]

/-- **Optimality of maximum likelihood decoding for general channels**: when all codewords
`s m` have equal prior weight `ϕ (s m) = (M : ℝ≥0∞)⁻¹`, any maximum likelihood decoder `σML`
maximizes `channelDecodingProb ϕ W s σ` among all decoders `σ : O → Fin M`. -/
theorem isMLDecoder_le_channelDecodingProb_uniform [Fintype I] [Fintype O]
    (ϕ : PMF I) (W : DiscreteChannel I O) {M : ℕ} (s : Fin M → I)
    (huni : ∀ m : Fin M, ϕ (s m) = (M : ℝ≥0∞)⁻¹)
    {σML : O → Fin M} (hML : InformationTheory.IsMLDecoder (fun m ↦ W (s m)) id σML)
    (σ : O → Fin M) :
    channelDecodingProb ϕ W s σ ≤ channelDecodingProb ϕ W s σML := by
  rw [channelDecodingProb_eq_sum_joint, channelDecodingProb_eq_sum_joint]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [huni (σ y), huni (σML y)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono ((W (s (σML y))).apply_ne_top y) (hML y (σ y))

/-- Average probability $P_{\mathcal{D}}$ of correct decoding for a deterministic block code
`C : ChannelBlockCode I O n M` over `W : DiscreteChannel I O` under uniform message selection. -/
@[expose] def correctDecodingProb [Fintype O] {n M : ℕ} (W : DiscreteChannel I O)
    (C : ChannelBlockCode I O n M) : ℝ :=
  (∑ m : Fin M, ∑ y : Fin n → O,
    if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) / (M : ℝ)

/-- Definitional unfolding of `correctDecodingProb`. -/
lemma correctDecodingProb_def [Fintype O] {n M : ℕ} (W : DiscreteChannel I O)
    (C : ChannelBlockCode I O n M) :
    correctDecodingProb W C =
      (∑ m : Fin M, ∑ y : Fin n → O,
        if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) / (M : ℝ) := rfl

/-- When `0 < M`, the average probability of correct decoding is the complement of average block
decoding error: `correctDecodingProb W C = 1 - avgBlockError W C`. -/
theorem correctDecodingProb_eq_one_sub_avgBlockError [Fintype O] {n M : ℕ} (hM : 0 < M)
    (W : DiscreteChannel I O) (C : ChannelBlockCode I O n M) :
    correctDecodingProb W C = 1 - avgBlockError W C := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [correctDecodingProb_def, avgBlockError_def]
  have hsum :
      (∑ m : Fin M, ∑ y : Fin n → O,
        if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) +
      (∑ m : Fin M, codeWordError W C m) = (M : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ m : Fin M,
        (∑ y : Fin n → O,
          if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) +
        codeWordError W C m = 1 := fun m ↦ by
      rw [codeWordError_def, ← Finset.sum_add_distrib]
      have hpt : ∀ y : Fin n → O,
          (if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) +
          (if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0) =
            (dmcExtend n W (C.encoder m) y).toReal := fun y ↦ by
        by_cases hy : C.decoder y = m <;> simp [hy]
      simp_rw [hpt]
      exact (dmcExtend n W (C.encoder m)).sum_toReal_eq_one
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc
    (∑ m : Fin M, ∑ y : Fin n → O,
      if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) / (M : ℝ)
      = ((M : ℝ) - ∑ m : Fin M, codeWordError W C m) / (M : ℝ) := by
        congr 1; linarith
    _ = 1 - (∑ m : Fin M, codeWordError W C m) / (M : ℝ) := by
      rw [sub_div, div_self hM_ne]

/-- Equivalence between `1 - δ < correctDecodingProb W C` and `avgBlockError W C < δ` when
`0 < M`. -/
theorem one_sub_lt_correctDecodingProb_iff [Fintype O] {n M : ℕ} (hM : 0 < M)
    (W : DiscreteChannel I O) (C : ChannelBlockCode I O n M) (δ : ℝ) :
    1 - δ < correctDecodingProb W C ↔ avgBlockError W C < δ := by
  rw [correctDecodingProb_eq_one_sub_avgBlockError hM]
  constructor <;> intro h <;> linarith

/-- **Posterior decomposition of correct decoding probability**: under a uniform message prior
`ϕ = PMF.uniformFintype (Fin M)` (`0 < M`) and induced channel
`Wcode m = dmcExtend n W (C.encoder m)`,
$P_{\mathcal{D}} = \sum_{y} \varphi(y) \varphi_{\mathrm{dec}(y), y}$. -/
theorem correctDecodingProb_eq_sum_posterior [Fintype O] {n M : ℕ} (hM : 0 < M)
    (W : DiscreteChannel I O) (C : ChannelBlockCode I O n M) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let ϕ : PMF (Fin M) := PMF.uniformFintype (Fin M)
    let Wcode : DiscreteChannel (Fin M) (Fin n → O) := fun m ↦ dmcExtend n W (C.encoder m)
    correctDecodingProb W C =
      ∑ y : Fin n → O, (channelOutputPMF ϕ Wcode y).toReal *
        (backwardChannel ϕ Wcode y (C.decoder y)).toReal := by
  intro _ ϕ Wcode
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [correctDecodingProb_def, Finset.sum_comm]
  have hterm : ∀ y : Fin n → O,
      (∑ m : Fin M, if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) /
        (M : ℝ) =
      (channelOutputPMF ϕ Wcode y).toReal *
        (backwardChannel ϕ Wcode y (C.decoder y)).toReal := fun y ↦ by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← ENNReal.toReal_mul, channelOutput_mul_backwardChannel, channelJointPMF_apply,
      ENNReal.toReal_mul]
    have huni : (ϕ (C.decoder y)).toReal = (M : ℝ)⁻¹ := by
      simp [ϕ, PMF.uniformFintype_apply, Fintype.card_fin]
    rw [huni, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ ↦ hterm y

/-- Identification of `correctDecodingProb W C` with `channelDecodingProb` under a uniform
message prior. -/
theorem correctDecodingProb_eq_channelDecodingProb [Fintype O] {n M : ℕ} (hM : 0 < M)
    (W : DiscreteChannel I O) (C : ChannelBlockCode I O n M) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    correctDecodingProb W C =
      channelDecodingProb (PMF.uniformFintype (Fin M))
        (fun m ↦ dmcExtend n W (C.encoder m)) id C.decoder := by
  intro _
  rw [correctDecodingProb_eq_sum_posterior hM W C, channelDecodingProb_def]
  rfl

/-- **Optimality of maximum likelihood decoding (correct decoding probability)**: for any fixed
encoder `enc` and any maximum likelihood decoder `decML`, `decML` achieves correct decoding
probability at least as large as any other decoder `dec`. -/
theorem isMLDecoder_le_correctDecodingProb [Fintype O] {n M : ℕ}
    {W : DiscreteChannel I O} {enc : Fin M → (Fin n → I)} {decML : (Fin n → O) → Fin M}
    (hML : InformationTheory.IsMLDecoder (dmcExtend n W) enc decML)
    (dec : (Fin n → O) → Fin M) :
    correctDecodingProb W ⟨enc, dec⟩ ≤ correctDecodingProb W ⟨enc, decML⟩ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [correctDecodingProb_def]
  · let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    rw [correctDecodingProb_eq_channelDecodingProb hM W ⟨enc, dec⟩,
      correctDecodingProb_eq_channelDecodingProb hM W ⟨enc, decML⟩]
    refine isMLDecoder_le_channelDecodingProb_uniform (PMF.uniformFintype (Fin M))
      (fun m ↦ dmcExtend n W (enc m)) id (fun m ↦ ?_) hML dec
    simp [PMF.uniformFintype_apply, Fintype.card_fin]

/-- **Optimality of maximum likelihood decoding (average block error)**: for any fixed encoder
`enc` and any maximum likelihood decoder `decML`, `decML` achieves average block error no larger
than any other decoder `dec`. -/
theorem isMLDecoder_avgBlockError_le [Fintype O] {n M : ℕ}
    {W : DiscreteChannel I O} {enc : Fin M → (Fin n → I)} {decML : (Fin n → O) → Fin M}
    (hML : InformationTheory.IsMLDecoder (dmcExtend n W) enc decML)
    (dec : (Fin n → O) → Fin M) :
    avgBlockError W ⟨enc, decML⟩ ≤ avgBlockError W ⟨enc, dec⟩ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [avgBlockError_def]
  · rw [← sub_le_sub_iff_left (1 : ℝ),
      ← correctDecodingProb_eq_one_sub_avgBlockError hM W ⟨enc, decML⟩,
      ← correctDecodingProb_eq_one_sub_avgBlockError hM W ⟨enc, dec⟩]
    exact isMLDecoder_le_correctDecodingProb hML dec

end MaximumLikelihoodDecoding

/-! ### Hamming-Metric Characterization of ML Decoding on the Binary Symmetric Channel -/

section BSCMaximumLikelihood

/-- Exact $n$-letter transition probability of `binarySymmetricChannel p hp0 hp1`:
$(W^n(u))(v) = (1 - p)^{n - d_H(u, v)} \, p^{d_H(u, v)}$. -/
theorem toReal_dmcExtend_bsc_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (u v : Fin n → Bool) :
    (dmcExtend n (binarySymmetricChannel p hp0 hp1) u v).toReal =
      (1 - p) ^ (n - hammingDist u v) * p ^ hammingDist u v := by
  classical
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [toReal_binarySymmetricChannel_apply]
  have hsplit : (∏ i : Fin n, if v i = u i then 1 - p else p) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = u i), (1 - p)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(v i = u i)), p) := by
    rw [← Finset.prod_ite]
  rw [hsplit, Finset.prod_const, Finset.prod_const]
  have hneq : (Finset.univ.filter (fun i : Fin n ↦ ¬(v i = u i))).card = hammingDist u v := by
    rw [hammingDist]
    congr 1
    ext i
    simp [eq_comm]
  have heq : (Finset.univ.filter (fun i : Fin n ↦ v i = u i)).card = n - hammingDist u v := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ v i = u i)
    rw [Finset.card_univ, Fintype.card_fin, hneq] at hsum
    omega
  rw [heq, hneq]

private lemma bsc_likelihood_le_iff_hammingDist_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n d₁ d₂ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n) :
    (1 - p) ^ (n - d₂) * p ^ d₂ ≤ (1 - p) ^ (n - d₁) * p ^ d₁ ↔ d₁ ≤ d₂ := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hp_lt : p < 1 - p := by linarith
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnot
    have hk_pos : 0 < k + 1 := Nat.succ_pos k
    have hnd : n - d₂ = (n - (d₂ + (k + 1))) + (k + 1) := by omega
    have hpow_lt : p ^ (k + 1) < (1 - p) ^ (k + 1) :=
      pow_lt_pow_left₀ hp_lt hp0.le hk_pos.ne'
    have hbase_pos : 0 < (1 - p) ^ (n - (d₂ + (k + 1))) * p ^ d₂ :=
      mul_pos (pow_pos h1p_pos _) (pow_pos hp0 _)
    have hstrict :
        (1 - p) ^ (n - (d₂ + (k + 1))) * p ^ (d₂ + (k + 1)) <
        (1 - p) ^ (n - d₂) * p ^ d₂ := by
      rw [hnd, pow_add (1 - p), pow_add p]
      calc (1 - p) ^ (n - (d₂ + (k + 1))) * (p ^ d₂ * p ^ (k + 1))
          = ((1 - p) ^ (n - (d₂ + (k + 1))) * p ^ d₂) * p ^ (k + 1) := by ring
        _ < ((1 - p) ^ (n - (d₂ + (k + 1))) * p ^ d₂) * (1 - p) ^ (k + 1) :=
          mul_lt_mul_of_pos_left hpow_lt hbase_pos
        _ = (1 - p) ^ (n - (d₂ + (k + 1))) * (1 - p) ^ (k + 1) * p ^ d₂ := by ring
    rw [← add_assoc] at hstrict
    linarith
  · intro hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hnd : n - d₁ = (n - (d₁ + k)) + k := by omega
    rw [hnd, pow_add (1 - p), pow_add p]
    have hpow_le : p ^ k ≤ (1 - p) ^ k := pow_le_pow_left₀ hp0.le hp_lt.le k
    have hbase_nonneg : 0 ≤ (1 - p) ^ (n - (d₁ + k)) * p ^ d₁ :=
      mul_nonneg (pow_nonneg h1p_pos.le _) (pow_nonneg hp0.le _)
    calc (1 - p) ^ (n - (d₁ + k)) * (p ^ d₁ * p ^ k)
        = ((1 - p) ^ (n - (d₁ + k)) * p ^ d₁) * p ^ k := by ring
      _ ≤ ((1 - p) ^ (n - (d₁ + k)) * p ^ d₁) * (1 - p) ^ k :=
        mul_le_mul_of_nonneg_left hpow_le hbase_nonneg
      _ = (1 - p) ^ (n - (d₁ + k)) * (1 - p) ^ k * p ^ d₁ := by ring

private lemma bsc_likelihood_le_of_hammingDist_le {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {n d₁ d₂ : ℕ} (hd₂ : d₂ ≤ n) (hd : d₁ ≤ d₂) :
    (1 - p) ^ (n - d₁) * p ^ d₁ ≤ (1 - p) ^ (n - d₂) * p ^ d₂ := by
  have hp_pos : 0 < p := by linarith
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have h1p_le : 1 - p ≤ p := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hnd : n - d₁ = (n - (d₁ + k)) + k := by omega
  rw [hnd, pow_add (1 - p), pow_add p]
  have hpow_le : (1 - p) ^ k ≤ p ^ k := pow_le_pow_left₀ h1p_nonneg h1p_le k
  have hbase_nonneg : 0 ≤ (1 - p) ^ (n - (d₁ + k)) * p ^ d₁ :=
    mul_nonneg (pow_nonneg h1p_nonneg _) (pow_nonneg hp_pos.le _)
  calc (1 - p) ^ (n - (d₁ + k)) * (1 - p) ^ k * p ^ d₁
      = ((1 - p) ^ (n - (d₁ + k)) * p ^ d₁) * (1 - p) ^ k := by ring
    _ ≤ ((1 - p) ^ (n - (d₁ + k)) * p ^ d₁) * p ^ k :=
      mul_le_mul_of_nonneg_left hpow_le hbase_nonneg
    _ = (1 - p) ^ (n - (d₁ + k)) * (p ^ d₁ * p ^ k) := by ring

private lemma bsc_likelihood_le_iff_hammingDist_ge {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {n d₁ d₂ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n) :
    (1 - p) ^ (n - d₁) * p ^ d₁ ≤ (1 - p) ^ (n - d₂) * p ^ d₂ ↔ d₁ ≤ d₂ := by
  refine ⟨fun hle ↦ ?_, bsc_likelihood_le_of_hammingDist_le hp0 hp1.le hd₂⟩
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_lt : 1 - p < p := by linarith
  by_contra hnot
  push Not at hnot
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnot
  have hk_pos : 0 < k + 1 := Nat.succ_pos k
  have hnd : n - d₂ = (n - (d₂ + (k + 1))) + (k + 1) := by omega
  have hpow_lt : (1 - p) ^ (k + 1) < p ^ (k + 1) :=
    pow_lt_pow_left₀ h1p_lt h1p_pos.le hk_pos.ne'
  have hbase_pos : 0 < (1 - p) ^ (n - (d₂ + (k + 1))) * p ^ d₂ :=
    mul_pos (pow_pos h1p_pos _) (pow_pos hp_pos _)
  have hstrict :
      (1 - p) ^ (n - d₂) * p ^ d₂ <
      (1 - p) ^ (n - (d₂ + (k + 1))) * p ^ (d₂ + (k + 1)) := by
    rw [hnd, pow_add (1 - p), pow_add p]
    calc (1 - p) ^ (n - (d₂ + (k + 1))) * (1 - p) ^ (k + 1) * p ^ d₂
        = ((1 - p) ^ (n - (d₂ + (k + 1))) * p ^ d₂) * (1 - p) ^ (k + 1) := by ring
      _ < ((1 - p) ^ (n - (d₂ + (k + 1))) * p ^ d₂) * p ^ (k + 1) :=
        mul_lt_mul_of_pos_left hpow_lt hbase_pos
      _ = (1 - p) ^ (n - (d₂ + (k + 1))) * (p ^ d₂ * p ^ (k + 1)) := by ring
  rw [← add_assoc] at hstrict
  linarith

/-- **Maximum likelihood decoding on a binary symmetric channel**: for `0 < p < 1/2`, a decoder
`dec` for an encoder `enc : Fin M → (Fin n → Bool)` is a maximum likelihood decoder if and only
if for every received vector `v : Fin n → Bool`, `enc (dec v)` minimizes Hamming distance to `v`
among all codewords `enc m`. -/
theorem isMLDecoder_bsc_iff_min_hammingDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n M : ℕ} (enc : Fin M → (Fin n → Bool)) (dec : (Fin n → Bool) → Fin M) :
    InformationTheory.IsMLDecoder
        (dmcExtend n (binarySymmetricChannel p hp0.le (by linarith))) enc dec ↔
      ∀ (v : Fin n → Bool) (m : Fin M),
        hammingDist (enc (dec v)) v ≤ hammingDist (enc m) v := by
  have hp_le1 : p ≤ 1 := by linarith
  rw [isMLDecoder_dmcExtend_iff_toReal]
  refine forall₂_congr fun v m ↦ ?_
  rw [toReal_dmcExtend_bsc_apply hp0.le hp_le1, toReal_dmcExtend_bsc_apply hp0.le hp_le1]
  exact bsc_likelihood_le_iff_hammingDist_le hp0 hp1
    (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n))
    (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n))

/-- Subset-codebook characterization of maximum likelihood decoding on `BSC(p)` for `0 < p < 1/2`:
for `C : Finset (Fin n → Bool)`, `dec : (Fin n → Bool) → C` is a maximum likelihood decoder if
and only if `dec v` minimizes Hamming distance to `v` among all `u ∈ C`. -/
theorem isMLDecoder_bsc_finset_iff_min_hammingDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n : ℕ} (C : Finset (Fin n → Bool)) (dec : (Fin n → Bool) → C) :
    let e := C.equivFin
    InformationTheory.IsMLDecoder
        (dmcExtend n (binarySymmetricChannel p hp0.le (by linarith)))
        (fun i : Fin C.card ↦ (e.symm i : Fin n → Bool)) (fun v ↦ e (dec v)) ↔
      ∀ (v : Fin n → Bool), ∀ u ∈ C,
        hammingDist (dec v : Fin n → Bool) v ≤ hammingDist u v := by
  intro e
  rw [isMLDecoder_bsc_iff_min_hammingDist hp0 hp1
    (fun i : Fin C.card ↦ (e.symm i : Fin n → Bool)) (fun v ↦ e (dec v))]
  constructor
  · intro h v u hu
    have hdec : (e.symm (e (dec v)) : Fin n → Bool) = (dec v : Fin n → Bool) :=
      congrArg Subtype.val (e.symm_apply_apply (dec v))
    have hu_eq : (e.symm (e ⟨u, hu⟩) : Fin n → Bool) = u :=
      congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)
    simpa only [hdec, hu_eq] using h v (e ⟨u, hu⟩)
  · intro h v i
    have hdec : (e.symm (e (dec v)) : Fin n → Bool) = (dec v : Fin n → Bool) :=
      congrArg Subtype.val (e.symm_apply_apply (dec v))
    rw [hdec]
    exact h v (e.symm i : Fin n → Bool) (e.symm i).2

/-- Farthest-codeword decoding on a binary symmetric channel with `1 / 2 < p ≤ 1` is always a
maximum likelihood decoder. -/
theorem isMLDecoder_bsc_of_max_hammingDist {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {n M : ℕ} (enc : Fin M → (Fin n → Bool)) (dec : (Fin n → Bool) → Fin M)
    (hmax : ∀ (v : Fin n → Bool) (m : Fin M),
      hammingDist (enc m) v ≤ hammingDist (enc (dec v)) v) :
    InformationTheory.IsMLDecoder
      (dmcExtend n (binarySymmetricChannel p (by linarith) hp1)) enc dec := by
  have hp_nonneg : 0 ≤ p := by linarith
  rw [isMLDecoder_dmcExtend_iff_toReal]
  intro v m
  rw [toReal_dmcExtend_bsc_apply hp_nonneg hp1, toReal_dmcExtend_bsc_apply hp_nonneg hp1]
  exact bsc_likelihood_le_of_hammingDist_le hp0 hp1
    (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)) (hmax v m)

/-- **Farthest-codeword characterization of ML decoding on `BSC(p)` for `1 / 2 < p < 1`**: when
`1 / 2 < p < 1`, a decoder `dec` for `enc : Fin M → (Fin n → Bool)` is a maximum likelihood decoder
if and only if for every received vector `v`, `enc (dec v)` maximizes Hamming distance to `v`
among all codewords `enc m`. (At the boundary `p = 1`, `1 - p = 0` collapses all distances `< n`
to zero likelihood, so only the backward implication `isMLDecoder_bsc_of_max_hammingDist` holds in
general.) -/
theorem isMLDecoder_bsc_iff_max_hammingDist {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {n M : ℕ} (enc : Fin M → (Fin n → Bool)) (dec : (Fin n → Bool) → Fin M) :
    InformationTheory.IsMLDecoder
        (dmcExtend n (binarySymmetricChannel p (by linarith) hp1.le)) enc dec ↔
      ∀ (v : Fin n → Bool) (m : Fin M),
        hammingDist (enc m) v ≤ hammingDist (enc (dec v)) v := by
  have hp_nonneg : 0 ≤ p := by linarith
  rw [isMLDecoder_dmcExtend_iff_toReal]
  refine forall₂_congr fun v m ↦ ?_
  rw [toReal_dmcExtend_bsc_apply hp_nonneg hp1.le, toReal_dmcExtend_bsc_apply hp_nonneg hp1.le]
  exact bsc_likelihood_le_iff_hammingDist_ge hp0 hp1
    (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n))
    (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n))

end BSCMaximumLikelihood

/-! ### Shannon's Noisy-Channel Coding Theorem under Maximum Likelihood Decoding -/

section ShannonCodingBSC

private lemma injective_encoder_of_maxBlockError_lt_half {I O : Type*} [Fintype O] {n M : ℕ}
    (W : DiscreteChannel I O) (C : ChannelBlockCode I O n M)
    (hmax : maxBlockError W C < 1 / 2) :
    Function.Injective C.encoder := by
  intro m₁ m₂ henc
  by_contra hne
  have h1 : codeWordError W C m₁ < 1 / 2 :=
    (codeWordError_le_maxBlockError W C m₁).trans_lt hmax
  have h2 : codeWordError W C m₂ < 1 / 2 :=
    (codeWordError_le_maxBlockError W C m₂).trans_lt hmax
  have hsum : (1 : ℝ) ≤ codeWordError W C m₁ + codeWordError W C m₂ := by
    rw [← (dmcExtend n W (C.encoder m₁)).sum_toReal_eq_one, codeWordError_def, codeWordError_def,
      henc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    set x : ℝ := (dmcExtend n W (C.encoder m₂) y).toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    by_cases hy1 : C.decoder y = m₁ <;> by_cases hy2 : C.decoder y = m₂
    · exact absurd (hy1.symm.trans hy2) hne
    · simp [hy1, hne]
    · simp [hy2, Ne.symm hne]
    · simp [hy1, hy2, hx]
  linarith

/-- **Shannon's noisy-channel coding theorem under maximum likelihood decoding**: for any discrete
channel `W : DiscreteChannel I O` with nonempty finite input alphabet `I` and finite output alphabet
`O`, any rate `0 < R < infoCapacity W`, and any `δ > 0`, for all sufficiently large block lengths
`n` there exists a block code `C` of length `n`, positive message count `M`, injective encoder
`C.encoder`, and rate `log₂(M) / n ≥ R` whose decoder is a maximum likelihood decoder and whose
average correct decoding probability satisfies $P_{\mathcal{D}} > 1 - \delta$. -/
theorem shannon_noisyChannel_coding_ml {I O : Type*} [Fintype I] [Nonempty I] [Fintype O]
    (W : DiscreteChannel I O) {R : ℝ} (hR0 : 0 < R) (hR : R < infoCapacity W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (M : ℕ) (_ : 0 < M) (C : ChannelBlockCode I O n M),
        Function.Injective C.encoder ∧
        R ≤ Real.logb 2 M / (n : ℝ) ∧
        InformationTheory.IsMLDecoder (dmcExtend n W) C.encoder C.decoder ∧
        1 - δ < correctDecodingProb W C := by
  obtain ⟨_, M, C₀, hM, herr⟩ := isAchievableMaxRate_of_lt_infoCapacity hR0.le hR
  set δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herr δ' hδ'
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with n hn
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 1 N₀).trans hn
  obtain ⟨hMn1, hrate⟩ := hM n hn1
  have hMn_pos : 0 < M n := Nat.lt_of_lt_of_le Nat.zero_lt_one hMn1
  have hne : NeZero (M n) := ⟨hMn_pos.ne'⟩
  have hmax_lt : maxBlockError W (C₀ n) < δ' := by
    have hdist := hN₀ n hnN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxBlockError_nonneg W (C₀ n) hMn_pos)] at hdist
    exact hdist
  have hinj : Function.Injective (C₀ n).encoder :=
    injective_encoder_of_maxBlockError_lt_half W (C₀ n) (hmax_lt.trans_le (min_le_right _ _))
  let C : ChannelBlockCode I O n (M n) :=
    { encoder := (C₀ n).encoder, decoder := mlDecoder (dmcExtend n W) (C₀ n).encoder }
  have hML : InformationTheory.IsMLDecoder (dmcExtend n W) C.encoder C.decoder :=
    isMLDecoder_mlDecoder (dmcExtend n W) (C₀ n).encoder
  have herr_C₀ : avgBlockError W (C₀ n) < δ :=
    (avgBlockError_le_maxBlockError W (C₀ n) hMn_pos).trans_lt
      (hmax_lt.trans_le (min_le_left _ _))
  have herr_C : avgBlockError W C < δ :=
    (isMLDecoder_avgBlockError_le hML (C₀ n).decoder).trans_lt herr_C₀
  refine ⟨M n, hMn_pos, C, hinj, hrate, hML, ?_⟩
  exact (one_sub_lt_correctDecodingProb_iff hMn_pos W C δ).mpr herr_C

/-- **Shannon's noisy-channel coding theorem for the binary symmetric channel under maximum
likelihood decoding**: for any crossover probability `0 ≤ p ≤ 1`, any rate `0 < R < C(BSC(p))`,
and any `δ > 0`, for all sufficiently large block lengths `n` there exists a block code `C` of
length `n`, positive message count `M`, injective encoder `C.encoder`, and rate `log₂(M) / n ≥ R`
whose decoder is a maximum likelihood decoder and whose average correct decoding probability
satisfies $P_{\mathcal{D}} > 1 - \delta$. -/
theorem shannon_noisyChannel_coding_bsc_ml
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR0 : 0 < R)
    (hR : R < infoCapacity (binarySymmetricChannel p hp0 hp1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (M : ℕ) (_ : 0 < M) (C : ChannelBlockCode Bool Bool n M),
        Function.Injective C.encoder ∧
        R ≤ Real.logb 2 M / (n : ℝ) ∧
        InformationTheory.IsMLDecoder
          (dmcExtend n (binarySymmetricChannel p hp0 hp1)) C.encoder C.decoder ∧
        1 - δ < correctDecodingProb (binarySymmetricChannel p hp0 hp1) C :=
  shannon_noisyChannel_coding_ml (binarySymmetricChannel p hp0 hp1) hR0 hR hδ

/-- **Shannon's noisy-channel coding theorem for `BSC(p)` in base-`2` capacity form**: stated
directly with `R < channelCapacityBase 2 (binarySymmetricChannel p hp0 hp1)`. -/
theorem shannon_noisyChannel_coding_bsc_ml_base2
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR0 : 0 < R)
    (hR : R < channelCapacityBase 2 (binarySymmetricChannel p hp0 hp1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (M : ℕ) (_ : 0 < M) (C : ChannelBlockCode Bool Bool n M),
        Function.Injective C.encoder ∧
        R ≤ Real.logb 2 M / (n : ℝ) ∧
        InformationTheory.IsMLDecoder
          (dmcExtend n (binarySymmetricChannel p hp0 hp1)) C.encoder C.decoder ∧
        1 - δ < correctDecodingProb (binarySymmetricChannel p hp0 hp1) C :=
  shannon_noisyChannel_coding_bsc_ml hp0 hp1 hR0
    (hR.trans_eq (channelCapacityBase_two_eq_infoCapacity (binarySymmetricChannel p hp0 hp1))) hδ

private lemma tenth_lt_one_sub_qaryEntropyBase_quarter :
    (1 / 10 : ℝ) < 1 - Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h89
  have hq : Real.qaryEntropyBase 2 (1 / 4 : ℝ) = 2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) := by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
      show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num]
    have hl4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    have hl34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
        show (4 : ℝ)⁻¹ = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    rw [hl4, hl34]
    field_simp [hlog2.ne']
    ring
  linarith [(lt_div_iff₀ hlog2).mpr (by linarith : (3 / 2 : ℝ) * Real.log 2 < Real.log 3)]

/-- **Non-vacuity witness for `shannon_noisyChannel_coding_bsc_ml` at `p = 1/4`**: at crossover
probability `p = 1/4`, rate `R = 1/10`, and tolerance `δ = 1/100`, all hypotheses are jointly
satisfied. -/
theorem bsc_quarter_coding_hypotheses_nonvacuous :
    let p : ℝ := 1 / 4
    have hp0 : 0 < p := by norm_num
    have hp1 : p < 1 / 2 := by norm_num
    let R : ℝ := 1 / 10
    let δ : ℝ := 1 / 100
    0 < p ∧ p < 1 / 2 ∧ 0 < R ∧
      R < infoCapacity (binarySymmetricChannel p hp0.le (by dsimp [p]; norm_num)) ∧ 0 < δ := by
  intro p hp0 hp1 R δ
  refine ⟨hp0, hp1, by norm_num, ?_, by norm_num⟩
  rw [bsc_infoCapacity]
  exact tenth_lt_one_sub_qaryEntropyBase_quarter

/-- **Non-vacuity witness for `shannon_noisyChannel_coding_bsc_ml` at `p = 3/4`**: at crossover
probability `p = 3/4 > 1/2`, rate `R = 1/10`, and tolerance `δ = 1/100`, all hypotheses of
`shannon_noisyChannel_coding_bsc_ml` are jointly satisfied. -/
theorem bsc_three_quarters_coding_hypotheses_nonvacuous :
    let p : ℝ := 3 / 4
    have hp0 : 0 ≤ p := by norm_num
    have hp1 : p ≤ 1 := by norm_num
    let R : ℝ := 1 / 10
    let δ : ℝ := 1 / 100
    0 ≤ p ∧ p ≤ 1 ∧ 0 < R ∧
      R < infoCapacity (binarySymmetricChannel p hp0 hp1) ∧ 0 < δ := by
  intro p hp0 hp1 R δ
  refine ⟨hp0, hp1, by norm_num, ?_, by norm_num⟩
  rw [bsc_infoCapacity]
  have hsymm : Real.qaryEntropyBase 2 (3 / 4 : ℝ) = Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
    rw [Real.qaryEntropyBase_eq_logb, Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one, mul_zero, zero_sub,
      show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    ring
  dsimp [p, R]
  rw [hsymm]
  exact tenth_lt_one_sub_qaryEntropyBase_quarter

end ShannonCodingBSC

end Papers.arxiv_2512_05316

end

end
