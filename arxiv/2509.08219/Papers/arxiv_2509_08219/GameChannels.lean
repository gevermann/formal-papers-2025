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

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Weakly Symmetric Channels, Game-Induced Interference Channels, and Depolarizing Benchmarks

Weakly symmetric discrete memoryless channels, column-sum and row-entropy invariance, closed-form
Shannon and operational capacities $\log_2 |Y| - H_2(W(\cdot \mid q))$ with uniform-output
characterization of capacity-achieving input distributions, full-support optimal inputs on two- and
three-symbol input alphabets, $K$-party game-induced interference channels (`GameChannel`) that
factor into weakly symmetric parallel subchannels on a winning set and have strictly larger
conditional output entropy outside the winning set, uniform-noise depolarizing subchannels,
parallel depolarizing game channels, and joint-depolarizing multiple-access game channels.

## Main declarations

- `Papers.arxiv_2509_08219.IsWeaklySymmetric`,
  `Papers.arxiv_2509_08219.isWeaklySymmetric_def`,
  `Papers.arxiv_2509_08219.isWeaklySymmetric_iff`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.sum_toReal_eq`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.pmfShannonEntropyReal_eq`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.pmfEntropyBase_eq`.
- `Papers.arxiv_2509_08219.IsWeaklySymmetric.channelOutputPMF_uniformFintype`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.channelMutualInfo_le`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.channelMutualInfo_eq_iff`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.channelMutualInfo_uniformFintype`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.infoCapacity_eq`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.operationalAvgCapacity_eq`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.operationalMaxCapacity_eq`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.uniformFintype_mem_optimalInputSet`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.mem_optimalInputSet_iff`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.support_eq_univ_of_mem_optimalInputSet_of_card_two`,
  `Papers.arxiv_2509_08219.IsWeaklySymmetric.support_eq_univ_of_mem_optimalInputSet_of_card_three`
  (short-alphabet full-support consequences).
- `Papers.arxiv_2509_08219.gameInputSplit`, `Papers.arxiv_2509_08219.GameChannel`,
  `Papers.arxiv_2509_08219.GameChannel.winSubchannelEntropy`,
  `Papers.arxiv_2509_08219.GameChannel.pmfEntropyBase_subchannel_eq`,
  `Papers.arxiv_2509_08219.GameChannel.pmfEntropyBase_channel_of_mem`,
  `Papers.arxiv_2509_08219.GameChannel.sum_winSubchannelEntropy_lt_of_notMem`,
  `Papers.arxiv_2509_08219.GameChannel.maxWinSumRate`,
  `Papers.arxiv_2509_08219.GameChannel.maxWinSumRate_eq_sum_infoCapacity`,
  `Papers.arxiv_2509_08219.GameChannel.maxWinSumRate_nonneg`.
- `Papers.arxiv_2509_08219.depolarizingSubchannel`,
  `Papers.arxiv_2509_08219.isWeaklySymmetric_depolarizingSubchannel`,
  `Papers.arxiv_2509_08219.optimalInputSet_depolarizingSubchannel_eq_singleton`,
  `Papers.arxiv_2509_08219.support_eq_univ_of_mem_optimalInputSet_depolarizingSubchannel`,
  `Papers.arxiv_2509_08219.pmfEntropyBase_depolarizingSubchannel_lt`,
  `Papers.arxiv_2509_08219.uniformNoiseGameChannel`,
  `Papers.arxiv_2509_08219.noiselessUniformGameChannel`,
  `Papers.arxiv_2509_08219.yunJointMACChannel`,
  `Papers.arxiv_2509_08219.pmfEntropyBase_yunJointMACChannel_lt`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`, Sections III-A and III-B):
- Section III-A, Definition 2: `IsWeaklySymmetric`, `isWeaklySymmetric_def`,
  `isWeaklySymmetric_iff`, `IsWeaklySymmetric.sum_toReal_eq`,
  `IsWeaklySymmetric.pmfShannonEntropyReal_eq`, `IsWeaklySymmetric.pmfEntropyBase_eq`.
- Section III-A, Lemma 1 and optimal-input support consequences:
  `IsWeaklySymmetric.channelOutputPMF_uniformFintype`,
  `IsWeaklySymmetric.channelMutualInfo_le`, `IsWeaklySymmetric.channelMutualInfo_eq_iff`,
  `IsWeaklySymmetric.channelMutualInfo_uniformFintype`, `IsWeaklySymmetric.infoCapacity_eq`,
  `IsWeaklySymmetric.operationalAvgCapacity_eq`, `IsWeaklySymmetric.operationalMaxCapacity_eq`,
  `IsWeaklySymmetric.uniformFintype_mem_optimalInputSet`,
  `IsWeaklySymmetric.mem_optimalInputSet_iff`,
  `IsWeaklySymmetric.support_eq_univ_of_mem_optimalInputSet_of_card_two`,
  `IsWeaklySymmetric.support_eq_univ_of_mem_optimalInputSet_of_card_three`.
- Section III-A, Definition 3 ($G$-game channel; the unique capacity-achieving input condition in
  item 2 is supplied as an explicit hypothesis `huniq` in `ConverseBounds.lean` and
  `SumCapacityEnhancement.lean`): `gameInputSplit`, `GameChannel`,
  `GameChannel.winSubchannelEntropy`, `GameChannel.pmfEntropyBase_subchannel_eq`,
  `GameChannel.pmfEntropyBase_channel_of_mem`, `GameChannel.sum_winSubchannelEntropy_lt_of_notMem`,
  `GameChannel.maxWinSumRate`, `GameChannel.maxWinSumRate_eq_sum_infoCapacity`,
  `GameChannel.maxWinSumRate_nonneg`.
- Section III-A (Example 3) and Section III-B1 (uniform random noise $G$-game channels):
  `depolarizingSubchannel`, `isWeaklySymmetric_depolarizingSubchannel`,
  `optimalInputSet_depolarizingSubchannel_eq_singleton`,
  `support_eq_univ_of_mem_optimalInputSet_depolarizingSubchannel`,
  `pmfEntropyBase_depolarizingSubchannel_lt`, `uniformNoiseGameChannel`,
  `noiselessUniformGameChannel`.
- Companion joint-depolarizing MAC benchmark: `yunJointMACChannel`,
  `pmfEntropyBase_yunJointMACChannel_lt`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory Set

namespace Papers.arxiv_2509_08219

/-! ### Weakly symmetric discrete channels and point-to-point channel capacity -/

section WeaklySymmetric

variable {Q Y : Type*}

/-- A discrete channel `W : DiscreteChannel Q Y` on a finite input alphabet `Q` is weakly symmetric
if every column sum $\sum_{q \in Q} W(y \mid q)$ is independent of $y \in Y$ and any two transition
rows $W(\cdot \mid q)$ and $W(\cdot \mid q')$ are permutations of one another. -/
def IsWeaklySymmetric [Fintype Q] (W : DiscreteChannel Q Y) : Prop :=
  (∀ y₁ y₂ : Y, (∑ q : Q, (W q y₁).toReal) = ∑ q : Q, (W q y₂).toReal) ∧
    (∀ q q' : Q, ∃ σ : Equiv.Perm Y, ∀ y : Y, W q' y = W q (σ y))

/-- Definitional unfolding of `IsWeaklySymmetric`. -/
lemma isWeaklySymmetric_def [Fintype Q] (W : DiscreteChannel Q Y) :
    IsWeaklySymmetric W =
      ((∀ y₁ y₂ : Y, (∑ q : Q, (W q y₁).toReal) = ∑ q : Q, (W q y₂).toReal) ∧
        (∀ q q' : Q, ∃ σ : Equiv.Perm Y, ∀ y : Y, W q' y = W q (σ y))) := rfl

/-- Logical equivalence characterization of `IsWeaklySymmetric`. -/
@[simp, grind =]
theorem isWeaklySymmetric_iff [Fintype Q] {W : DiscreteChannel Q Y} :
    IsWeaklySymmetric W ↔
      (∀ y₁ y₂ : Y, (∑ q : Q, (W q y₁).toReal) = ∑ q : Q, (W q y₂).toReal) ∧
        (∀ q q' : Q, ∃ σ : Equiv.Perm Y, ∀ y : Y, W q' y = W q (σ y)) := Iff.rfl

/-- Column-sum invariance of a weakly symmetric channel across any pair of outputs `y₁, y₂ : Y`. -/
theorem IsWeaklySymmetric.sum_toReal_eq_sum_toReal [Fintype Q] {W : DiscreteChannel Q Y}
    (hW : IsWeaklySymmetric W) (y₁ y₂ : Y) :
    (∑ q : Q, (W q y₁).toReal) = ∑ q : Q, (W q y₂).toReal :=
  hW.1 y₁ y₂

/-- Row-permutation property of a weakly symmetric channel for any pair of inputs `q, q' : Q`. -/
theorem IsWeaklySymmetric.exists_perm [Fintype Q] {W : DiscreteChannel Q Y}
    (hW : IsWeaklySymmetric W) (q q' : Q) :
    ∃ σ : Equiv.Perm Y, ∀ y : Y, W q' y = W q (σ y) :=
  hW.2 q q'

/-- Every column sum $\sum_{q \in Q} W(y \mid q)$ of a weakly symmetric channel `W` into a finite
nonempty output alphabet `Y` equals $|Q| / |Y|$. -/
theorem IsWeaklySymmetric.sum_toReal_eq [Fintype Q] [Fintype Y] [Nonempty Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (y : Y) :
    (∑ q : Q, (W q y).toReal) = (Fintype.card Q : ℝ) / (Fintype.card Y : ℝ) := by
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htot : (∑ y' : Y, ∑ q : Q, (W q y').toReal) = (Fintype.card Q : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [(W _).sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hconst : (∑ y' : Y, ∑ q : Q, (W q y').toReal) =
      (Fintype.card Y : ℝ) * ∑ q : Q, (W q y).toReal := by
    rw [Finset.sum_congr rfl fun y' _ ↦ hW.1 y' y, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [eq_div_iff hY_ne, mul_comm, ← hconst, htot]

/-- All rows of a weakly symmetric channel `W` have identical real-valued Shannon entropy
`pmfShannonEntropyReal`. -/
theorem IsWeaklySymmetric.pmfShannonEntropyReal_eq [Fintype Q] [Fintype Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (q q' : Q) :
    pmfShannonEntropyReal (W q) = pmfShannonEntropyReal (W q') := by
  obtain ⟨σ, hσ⟩ := hW.2 q q'
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
  simp_rw [hσ]
  exact (Equiv.sum_comp σ fun y ↦ Real.negMulLog (W q y).toReal).symm

/-- All rows of a weakly symmetric channel `W` have identical base-`b` Shannon entropy
`pmfEntropyBase b`. -/
theorem IsWeaklySymmetric.pmfEntropyBase_eq [Fintype Q] [Fintype Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (b : ℕ) (q q' : Q) :
    pmfEntropyBase b (W q) = pmfEntropyBase b (W q') := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, hW.pmfShannonEntropyReal_eq q q']

/-- Sending the uniform input distribution `PMF.uniformFintype Q` through a weakly symmetric
channel `W` yields the uniform output distribution `PMF.uniformFintype Y`. -/
theorem IsWeaklySymmetric.channelOutputPMF_uniformFintype [Fintype Q] [Nonempty Q]
    [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) :
    channelOutputPMF (PMF.uniformFintype Q) W = PMF.uniformFintype Y := by
  have hQ_ne : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext y
  refine (ENNReal.toReal_eq_toReal_iff'
    ((channelOutputPMF (PMF.uniformFintype Q) W).apply_ne_top y)
    ((PMF.uniformFintype Y).apply_ne_top y)).mp ?_
  rw [toReal_channelOutputPMF_apply]
  simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, hW.sum_toReal_eq y]
  rw [inv_mul_eq_div, div_div_cancel_left₀ hQ_ne]

/-- For a weakly symmetric channel `W`, the mutual information under any input distribution `p`
equals `pmfEntropyBase 2 (channelOutputPMF p W) - pmfEntropyBase 2 (W q)` for every `q : Q`. -/
theorem IsWeaklySymmetric.channelMutualInfo_eq_sub [Fintype Q] [Fintype Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (p : PMF Q) (q : Q) :
    channelMutualInfo p W =
      pmfEntropyBase 2 (channelOutputPMF p W) - pmfEntropyBase 2 (W q) := by
  have hcond : (∑ q' : Q, (p q').toReal * pmfShannonEntropyReal (W q')) =
      pmfShannonEntropyReal (W q) := by
    have hrow : ∀ q' : Q, pmfShannonEntropyReal (W q') = pmfShannonEntropyReal (W q) :=
      fun q' ↦ hW.pmfShannonEntropyReal_eq q' q
    simp_rw [hrow, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  rw [channelMutualInfo_def, hcond, pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, sub_div]

/-- For a weakly symmetric channel `W`, the mutual information under any input distribution `p` is
at most `Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q)`. -/
theorem IsWeaklySymmetric.channelMutualInfo_le [Fintype Q] [Fintype Y] [Nonempty Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (p : PMF Q) (q : Q) :
    channelMutualInfo p W ≤ Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q) := by
  have _ : Nonempty Y := ‹Nonempty Y›
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hW.channelMutualInfo_eq_sub p q, sub_le_sub_iff_right, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card _) hlog2.le

/-- For a weakly symmetric channel `W`, an input distribution `p` attains
`channelMutualInfo p W = Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q)` if and only if
its induced output distribution `channelOutputPMF p W` is `PMF.uniformFintype Y`. -/
theorem IsWeaklySymmetric.channelMutualInfo_eq_iff [Fintype Q] [Fintype Y] [Nonempty Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (p : PMF Q) (q : Q) :
    channelMutualInfo p W = Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q) ↔
      channelOutputPMF p W = PMF.uniformFintype Y := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hW.channelMutualInfo_eq_sub p q, sub_left_inj, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, Real.logb, div_left_inj₀ hlog2,
    pmfShannonEntropyReal_eq_log_card_iff]

/-- Under uniform input `PMF.uniformFintype Q`, a weakly symmetric channel `W` achieves mutual
information `Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q)`. -/
theorem IsWeaklySymmetric.channelMutualInfo_uniformFintype [Fintype Q] [Nonempty Q]
    [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (q : Q) :
    channelMutualInfo (PMF.uniformFintype Q) W =
      Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q) :=
  (hW.channelMutualInfo_eq_iff (PMF.uniformFintype Q) q).mpr hW.channelOutputPMF_uniformFintype

/-- The single-letter information capacity `infoCapacity W` of a weakly symmetric channel `W`
equals `Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q)` for every `q : Q`. -/
theorem IsWeaklySymmetric.infoCapacity_eq [Fintype Q] [Nonempty Q] [Fintype Y] [Nonempty Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (q : Q) :
    infoCapacity W = Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q) := by
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]
    exact csSup_le ⟨_, ⟨PMF.uniformFintype Q, rfl⟩⟩
      fun _ ⟨p, hp⟩ ↦ hp ▸ hW.channelMutualInfo_le p q
  · rw [← hW.channelMutualInfo_uniformFintype q]
    exact channelMutualInfo_le_infoCapacity (PMF.uniformFintype Q) W

/-- The operational average-error capacity `operationalAvgCapacity W` of a weakly symmetric
channel `W` equals `Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q)` for every `q : Q`. -/
theorem IsWeaklySymmetric.operationalAvgCapacity_eq [Fintype Q] [Nonempty Q]
    [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (q : Q) :
    operationalAvgCapacity W = Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q) := by
  rw [operationalAvgCapacity_eq_infoCapacity, hW.infoCapacity_eq q]

/-- The operational maximum-error capacity `operationalMaxCapacity W` of a weakly symmetric
channel `W` equals `Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q)` for every `q : Q`. -/
theorem IsWeaklySymmetric.operationalMaxCapacity_eq [Fintype Q] [Nonempty Q]
    [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (q : Q) :
    operationalMaxCapacity W = Real.logb 2 (Fintype.card Y) - pmfEntropyBase 2 (W q) := by
  rw [operationalMaxCapacity_eq_infoCapacity, hW.infoCapacity_eq q]

/-- The uniform input distribution `PMF.uniformFintype Q` is capacity-achieving for any weakly
symmetric channel `W`. -/
theorem IsWeaklySymmetric.uniformFintype_mem_optimalInputSet [Fintype Q] [Nonempty Q]
    [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) :
    PMF.uniformFintype Q ∈ optimalInputSet W := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  rw [InformationTheory.mem_optimalInputSet_iff, hW.channelMutualInfo_uniformFintype q₀,
    hW.infoCapacity_eq q₀]

/-- An input distribution `p` is capacity-achieving for a weakly symmetric channel `W` if and only
if its output distribution `channelOutputPMF p W` is `PMF.uniformFintype Y`. -/
theorem IsWeaklySymmetric.mem_optimalInputSet_iff [Fintype Q] [Nonempty Q]
    [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (p : PMF Q) :
    p ∈ optimalInputSet W ↔ channelOutputPMF p W = PMF.uniformFintype Y := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  rw [InformationTheory.mem_optimalInputSet_iff, hW.infoCapacity_eq q₀,
    hW.channelMutualInfo_eq_iff p q₀]

private lemma IsWeaklySymmetric.row_ne_uniformFintype_of_entropy_lt [Fintype Q] [Fintype Y]
    [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) {q₀ : Q}
    (hcap : pmfEntropyBase 2 (W q₀) < Real.logb 2 (Fintype.card Y)) (q : Q) :
    W q ≠ PMF.uniformFintype Y := by
  intro heq
  have h1 : pmfShannonEntropyReal (W q) = Real.log (Fintype.card Y) :=
    (pmfShannonEntropyReal_eq_log_card_iff (W q)).mpr heq
  have h2 : pmfEntropyBase 2 (W q₀) = Real.logb 2 (Fintype.card Y) := by
    rw [← hW.pmfEntropyBase_eq 2 q q₀, pmfEntropyBase_def, Nat.cast_ofNat,
      ← pmfShannonEntropyReal_def, h1, Real.logb]
  exact hcap.ne h2

private lemma IsWeaklySymmetric.sum_sq_sub_uniformFintype_eq [Fintype Q] [Fintype Y] [Nonempty Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (q q' : Q) :
    (∑ y : Y, ((W q' y).toReal - (PMF.uniformFintype Y y).toReal) ^ 2) =
      ∑ y : Y, ((W q y).toReal - (PMF.uniformFintype Y y).toReal) ^ 2 := by
  obtain ⟨σ, hσ⟩ := hW.2 q q'
  have hterm : ∀ y : Y,
      ((W q' y).toReal - (PMF.uniformFintype Y y).toReal) ^ 2 =
        ((W q (σ y)).toReal - (PMF.uniformFintype Y (σ y)).toReal) ^ 2 := fun y ↦ by
    rw [hσ y, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  simp_rw [hterm]
  exact Equiv.sum_comp σ fun y ↦ ((W q y).toReal - (PMF.uniformFintype Y y).toReal) ^ 2

private lemma IsWeaklySymmetric.sum_sq_sub_uniformFintype_pos [Fintype Q] [Fintype Y] [Nonempty Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) {q₀ : Q}
    (hcap : pmfEntropyBase 2 (W q₀) < Real.logb 2 (Fintype.card Y)) (q : Q) :
    0 < ∑ y : Y, ((W q y).toReal - (PMF.uniformFintype Y y).toReal) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm fun h0 ↦ ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0
  refine hW.row_ne_uniformFintype_of_entropy_lt hcap q (PMF.ext fun y ↦ ?_)
  have hy := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall y (Finset.mem_univ y)))
  exact (ENNReal.toReal_eq_toReal_iff' ((W q).apply_ne_top y)
    ((PMF.uniformFintype Y).apply_ne_top y)).mp hy

private lemma IsWeaklySymmetric.sum_sub_uniformFintype_eq_zero [Fintype Q] [Fintype Y] [Nonempty Y]
    {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) (y : Y) :
    (∑ q : Q, ((W q y).toReal - (PMF.uniformFintype Y y).toReal)) = 0 := by
  have hQ : (Fintype.card Q : ℝ) * (PMF.uniformFintype Y y).toReal =
      (Fintype.card Q : ℝ) / (Fintype.card Y : ℝ) := by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [Finset.sum_sub_distrib, hW.sum_toReal_eq y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hQ, sub_self]

private lemma IsWeaklySymmetric.sum_mul_sub_uniformFintype_eq_zero [Fintype Q] [Nonempty Q]
    [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y} (hW : IsWeaklySymmetric W) {p : PMF Q}
    (hp : p ∈ optimalInputSet W) (y : Y) :
    (∑ q : Q, (p q).toReal * ((W q y).toReal - (PMF.uniformFintype Y y).toReal)) = 0 := by
  have hout := (hW.mem_optimalInputSet_iff p).mp hp
  have hy : (channelOutputPMF p W y).toReal = (PMF.uniformFintype Y y).toReal := by rw [hout]
  rw [toReal_channelOutputPMF_apply] at hy
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hy, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, sub_self]

/-- On a two-element input alphabet (`Fintype.card Q = 2`), if a weakly symmetric channel `W` has
strictly positive capacity (`pmfEntropyBase 2 (W q₀) < Real.logb 2 (Fintype.card Y)`), then every
capacity-achieving input distribution `p ∈ optimalInputSet W` has full support `p.support = univ`.
-/
theorem IsWeaklySymmetric.support_eq_univ_of_mem_optimalInputSet_of_card_two
    [Fintype Q] [Nonempty Q] [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y}
    (hW : IsWeaklySymmetric W) (hcard : Fintype.card Q = 2) {q₀ : Q}
    (hcap : pmfEntropyBase 2 (W q₀) < Real.logb 2 (Fintype.card Y)) {p : PMF Q}
    (hp : p ∈ optimalInputSet W) : p.support = Set.univ := by
  classical
  ext q
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  intro hq0
  have hcard_erase : (Finset.univ.erase q).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, hcard]
  obtain ⟨q₁, heq_singleton⟩ := Finset.card_eq_one.mp hcard_erase
  have hsum_two : ∀ f : Q → ℝ, (∑ x : Q, f x) = f q + f q₁ := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ q), heq_singleton, Finset.sum_singleton]
  have hpq0 : (p q).toReal = 0 := by simp [hq0]
  have hpq1 : (p q₁).toReal = 1 := by
    have h1 := p.sum_toReal_eq_one
    rw [hsum_two, hpq0, zero_add] at h1
    exact h1
  have hd1 : ∀ y : Y, (W q₁ y).toReal - (PMF.uniformFintype Y y).toReal = 0 := fun y ↦ by
    have h0 := hW.sum_mul_sub_uniformFintype_eq_zero hp y
    rw [hsum_two, hpq0, zero_mul, zero_add, hpq1, one_mul] at h0
    exact h0
  have hpos := hW.sum_sq_sub_uniformFintype_pos hcap q₁
  simp_rw [hd1, sq, mul_zero, Finset.sum_const_zero] at hpos
  exact lt_irrefl 0 hpos

/-- On a three-element input alphabet (`Fintype.card Q = 3`), if a weakly symmetric channel `W` has
strictly positive capacity (`pmfEntropyBase 2 (W q₀) < Real.logb 2 (Fintype.card Y)`), then every
capacity-achieving input distribution `p ∈ optimalInputSet W` has full support `p.support = univ`.
-/
theorem IsWeaklySymmetric.support_eq_univ_of_mem_optimalInputSet_of_card_three
    [Fintype Q] [Nonempty Q] [Fintype Y] [Nonempty Y] {W : DiscreteChannel Q Y}
    (hW : IsWeaklySymmetric W) (hcard : Fintype.card Q = 3) {q₀ : Q}
    (hcap : pmfEntropyBase 2 (W q₀) < Real.logb 2 (Fintype.card Y)) {p : PMF Q}
    (hp : p ∈ optimalInputSet W) : p.support = Set.univ := by
  classical
  ext q₃
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  intro hq₃0
  have hcard_erase : (Finset.univ.erase q₃).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q₃), Finset.card_univ, hcard]
  obtain ⟨q₁, q₂, hq₁₂, heq_pair⟩ := Finset.card_eq_two.mp hcard_erase
  have hsum_three : ∀ f : Q → ℝ, (∑ q : Q, f q) = f q₃ + (f q₁ + f q₂) := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ q₃), heq_pair, Finset.sum_pair hq₁₂]
  let d : Q → Y → ℝ := fun q y ↦ (W q y).toReal - (PMF.uniformFintype Y y).toReal
  set w₁ : ℝ := (p q₁).toReal
  set w₂ : ℝ := (p q₂).toReal
  have hw₁_nn : 0 ≤ w₁ := ENNReal.toReal_nonneg
  have hw₂_nn : 0 ≤ w₂ := ENNReal.toReal_nonneg
  have hp₃0 : (p q₃).toReal = 0 := by simp [hq₃0]
  have hw_sum : w₁ + w₂ = 1 := by
    have h1 := p.sum_toReal_eq_one
    rw [hsum_three, hp₃0, zero_add] at h1
    exact h1
  have hwd : ∀ y : Y, w₁ * d q₁ y = -(w₂ * d q₂ y) := fun y ↦ by
    have h0 := hW.sum_mul_sub_uniformFintype_eq_zero hp y
    change (∑ q : Q, (p q).toReal * d q y) = 0 at h0
    rw [hsum_three, hp₃0, zero_mul, zero_add] at h0
    change w₁ * d q₁ y + w₂ * d q₂ y = 0 at h0
    linarith
  have hsq_pt : ∀ y : Y, w₁ ^ 2 * (d q₁ y) ^ 2 = w₂ ^ 2 * (d q₂ y) ^ 2 := fun y ↦ by
    calc w₁ ^ 2 * (d q₁ y) ^ 2 = (w₁ * d q₁ y) ^ 2 := by ring
      _ = (-(w₂ * d q₂ y)) ^ 2 := by rw [hwd y]
      _ = w₂ ^ 2 * (d q₂ y) ^ 2 := by ring
  have hsq_sum : w₁ ^ 2 * (∑ y : Y, (d q₁ y) ^ 2) = w₂ ^ 2 * (∑ y : Y, (d q₂ y) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ hsq_pt y
  have hS_eq : (∑ y : Y, (d q₂ y) ^ 2) = ∑ y : Y, (d q₁ y) ^ 2 :=
    hW.sum_sq_sub_uniformFintype_eq q₁ q₂
  have hS_pos : 0 < ∑ y : Y, (d q₁ y) ^ 2 := hW.sum_sq_sub_uniformFintype_pos hcap q₁
  rw [hS_eq] at hsq_sum
  have hw_sq_eq : w₁ ^ 2 = w₂ ^ 2 := mul_right_cancel₀ hS_pos.ne' hsq_sum
  have hw_eq : w₁ = w₂ := by nlinarith
  have hw₁_pos : w₁ ≠ 0 := by linarith
  have hd_add : ∀ y : Y, d q₁ y + d q₂ y = 0 := fun y ↦ by
    have h0 := hwd y
    rw [← hw_eq] at h0
    have h1 : w₁ * (d q₁ y + d q₂ y) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hw₁_pos
  have hd₃ : ∀ y : Y, d q₃ y = 0 := fun y ↦ by
    have hcol := hW.sum_sub_uniformFintype_eq_zero y
    change (∑ q : Q, d q y) = 0 at hcol
    rw [hsum_three, hd_add y, add_zero] at hcol
    exact hcol
  have hpos₃ : 0 < ∑ y : Y, (d q₃ y) ^ 2 := hW.sum_sq_sub_uniformFintype_pos hcap q₃
  simp_rw [hd₃, sq, mul_zero, Finset.sum_const_zero] at hpos₃
  exact lt_irrefl 0 hpos₃

end WeaklySymmetric

/-! ### Game-induced interference channels and conditional output entropy bounds -/

section GameChannels

variable {ι : Type*}

/-- Canonical equivalence splitting a family of question-answer pairs `∀ i : ι, Q i × A i` into a
question tuple `∀ i : ι, Q i` and an answer tuple `∀ i : ι, A i`. -/
def gameInputSplit {Q A : ι → Type*} :
    (∀ i : ι, Q i × A i) ≃ (∀ i : ι, Q i) × (∀ i : ι, A i) where
  toFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `gameInputSplit`. -/
lemma gameInputSplit_def {Q A : ι → Type*} :
    (gameInputSplit : (∀ i : ι, Q i × A i) ≃ (∀ i : ι, Q i) × (∀ i : ι, A i)) =
      { toFun := fun x ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2)
        invFun := fun p i ↦ (p.1 i, p.2 i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- Evaluation of `gameInputSplit` on an input tuple `x : ∀ i : ι, Q i × A i`. -/
@[simp, grind =]
theorem gameInputSplit_apply {Q A : ι → Type*} (x : ∀ i : ι, Q i × A i) :
    gameInputSplit x = (fun i ↦ (x i).1, fun i ↦ (x i).2) := rfl

/-- First projection of `gameInputSplit x` at party `i` is `(x i).1`. -/
@[simp, grind =]
theorem gameInputSplit_fst_apply {Q A : ι → Type*} (x : ∀ i : ι, Q i × A i) (i : ι) :
    (gameInputSplit x).1 i = (x i).1 := rfl

/-- Second projection of `gameInputSplit x` at party `i` is `(x i).2`. -/
@[simp, grind =]
theorem gameInputSplit_snd_apply {Q A : ι → Type*} (x : ∀ i : ι, Q i × A i) (i : ι) :
    (gameInputSplit x).2 i = (x i).2 := rfl

/-- Evaluation of `gameInputSplit.symm` on a pair of question and answer tuples `p` at party `i`. -/
@[simp, grind =]
theorem gameInputSplit_symm_apply {Q A : ι → Type*} (p : (∀ i : ι, Q i) × (∀ i : ι, A i)) (i : ι) :
    gameInputSplit.symm p i = (p.1 i, p.2 i) := rfl

variable [Fintype ι] [DecidableEq ι] {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Fintype (Y i)]

/-- A $G$-game channel parameterized by a winning-condition set
`Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))`, consisting of a multi-party discrete channel
`channel : DiscreteChannel (∀ i : ι, Q i × A i) (∀ i : ι, Y i)` and weakly symmetric single-party
subchannels `subchannel : ∀ i : ι, DiscreteChannel (Q i) (Y i)` such that `channel` decomposes into
the product of `subchannel i` whenever the input tuple lies in `Wset` and has strictly larger
base-$2$ conditional output entropy outside `Wset` than inside `Wset`. -/
@[ext]
structure GameChannel (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) where
  /-- Multi-party discrete memoryless channel from `∀ i : ι, Q i × A i` to `∀ i : ι, Y i`. -/
  channel : DiscreteChannel (∀ i : ι, Q i × A i) (∀ i : ι, Y i)
  /-- Single-party subchannels governing the parallel product decomposition on the winning set. -/
  subchannel : ∀ i : ι, DiscreteChannel (Q i) (Y i)
  /-- Each single-party subchannel is weakly symmetric. -/
  subchannel_weaklySymmetric : ∀ i : ι, IsWeaklySymmetric (subchannel i)
  /-- On the winning set `Wset`, `channel x` factors into the product of `subchannel i (x i).1`. -/
  channel_eq_pi_of_mem : ∀ x : ∀ i : ι, Q i × A i,
    gameInputSplit x ∈ Wset → channel x = PMF.pi (fun i ↦ subchannel i (x i).1)
  /-- Inputs in `Wset` have strictly smaller conditional output entropy than inputs outside `Wset`.
  -/
  condEntropy_lt_of_notMem : ∀ x x' : ∀ i : ι, Q i × A i,
    gameInputSplit x ∈ Wset → gameInputSplit x' ∉ Wset →
      pmfEntropyBase 2 (channel x) < pmfEntropyBase 2 (channel x')

variable {Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))}

/-- On the winning set `Wset`, the base-$2$ conditional output entropy of `W.channel x` decomposes
into the sum of the single-party subchannel output entropies. -/
theorem GameChannel.pmfEntropyBase_channel_eq_sum_subchannel_of_mem
    (W : GameChannel (Y := Y) Wset) {x : ∀ i : ι, Q i × A i} (hx : gameInputSplit x ∈ Wset) :
    pmfEntropyBase 2 (W.channel x) = ∑ i : ι, pmfEntropyBase 2 (W.subchannel i (x i).1) := by
  rw [W.channel_eq_pi_of_mem x hx, pmfEntropyBase_pi 2]

variable [∀ i, Nonempty (Q i)]

/-- Common row conditional output entropy $h_i^w = H_2(Y_i \mid Q_i = q_i)$ of the $i$-th weakly
symmetric winning subchannel of a game channel `W`. -/
def GameChannel.winSubchannelEntropy (W : GameChannel (Y := Y) Wset) (i : ι) : ℝ :=
  pmfEntropyBase 2 (W.subchannel i (Classical.arbitrary (Q i)))

/-- Definitional unfolding of `GameChannel.winSubchannelEntropy`. -/
lemma GameChannel.winSubchannelEntropy_def (W : GameChannel (Y := Y) Wset) (i : ι) :
    W.winSubchannelEntropy i =
      pmfEntropyBase 2 (W.subchannel i (Classical.arbitrary (Q i))) := rfl

/-- Nonnegativity of `GameChannel.winSubchannelEntropy`. -/
theorem GameChannel.winSubchannelEntropy_nonneg (W : GameChannel (Y := Y) Wset) (i : ι) :
    0 ≤ W.winSubchannelEntropy i :=
  pmfEntropyBase_nonneg 2 _

/-- Every input `q : Q i` to `W.subchannel i` has base-$2$ output entropy equal to
`W.winSubchannelEntropy i`. -/
@[simp, grind =]
theorem GameChannel.pmfEntropyBase_subchannel_eq (W : GameChannel (Y := Y) Wset) (i : ι) (q : Q i) :
    pmfEntropyBase 2 (W.subchannel i q) = W.winSubchannelEntropy i :=
  (W.subchannel_weaklySymmetric i).pmfEntropyBase_eq 2 q (Classical.arbitrary (Q i))

/-- For every winning input `x` (`gameInputSplit x ∈ Wset`), the base-$2$ conditional output
entropy `pmfEntropyBase 2 (W.channel x)` equals the constant sum `∑ i : ι, W.winSubchannelEntropy i`
independent of `x`. -/
theorem GameChannel.pmfEntropyBase_channel_of_mem (W : GameChannel (Y := Y) Wset)
    {x : ∀ i : ι, Q i × A i} (hx : gameInputSplit x ∈ Wset) :
    pmfEntropyBase 2 (W.channel x) = ∑ i : ι, W.winSubchannelEntropy i := by
  rw [W.pmfEntropyBase_channel_eq_sum_subchannel_of_mem hx]
  exact Finset.sum_congr rfl fun i _ ↦ W.pmfEntropyBase_subchannel_eq i (x i).1

/-- Whenever `Wset` is nonempty, every non-winning input `x'` (`gameInputSplit x' ∉ Wset`) has
base-$2$ conditional output entropy strictly exceeding `∑ i : ι, W.winSubchannelEntropy i`. -/
theorem GameChannel.sum_winSubchannelEntropy_lt_of_notMem (W : GameChannel (Y := Y) Wset)
    (hne : Wset.Nonempty) {x' : ∀ i : ι, Q i × A i} (hx' : gameInputSplit x' ∉ Wset) :
    (∑ i : ι, W.winSubchannelEntropy i) < pmfEntropyBase 2 (W.channel x') := by
  obtain ⟨p, hp⟩ := hne
  have hx : gameInputSplit (gameInputSplit.symm p) ∈ Wset := by
    rwa [gameInputSplit.apply_symm_apply]
  rw [← W.pmfEntropyBase_channel_of_mem hx]
  exact W.condEntropy_lt_of_notMem (gameInputSplit.symm p) x' hx hx'

/-- Maximum winning sum rate $\sum_{i \in \iota} (\log_2 |Y_i| - h_i^w)$ across the parallel
winning subchannels of a game channel `W`. -/
def GameChannel.maxWinSumRate (W : GameChannel (Y := Y) Wset) : ℝ :=
  ∑ i : ι, (Real.logb 2 (Fintype.card (Y i)) - W.winSubchannelEntropy i)

/-- Definitional unfolding of `GameChannel.maxWinSumRate`. -/
lemma GameChannel.maxWinSumRate_def (W : GameChannel (Y := Y) Wset) :
    W.maxWinSumRate = ∑ i : ι, (Real.logb 2 (Fintype.card (Y i)) - W.winSubchannelEntropy i) := rfl

/-- The maximum winning sum rate `W.maxWinSumRate` equals
`Real.logb 2 (Fintype.card (∀ i : ι, Y i)) - ∑ i : ι, W.winSubchannelEntropy i`. -/
theorem GameChannel.maxWinSumRate_eq_logb_card_pi_sub [∀ i, Nonempty (Y i)]
    (W : GameChannel (Y := Y) Wset) :
    W.maxWinSumRate =
      Real.logb 2 (Fintype.card (∀ i : ι, Y i)) - ∑ i : ι, W.winSubchannelEntropy i := by
  rw [GameChannel.maxWinSumRate_def, Finset.sum_sub_distrib]; congr 1
  rw [Fintype.card_pi, Nat.cast_prod, Real.logb,
    Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero, Finset.sum_div]
  rfl

/-- The maximum winning sum rate `W.maxWinSumRate` equals the sum of the single-letter information
capacities `∑ i : ι, infoCapacity (W.subchannel i)`. -/
theorem GameChannel.maxWinSumRate_eq_sum_infoCapacity [∀ i, Nonempty (Y i)]
    (W : GameChannel (Y := Y) Wset) :
    W.maxWinSumRate = ∑ i : ι, infoCapacity (W.subchannel i) := by
  rw [GameChannel.maxWinSumRate_def]
  exact Finset.sum_congr rfl fun i _ ↦
    ((W.subchannel_weaklySymmetric i).infoCapacity_eq (Classical.arbitrary (Q i))).symm

/-- Nonnegativity of `GameChannel.maxWinSumRate`. -/
theorem GameChannel.maxWinSumRate_nonneg [∀ i, Nonempty (Y i)] (W : GameChannel (Y := Y) Wset) :
    0 ≤ W.maxWinSumRate := by
  rw [W.maxWinSumRate_eq_sum_infoCapacity]
  exact Finset.sum_nonneg fun i _ ↦ infoCapacity_nonneg (W.subchannel i)

end GameChannels

/-! ### Uniform-noise depolarizing subchannels, parallel game channels, and joint MAC channels -/

section DepolarizingExamples

/-- Normalization identity for the transition row of a uniform-noise depolarizing subchannel. -/
lemma depolarizingSubchannel_sum_eq_one (Q : Type*) [Fintype Q] [Nonempty Q]
    [DecidableEq Q] (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q : Q) :
    (∑ y : Q, ENNReal.ofReal
      (if y = q then η + (1 - η) / (Fintype.card Q : ℝ)
        else (1 - η) / (Fintype.card Q : ℝ))) = 1 := by
  have hQ_pos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : ∀ y : Q, 0 ≤ (if y = q then η + (1 - η) / (Fintype.card Q : ℝ)
      else (1 - η) / (Fintype.card Q : ℝ)) := fun y ↦ by
    split_ifs
    · exact add_nonneg hη0 (div_nonneg (sub_nonneg.mpr hη1) hQ_pos.le)
    · exact div_nonneg (sub_nonneg.mpr hη1) hQ_pos.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y]
  have hsplit : ∀ y : Q,
      (if y = q then η + (1 - η) / (Fintype.card Q : ℝ)
        else (1 - η) / (Fintype.card Q : ℝ)) =
      (if y = q then η else 0) + (1 - η) / (Fintype.card Q : ℝ) := fun y ↦ by
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hQ_pos.ne', add_sub_cancel, ENNReal.ofReal_one]

/-- Uniform-noise depolarizing subchannel on a finite nonempty alphabet `Q` with fidelity parameter
$\eta \in [0, 1]$ and transition probabilities
$W_\eta(y \mid q) = \eta \delta_{y, q} + (1 - \eta) / |Q|$. -/
def depolarizingSubchannel (Q : Type*) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : DiscreteChannel Q Q :=
  fun q ↦ PMF.ofFintype
    (fun y : Q ↦ ENNReal.ofReal
      (if y = q then η + (1 - η) / (Fintype.card Q : ℝ) else (1 - η) / (Fintype.card Q : ℝ)))
    (depolarizingSubchannel_sum_eq_one Q η hη0 hη1 q)

/-- Definitional unfolding of `depolarizingSubchannel`. -/
lemma depolarizingSubchannel_def (Q : Type*) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    depolarizingSubchannel Q η hη0 hη1 =
      fun q ↦ PMF.ofFintype
        (fun y : Q ↦ ENNReal.ofReal
          (if y = q then η + (1 - η) / (Fintype.card Q : ℝ)
            else (1 - η) / (Fintype.card Q : ℝ)))
        (depolarizingSubchannel_sum_eq_one Q η hη0 hη1 q) := rfl

/-- Pointwise evaluation of `depolarizingSubchannel Q η hη0 hη1 q y`. -/
@[simp, grind =]
theorem depolarizingSubchannel_apply (Q : Type*) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q y : Q) :
    depolarizingSubchannel Q η hη0 hη1 q y =
      ENNReal.ofReal (if y = q then η + (1 - η) / (Fintype.card Q : ℝ)
        else (1 - η) / (Fintype.card Q : ℝ)) := rfl

/-- Real-valued transition probability `(depolarizingSubchannel Q η hη0 hη1 q y).toReal`. -/
theorem toReal_depolarizingSubchannel_apply (Q : Type*) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q y : Q) :
    (depolarizingSubchannel Q η hη0 hη1 q y).toReal =
      if y = q then η + (1 - η) / (Fintype.card Q : ℝ)
      else (1 - η) / (Fintype.card Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  rw [depolarizingSubchannel_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact add_nonneg hη0 (div_nonneg (sub_nonneg.mpr hη1) hQ_pos.le)
  · exact div_nonneg (sub_nonneg.mpr hη1) hQ_pos.le

/-- Every uniform-noise depolarizing subchannel `depolarizingSubchannel Q η hη0 hη1` is weakly
symmetric. -/
theorem isWeaklySymmetric_depolarizingSubchannel (Q : Type*) [Fintype Q] [Nonempty Q]
    [DecidableEq Q] (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsWeaklySymmetric (depolarizingSubchannel Q η hη0 hη1) := by
  have hQ_pos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hcol : ∀ y : Q, (∑ q : Q, (depolarizingSubchannel Q η hη0 hη1 q y).toReal) = 1 := fun y ↦ by
    have hsplit : ∀ q : Q,
        (depolarizingSubchannel Q η hη0 hη1 q y).toReal =
          (if y = q then η else 0) + (1 - η) / (Fintype.card Q : ℝ) := fun q ↦ by
      rw [toReal_depolarizingSubchannel_apply]; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hQ_pos.ne', add_sub_cancel]
  refine ⟨fun y₁ y₂ ↦ by rw [hcol y₁, hcol y₂], fun q q' ↦ ⟨Equiv.swap q q', fun y ↦ ?_⟩⟩
  rw [depolarizingSubchannel_apply, depolarizingSubchannel_apply]
  have hswap : (Equiv.swap q q' y = q) ↔ (y = q') := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Equiv.swap_apply_right]⟩
    simpa using congrArg (Equiv.swap q q') h
  simp only [hswap]

/-- Real-valued output probability of `depolarizingSubchannel Q η hη0 hη1` under input `p : PMF Q`:
`(p W_\eta)(y) = \eta p(y) + (1 - \eta) / |Q|`. -/
theorem toReal_channelOutputPMF_depolarizingSubchannel_apply {Q : Type*} [Fintype Q] [Nonempty Q]
    [DecidableEq Q] (p : PMF Q) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (y : Q) :
    (channelOutputPMF p (depolarizingSubchannel Q η hη0 hη1) y).toReal =
      η * (p y).toReal + (1 - η) / (Fintype.card Q : ℝ) := by
  rw [toReal_channelOutputPMF_apply]
  have hsplit : ∀ q : Q,
      (p q).toReal * (depolarizingSubchannel Q η hη0 hη1 q y).toReal =
        (if y = q then η * (p q).toReal else 0) +
          (p q).toReal * ((1 - η) / (Fintype.card Q : ℝ)) := fun q ↦ by
    rw [toReal_depolarizingSubchannel_apply]; split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- For strictly positive fidelity `0 < η`, the output of `depolarizingSubchannel Q η hη0 hη1` is
uniform if and only if the input distribution `p` is `PMF.uniformFintype Q`. -/
theorem channelOutputPMF_depolarizingSubchannel_eq_uniformFintype_iff {Q : Type*} [Fintype Q]
    [Nonempty Q] [DecidableEq Q] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη_pos : 0 < η)
    (p : PMF Q) :
    channelOutputPMF p (depolarizingSubchannel Q η hη0 hη1) = PMF.uniformFintype Q ↔
      p = PMF.uniformFintype Q := by
  refine ⟨fun hout ↦ PMF.ext fun y ↦ ?_, fun hp ↦ by
    rw [hp]
    exact (isWeaklySymmetric_depolarizingSubchannel Q η hη0 hη1).channelOutputPMF_uniformFintype⟩
  have hy : (channelOutputPMF p (depolarizingSubchannel Q η hη0 hη1) y).toReal =
      (PMF.uniformFintype Q y).toReal := by rw [hout]
  rw [toReal_channelOutputPMF_depolarizingSubchannel_apply, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast] at hy
  have hpy : (p y).toReal = (PMF.uniformFintype Q y).toReal := by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hmul : η * (p y).toReal = η * (Fintype.card Q : ℝ)⁻¹ := by
      have : η * (p y).toReal + (1 - η) * (Fintype.card Q : ℝ)⁻¹ =
          1 * (Fintype.card Q : ℝ)⁻¹ := by
        simpa [div_eq_mul_inv] using hy
      linarith
    exact mul_left_cancel₀ hη_pos.ne' hmul
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top y)
    ((PMF.uniformFintype Q).apply_ne_top y)).mp hpy

/-- For `0 < η` and `2 ≤ Fintype.card Q`, `PMF.uniformFintype Q` is the unique capacity-achieving
input distribution of `depolarizingSubchannel Q η hη0 hη1`. -/
theorem optimalInputSet_depolarizingSubchannel_eq_singleton {Q : Type*} [Fintype Q] [Nonempty Q]
    [DecidableEq Q] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη_pos : 0 < η)
    (hcard : 2 ≤ Fintype.card Q) :
    optimalInputSet (depolarizingSubchannel Q η hη0 hη1) = {PMF.uniformFintype Q} := by
  have _ := hcard
  ext p
  rw [(isWeaklySymmetric_depolarizingSubchannel Q η hη0 hη1).mem_optimalInputSet_iff p,
    channelOutputPMF_depolarizingSubchannel_eq_uniformFintype_iff hη0 hη1 hη_pos p,
    Set.mem_singleton_iff]

/-- Every capacity-achieving input distribution for `depolarizingSubchannel Q η hη0 hη1` with
`0 < η` and `2 ≤ Fintype.card Q` has full support `Set.univ`. -/
theorem support_eq_univ_of_mem_optimalInputSet_depolarizingSubchannel {Q : Type*} [Fintype Q]
    [Nonempty Q] [DecidableEq Q] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη_pos : 0 < η)
    (hcard : 2 ≤ Fintype.card Q) {p : PMF Q}
    (hp : p ∈ optimalInputSet (depolarizingSubchannel Q η hη0 hη1)) :
    p.support = Set.univ := by
  rw [optimalInputSet_depolarizingSubchannel_eq_singleton hη0 hη1 hη_pos hcard,
    Set.mem_singleton_iff] at hp
  rw [hp, PMF.support_uniformFintype]

private lemma depolarizingSubchannel_ne_uniformFintype {Q : Type*} [Fintype Q] [Nonempty Q]
    [DecidableEq Q] (hcard : 2 ≤ Fintype.card Q) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη_pos : 0 < η) (q : Q) :
    depolarizingSubchannel Q η hη0 hη1 q ≠ PMF.uniformFintype Q := by
  intro heq
  have hQ_gt1 : (1 : ℝ) < Fintype.card Q := by exact_mod_cast (by omega : 1 < Fintype.card Q)
  have hQ_pos : (0 : ℝ) < Fintype.card Q := by linarith
  have hq : (depolarizingSubchannel Q η hη0 hη1 q q).toReal =
      (PMF.uniformFintype Q q).toReal := by rw [heq]
  rw [toReal_depolarizingSubchannel_apply, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast] at hq
  simp only [↓reduceIte] at hq
  have hmul : (η + (1 - η) / (Fintype.card Q : ℝ)) * (Fintype.card Q : ℝ) =
      (Fintype.card Q : ℝ)⁻¹ * (Fintype.card Q : ℝ) := congrArg (· * (Fintype.card Q : ℝ)) hq
  rw [add_mul, div_mul_cancel₀ _ hQ_pos.ne', inv_mul_cancel₀ hQ_pos.ne'] at hmul
  nlinarith

/-- Strict monotonicity of conditional output entropy for depolarizing subchannels: when
`2 ≤ Fintype.card Q` and `0 ≤ η_l < η_w ≤ 1`, the noisier subchannel `η_l` has strictly larger
base-$2$ output entropy than `η_w`. -/
theorem pmfEntropyBase_depolarizingSubchannel_lt {Q : Type*} [Fintype Q] [Nonempty Q]
    [DecidableEq Q] (hcard : 2 ≤ Fintype.card Q) {η_l η_w : ℝ} (h0 : 0 ≤ η_l)
    (hlt : η_l < η_w) (h1 : η_w ≤ 1) (q : Q) :
    pmfEntropyBase 2 (depolarizingSubchannel Q η_w (h0.trans hlt.le) h1 q) <
      pmfEntropyBase 2 (depolarizingSubchannel Q η_l h0 (hlt.le.trans h1) q) := by
  have hηw_pos : 0 < η_w := lt_of_le_of_lt h0 hlt
  have ha_nn : 0 ≤ η_l / η_w := div_nonneg h0 hηw_pos.le
  have hb_pos : 0 < 1 - η_l / η_w := sub_pos.mpr ((div_lt_one hηw_pos).mpr hlt)
  let a : ℝ≥0 := ⟨η_l / η_w, ha_nn⟩
  let b : ℝ≥0 := ⟨1 - η_l / η_w, hb_pos.le⟩
  have hab : a + b = 1 := by
    ext
    change η_l / η_w + (1 - η_l / η_w) = 1
    ring
  set pw := depolarizingSubchannel Q η_w (h0.trans hlt.le) h1 q
  set pl := depolarizingSubchannel Q η_l h0 (hlt.le.trans h1) q
  set u := PMF.uniformFintype Q
  have hmix : pl = pw.mix hab u := by
    ext y
    refine (ENNReal.toReal_eq_toReal_iff' (pl.apply_ne_top y) ((pw.mix hab u).apply_ne_top y)).mp ?_
    rw [PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (pw.apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (u.apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    have ha_coe : (a : ℝ) = η_l / η_w := rfl
    have hb_coe : (b : ℝ) = 1 - η_l / η_w := rfl
    rw [ha_coe, hb_coe]
    dsimp only [pl, pw, u]
    rw [toReal_depolarizingSubchannel_apply, toReal_depolarizingSubchannel_apply,
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hηw_ne : η_w ≠ 0 := hηw_pos.ne'
    split_ifs
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      calc η_l + (1 - η_l) * (Fintype.card Q : ℝ)⁻¹
          = (η_l / η_w * η_w) * (1 - (Fintype.card Q : ℝ)⁻¹) + (Fintype.card Q : ℝ)⁻¹ := by
            rw [div_mul_cancel₀ _ hηw_ne]; ring
        _ = η_l / η_w * (η_w + (1 - η_w) * (Fintype.card Q : ℝ)⁻¹) +
              (1 - η_l / η_w) * (Fintype.card Q : ℝ)⁻¹ := by ring
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      calc (1 - η_l) * (Fintype.card Q : ℝ)⁻¹
          = (1 - (η_l / η_w * η_w)) * (Fintype.card Q : ℝ)⁻¹ := by
            rw [div_mul_cancel₀ _ hηw_ne]
        _ = η_l / η_w * ((1 - η_w) * (Fintype.card Q : ℝ)⁻¹) +
              (1 - η_l / η_w) * (Fintype.card Q : ℝ)⁻¹ := by ring
  have hu_ent : pmfShannonEntropyReal u = Real.log (Fintype.card Q) :=
    (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl
  have hpw_lt_u : pmfShannonEntropyReal pw < pmfShannonEntropyReal u := by
    rw [hu_ent]
    refine lt_of_le_of_ne (pmfShannonEntropyReal_le_log_card pw) fun heq ↦ ?_
    exact depolarizingSubchannel_ne_uniformFintype hcard (h0.trans hlt.le) h1 hηw_pos q
      ((pmfShannonEntropyReal_eq_log_card_iff pw).mp heq)
  have hconc := add_mul_pmfShannonEntropyReal_le_mix hab pw u
  rw [← hmix] at hconc
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hb_r_pos : 0 < (b : ℝ) := hb_pos
  have hmul_lt := mul_lt_mul_of_pos_left hpw_lt_u hb_r_pos
  have hstrict : pmfShannonEntropyReal pw < pmfShannonEntropyReal pl := by
    have hsum_pw : pmfShannonEntropyReal pw =
        (a : ℝ) * pmfShannonEntropyReal pw + (b : ℝ) * pmfShannonEntropyReal pw := by
      rw [← add_mul, hab_r, one_mul]
    linarith
  rw [pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def]
  exact div_lt_div_of_pos_right hstrict (Real.log_pos (by norm_num))

/-- Parallel uniform-noise $G$-game channel that decomposes into independent depolarizing
subchannels with fidelity $\eta_w$ when `gameInputSplit x ∈ Wset` and with fidelity $\eta_l$ when
`gameInputSplit x ∉ Wset`, for $0 \le \eta_l < \eta_w \le 1$ and $2 \le |Q_i|$. -/
def uniformNoiseGameChannel {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (hcard : ∀ i, 2 ≤ Fintype.card (Q i))
    (η_w η_l : ℝ) (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1) :
    GameChannel (Y := Q) Wset where
  channel x := by
    classical
    exact if gameInputSplit x ∈ Wset
      then PMF.pi (fun i ↦ depolarizingSubchannel (Q i) η_w (h0.trans hlt.le) h1 (x i).1)
      else PMF.pi (fun i ↦ depolarizingSubchannel (Q i) η_l h0 (hlt.le.trans h1) (x i).1)
  subchannel i := depolarizingSubchannel (Q i) η_w (h0.trans hlt.le) h1
  subchannel_weaklySymmetric i :=
    isWeaklySymmetric_depolarizingSubchannel (Q i) η_w (h0.trans hlt.le) h1
  channel_eq_pi_of_mem x hx := by simp only [hx, ↓reduceIte]
  condEntropy_lt_of_notMem x x' hx hx' := by
    simp only [hx, ↓reduceIte, hx']
    rw [pmfEntropyBase_pi 2, pmfEntropyBase_pi 2]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    rw [(isWeaklySymmetric_depolarizingSubchannel (Q i) η_l h0 (hlt.le.trans h1))
      |>.pmfEntropyBase_eq 2 (x' i).1 (x i).1]
    exact pmfEntropyBase_depolarizingSubchannel_lt (hcard i) h0 hlt h1 (x i).1

/-- Definitional unfolding of `(uniformNoiseGameChannel Wset hcard η_w η_l h0 hlt h1).subchannel`.
-/
@[simp, grind =]
theorem uniformNoiseGameChannel_subchannel {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (hcard : ∀ i, 2 ≤ Fintype.card (Q i))
    (η_w η_l : ℝ) (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1) (i : ι) :
    (uniformNoiseGameChannel Wset hcard η_w η_l h0 hlt h1).subchannel i =
      depolarizingSubchannel (Q i) η_w (h0.trans hlt.le) h1 := rfl

/-- Evaluation of `(uniformNoiseGameChannel Wset hcard η_w η_l h0 hlt h1).channel` on `Wset`. -/
theorem uniformNoiseGameChannel_channel_of_mem {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (hcard : ∀ i, 2 ≤ Fintype.card (Q i))
    (η_w η_l : ℝ) (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1)
    {x : ∀ i : ι, Q i × A i} (hx : gameInputSplit x ∈ Wset) :
    (uniformNoiseGameChannel Wset hcard η_w η_l h0 hlt h1).channel x =
      PMF.pi (fun i ↦ depolarizingSubchannel (Q i) η_w (h0.trans hlt.le) h1 (x i).1) := by
  simp only [uniformNoiseGameChannel, hx, ↓reduceIte]

/-- Evaluation of `(uniformNoiseGameChannel Wset hcard η_w η_l h0 hlt h1).channel` outside `Wset`.
-/
theorem uniformNoiseGameChannel_channel_of_notMem {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, DecidableEq (Q i)] (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i)))
    (hcard : ∀ i, 2 ≤ Fintype.card (Q i)) (η_w η_l : ℝ) (h0 : 0 ≤ η_l) (hlt : η_l < η_w)
    (h1 : η_w ≤ 1) {x : ∀ i : ι, Q i × A i} (hx : gameInputSplit x ∉ Wset) :
    (uniformNoiseGameChannel Wset hcard η_w η_l h0 hlt h1).channel x =
      PMF.pi (fun i ↦ depolarizingSubchannel (Q i) η_l h0 (hlt.le.trans h1) (x i).1) := by
  simp only [uniformNoiseGameChannel, hx, ↓reduceIte]

/-- Special case of `uniformNoiseGameChannel` with noiseless winning subchannels ($\eta_w = 1$) and
completely uniform losing subchannels ($\eta_l = 0$). -/
def noiselessUniformGameChannel {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (hcard : ∀ i, 2 ≤ Fintype.card (Q i)) :
    GameChannel (Y := Q) Wset :=
  uniformNoiseGameChannel Wset hcard 1 0 le_rfl zero_lt_one le_rfl

/-- Definitional unfolding of `noiselessUniformGameChannel`. -/
lemma noiselessUniformGameChannel_def {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (hcard : ∀ i, 2 ≤ Fintype.card (Q i)) :
    noiselessUniformGameChannel Wset hcard =
      uniformNoiseGameChannel Wset hcard 1 0 le_rfl zero_lt_one le_rfl := rfl

/-- Joint-depolarizing multiple-access game channel on output alphabet `∀ i : ι, Q i`, defined as
`depolarizingSubchannel (∀ i : ι, Q i) η_w` on `(gameInputSplit x).1` when
`gameInputSplit x ∈ Wset` and `depolarizingSubchannel (∀ i : ι, Q i) η_l` otherwise. -/
def yunJointMACChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (η_w η_l : ℝ)
    (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1) :
    DiscreteChannel (∀ i : ι, Q i × A i) (∀ i : ι, Q i) :=
  fun x ↦ by
    classical
    exact if gameInputSplit x ∈ Wset
      then depolarizingSubchannel (∀ i : ι, Q i) η_w (h0.trans hlt.le) h1 (gameInputSplit x).1
      else depolarizingSubchannel (∀ i : ι, Q i) η_l h0 (hlt.le.trans h1) (gameInputSplit x).1

/-- Definitional unfolding of `yunJointMACChannel`. -/
lemma yunJointMACChannel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (η_w η_l : ℝ)
    (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1) :
    yunJointMACChannel Wset η_w η_l h0 hlt h1 =
      fun x ↦ by
        classical
        exact if gameInputSplit x ∈ Wset
          then depolarizingSubchannel (∀ i : ι, Q i) η_w (h0.trans hlt.le) h1 (gameInputSplit x).1
          else depolarizingSubchannel (∀ i : ι, Q i) η_l h0 (hlt.le.trans h1)
            (gameInputSplit x).1 := rfl

/-- Evaluation of `yunJointMACChannel` on a winning input `gameInputSplit x ∈ Wset`. -/
theorem yunJointMACChannel_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (η_w η_l : ℝ)
    (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1)
    {x : ∀ i : ι, Q i × A i} (hx : gameInputSplit x ∈ Wset) :
    yunJointMACChannel Wset η_w η_l h0 hlt h1 x =
      depolarizingSubchannel (∀ i : ι, Q i) η_w (h0.trans hlt.le) h1 (gameInputSplit x).1 := by
  simp only [yunJointMACChannel, hx, ↓reduceIte]

/-- Evaluation of `yunJointMACChannel` on a non-winning input `gameInputSplit x ∉ Wset`. -/
theorem yunJointMACChannel_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))) (η_w η_l : ℝ)
    (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1)
    {x : ∀ i : ι, Q i × A i} (hx : gameInputSplit x ∉ Wset) :
    yunJointMACChannel Wset η_w η_l h0 hlt h1 x =
      depolarizingSubchannel (∀ i : ι, Q i) η_l h0 (hlt.le.trans h1) (gameInputSplit x).1 := by
  simp only [yunJointMACChannel, hx, ↓reduceIte]

/-- Conditional output entropy inequality for `yunJointMACChannel`: when the joint question space
`∀ i : ι, Q i` has at least two elements, any winning input `x` has strictly smaller base-$2$
conditional output entropy than any non-winning input `x'`. -/
theorem pmfEntropyBase_yunJointMACChannel_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, DecidableEq (Q i)]
    (Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i)))
    (hcard : 2 ≤ Fintype.card (∀ i : ι, Q i)) (η_w η_l : ℝ)
    (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1)
    {x x' : ∀ i : ι, Q i × A i} (hx : gameInputSplit x ∈ Wset)
    (hx' : gameInputSplit x' ∉ Wset) :
    pmfEntropyBase 2 (yunJointMACChannel Wset η_w η_l h0 hlt h1 x) <
      pmfEntropyBase 2 (yunJointMACChannel Wset η_w η_l h0 hlt h1 x') := by
  rw [yunJointMACChannel_of_mem Wset η_w η_l h0 hlt h1 hx,
    yunJointMACChannel_of_notMem Wset η_w η_l h0 hlt h1 hx',
    (isWeaklySymmetric_depolarizingSubchannel (∀ i : ι, Q i) η_l h0 (hlt.le.trans h1))
      |>.pmfEntropyBase_eq 2 (gameInputSplit x').1 (gameInputSplit x).1]
  exact pmfEntropyBase_depolarizingSubchannel_lt hcard h0 hlt h1 (gameInputSplit x).1

end DepolarizingExamples

end Papers.arxiv_2509_08219

end
