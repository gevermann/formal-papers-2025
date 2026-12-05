module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikit Phadke, "The Information Theory of
   Similarity", arXiv:2512.00378 (v1), https://arxiv.org/abs/2512.00378. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs

import PaperLib.InformationTheory.Coding.EntropyTail
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact $M$-ary Hamming Rate-Distortion Theory

Self-contained development of the exact $M$-ary Hamming rate-distortion function for a uniform
discrete source `PMF.uniformFintype α` on a finite alphabet `α` with `2 ≤ Fintype.card α`, used in
the Section 6.2 rate-distortion analysis of Nikit Phadke, *The Information Theory of Similarity*
(`arXiv:2512.00378v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_00378.qarySymmetricChannel_row_sum`,
  `Papers.arxiv_2512_00378.qarySymmetricChannel`,
  `Papers.arxiv_2512_00378.qarySymmetricChannel_def`,
  `Papers.arxiv_2512_00378.qarySymmetricChannel_apply`,
  `Papers.arxiv_2512_00378.toReal_qarySymmetricChannel_apply`: the $M$-ary symmetric test channel
  assigning mass `1 - ε` to `y = x` and `ε / (Fintype.card α - 1)` to each `y ≠ x`.
- `Papers.arxiv_2512_00378.expectedDistortion_qarySymmetricChannel_hamming`,
  `Papers.arxiv_2512_00378.qarySymmetricChannel_mem_rdFeasibleChannels`,
  `Papers.arxiv_2512_00378.channelOutputPMF_uniformFintype_qarySymmetricChannel`,
  `Papers.arxiv_2512_00378.pmfShannonEntropyReal_qarySymmetricChannel_apply`,
  `Papers.arxiv_2512_00378.channelMutualInfoNat_uniformFintype_qarySymmetricChannel`: expected
  Hamming distortion, feasibility, uniform output preservation, conditional row entropy, and
  natural-base mutual information $\log |\alpha| - H(\varepsilon) - \varepsilon \log(|\alpha| - 1)$
  of the $M$-ary symmetric channel.
- `Papers.arxiv_2512_00378.log_card_sub_binEntropy_sub_mul_log_le_channelMutualInfoNat`: Fano's
  uniform-prior rate lower bound across every distortion-`ε`-feasible test channel for
  `ε ≤ 1 - (Fintype.card α : ℝ)⁻¹`.
- `Papers.arxiv_2512_00378.rateDistortion_uniformFintype_hamming_eq_of_le`,
  `Papers.arxiv_2512_00378.rateDistortion_uniformFintype_hamming_eq_zero_of_ge`: exact closed-form
  characterization of `InformationTheory.rateDistortion (PMF.uniformFintype α)` under
  `InformationTheory.hammingDistortion α` in both the non-trivial regime
  `0 ≤ ε ≤ 1 - (Fintype.card α : ℝ)⁻¹` and the zero-rate regime
  `1 - (Fintype.card α : ℝ)⁻¹ ≤ ε`.

## Source correspondence

In `main.tex` (`arXiv:2512.00378v1`):
- Section 6, Theorem 6.2 (`\label{thm:rate-distortion}`, lines 425–461): general $M$-ary Hamming
  rate-distortion foundation (`qarySymmetricChannel`,
  `log_card_sub_binEntropy_sub_mul_log_le_channelMutualInfoNat`,
  `rateDistortion_uniformFintype_hamming_eq_of_le`,
  `rateDistortion_uniformFintype_hamming_eq_zero_of_ge`) instantiated at $M = \binom{N}{k}$ in
  `Papers.arxiv_2512_00378.RateDistortionRanking`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2512_00378

/-! ### Exact $M$-ary Hamming rate-distortion theorem and Fano lower bounds -/

section QaryHammingRateDistortion

private lemma card_sub_one_pos_of_two_le {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) :
    0 < (Fintype.card α : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  linarith

private lemma sum_erase_const_div {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (x : α) (c : ℝ) :
    ∑ _y ∈ Finset.univ.erase x, c / ((Fintype.card α : ℝ) - 1) = c := by
  have hpos := card_sub_one_pos_of_two_le hcard
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one,
    mul_div_cancel₀ _ hpos.ne']

/-- Each row of the $M$-ary symmetric channel transition kernel sums to `1` in `ℝ≥0∞`. -/
lemma qarySymmetricChannel_row_sum {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : α) :
    ∑ y : α, ENNReal.ofReal (if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1)) = 1 := by
  have hpos := card_sub_one_pos_of_two_le hcard
  have hnn : ∀ y : α,
      0 ≤ (if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1)) := fun y ↦ by
    split_ifs
    · linarith
    · exact div_nonneg hε0 hpos.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have herase :
      ∑ y ∈ Finset.univ.erase x,
        (if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1)) =
        ∑ _y ∈ Finset.univ.erase x, ε / ((Fintype.card α : ℝ) - 1) :=
    Finset.sum_congr rfl fun y hy ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hy)]
  rw [ite_eq_left rfl, herase, sum_erase_const_div hcard x ε, sub_add_cancel, ENNReal.ofReal_one]

/-- The $M$-ary symmetric channel on a finite alphabet `α` with `2 ≤ Fintype.card α` and crossover
error probability `ε ∈ [0, 1]`, assigning probability `1 - ε` to `y = x` and
`ε / (Fintype.card α - 1)` to each `y ≠ x`. -/
def qarySymmetricChannel (α : Type*) [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : InformationTheory.DiscreteChannel α α :=
  fun x ↦ PMF.ofFintype
    (fun y : α ↦ ENNReal.ofReal (if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1)))
    (qarySymmetricChannel_row_sum hcard hε0 hε1 x)

/-- Definitional unfolding of `qarySymmetricChannel`. -/
lemma qarySymmetricChannel_def (α : Type*) [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    qarySymmetricChannel α hcard ε hε0 hε1 = fun x ↦ PMF.ofFintype
      (fun y : α ↦ ENNReal.ofReal (if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1)))
      (qarySymmetricChannel_row_sum hcard hε0 hε1 x) := by
  rfl

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Pointwise evaluation of `qarySymmetricChannel`. -/
@[simp, grind =]
theorem qarySymmetricChannel_apply (hcard : 2 ≤ Fintype.card α) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x y : α) :
    qarySymmetricChannel α hcard ε hε0 hε1 x y =
      ENNReal.ofReal (if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1)) := by
  rfl

/-- Real-valued pointwise transition probability of `qarySymmetricChannel`. -/
theorem toReal_qarySymmetricChannel_apply (hcard : 2 ≤ Fintype.card α) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x y : α) :
    (qarySymmetricChannel α hcard ε hε0 hε1 x y).toReal =
      if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1) := by
  have hpos := card_sub_one_pos_of_two_le hcard
  rw [qarySymmetricChannel_apply, ENNReal.toReal_ofReal]
  split_ifs
  · linarith
  · exact div_nonneg hε0 hpos.le

/-- Expected Hamming distortion across `qarySymmetricChannel α hcard ε hε0 hε1` equals `ε` for
every input distribution `p : PMF α`. -/
@[simp]
theorem expectedDistortion_qarySymmetricChannel_hamming (hcard : 2 ≤ Fintype.card α) (p : PMF α)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    InformationTheory.expectedDistortion p (qarySymmetricChannel α hcard ε hε0 hε1)
      (InformationTheory.hammingDistortion α) = ε := by
  rw [InformationTheory.expectedDistortion_def]
  have hrow : ∀ x : α,
      (∑ y : α, (qarySymmetricChannel α hcard ε hε0 hε1 x y).toReal *
        InformationTheory.hammingDistortion α x y) = ε := fun x ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      InformationTheory.hammingDistortion_self, mul_zero, zero_add]
    have herase :
        ∑ y ∈ Finset.univ.erase x,
          (qarySymmetricChannel α hcard ε hε0 hε1 x y).toReal *
            InformationTheory.hammingDistortion α x y =
          ∑ _y ∈ Finset.univ.erase x, ε / ((Fintype.card α : ℝ) - 1) :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hne : y ≠ x := Finset.ne_of_mem_erase hy
        rw [toReal_qarySymmetricChannel_apply, ite_eq_right hne,
          InformationTheory.hammingDistortion_of_ne hne.symm, mul_one]
    rw [herase, sum_erase_const_div hcard x ε]
  simp_rw [mul_assoc (p _).toReal, ← Finset.mul_sum, hrow, ← Finset.sum_mul, p.sum_toReal_eq_one,
    one_mul]

/-- `qarySymmetricChannel α hcard ε hε0 hε1` belongs to the distortion-`ε`-feasible channel set
`InformationTheory.rdFeasibleChannels p (InformationTheory.hammingDistortion α) ε`. -/
theorem qarySymmetricChannel_mem_rdFeasibleChannels (hcard : 2 ≤ Fintype.card α) (p : PMF α)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    qarySymmetricChannel α hcard ε hε0 hε1 ∈
      InformationTheory.rdFeasibleChannels p (InformationTheory.hammingDistortion α) ε := by
  rw [InformationTheory.mem_rdFeasibleChannels_iff,
    expectedDistortion_qarySymmetricChannel_hamming]

/-- Under a uniform input `PMF.uniformFintype α`, the output distribution of `qarySymmetricChannel`
is again `PMF.uniformFintype α`. -/
@[simp]
theorem channelOutputPMF_uniformFintype_qarySymmetricChannel [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    InformationTheory.channelOutputPMF (PMF.uniformFintype α)
      (qarySymmetricChannel α hcard ε hε0 hε1) = PMF.uniformFintype α := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff'
    ((InformationTheory.channelOutputPMF _ _).apply_ne_top y)
    ((PMF.uniformFintype α).apply_ne_top y)).mp ?_
  rw [InformationTheory.toReal_channelOutputPMF_apply]
  simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_qarySymmetricChannel_apply, ← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y), ite_eq_left rfl]
  have herase :
      ∑ x ∈ Finset.univ.erase y,
        (if y = x then 1 - ε else ε / ((Fintype.card α : ℝ) - 1)) =
        ∑ _x ∈ Finset.univ.erase y, ε / ((Fintype.card α : ℝ) - 1) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hx).symm]
  rw [herase, sum_erase_const_div hcard y ε, sub_add_cancel, mul_one]

/-- Each conditional output row of `qarySymmetricChannel` has natural-base Shannon entropy
$H(\varepsilon) + \varepsilon \log(|\alpha| - 1)$. -/
theorem pmfShannonEntropyReal_qarySymmetricChannel_apply (hcard : 2 ≤ Fintype.card α) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : α) :
    InformationTheory.pmfShannonEntropyReal (qarySymmetricChannel α hcard ε hε0 hε1 x) =
      Real.binEntropy ε + ε * Real.log ((Fintype.card α : ℝ) - 1) := by
  have hpos := card_sub_one_pos_of_two_le hcard
  rw [InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    toReal_qarySymmetricChannel_apply, ite_eq_left rfl]
  have herase :
      ∑ y ∈ Finset.univ.erase x,
        Real.negMulLog (qarySymmetricChannel α hcard ε hε0 hε1 x y).toReal =
        ∑ _y ∈ Finset.univ.erase x, Real.negMulLog (ε / ((Fintype.card α : ℝ) - 1)) :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [toReal_qarySymmetricChannel_apply, ite_eq_right (Finset.ne_of_mem_erase hy)]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  by_cases hε : ε = 0
  · subst hε; simp
  · rw [Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_div hε hpos.ne']
    have := hpos.ne'
    field_simp
    ring

/-- Natural-base mutual information of `qarySymmetricChannel` under `PMF.uniformFintype α` equals
$\log |\alpha| - H(\varepsilon) - \varepsilon \log(|\alpha| - 1)$. -/
theorem channelMutualInfoNat_uniformFintype_qarySymmetricChannel [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    InformationTheory.channelMutualInfoNat (PMF.uniformFintype α)
      (qarySymmetricChannel α hcard ε hε0 hε1) =
      Real.log (Fintype.card α) - Real.binEntropy ε -
        ε * Real.log ((Fintype.card α : ℝ) - 1) := by
  have hent_out : InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype α) =
      Real.log (Fintype.card α) :=
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl
  rw [InformationTheory.channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelOutputPMF_uniformFintype_qarySymmetricChannel, hent_out]
  simp_rw [pmfShannonEntropyReal_qarySymmetricChannel_apply hcard ε hε0 hε1, ← Finset.sum_mul,
    (PMF.uniformFintype α).sum_toReal_eq_one, one_mul]
  ring

omit [DecidableEq α] in
private lemma binEntropy_add_mul_log_mono (hcard : 2 ≤ Fintype.card α) {d ε : ℝ}
    (hd0 : 0 ≤ d) (hdε : d ≤ ε) (hε1 : ε ≤ 1 - (Fintype.card α : ℝ)⁻¹) :
    Real.binEntropy d + d * Real.log ((Fintype.card α : ℝ) - 1) ≤
      Real.binEntropy ε + ε * Real.log ((Fintype.card α : ℝ) - 1) := by
  have hs : (1 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 1 < Fintype.card α)
  have hlogs : 0 < Real.log (Fintype.card α) := Real.log_pos hs
  have hmono := (Real.qaryEntropyReal_strictMonoOn hs).monotoneOn
  have hd_mem : d ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card α : ℝ)) := by
    rw [one_div]; exact ⟨hd0, hdε.trans hε1⟩
  have hε_mem : ε ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card α : ℝ)) := by
    rw [one_div]; exact ⟨hd0.trans hdε, hε1⟩
  have hle := mul_le_mul_of_nonneg_right (hmono hd_mem hε_mem hdε) hlogs.le
  rw [Real.qaryEntropyReal_def, Real.qaryEntropyReal_def, div_mul_cancel₀ _ hlogs.ne',
    div_mul_cancel₀ _ hlogs.ne'] at hle
  linarith

/-- **Fano rate-distortion lower bound on finite alphabets**: for any test channel `W` in
`InformationTheory.rdFeasibleChannels (PMF.uniformFintype α)` under
`InformationTheory.hammingDistortion α` at distortion budget `ε`
with `2 ≤ Fintype.card α` and `ε ≤ 1 - (Fintype.card α : ℝ)⁻¹`,
$\log |\alpha| - H(\varepsilon) - \varepsilon \log(|\alpha| - 1) \le
I_{\mathrm{nat}}(p_{\mathrm{unif}}, W)$. -/
theorem log_card_sub_binEntropy_sub_mul_log_le_channelMutualInfoNat [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) {ε : ℝ}
    (hε1 : ε ≤ 1 - (Fintype.card α : ℝ)⁻¹) {W : InformationTheory.DiscreteChannel α α}
    (hW : W ∈ InformationTheory.rdFeasibleChannels (PMF.uniformFintype α)
      (InformationTheory.hammingDistortion α) ε) :
    Real.log (Fintype.card α) - Real.binEntropy ε -
        ε * Real.log ((Fintype.card α : ℝ) - 1) ≤
      InformationTheory.channelMutualInfoNat (PMF.uniformFintype α) W := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let p : PMF α := PMF.uniformFintype α
  let q : PMF (α × α) := InformationTheory.channelJointPMF p W
  let P : Measure (α × α) := q.toMeasure
  have hU : AEMeasurable (Prod.fst : α × α → α) P := measurable_fst.aemeasurable
  have hV : AEMeasurable (Prod.snd : α × α → α) P := measurable_snd.aemeasurable
  have hmi : InformationTheory.channelMutualInfoNat p W =
      InformationTheory.shannonEntropyRVReal Prod.fst P -
        InformationTheory.condEntropyRVReal Prod.fst Prod.snd P := by
    rw [← InformationTheory.toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat p W,
      ← InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV,
      InformationTheory.mutualInfoRV_def,
      show P.map (fun ω : α × α ↦ (ω.1, ω.2)) = q.toMeasure from Measure.map_id]
  have hentU : InformationTheory.shannonEntropyRVReal Prod.fst P = Real.log (Fintype.card α) := by
    rw [InformationTheory.shannonEntropyRVReal_def,
      show P.map Prod.fst = p.toMeasure by
        change q.toMeasure.map Prod.fst = p.toMeasure
        rw [q.toMeasure_map Prod.fst measurable_fst,
          InformationTheory.map_fst_channelJointPMF],
      InformationTheory.shannonEntropyReal_toMeasure]
    exact (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).mpr rfl
  have herr_eq : P.real {ω : α × α | id ω.2 ≠ ω.1} =
      InformationTheory.expectedDistortion p W (InformationTheory.hammingDistortion α) := by
    rw [InformationTheory.expectedDistortion_eq_sum_channelJointPMF, Measure.real]
    change (q.toMeasure {ω : α × α | id ω.2 ≠ ω.1}).toReal =
      ∑ z : α × α, (q z).toReal * InformationTheory.hammingDistortion α z.1 z.2
    rw [q.toMeasure_apply_fintype, ENNReal.toReal_sum fun z _ ↦ by
      rw [Set.indicator_apply]
      split_ifs <;> simp [q.apply_ne_top z]]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Set.indicator_apply, InformationTheory.hammingDistortion_def]
    by_cases hz : z.1 = z.2
    · simp [hz]
    · have hne : z.2 ≠ z.1 := Ne.symm hz
      simp [hz, hne]
  have hfano := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log hcard hU hV
    (gHat := id) measurable_id
  rw [herr_eq] at hfano
  have hd_nn : 0 ≤ InformationTheory.expectedDistortion p W
      (InformationTheory.hammingDistortion α) :=
    InformationTheory.expectedDistortion_nonneg p W
      (InformationTheory.hammingDistortion_nonneg α)
  have hd_le : InformationTheory.expectedDistortion p W
      (InformationTheory.hammingDistortion α) ≤ ε :=
    InformationTheory.mem_rdFeasibleChannels_iff.mp hW
  have hmono := binEntropy_add_mul_log_mono hcard hd_nn hd_le hε1
  linarith

/-- **Exact $M$-ary Hamming rate-distortion theorem** in the non-trivial distortion regime
`0 ≤ ε ≤ 1 - (Fintype.card α : ℝ)⁻¹` for `2 ≤ Fintype.card α`:
$R(p_{\mathrm{unif}}, d_H, \varepsilon) =
\log |\alpha| - H(\varepsilon) - \varepsilon \log(|\alpha| - 1)$. -/
theorem rateDistortion_uniformFintype_hamming_eq_of_le [Nonempty α] (hcard : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - (Fintype.card α : ℝ)⁻¹) :
    InformationTheory.rateDistortion (PMF.uniformFintype α)
      (InformationTheory.hammingDistortion α) ε =
      Real.log (Fintype.card α) - Real.binEntropy ε -
        ε * Real.log ((Fintype.card α : ℝ) - 1) := by
  have hε_le_one : ε ≤ 1 := hε1.trans (sub_le_self 1 (by positivity))
  let Wstar := qarySymmetricChannel α hcard ε hε0 hε_le_one
  have hWstar_feas : Wstar ∈ InformationTheory.rdFeasibleChannels (PMF.uniformFintype α)
      (InformationTheory.hammingDistortion α) ε :=
    qarySymmetricChannel_mem_rdFeasibleChannels hcard (PMF.uniformFintype α) ε hε0 hε_le_one
  refine le_antisymm ?_ ?_
  · exact (InformationTheory.rateDistortion_le_of_mem_rdFeasibleChannels hWstar_feas).trans_eq
      (channelMutualInfoNat_uniformFintype_qarySymmetricChannel hcard ε hε0 hε_le_one)
  · rw [InformationTheory.rateDistortion_def]
    refine le_csInf (Set.Nonempty.image _ ⟨Wstar, hWstar_feas⟩) ?_
    rintro _ ⟨W, hW, rfl⟩
    exact log_card_sub_binEntropy_sub_mul_log_le_channelMutualInfoNat hcard hε1 hW

/-- **Zero-rate regime for $M$-ary Hamming rate-distortion**: whenever
`1 - (Fintype.card α : ℝ)⁻¹ ≤ ε`, a constant output channel achieves expected distortion
`1 - (Fintype.card α : ℝ)⁻¹ ≤ ε` with zero mutual information, so the rate-distortion value
vanishes. -/
theorem rateDistortion_uniformFintype_hamming_eq_zero_of_ge [Nonempty α] {ε : ℝ}
    (hε : 1 - (Fintype.card α : ℝ)⁻¹ ≤ ε) :
    InformationTheory.rateDistortion (PMF.uniformFintype α)
      (InformationTheory.hammingDistortion α) ε = 0 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let Wconst : InformationTheory.DiscreteChannel α α := fun _ ↦ PMF.pure a₀
  have hdist : InformationTheory.expectedDistortion (PMF.uniformFintype α) Wconst
      (InformationTheory.hammingDistortion α) = 1 - (Fintype.card α : ℝ)⁻¹ := by
    rw [InformationTheory.expectedDistortion_def]
    have hrow : ∀ x : α,
        (∑ y : α, (Wconst x y).toReal * InformationTheory.hammingDistortion α x y) =
          if x = a₀ then 0 else 1 := fun x ↦ by
      dsimp [Wconst]
      rw [Finset.sum_eq_single a₀]
      · simp [InformationTheory.hammingDistortion_def]
      · intro y _ hy; simp [hy]
      · intro ha₀; exact False.elim (ha₀ (Finset.mem_univ a₀))
    simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      mul_assoc, ← Finset.mul_sum, hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), ite_eq_left rfl, zero_add]
    have herase :
        ∑ x ∈ Finset.univ.erase a₀, (if x = a₀ then (0 : ℝ) else 1) =
          (Fintype.card α : ℝ) - 1 := by
      have h1 : ∑ x ∈ Finset.univ.erase a₀, (if x = a₀ then (0 : ℝ) else 1) =
          ∑ _x ∈ Finset.univ.erase a₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [herase]
    field_simp [hcard_ne]
  have hfeas : Wconst ∈ InformationTheory.rdFeasibleChannels (PMF.uniformFintype α)
      (InformationTheory.hammingDistortion α) ε := by
    rw [InformationTheory.mem_rdFeasibleChannels_iff, hdist]
    exact hε
  have hmi0 : InformationTheory.channelMutualInfoNat (PMF.uniformFintype α) Wconst = 0 := by
    have hout : InformationTheory.channelOutputPMF (PMF.uniformFintype α) Wconst =
        PMF.pure a₀ := by
      rw [InformationTheory.channelOutputPMF_def]
      exact PMF.bind_const _ _
    rw [InformationTheory.channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
    dsimp [Wconst]
    simp [InformationTheory.pmfShannonEntropyReal_pure]
  refine le_antisymm ?_ (InformationTheory.rateDistortion_nonneg ⟨Wconst, hfeas⟩)
  rw [← hmi0]
  exact InformationTheory.rateDistortion_le_of_mem_rdFeasibleChannels hfeas

end QaryHammingRateDistortion

end Papers.arxiv_2512_00378
