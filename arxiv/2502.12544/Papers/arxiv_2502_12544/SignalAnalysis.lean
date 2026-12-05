module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachith Dassanayaka, "Mixing Algorithm for
   Extending the Tiers of the Unapparent Information Send through the Audio Streams",
   arXiv:2502.12544, https://arxiv.org/abs/2502.12544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12544.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signal-to-Noise Ratio, Byte Distortion Bounds & Bandlimited Sampling

Formalization of Section 3.1 (Noise and Segmental SNR, Eq. (1)), Section 3.2 (Sampling Rate and
bandlimited Fourier integral evaluation, Eqs. (2)–(4)), and explicit distortion / SNR lower bounds
for the Regular and Excessive embedding algorithms from Section 4 of Sachith Dassanayaka,
*"Mixing Algorithm for Extending the Tiers of the Unapparent Information Send through the Audio
Streams"* (`arXiv:2502.12544`).

## Main definitions

* `Papers.arxiv_2502_12544.signalEnergy`, `Papers.arxiv_2502_12544.distortionEnergy`,
  `Papers.arxiv_2502_12544.segmentalSNRdB`: frame signal energy, distortion energy, and
  segmental SNR in decibels (Eq. (1)).
* `Papers.arxiv_2502_12544.byteSignal`, `Papers.arxiv_2502_12544.byteDistortion`: real-valued
  signal view and squared distortion energy of a byte-stream embedding.
* `Papers.arxiv_2502_12544.bandlimitedSignal`: inverse Fourier integral `x(t)` of a spectrum
  `X(ω)` (Eq. (2)).

## Main results

* `Papers.arxiv_2502_12544.segmentalSNRdB_le_of_distortion_le`,
  `Papers.arxiv_2502_12544.segmentalSNRdB_lt_of_distortion_lt`: antitonicity of segmental SNR
  with respect to nonzero distortion energy.
* `Papers.arxiv_2502_12544.embedRegular_distortion_le`,
  `Papers.arxiv_2502_12544.embedExcessive_distortion_le`: explicit squared-error upper bounds
  (`≤ 41 + 8m` for Regular mode; `≤ 181 + 36m` for Excessive mode).
* `Papers.arxiv_2502_12544.embedRegular_segmentalSNRdB_ge`,
  `Papers.arxiv_2502_12544.embedExcessive_segmentalSNRdB_ge`: explicit SNR lower bounds for
  Regular and Excessive embeddings.
* `Papers.arxiv_2502_12544.bandlimitedSignal_eq_intervalIntegral`,
  `Papers.arxiv_2502_12544.bandlimitedSignal_sample`: bandlimited reduction (Eq. (2)) and
  Nyquist-rate sample evaluation at `t = n / (2B)` (Eqs. (3)–(4)), with concrete witness
  `Papers.arxiv_2502_12544.bandlimitedSignal_box_witness`.
-/

public section

namespace Papers.arxiv_2502_12544

open Cslib.Crypto MeasureTheory

/-! ### Section 3.1: Segmental Signal-to-Noise Ratio (Eq. (1)) -/

/-- Energy `∑_{n} |s_c[n]|²` of an `N`-sample audio frame. -/
def signalEnergy {N : ℕ} (sc : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, |sc n| ^ 2

/-- Squared distortion energy `∑_{n} |s_c[n] - s_s[n]|²` between cover and embedded frames. -/
def distortionEnergy {N : ℕ} (sc ss : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, |sc n - ss n| ^ 2

/-- Segmental Signal-to-Noise Ratio in decibels (Section 3.1, Eq. (1)):
`SNR_dB = 10 log₁₀ (∑ |s_c[n]|² / ∑ |s_c[n] - s_s[n]|²)`. -/
noncomputable def segmentalSNRdB {N : ℕ} (sc ss : Fin N → ℝ) : ℝ :=
  10 * Real.logb 10 (signalEnergy sc / distortionEnergy sc ss)

/-- Frame signal energy is always nonnegative. -/
theorem signalEnergy_nonneg {N : ℕ} (sc : Fin N → ℝ) : 0 ≤ signalEnergy sc :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Frame distortion energy is always nonnegative. -/
theorem distortionEnergy_nonneg {N : ℕ} (sc ss : Fin N → ℝ) : 0 ≤ distortionEnergy sc ss :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Frame distortion energy vanishes if and only if the two audio frames are identical. -/
theorem distortionEnergy_eq_zero_iff {N : ℕ} (sc ss : Fin N → ℝ) :
    distortionEnergy sc ss = 0 ↔ sc = ss := by
  constructor
  · intro h
    have hall : ∀ n ∈ (Finset.univ : Finset (Fin N)), |sc n - ss n| ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h
    funext n
    have hn : |sc n - ss n| = 0 := sq_eq_zero_iff.mp (hall n (Finset.mem_univ n))
    exact sub_eq_zero.mp (abs_eq_zero.mp hn)
  · rintro rfl
    simp [distortionEnergy]

/-- Frame signal energy is strictly positive whenever at least one sample is nonzero. -/
theorem signalEnergy_pos_of_ne_zero {N : ℕ} {sc : Fin N → ℝ} {i : Fin N} (hi : sc i ≠ 0) :
    0 < signalEnergy sc := by
  have hpos : (0 : ℝ) < |sc i| ^ 2 := by
    have : 0 < |sc i| := abs_pos.mpr hi
    positivity
  have hle : |sc i| ^ 2 ≤ signalEnergy sc := by
    simpa only [signalEnergy] using
      Finset.single_le_sum (f := fun n : Fin N => |sc n| ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le hpos hle

/-- Smaller nonzero distortion energy yields higher (or equal) segmental SNR in dB. -/
theorem segmentalSNRdB_le_of_distortion_le {N : ℕ} {sc ss₁ ss₂ : Fin N → ℝ}
    (hsc : 0 < signalEnergy sc) (hd₁ : 0 < distortionEnergy sc ss₁)
    (hle : distortionEnergy sc ss₁ ≤ distortionEnergy sc ss₂) :
    segmentalSNRdB sc ss₂ ≤ segmentalSNRdB sc ss₁ := by
  have hd₂ : 0 < distortionEnergy sc ss₂ := lt_of_lt_of_le hd₁ hle
  have hdiv : signalEnergy sc / distortionEnergy sc ss₂ ≤
      signalEnergy sc / distortionEnergy sc ss₁ :=
    div_le_div_of_nonneg_left hsc.le hd₁ hle
  have hpos : 0 < signalEnergy sc / distortionEnergy sc ss₂ := div_pos hsc hd₂
  have hlog : Real.logb 10 (signalEnergy sc / distortionEnergy sc ss₂) ≤
      Real.logb 10 (signalEnergy sc / distortionEnergy sc ss₁) :=
    Real.logb_le_logb_of_le (by norm_num) hpos hdiv
  simp only [segmentalSNRdB]
  linarith

/-- Strictly smaller nonzero distortion energy yields strictly higher segmental SNR in dB. -/
theorem segmentalSNRdB_lt_of_distortion_lt {N : ℕ} {sc ss₁ ss₂ : Fin N → ℝ}
    (hsc : 0 < signalEnergy sc) (hd₁ : 0 < distortionEnergy sc ss₁)
    (hlt : distortionEnergy sc ss₁ < distortionEnergy sc ss₂) :
    segmentalSNRdB sc ss₂ < segmentalSNRdB sc ss₁ := by
  have hd₂ : 0 < distortionEnergy sc ss₂ := lt_trans hd₁ hlt
  have hdiv : signalEnergy sc / distortionEnergy sc ss₂ <
      signalEnergy sc / distortionEnergy sc ss₁ :=
    div_lt_div_of_pos_left hsc hd₁ hlt
  have hpos : 0 < signalEnergy sc / distortionEnergy sc ss₂ := div_pos hsc hd₂
  have hlog : Real.logb 10 (signalEnergy sc / distortionEnergy sc ss₂) <
      Real.logb 10 (signalEnergy sc / distortionEnergy sc ss₁) :=
    Real.logb_lt_logb (by norm_num) hpos hdiv
  simp only [segmentalSNRdB]
  linarith

/-! ### Distortion and SNR bounds for Regular and Excessive byte-stream embedding -/

/-- Real-valued sample view of an unsigned byte stream. -/
def byteSignal (s : List Byte) : Fin s.length → ℝ :=
  fun i => ((s[i.val]).val : ℝ)

/-- Coordinate value of `byteSignal`. -/
theorem byteSignal_apply (s : List Byte) (i : Fin s.length) :
    byteSignal s i = ((s[i.val]).val : ℝ) := by rfl

/-- Squared distortion energy between a cover stream and an equal-length stego stream. -/
def byteDistortion (cover stego : List Byte) (hlen : stego.length = cover.length) : ℝ :=
  distortionEnergy (byteSignal cover) (fun i => byteSignal stego ⟨i.val, by omega⟩)

/-- `byteDistortion` is strictly positive whenever the two streams differ at some index. -/
theorem byteDistortion_pos_of_ne {cover stego : List Byte} (hlen : stego.length = cover.length)
    {i : ℕ} (hi : i < cover.length) (hne : stego[i]'(by omega) ≠ cover[i]) :
    0 < byteDistortion cover stego hlen := by
  have hne_zero : byteDistortion cover stego hlen ≠ 0 := by
    intro hzero
    have heq := (distortionEnergy_eq_zero_iff _ _).mp hzero
    have hfun := congrFun heq ⟨i, hi⟩
    simp only [byteSignal] at hfun
    have hval : (stego[i]'(by omega)).val = cover[i].val := by exact_mod_cast hfun.symm
    exact hne (Fin.ext hval)
  exact lt_of_le_of_ne (distortionEnergy_nonneg _ _) hne_zero.symm

private theorem abs_sub_byte_cast_eq (a b : Byte) :
    |(a.val : ℝ) - (b.val : ℝ)| = ((((b.val : ℤ) - (a.val : ℤ)).natAbs : ℕ) : ℝ) := by
  have h1 : (a.val : ℝ) - (b.val : ℝ) = -(((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h1, abs_neg]
  have h2 : |(((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℝ)| =
      ((((b.val : ℤ) - (a.val : ℤ)).natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact h2

/-- Regular mode perturbs every individual byte by at most `1`. -/
theorem embedRegular_byte_dist_le (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte)
    (i : Fin cover.length) :
    |byteSignal cover i -
      byteSignal (embedRegular H cover fmt ct)
        ⟨i.val, by rw [length_embedRegular]; exact i.isLt⟩| ≤ 1 := by
  simp only [byteSignal]
  rcases embedRegular_getElem_eq_or_setLsb H cover fmt ct i.val i.isLt with hsame | ⟨bit, hset⟩
  · simp [hsame]
  · rw [hset, abs_sub_byte_cast_eq]
    have hle : (((setLsb cover[i.val] bit).val : ℤ) - (cover[i.val].val : ℤ)).natAbs ≤ 1 :=
      natAbs_sub_setLsb_le cover[i.val] bit
    exact_mod_cast hle

/-- Excessive mode perturbs every individual byte by at most `3`. -/
theorem embedExcessive_byte_dist_le (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte)
    (i : Fin cover.length) :
    |byteSignal cover i -
      byteSignal (embedExcessive H cover fmt ct)
        ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ≤ 3 := by
  simp only [byteSignal]
  rcases embedExcessive_getElem_cases H cover fmt ct i.val i.isLt with
    ⟨_, hsame⟩ | ⟨_, bit, hset⟩ | ⟨_, b8, b7, hset⟩
  · simp [hsame]
  · rw [hset, abs_sub_byte_cast_eq]
    have hle : (((setLsb cover[i.val] bit).val : ℤ) - (cover[i.val].val : ℤ)).natAbs ≤ 3 :=
      le_trans (natAbs_sub_setLsb_le cover[i.val] bit) (by decide)
    exact_mod_cast hle
  · rw [hset, abs_sub_byte_cast_eq]
    have hle :
        (((setBit7 (setLsb cover[i.val] b8) b7).val : ℤ) - (cover[i.val].val : ℤ)).natAbs ≤ 3 :=
      natAbs_sub_setBit7_setLsb_le cover[i.val] b8 b7
    exact_mod_cast hle

/-- Total squared distortion energy of Regular-mode embedding is at most `41 + 8 * ct.length`
(at most `41` metadata bytes plus `8m` payload bytes modified, each by at most `±1`). -/
theorem embedRegular_distortion_le (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) :
    byteDistortion cover (embedRegular H cover fmt ct) (length_embedRegular H cover fmt ct) ≤
      (41 + 8 * ct.length : ℝ) := by
  classical
  set active : Finset ℕ :=
    Finset.Ico H (H + 41) ∪
      ((Finset.range (8 * splitLen₁ ct.length)).image (fun k => H + 41 + 2 * k) ∪
       (Finset.range (8 * splitLen₂ ct.length)).image (fun k => H + 41 + 2 * k + 1)) with hactive
  set S : Finset (Fin cover.length) := Finset.univ.filter fun i => i.val ∈ active
  have hzero : ∀ i : Fin cover.length, i ∉ S →
      |byteSignal cover i -
        byteSignal (embedRegular H cover fmt ct)
          ⟨i.val, by rw [length_embedRegular]; exact i.isLt⟩| ^ 2 = 0 := by
    intro i hi
    have hnot : i.val ∉ active := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hsame : (embedRegular H cover fmt ct)[i.val]'(by
        rw [length_embedRegular]; exact i.isLt) = cover[i.val] := by
      by_cases hH : i.val < H
      · exact embedRegular_getElem_of_lt i.isLt hH
      · by_cases h41 : i.val < H + 41
        · exfalso; apply hnot
          exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, h41⟩)
        · by_cases hge : regularMinCarrierLen H ct.length ≤ i.val
          · exact embedRegular_getElem_of_ge i.isLt hge
          · have hlt : i.val < regularMinCarrierLen H ct.length := by omega
            set off := i.val - (H + 41)
            by_cases heven : off % 2 = 0
            · exfalso; apply hnot
              have hk : off / 2 < 8 * splitLen₁ ct.length := by
                rw [regularMinCarrierLen_eq_add] at hlt
                by_cases hm0 : ct.length = 0
                · rw [hm0, regularPayloadSpan_zero] at hlt; omega
                · by_cases hme : ct.length % 2 = 0
                  · rw [regularPayloadSpan_of_even hme] at hlt
                    rw [splitLen₁_of_even hme]; omega
                  · have hmo : ct.length % 2 = 1 := by omega
                    rw [regularPayloadSpan_of_odd hmo] at hlt
                    rw [splitLen₁_of_odd hmo]; omega
              refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
              exact Finset.mem_image.mpr ⟨off / 2, Finset.mem_range.mpr hk, by omega⟩
            · by_cases hk2 : off / 2 < 8 * splitLen₂ ct.length
              · exfalso; apply hnot
                refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
                exact Finset.mem_image.mpr ⟨off / 2, Finset.mem_range.mpr hk2, by omega⟩
              · exact embedRegular_getElem_odd_gap i.isLt (by omega) (by omega) (by omega)
    simp only [byteSignal, hsame, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
  have hsum_eq :
      byteDistortion cover (embedRegular H cover fmt ct) (length_embedRegular H cover fmt ct) =
        ∑ i ∈ S, |byteSignal cover i -
          byteSignal (embedRegular H cover fmt ct)
            ⟨i.val, by rw [length_embedRegular]; exact i.isLt⟩| ^ 2 := by
    simp only [byteDistortion, distortionEnergy]
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hzero i hi
  have hterm_le : ∀ i ∈ S,
      |byteSignal cover i -
        byteSignal (embedRegular H cover fmt ct)
          ⟨i.val, by rw [length_embedRegular]; exact i.isLt⟩| ^ 2 ≤ (1 : ℝ) := by
    intro i _
    have h1 := embedRegular_byte_dist_le H cover fmt ct i
    have h0 : 0 ≤ |byteSignal cover i -
        byteSignal (embedRegular H cover fmt ct)
          ⟨i.val, by rw [length_embedRegular]; exact i.isLt⟩| := abs_nonneg _
    nlinarith
  have hcard_S : S.card ≤ active.card := by
    have hinj : S.card = (S.image Fin.val).card :=
      (Finset.card_image_of_injective S Fin.val_injective).symm
    rw [hinj]
    exact Finset.card_le_card fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
  have hcard_active : active.card ≤ 41 + 8 * ct.length := by
    have h1 : active.card ≤ (Finset.Ico H (H + 41)).card +
        (((Finset.range (8 * splitLen₁ ct.length)).image (fun k => H + 41 + 2 * k)).card +
         ((Finset.range (8 * splitLen₂ ct.length)).image (fun k => H + 41 + 2 * k + 1)).card) :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have hIco : (Finset.Ico H (H + 41)).card = 41 := by simp
    have hIm1 : ((Finset.range (8 * splitLen₁ ct.length)).image
        (fun k => H + 41 + 2 * k)).card ≤ 8 * splitLen₁ ct.length := by
      simpa using Finset.card_image_le (f := fun k => H + 41 + 2 * k)
        (s := Finset.range (8 * splitLen₁ ct.length))
    have hIm2 : ((Finset.range (8 * splitLen₂ ct.length)).image
        (fun k => H + 41 + 2 * k + 1)).card ≤ 8 * splitLen₂ ct.length := by
      simpa using Finset.card_image_le (f := fun k => H + 41 + 2 * k + 1)
        (s := Finset.range (8 * splitLen₂ ct.length))
    have hsplit : splitLen₁ ct.length + splitLen₂ ct.length = ct.length :=
      splitLen₁_add_splitLen₂ ct.length
    omega
  rw [hsum_eq]
  calc ∑ i ∈ S, |byteSignal cover i -
        byteSignal (embedRegular H cover fmt ct)
          ⟨i.val, by rw [length_embedRegular]; exact i.isLt⟩| ^ 2
      ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) := by simp
    _ ≤ (41 + 8 * ct.length : ℝ) := by exact_mod_cast le_trans hcard_S hcard_active

/-- Total squared distortion energy of Excessive-mode embedding is at most
`1 + 8 * (ct.length % 2) + 9 * (20 + 8 * (ct.length / 2))` (splitting LSB-only bytes of squared
error `≤ 1` and two-bit modified bytes of squared error `≤ 9`). -/
theorem embedExcessive_distortion_le_sharp (H : ℕ) (cover : List Byte) (fmt : Byte)
    (ct : List Byte) :
    byteDistortion cover (embedExcessive H cover fmt ct)
        (length_embedExcessive H cover fmt ct) ≤
      ((1 + 8 * (ct.length % 2) + 9 * (20 + 8 * (ct.length / 2)) : ℕ) : ℝ) := by
  classical
  set S1 : Finset (Fin cover.length) := Finset.univ.filter fun i =>
    i.val = H ∨
      (H + 21 + 8 * splitLen₂ ct.length ≤ i.val ∧ i.val < excessiveMinCarrierLen H ct.length)
  set S2 : Finset (Fin cover.length) := Finset.univ.filter fun i =>
    H + 1 ≤ i.val ∧ i.val < H + 21 + 8 * splitLen₂ ct.length
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    omega
  have hzero : ∀ i : Fin cover.length, i ∉ S1 ∪ S2 →
      |byteSignal cover i -
        byteSignal (embedExcessive H cover fmt ct)
          ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ^ 2 = 0 := by
    intro i hi
    have hnot1 : ¬ (i.val = H ∨
        (H + 21 + 8 * splitLen₂ ct.length ≤ i.val ∧
          i.val < excessiveMinCarrierLen H ct.length)) := by
      intro h; exact hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnot2 : ¬ (H + 1 ≤ i.val ∧ i.val < H + 21 + 8 * splitLen₂ ct.length) := by
      intro h; exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rcases embedExcessive_getElem_cases H cover fmt ct i.val i.isLt with
      ⟨_, hsame⟩ | ⟨hcond, _⟩ | ⟨hcond, _⟩
    · simp only [byteSignal, hsame, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    · exact absurd hcond hnot1
    · exact absurd hcond hnot2
  have hsum_eq :
      byteDistortion cover (embedExcessive H cover fmt ct)
          (length_embedExcessive H cover fmt ct) =
        (∑ i ∈ S1, |byteSignal cover i -
          byteSignal (embedExcessive H cover fmt ct)
            ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ^ 2) +
        (∑ i ∈ S2, |byteSignal cover i -
          byteSignal (embedExcessive H cover fmt ct)
            ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ^ 2) := by
    simp only [byteDistortion, distortionEnergy]
    rw [← Finset.sum_union hdisj]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  have hS1_le : ∀ i ∈ S1,
      |byteSignal cover i -
        byteSignal (embedExcessive H cover fmt ct)
          ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ^ 2 ≤ (1 : ℝ) := by
    intro i hi
    have hcond := (Finset.mem_filter.mp hi).2
    rcases embedExcessive_getElem_cases H cover fmt ct i.val i.isLt with
      ⟨_, hsame⟩ | ⟨_, bit, hset⟩ | ⟨hcond2, _⟩
    · simp [byteSignal, hsame]
    · simp only [byteSignal, hset, abs_sub_byte_cast_eq]
      have h1 : ((((setLsb cover[i.val] bit).val : ℤ) - (cover[i.val].val : ℤ)).natAbs : ℝ) ≤
          1 := by exact_mod_cast natAbs_sub_setLsb_le cover[i.val] bit
      have h0 : 0 ≤ ((((setLsb cover[i.val] bit).val : ℤ) -
          (cover[i.val].val : ℤ)).natAbs : ℝ) := by positivity
      nlinarith
    · exfalso; omega
  have hS2_le : ∀ i ∈ S2,
      |byteSignal cover i -
        byteSignal (embedExcessive H cover fmt ct)
          ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ^ 2 ≤ (9 : ℝ) := by
    intro i _
    have h3 := embedExcessive_byte_dist_le H cover fmt ct i
    have h0 : 0 ≤ |byteSignal cover i -
        byteSignal (embedExcessive H cover fmt ct)
          ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| := abs_nonneg _
    nlinarith
  have hcard1 : S1.card ≤ 1 + 8 * (ct.length % 2) := by
    set T1 : Finset ℕ :=
      {H} ∪ Finset.Ico (H + 21 + 8 * splitLen₂ ct.length) (excessiveMinCarrierLen H ct.length)
    have hsub : S1.image Fin.val ⊆ T1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with rfl | ⟨hlo, hhi⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)
    have h1 : S1.card ≤ T1.card := by
      rw [← Finset.card_image_of_injective S1 Fin.val_injective]
      exact Finset.card_le_card hsub
    have hT1 : T1.card ≤ 1 + (excessiveMinCarrierLen H ct.length -
        (H + 21 + 8 * splitLen₂ ct.length)) := by
      have hu := Finset.card_union_le ({H} : Finset ℕ)
        (Finset.Ico (H + 21 + 8 * splitLen₂ ct.length) (excessiveMinCarrierLen H ct.length))
      simpa only [Finset.card_singleton, Nat.card_Ico] using hu
    have hdiff : excessiveMinCarrierLen H ct.length - (H + 21 + 8 * splitLen₂ ct.length) =
        8 * (ct.length % 2) := by
      rw [excessiveMinCarrierLen_eq_add, excessivePayloadSpan_eq_eight_mul, splitLen₂_eq_div_two]
      by_cases heven : ct.length % 2 = 0
      · rw [splitLen₁_of_even heven]; omega
      · have hodd : ct.length % 2 = 1 := by omega
        rw [splitLen₁_of_odd hodd]; omega
    omega
  have hcard2 : S2.card ≤ 20 + 8 * (ct.length / 2) := by
    set T2 : Finset ℕ := Finset.Ico (H + 1) (H + 21 + 8 * splitLen₂ ct.length)
    have hsub : S2.image Fin.val ⊆ T2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    have h2 : S2.card ≤ T2.card := by
      rw [← Finset.card_image_of_injective S2 Fin.val_injective]
      exact Finset.card_le_card hsub
    have hT2 : T2.card = 20 + 8 * (ct.length / 2) := by
      simp only [T2, Nat.card_Ico, splitLen₂_eq_div_two]; omega
    omega
  rw [hsum_eq]
  have hsum1 : ∑ i ∈ S1, |byteSignal cover i -
      byteSignal (embedExcessive H cover fmt ct)
        ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ^ 2 ≤ (S1.card : ℝ) := by
    calc _ ≤ ∑ _i ∈ S1, (1 : ℝ) := Finset.sum_le_sum hS1_le
      _ = (S1.card : ℝ) := by simp
  have hsum2 : ∑ i ∈ S2, |byteSignal cover i -
      byteSignal (embedExcessive H cover fmt ct)
        ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩| ^ 2 ≤ 9 * (S2.card : ℝ) := by
    calc _ ≤ ∑ _i ∈ S2, (9 : ℝ) := Finset.sum_le_sum hS2_le
      _ = 9 * (S2.card : ℝ) := by simp [mul_comm]
  have hc1 : (S1.card : ℝ) ≤ ((1 + 8 * (ct.length % 2) : ℕ) : ℝ) := by exact_mod_cast hcard1
  have hc2 : (S2.card : ℝ) ≤ ((20 + 8 * (ct.length / 2) : ℕ) : ℝ) := by exact_mod_cast hcard2
  have hcast : ((1 + 8 * (ct.length % 2) + 9 * (20 + 8 * (ct.length / 2)) : ℕ) : ℝ) =
      ((1 + 8 * (ct.length % 2) : ℕ) : ℝ) + 9 * ((20 + 8 * (ct.length / 2) : ℕ) : ℝ) := by
    push_cast; ring
  linarith

/-- Uniform squared distortion bound for Excessive mode: `≤ 181 + 36 * ct.length`. -/
theorem embedExcessive_distortion_le (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) :
    byteDistortion cover (embedExcessive H cover fmt ct)
        (length_embedExcessive H cover fmt ct) ≤
      (181 + 36 * ct.length : ℝ) := by
  have hsharp := embedExcessive_distortion_le_sharp H cover fmt ct
  have hnat : 1 + 8 * (ct.length % 2) + 9 * (20 + 8 * (ct.length / 2)) ≤
      181 + 36 * ct.length := by omega
  have hcast : ((1 + 8 * (ct.length % 2) + 9 * (20 + 8 * (ct.length / 2)) : ℕ) : ℝ) ≤
      (181 + 36 * ct.length : ℝ) := by exact_mod_cast hnat
  exact le_trans hsharp hcast

/-- Segmental SNR lower bound for Regular-mode embedding whenever both signal and distortion
energies are strictly positive (combining Section 3.1 Eq. (1) and Section 4.1.1). -/
theorem embedRegular_segmentalSNRdB_ge {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hsc : 0 < signalEnergy (byteSignal cover))
    (hd : 0 < byteDistortion cover (embedRegular H cover fmt ct)
      (length_embedRegular H cover fmt ct)) :
    10 * Real.logb 10 (signalEnergy (byteSignal cover) / (41 + 8 * ct.length : ℝ)) ≤
      segmentalSNRdB (byteSignal cover)
        (fun i => byteSignal (embedRegular H cover fmt ct)
          ⟨i.val, by rw [length_embedRegular]; exact i.isLt⟩) := by
  have hle := embedRegular_distortion_le H cover fmt ct
  have hbound_pos : (0 : ℝ) < (41 + 8 * ct.length : ℝ) := by positivity
  have hdiv : signalEnergy (byteSignal cover) / (41 + 8 * ct.length : ℝ) ≤
      signalEnergy (byteSignal cover) /
        byteDistortion cover (embedRegular H cover fmt ct)
          (length_embedRegular H cover fmt ct) :=
    div_le_div_of_nonneg_left hsc.le hd hle
  have hlog : Real.logb 10 (signalEnergy (byteSignal cover) / (41 + 8 * ct.length : ℝ)) ≤
      Real.logb 10 (signalEnergy (byteSignal cover) /
        byteDistortion cover (embedRegular H cover fmt ct)
          (length_embedRegular H cover fmt ct)) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos hsc hbound_pos) hdiv
  simp only [segmentalSNRdB, byteDistortion] at hlog ⊢
  linarith

/-- Segmental SNR lower bound for Excessive-mode embedding whenever both signal and distortion
energies are strictly positive (combining Section 3.1 Eq. (1) and Section 4.1.2). -/
theorem embedExcessive_segmentalSNRdB_ge {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hsc : 0 < signalEnergy (byteSignal cover))
    (hd : 0 < byteDistortion cover (embedExcessive H cover fmt ct)
      (length_embedExcessive H cover fmt ct)) :
    10 * Real.logb 10 (signalEnergy (byteSignal cover) / (181 + 36 * ct.length : ℝ)) ≤
      segmentalSNRdB (byteSignal cover)
        (fun i => byteSignal (embedExcessive H cover fmt ct)
          ⟨i.val, by rw [length_embedExcessive]; exact i.isLt⟩) := by
  have hle := embedExcessive_distortion_le H cover fmt ct
  have hbound_pos : (0 : ℝ) < (181 + 36 * ct.length : ℝ) := by positivity
  have hdiv : signalEnergy (byteSignal cover) / (181 + 36 * ct.length : ℝ) ≤
      signalEnergy (byteSignal cover) /
        byteDistortion cover (embedExcessive H cover fmt ct)
          (length_embedExcessive H cover fmt ct) :=
    div_le_div_of_nonneg_left hsc.le hd hle
  have hlog : Real.logb 10 (signalEnergy (byteSignal cover) / (181 + 36 * ct.length : ℝ)) ≤
      Real.logb 10 (signalEnergy (byteSignal cover) /
        byteDistortion cover (embedExcessive H cover fmt ct)
          (length_embedExcessive H cover fmt ct)) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos hsc hbound_pos) hdiv
  simp only [segmentalSNRdB, byteDistortion] at hlog ⊢
  linarith

/-! ### Section 3.2: Nyquist–Shannon Bandlimited Signal Representation (Eqs. (2)–(4)) -/

/-- Inverse Fourier integral `x(t) = (1 / 2π) ∫_{-∞}^{∞} X(ω) e^{i ω t} dω` (Section 3.2,
Eq. (2)). -/
noncomputable def bandlimitedSignal (X : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, X ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

/-- For any integrable spectrum `X ∈ L¹(ℝ)`, the inverse Fourier integrand
`ω ↦ X(ω) e^{i ω t}` is integrable on `ℝ` for every `t : ℝ`. -/
theorem bandlimitedSignal_integrand_integrable {X : ℝ → ℂ} (hX : Integrable X) (t : ℝ) :
    Integrable (fun ω : ℝ => X ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
  have hcont : Continuous (fun ω : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
    fun_prop
  refine Integrable.mono' hX.norm (hX.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with ω
  have hnorm : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
    have hmul : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hnorm, mul_one]

/-- Section 3.2, Eq. (2): when the spectrum `X` vanishes outside the band `|ω / (2π)| < B`
(`B > 0`), the inverse Fourier integral collapses to the finite interval `[-2πB, 2πB]`. -/
theorem bandlimitedSignal_eq_intervalIntegral {X : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hsupp : ∀ ω : ℝ, B ≤ |ω / (2 * Real.pi)| → X ω = 0) (t : ℝ) :
    bandlimitedSignal X t =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-2 * Real.pi * B)..(2 * Real.pi * B),
          X ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  have hle : -2 * Real.pi * B ≤ 2 * Real.pi * B := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  simp only [bandlimitedSignal]
  rw [intervalIntegral.integral_of_le hle]
  congr 1
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => ?_
  have hpi : 0 < 2 * Real.pi := by positivity
  have hband : B ≤ |ω / (2 * Real.pi)| := by
    rw [abs_div, abs_of_pos hpi, le_div_iff₀ hpi]
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hω
    rcases hω with hleft | hright
    · have hneg : ω ≤ 0 := by nlinarith
      rw [abs_of_nonpos hneg]; linarith
    · have hpos : 0 ≤ ω := by nlinarith
      rw [abs_of_nonneg hpos]; linarith
  rw [hsupp ω hband, zero_mul]

/-- Section 3.2, Eqs. (3)–(4): evaluating a `B`-bandlimited signal at Nyquist sample instants
`t = n / (2B)` (`n ∈ ℤ`), together with `L¹` integrability of the integrand. -/
theorem bandlimitedSignal_sample {X : ℝ → ℂ} {B : ℝ} (hB : 0 < B) (hX : Integrable X)
    (hsupp : ∀ ω : ℝ, B ≤ |ω / (2 * Real.pi)| → X ω = 0) (n : ℤ) :
    Integrable (fun ω : ℝ =>
      X ω * Complex.exp (Complex.I * (ω : ℂ) * (((n : ℝ) / (2 * B) : ℝ) : ℂ))) ∧
    bandlimitedSignal X ((n : ℝ) / (2 * B)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-2 * Real.pi * B)..(2 * Real.pi * B),
          X ω * Complex.exp (Complex.I * (ω : ℂ) * (((n : ℝ) / (2 * B) : ℝ) : ℂ)) :=
  ⟨bandlimitedSignal_integrand_integrable hX _,
    bandlimitedSignal_eq_intervalIntegral hB hsupp ((n : ℝ) / (2 * B))⟩

/-- Concrete non-degenerate witness for Eqs. (2)–(4): the unit box spectrum
`1_{(-2π, 2π)}` is integrable, supported in `|ω / (2π)| < 1`, and has nonzero inverse Fourier
transform `bandlimitedSignal X 0 = 2`. -/
theorem bandlimitedSignal_box_witness :
    ∃ X : ℝ → ℂ,
      Integrable X ∧
      (∀ ω : ℝ, (1 : ℝ) ≤ |ω / (2 * Real.pi)| → X ω = 0) ∧
      bandlimitedSignal X 0 = 2 := by
  set s : Set ℝ := Set.Ioo (-2 * Real.pi) (2 * Real.pi)
  set X : ℝ → ℂ := Set.indicator s (fun _ => (1 : ℂ))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hInt : Integrable X := by
    have hfin : volume s < ⊤ := by
      simp [s, Real.volume_Ioo]
    exact (integrableOn_const (hs := hfin.ne)).integrable_indicator measurableSet_Ioo
  have hsupp : ∀ ω : ℝ, (1 : ℝ) ≤ |ω / (2 * Real.pi)| → X ω = 0 := by
    intro ω hω
    have hnot : ω ∉ s := by
      rw [abs_div, abs_of_pos hpi, le_div_iff₀ hpi, one_mul] at hω
      simp only [s, Set.mem_Ioo, not_and_or, not_lt]
      rcases le_or_gt 0 ω with hnn | hneg
      · rw [abs_of_nonneg hnn] at hω; exact Or.inr hω
      · rw [abs_of_neg hneg] at hω; exact Or.inl (by linarith)
    exact Set.indicator_of_notMem hnot _
  refine ⟨X, hInt, hsupp, ?_⟩
  rw [bandlimitedSignal_eq_intervalIntegral (B := 1) (by norm_num) hsupp 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hle : -2 * Real.pi ≤ 2 * Real.pi := by linarith
  rw [intervalIntegral.integral_of_le hle]
  have hae : Set.EqOn X (fun _ => (1 : ℂ)) (Set.Ioo (-2 * Real.pi) (2 * Real.pi)) := fun ω hω =>
    Set.indicator_of_mem hω _
  have hioo : ∫ ω in Set.Ioc (-2 * Real.pi) (2 * Real.pi), X ω =
      ∫ ω in Set.Ioo (-2 * Real.pi) (2 * Real.pi), X ω :=
    integral_Ioc_eq_integral_Ioo
  rw [hioo, setIntegral_congr_fun measurableSet_Ioo hae, setIntegral_const, Complex.real_smul,
    mul_one]
  simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * Real.pi -
    (-2 * Real.pi))]
  have hne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast hpi.ne'
  push_cast
  field_simp [hne]
  ring

end Papers.arxiv_2502_12544
