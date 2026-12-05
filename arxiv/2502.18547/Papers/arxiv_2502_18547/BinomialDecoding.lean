module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Chun Chang, Isao Echizen,
   "Steganography Beyond Space-Time with Chain of Multimodal AI", arXiv:2502.18547,
   https://arxiv.org/abs/2502.18547, DOI: https://doi.org/10.1038/s41598-025-97238-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PoissonBinomial
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StochasticDomination.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2502_18547.Defs

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StochasticDomination.PoissonBinomial
import Papers.arxiv_2502_18547.BiasedSoftmax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Survival Decoding, False-Alarm Analysis, and Concentration (`arXiv:2502.18547`)

Exact measure-theoretic and probabilistic analysis of the zero-bit and multi-bit steganographic
decoding procedures in Eqs. (12)–(15) (`main.tex:244-262`) of Chang and Echizen
(`arXiv:2502.18547`), proved under standard Lean axioms using
`Mathlib.Probability.Distributions.Binomial`, `Mathlib.Probability.CDF`,
`CslibFrontier.Probability.PoissonBinomial`, `CslibFrontier.Probability.StochasticDomination`,
and `CslibFrontier.Probability.Concentration`.

## Main definitions

- `Papers.arxiv_2502_18547.tokenSeqPMF`: joint product distribution `PMF (Fin n → V)` of `n`
  independently sampled tokens from position-dependent biased softmax distributions.

## Main results

- `Papers.arxiv_2502_18547.binomialCDF_eq_measureReal_Iic`, `binomialCDF_eq_cdf_map_cast`,
  and `binomialSF_eq_measureReal_Ioi`: exact agreement of Eq. (13) with Mathlib's
  `ProbabilityTheory.binomial` and `ProbabilityTheory.cdf`.
- `Papers.arxiv_2502_18547.binomialSF_antitone` and `binomialSF_strictAntiOn`: antitonicity and
  strict antitonicity of the binomial survival function on `{0, ..., n}` for `0 < δ < 1`.
- `Papers.arxiv_2502_18547.zeroBitFalseAlarm_exact_bounds` and
  `inclusiveUpperTail_falseAlarm_le`: exact two-sided false-alarm characterization of Eq. (14)
  (`SF(t) < θ`) versus Type-I control `≤ θ` for the inclusive upper-tail rule `ℙ(T ≥ t) ≤ θ`.
- `Papers.arxiv_2502_18547.isMultiBitDecision_iff_isMaxKeywordKey` and
  `exists_isMultiBitDecision`: exact equivalence of Eq. (15) (`argmin_{K ∈ 𝒦} SF(t_K)`) with
  maximum keyword-count decoding when `0 < δ < 1`.
- `Papers.arxiv_2502_18547.map_keywordCount_tokenSeqPMF`,
  `toMeasure_map_keywordCount_stationary`, `tokenSeqPMF_count_stochasticallyDominates`, and
  `zeroBit_detectionProb_ge_unbiased`: exact Poisson–Binomial / Binomial laws for Eq. (12) and
  stochastic dominance proving biased detection rate `≥` unbiased false-alarm rate at all `θ`.
- `Papers.arxiv_2502_18547.tokenSeqPMF_count_le_mean_sub_le`,
  `tokenSeqPMF_count_ge_mean_add_le`, `multiBit_error_prob_le`, and
  `multiBit_error_prob_le_two_pow`: Hoeffding concentration bounds on zero-bit error and the
  multi-bit capacity–error trade-off (`|𝒦| = 2^b`, `main.tex:301`).
-/

public section

namespace Papers.arxiv_2502_18547

open scoped unitInterval
open MeasureTheory ProbabilityTheory

/-! ### Measure-Theoretic Identities & Monotonicity for Eq. (13) -/

/-- The finite binomial CDF sum (Eq. (13)) equals the Mathlib `ProbabilityTheory.binomial`
probability of `Set.Iic t`. -/
theorem binomialCDF_eq_measureReal_Iic (n : ℕ) (δ : I) (t : ℕ) :
    binomialCDF n δ t = (ProbabilityTheory.binomial n δ).real (Set.Iic t) := by
  have hset : (Set.Iic t : Set ℕ) = ⋃ i ∈ Finset.range (t + 1), ({i} : Set ℕ) := by
    ext k
    simp
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.range (t + 1)) : Set ℕ) (fun i : ℕ ↦ ({i} : Set ℕ)) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
  have hmeas : ProbabilityTheory.binomial n δ (Set.Iic t) =
      ∑ i ∈ Finset.range (t + 1), ProbabilityTheory.binomial n δ {i} := by
    rw [hset, MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  rw [MeasureTheory.Measure.real_def, hmeas,
    ENNReal.toReal_sum
      (fun i _ ↦ MeasureTheory.measure_ne_top (ProbabilityTheory.binomial n δ) {i}),
    binomialCDF_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← MeasureTheory.Measure.real_def, ProbabilityTheory.binomial_real_singleton]

/-- The finite binomial CDF sum (Eq. (13)) equals Mathlib's `ProbabilityTheory.cdf` of the
real-embedded binomial distribution at `t : ℝ`. -/
theorem binomialCDF_eq_cdf_map_cast (n : ℕ) (δ : I) (t : ℕ) :
    binomialCDF n δ t =
      ProbabilityTheory.cdf
        ((ProbabilityTheory.binomial n δ).map (Nat.cast : ℕ → ℝ)) (t : ℝ) := by
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real_def,
    MeasureTheory.Measure.map_apply Measurable.of_discrete measurableSet_Iic]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic (t : ℝ) = Set.Iic t := by
    ext k
    simp
  rw [hpre, ← MeasureTheory.Measure.real_def, binomialCDF_eq_measureReal_Iic]

/-- The binomial survival function (Eq. (13)) equals the `ProbabilityTheory.binomial` probability
of observing strictly more than `t` keyword tokens (`main.tex:248-251`). -/
theorem binomialSF_eq_measureReal_Ioi (n : ℕ) (δ : I) (t : ℕ) :
    binomialSF n δ t = (ProbabilityTheory.binomial n δ).real (Set.Ioi t) := by
  have hcompl : (Set.Ioi t : Set ℕ) = (Set.Iic t)ᶜ := by
    ext k
    simp
  rw [hcompl, MeasureTheory.probReal_compl_eq_one_sub measurableSet_Iic,
    binomialSF_eq_one_sub, binomialCDF_eq_measureReal_Iic]

/-- At `t = n`, the binomial CDF equals `1`. -/
@[simp]
theorem binomialCDF_self (n : ℕ) (δ : I) :
    binomialCDF n δ n = 1 := by
  have h := add_pow (δ : ℝ) (1 - (δ : ℝ)) n
  rw [add_sub_cancel, one_pow] at h
  rw [binomialCDF_eq_sum]
  calc
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i) =
        ∑ i ∈ Finset.range (n + 1), (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i) * (n.choose i : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = 1 := h.symm

/-- For all `t ≥ n`, the binomial CDF equals `1`. -/
theorem binomialCDF_of_le (n : ℕ) (δ : I) {t : ℕ} (ht : n ≤ t) :
    binomialCDF n δ t = 1 := by
  have hle : binomialCDF n δ t ≤ 1 := by
    rw [binomialCDF_eq_measureReal_Iic]
    calc
      (ProbabilityTheory.binomial n δ).real (Set.Iic t) ≤
          (ProbabilityTheory.binomial n δ).real Set.univ :=
        MeasureTheory.measureReal_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.probReal_univ
  have hge : 1 ≤ binomialCDF n δ t := by
    rw [← binomialCDF_self n δ, binomialCDF_eq_measureReal_Iic, binomialCDF_eq_measureReal_Iic]
    exact MeasureTheory.measureReal_mono (Set.Iic_subset_Iic.mpr ht)
  exact le_antisymm hle hge

/-- For all `t ≥ n`, the binomial survival function equals `0`. -/
theorem binomialSF_of_le (n : ℕ) (δ : I) {t : ℕ} (ht : n ≤ t) :
    binomialSF n δ t = 0 := by
  rw [binomialSF_eq_one_sub, binomialCDF_of_le n δ ht, sub_self]

/-- At `t = n`, the binomial survival function equals `0`. -/
@[simp]
theorem binomialSF_self (n : ℕ) (δ : I) :
    binomialSF n δ n = 0 :=
  binomialSF_of_le n δ le_rfl

/-- Explicit upper-tail sum formula for `binomialSF n δ t`. -/
theorem binomialSF_eq_sum_Ioc (n : ℕ) (δ : I) (t : ℕ) :
    binomialSF n δ t =
      ∑ i ∈ Finset.Ioc t n, (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i) := by
  by_cases ht : n ≤ t
  · rw [binomialSF_of_le n δ ht, Finset.Ioc_eq_empty (not_lt.mpr ht), Finset.sum_empty]
  · have hlt : t < n := not_le.mp ht
    have hsub : Finset.range (t + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hlt.le)
    have hsdiff : Finset.range (n + 1) \ Finset.range (t + 1) = Finset.Ioc t n := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
      omega
    have hsplit := Finset.sum_sdiff hsub (f := fun i ↦
      (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i))
    rw [hsdiff, ← binomialCDF_eq_sum, ← binomialCDF_eq_sum, binomialCDF_self] at hsplit
    rw [binomialSF_eq_one_sub]
    linarith

/-- One-step recurrence relating `SF(t)` and `SF(t + 1)` by the point mass at `t + 1`. -/
theorem binomialSF_succ (n : ℕ) (δ : I) (t : ℕ) :
    binomialSF n δ t =
      binomialSF n δ (t + 1) +
        (n.choose (t + 1) : ℝ) * (δ : ℝ) ^ (t + 1) * (1 - (δ : ℝ)) ^ (n - (t + 1)) := by
  rw [binomialSF_eq_one_sub, binomialSF_eq_one_sub, binomialCDF_eq_sum, binomialCDF_eq_sum]
  conv_rhs => rw [Finset.sum_range_succ]
  ring

/-- The binomial survival function is nonnegative. -/
theorem binomialSF_nonneg (n : ℕ) (δ : I) (t : ℕ) :
    0 ≤ binomialSF n δ t := by
  rw [binomialSF_eq_measureReal_Ioi]
  exact MeasureTheory.measureReal_nonneg

/-- The binomial survival function is at most `1`. -/
theorem binomialSF_le_one (n : ℕ) (δ : I) (t : ℕ) :
    binomialSF n δ t ≤ 1 := by
  rw [binomialSF_eq_measureReal_Ioi]
  calc
    (ProbabilityTheory.binomial n δ).real (Set.Ioi t) ≤
        (ProbabilityTheory.binomial n δ).real Set.univ :=
      MeasureTheory.measureReal_mono (Set.subset_univ _)
    _ = 1 := MeasureTheory.probReal_univ

/-- The binomial survival function is antitone (non-increasing) in the keyword count `t`. -/
theorem binomialSF_antitone (n : ℕ) (δ : I) :
    Antitone (binomialSF n δ) := by
  intro t₁ t₂ ht
  rw [binomialSF_eq_measureReal_Ioi, binomialSF_eq_measureReal_Ioi]
  exact MeasureTheory.measureReal_mono (Set.Ioi_subset_Ioi ht)

/-- For `0 < δ < 1`, the binomial survival function is strictly decreasing on `{0, ..., n}`. -/
theorem binomialSF_strictAntiOn (n : ℕ) {δ : I} (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1)
    {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (ht₂ : t₂ ≤ n) :
    binomialSF n δ t₂ < binomialSF n δ t₁ := by
  have hsub : Finset.range (t₁ + 1) ⊆ Finset.range (t₂ + 1) :=
    Finset.range_mono (Nat.succ_le_succ hlt.le)
  have hdiff : binomialSF n δ t₁ - binomialSF n δ t₂ =
      ∑ i ∈ Finset.range (t₂ + 1) \ Finset.range (t₁ + 1),
        (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i) := by
    have hs := Finset.sum_sdiff hsub (f := fun i ↦
      (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i))
    rw [← binomialCDF_eq_sum, ← binomialCDF_eq_sum] at hs
    rw [binomialSF_eq_one_sub, binomialSF_eq_one_sub]
    linarith
  have hmem : t₂ ∈ Finset.range (t₂ + 1) \ Finset.range (t₁ + 1) := by
    simp only [Finset.mem_sdiff, Finset.mem_range]
    omega
  have hterm : 0 < (n.choose t₂ : ℝ) * (δ : ℝ) ^ t₂ * (1 - (δ : ℝ)) ^ (n - t₂) := by
    have hch : (0 : ℝ) < (n.choose t₂ : ℝ) := by exact_mod_cast Nat.choose_pos ht₂
    have h1 : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδ1
    positivity
  have hsum_pos :
      0 < ∑ i ∈ Finset.range (t₂ + 1) \ Finset.range (t₁ + 1),
        (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i) := by
    calc
      0 < (n.choose t₂ : ℝ) * (δ : ℝ) ^ t₂ * (1 - (δ : ℝ)) ^ (n - t₂) := hterm
      _ ≤ ∑ i ∈ Finset.range (t₂ + 1) \ Finset.range (t₁ + 1),
            (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i) :=
        Finset.single_le_sum
          (f := fun i ↦ (n.choose i : ℝ) * (δ : ℝ) ^ i * (1 - (δ : ℝ)) ^ (n - i))
          (fun _ _ ↦ ProbabilityTheory.binomial_nonneg) hmem
  linarith

/-- The inclusive upper tail at `0` equals `1`. -/
@[simp]
theorem inclusiveUpperTail_zero (n : ℕ) (δ : I) :
    inclusiveUpperTail n δ 0 = 1 := by
  have huniv : (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ := by
    ext k
    simp
  rw [inclusiveUpperTail_eq_measureReal_Ici, huniv, MeasureTheory.probReal_univ]

/-- For every `t : ℕ`, `ℙ(T ≥ t + 1) = ℙ(T > t) = SF(t)`. -/
theorem inclusiveUpperTail_succ (n : ℕ) (δ : I) (t : ℕ) :
    inclusiveUpperTail n δ (t + 1) = binomialSF n δ t := by
  have hset : (Set.Ici (t + 1) : Set ℕ) = Set.Ioi t := by
    ext k
    simp
  rw [inclusiveUpperTail_eq_measureReal_Ici, hset, binomialSF_eq_measureReal_Ioi]

/-- The inclusive upper-tail probability is antitone in `t`. -/
theorem inclusiveUpperTail_antitone (n : ℕ) (δ : I) :
    Antitone (inclusiveUpperTail n δ) := by
  intro t₁ t₂ ht
  rw [inclusiveUpperTail_eq_measureReal_Ici, inclusiveUpperTail_eq_measureReal_Ici]
  exact MeasureTheory.measureReal_mono (Set.Ici_subset_Ici.mpr ht)

/-! ### Exact Zero-Bit False-Alarm Analysis (Eq. (14), `main.tex:118, 252-257`) -/

/-- The zero-bit detection acceptance region `{t | SF(t) < θ}` is an upper set in `ℕ`. -/
theorem isUpperSet_zeroBitDetected (n : ℕ) (δ : I) (θ : ℝ) :
    IsUpperSet {t : ℕ | ZeroBitDetected n δ θ t} := by
  intro t₁ t₂ hle ht₁
  rw [Set.mem_ofPred_eq, zeroBitDetected_iff] at ht₁ ⊢
  exact lt_of_le_of_lt (binomialSF_antitone n δ hle) ht₁

/-- When `θ ≤ 0`, the zero-bit detector never fires, so the false-alarm rate is `0`. -/
theorem zeroBitFalseAlarm_of_nonpos (n : ℕ) (δ : I) {θ : ℝ} (hθ : θ ≤ 0) :
    (ProbabilityTheory.binomial n δ).real {t : ℕ | ZeroBitDetected n δ θ t} = 0 := by
  have hempty : {t : ℕ | ZeroBitDetected n δ θ t} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, zeroBitDetected_iff, not_lt]
    exact le_trans hθ (binomialSF_nonneg n δ t)
  rw [hempty, MeasureTheory.measureReal_empty]

/-- When `SF(0) < θ`, the zero-bit detector accepts every count `t : ℕ`, giving false-alarm
rate `1`. -/
theorem zeroBitFalseAlarm_of_sf_zero_lt (n : ℕ) (δ : I) {θ : ℝ}
    (hθ : binomialSF n δ 0 < θ) :
    (ProbabilityTheory.binomial n δ).real {t : ℕ | ZeroBitDetected n δ θ t} = 1 := by
  have huniv : {t : ℕ | ZeroBitDetected n δ θ t} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact isUpperSet_zeroBitDetected n δ θ (Nat.zero_le t) ((zeroBitDetected_iff n δ θ 0).mpr hθ)
  rw [huniv, MeasureTheory.probReal_univ]

/-- Exact sharp two-sided characterization of the false-alarm probability of Eq. (14)
(`SF(t) < θ`) under `T ~ Bin(n, δ)` for `0 < θ ≤ SF(0)`:
there is a unique threshold `t₀ ∈ {1, ..., n}` with acceptance region `Set.Ici t₀` whose exact
null false-alarm rate equals `SF(t₀ - 1)` and satisfies
`θ ≤ ℙ(SF(T) < θ) < θ + Bin(n, δ).real {t₀}`. -/
theorem zeroBitFalseAlarm_exact_bounds (n : ℕ) (δ : I) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ binomialSF n δ 0) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ n ∧
      {t : ℕ | ZeroBitDetected n δ θ t} = Set.Ici t₀ ∧
      (ProbabilityTheory.binomial n δ).real {t : ℕ | ZeroBitDetected n δ θ t} =
        binomialSF n δ (t₀ - 1) ∧
      θ ≤ (ProbabilityTheory.binomial n δ).real {t : ℕ | ZeroBitDetected n δ θ t} ∧
      (ProbabilityTheory.binomial n δ).real {t : ℕ | ZeroBitDetected n δ θ t} <
        θ + (ProbabilityTheory.binomial n δ).real {t₀} := by
  classical
  have hex : ∃ t : ℕ, ZeroBitDetected n δ θ t :=
    ⟨n, (zeroBitDetected_iff n δ θ n).mpr (by rw [binomialSF_self]; exact hθ0)⟩
  let t₀ : ℕ := Nat.find hex
  have ht₀_spec : ZeroBitDetected n δ θ t₀ := Nat.find_spec hex
  have ht₀_le : t₀ ≤ n :=
    Nat.find_min' hex ((zeroBitDetected_iff n δ θ n).mpr (by rw [binomialSF_self]; exact hθ0))
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    rw [h0, zeroBitDetected_iff] at ht₀_spec
    linarith
  have ht₀_ge : 1 ≤ t₀ := Nat.pos_of_ne_zero ht₀_ne
  have hset : {t : ℕ | ZeroBitDetected n δ θ t} = Set.Ici t₀ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro ht
      exact Nat.find_min' hex ht
    · intro hle
      exact isUpperSet_zeroBitDetected n δ θ hle ht₀_spec
  have hsucc : (t₀ - 1) + 1 = t₀ := Nat.sub_add_cancel ht₀_ge
  have hprob : (ProbabilityTheory.binomial n δ).real {t : ℕ | ZeroBitDetected n δ θ t} =
      binomialSF n δ (t₀ - 1) := by
    calc
      (ProbabilityTheory.binomial n δ).real {t : ℕ | ZeroBitDetected n δ θ t} =
          (ProbabilityTheory.binomial n δ).real (Set.Ici ((t₀ - 1) + 1)) := by
        rw [hset, hsucc]
      _ = inclusiveUpperTail n δ ((t₀ - 1) + 1) :=
        (inclusiveUpperTail_eq_measureReal_Ici n δ _).symm
      _ = binomialSF n δ (t₀ - 1) := inclusiveUpperTail_succ n δ (t₀ - 1)
  have hmin : ¬ ZeroBitDetected n δ θ (t₀ - 1) :=
    Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero ht₀_ne) Nat.zero_lt_one)
  have hlower : θ ≤ binomialSF n δ (t₀ - 1) :=
    not_lt.mp (mt (zeroBitDetected_iff n δ θ (t₀ - 1)).mpr hmin)
  have hupper : binomialSF n δ (t₀ - 1) < θ + (ProbabilityTheory.binomial n δ).real {t₀} := by
    have hrec := binomialSF_succ n δ (t₀ - 1)
    rw [hsucc] at hrec
    rw [hrec, ProbabilityTheory.binomial_real_singleton]
    have hlt : binomialSF n δ t₀ < θ := (zeroBitDetected_iff n δ θ t₀).mp ht₀_spec
    linarith
  exact ⟨t₀, ht₀_ge, ht₀_le, hset, hprob, hprob ▸ hlower, hprob ▸ hupper⟩

/-- Comparison Type-I error guarantee: using the inclusive upper-tail p-value
`inclusiveUpperTail n δ t = ℙ(T ≥ t)` with threshold `≤ θ` controls the null false-alarm rate
by `≤ θ` for all `n`, `δ`, and `θ ≥ 0`. -/
theorem inclusiveUpperTail_falseAlarm_le (n : ℕ) (δ : I) {θ : ℝ} (hθ : 0 ≤ θ) :
    (ProbabilityTheory.binomial n δ).real {t : ℕ | inclusiveUpperTail n δ t ≤ θ} ≤ θ := by
  classical
  by_cases hex : ∃ t : ℕ, inclusiveUpperTail n δ t ≤ θ
  · let t₀ : ℕ := Nat.find hex
    have ht₀ : inclusiveUpperTail n δ t₀ ≤ θ := Nat.find_spec hex
    have hset : {t : ℕ | inclusiveUpperTail n δ t ≤ θ} = Set.Ici t₀ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · intro ht
        exact Nat.find_min' hex ht
      · intro hle
        exact le_trans (inclusiveUpperTail_antitone n δ hle) ht₀
    rw [hset, ← inclusiveUpperTail_eq_measureReal_Ici]
    exact ht₀
  · have hempty : {t : ℕ | inclusiveUpperTail n δ t ≤ θ} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ht
      exact hex ⟨t, ht⟩
    rw [hempty, MeasureTheory.measureReal_empty]
    exact hθ

/-! ### Exact Multi-Bit Argmin Decoding Equivalence (Eq. (15), `main.tex:258-262`) -/

/-- Any key maximizing the keyword count `t_K` minimizes the survival function `SF(t_K)`. -/
theorem isMultiBitDecision_of_isMaxKeywordKey {K V : Type*} [DecidableEq V] {n : ℕ}
    (δ : I) (keyset : K → Finset V) (tokens : Fin n → V) {k : K}
    (hmax : IsMaxKeywordKey keyset tokens k) :
    IsMultiBitDecision δ keyset tokens k := by
  rw [isMultiBitDecision_iff]
  rw [isMaxKeywordKey_iff] at hmax
  exact fun k' ↦ binomialSF_antitone n δ (hmax k')

/-- For `0 < δ < 1`, minimizing the binomial survival function `SF(t_K)` (Eq. (15)) is equivalent
to maximizing the keyword count `t_K`. -/
theorem isMultiBitDecision_iff_isMaxKeywordKey {K V : Type*} [DecidableEq V] {n : ℕ}
    {δ : I} (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1)
    (keyset : K → Finset V) (tokens : Fin n → V) (k : K) :
    IsMultiBitDecision δ keyset tokens k ↔ IsMaxKeywordKey keyset tokens k := by
  constructor
  · intro hmin
    rw [isMultiBitDecision_iff] at hmin
    rw [isMaxKeywordKey_iff]
    intro k'
    by_contra hnot
    have hlt : keywordCount tokens (keyset k) < keywordCount tokens (keyset k') :=
      not_le.mp hnot
    have hsf := binomialSF_strictAntiOn n hδ0 hδ1 hlt (keywordCount_le tokens (keyset k'))
    exact not_lt_of_ge (hmin k') hsf
  · exact isMultiBitDecision_of_isMaxKeywordKey δ keyset tokens

/-- Every finite nonempty key set admits a multi-bit argmin decision key (Eq. (15)). -/
theorem exists_isMultiBitDecision {K V : Type*} [Finite K] [Nonempty K] [DecidableEq V] {n : ℕ}
    (δ : I) (keyset : K → Finset V) (tokens : Fin n → V) :
    ∃ k : K, IsMultiBitDecision δ keyset tokens k := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_min_image Finset.univ
      (fun k' : K ↦ binomialSF n δ (keywordCount tokens (keyset k'))) Finset.univ_nonempty
  refine ⟨k, (isMultiBitDecision_iff δ keyset tokens k).mpr fun k' ↦ hk k' (Finset.mem_univ k')⟩

/-! ### Token-Sequence Sampling Law, Stochastic Dominance & Hoeffding Concentration -/

section TokenSequenceProbability

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Joint product distribution of `n` independent token draws from position-dependent biased
softmax distributions (Eqs. (5)–(6)). -/
noncomputable def tokenSeqPMF {n : ℕ} (logits : Fin n → V → ℝ) (W : Finset V) (α : ℝ) :
    PMF (Fin n → V) :=
  Cslib.Probability.PMF.pi fun i ↦ biasedSoftmaxPMF (logits i) W α

/-- Mapping a single biased softmax draw through keyword membership yields a `coin` distribution
with parameter `keywordMassI z W α`. -/
theorem map_decide_mem_biasedSoftmaxPMF (z : V → ℝ) (W : Finset V) (α : ℝ) :
    (biasedSoftmaxPMF z W α).map (fun w ↦ decide (w ∈ W)) =
      Cslib.Probability.PMF.coin (keywordMassI z W α) := by
  ext b
  rw [PMF.map_apply, Cslib.Probability.PMF.coin_apply, tsum_fintype]
  cases b with
  | true =>
    simp only [ite_true, keywordMassI_coe]
    have hcongr :
        ∑ a : V, (if true = decide (a ∈ W) then biasedSoftmaxPMF z W α a else 0) =
          ∑ a : V, if a ∈ W then ENNReal.ofReal (biasedSoftmax z W α a) else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : a ∈ W <;> simp [ha]
    convert hcongr.trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ biasedSoftmax_nonneg z W α a), keywordMass_eq_sum]
  | false =>
    simp only [Bool.false_eq_true, ite_false, keywordMassI_coe]
    have hcongr :
        ∑ a : V, (if false = decide (a ∈ W) then biasedSoftmaxPMF z W α a else 0) =
          ∑ a : V, if a ∈ Wᶜ then ENNReal.ofReal (biasedSoftmax z W α a) else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : a ∈ W <;> simp [ha]
    convert hcongr.trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ biasedSoftmax_nonneg z W α a),
      sum_compl_biasedSoftmax]

private lemma pi_coin_eq_poissonBinomial_of_eq {m n : ℕ} (hmn : m = n) (ps : List I)
    (hlen : ps.length = m) (f : Fin n → I)
    (hf : ∀ i : Fin n, ps[i.1]'(by omega) = f i) :
    (Cslib.Probability.PMF.pi fun i : Fin n ↦ Cslib.Probability.PMF.coin (f i)).map
        (fun g : Fin n → Bool ↦ ∑ i : Fin n, if g i then 1 else 0) =
      Cslib.Probability.PMF.poissonBinomial ps := by
  subst hmn
  subst hlen
  rw [Cslib.Probability.PMF.poissonBinomial_eq_map_pi ps]
  congr 1
  congr 1
  funext i
  exact congrArg Cslib.Probability.PMF.coin (hf i).symm

/-- Under independent (possibly position-dependent) biased softmax draws, the keyword count
`keywordCount tokens W` (Eq. (12)) has exact Poisson–Binomial law with per-position keyword
probabilities `keywordMassI (logits i) W α`. -/
theorem map_keywordCount_tokenSeqPMF {n : ℕ} (logits : Fin n → V → ℝ) (W : Finset V) (α : ℝ) :
    (tokenSeqPMF logits W α).map (fun tokens ↦ keywordCount tokens W) =
      Cslib.Probability.PMF.poissonBinomial
        (List.ofFn fun i : Fin n ↦ keywordMassI (logits i) W α) := by
  have hcoin : (tokenSeqPMF logits W α).map (fun tokens i ↦ decide (tokens i ∈ W)) =
      Cslib.Probability.PMF.pi fun i : Fin n ↦
        Cslib.Probability.PMF.coin (keywordMassI (logits i) W α) := by
    rw [tokenSeqPMF,
      ← Cslib.Probability.PMF.pi_map (p := fun i : Fin n ↦ biasedSoftmaxPMF (logits i) W α)
        (f := fun (_ : Fin n) (w : V) ↦ decide (w ∈ W))]
    congr 1
    funext i
    exact map_decide_mem_biasedSoftmaxPMF (logits i) W α
  have hcomp : (fun tokens : Fin n → V ↦ keywordCount tokens W) =
      (fun f : Fin n → Bool ↦ ∑ i : Fin n, if f i then 1 else 0) ∘
        (fun tokens i ↦ decide (tokens i ∈ W)) := by
    funext tokens
    exact keywordCount_eq_sum_bool tokens W
  rw [hcomp, ← PMF.map_comp, hcoin]
  exact pi_coin_eq_poissonBinomial_of_eq rfl
    (List.ofFn fun i : Fin n ↦ keywordMassI (logits i) W α) List.length_ofFn
    (fun i : Fin n ↦ keywordMassI (logits i) W α) (fun i ↦ by simp)

/-- Stationary specialization: when all `n` token positions share the same logit vector `z`, the
keyword count law is exactly Mathlib's `ProbabilityTheory.binomial n (keywordMassI z W α)`. -/
theorem toMeasure_map_keywordCount_stationary {n : ℕ} (z : V → ℝ) (W : Finset V) (α : ℝ) :
    ((tokenSeqPMF (fun _ : Fin n ↦ z) W α).map (fun tokens ↦ keywordCount tokens W)).toMeasure =
      ProbabilityTheory.binomial n (keywordMassI z W α) := by
  rw [map_keywordCount_tokenSeqPMF]
  have hrep : (List.ofFn fun _ : Fin n ↦ keywordMassI z W α) =
      List.replicate n (keywordMassI z W α) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [hrep, Cslib.Probability.PMF.toMeasure_poissonBinomial_replicate]

/-- Monotonicity of bias induces first-order stochastic dominance on the keyword count
distribution (for arbitrary position-dependent logit sequences). -/
theorem tokenSeqPMF_count_stochasticallyDominates {n : ℕ} (logits : Fin n → V → ℝ)
    (W : Finset V) {α β : ℝ} (hαβ : α ≤ β) :
    Cslib.Probability.StochasticallyDominates
      ((tokenSeqPMF logits W β).map (fun tokens ↦ keywordCount tokens W)).toMeasure
      ((tokenSeqPMF logits W α).map (fun tokens ↦ keywordCount tokens W)).toMeasure := by
  rw [map_keywordCount_tokenSeqPMF, map_keywordCount_tokenSeqPMF]
  have hpmf : Cslib.Probability.PMF.StochasticallyDominates
      (Cslib.Probability.PMF.poissonBinomial
        (List.ofFn fun i : Fin n ↦ keywordMassI (logits i) W β))
      (Cslib.Probability.PMF.poissonBinomial
        (List.ofFn fun i : Fin n ↦ keywordMassI (logits i) W α)) := by
    apply Cslib.Probability.PMF.poissonBinomial_stochasticallyDominates_of_forall₂
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i hi₁ hi₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, keywordMassI_coe]
    exact keywordMass_mono_bias (logits ⟨i, by simpa using hi₁⟩) W hαβ
  exact hpmf.toMeasure

/-- For every nonnegative bias `α ≥ 0`, every selection ratio `δ`, and every threshold `θ`, the
zero-bit detection probability under biased sampling is at least the unbiased detection
probability (TPR ≥ FPR). -/
theorem zeroBit_detectionProb_ge_unbiased {n : ℕ} (logits : Fin n → V → ℝ)
    (W : Finset V) (δ : I) (θ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((tokenSeqPMF logits W 0).map (fun tokens ↦ keywordCount tokens W)).toMeasure.real
        {t : ℕ | ZeroBitDetected n δ θ t} ≤
      ((tokenSeqPMF logits W α).map (fun tokens ↦ keywordCount tokens W)).toMeasure.real
        {t : ℕ | ZeroBitDetected n δ θ t} :=
  (tokenSeqPMF_count_stochasticallyDominates logits W hα).real_le
    (DiscreteMeasurableSpace.forall_measurableSet _)
    (isUpperSet_zeroBitDetected n δ θ)

/-- Hoeffding lower-tail concentration for the keyword count under arbitrary biased token draws:
`ℙ(t ≤ E[t] - n γ) ≤ exp(-2 n γ²)`. -/
theorem tokenSeqPMF_count_le_mean_sub_le {n : ℕ} (logits : Fin n → V → ℝ)
    (W : Finset V) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((tokenSeqPMF logits W α).toOuterMeasure
        {tokens | (keywordCount tokens W : ℝ) ≤
          (∑ i : Fin n, keywordMass (logits i) W α) - (n : ℝ) * γ}).toReal ≤
      Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  let score : Fin n → V → ℝ := fun _ w ↦ if w ∈ W then 1 else 0
  have hscore : ∀ i w, w ∈ (biasedSoftmaxPMF (logits i) W α).support →
      score i w ∈ Set.Icc (0 : ℝ) 1 := by
    intro i w _
    by_cases hw : w ∈ W <;> simp [score, hw]
  have hmean : ∀ i : Fin n,
      ∑ w : V, (biasedSoftmaxPMF (logits i) W α w).toReal * score i w =
        keywordMass (logits i) W α := by
    intro i
    simp only [score, biasedSoftmaxPMF_toReal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, keywordMass_eq_sum]
  have hcount : ∀ tokens : Fin n → V,
      ∑ i : Fin n, score i (tokens i) = (keywordCount tokens W : ℝ) := by
    intro tokens
    exact (keywordCount_cast_eq_sum tokens W).symm
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun i : Fin n ↦ biasedSoftmaxPMF (logits i) W α) score hscore hγ
  have hset :
      {outcome : Fin n → V | ∑ i : Fin n, score i (outcome i) ≤
        (∑ i : Fin n, ∑ w : V, (biasedSoftmaxPMF (logits i) W α w).toReal * score i w) -
          (Fintype.card (Fin n) : ℝ) * γ} =
      {tokens : Fin n → V | (keywordCount tokens W : ℝ) ≤
        (∑ i : Fin n, keywordMass (logits i) W α) - (n : ℝ) * γ} := by
    ext tokens
    simp only [Set.mem_ofPred_eq, hcount, hmean, Fintype.card_fin]
  rw [hset, Fintype.card_fin] at hhoeff
  exact hhoeff

/-- Hoeffding upper-tail concentration for the keyword count under arbitrary (e.g. unbiased) token
draws: `ℙ(t ≥ E[t] + n γ) ≤ exp(-2 n γ²)`. -/
theorem tokenSeqPMF_count_ge_mean_add_le {n : ℕ} (logits : Fin n → V → ℝ)
    (W : Finset V) (α : ℝ) (W' : Finset V) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((tokenSeqPMF logits W α).toOuterMeasure
        {tokens | (∑ i : Fin n, ∑ w ∈ W', biasedSoftmax (logits i) W α w) + (n : ℝ) * γ ≤
          (keywordCount tokens W' : ℝ)}).toReal ≤
      Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  let score : Fin n → V → ℝ := fun _ w ↦ if w ∈ W' then 1 else 0
  have hscore : ∀ i w, w ∈ (biasedSoftmaxPMF (logits i) W α).support →
      score i w ∈ Set.Icc (0 : ℝ) 1 := by
    intro i w _
    by_cases hw : w ∈ W' <;> simp [score, hw]
  have hmean : ∀ i : Fin n,
      ∑ w : V, (biasedSoftmaxPMF (logits i) W α w).toReal * score i w =
        ∑ w ∈ W', biasedSoftmax (logits i) W α w := by
    intro i
    simp only [score, biasedSoftmaxPMF_toReal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  have hcount : ∀ tokens : Fin n → V,
      ∑ i : Fin n, score i (tokens i) = (keywordCount tokens W' : ℝ) := by
    intro tokens
    exact (keywordCount_cast_eq_sum tokens W').symm
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (fun i : Fin n ↦ biasedSoftmaxPMF (logits i) W α) score hscore hγ
  have hset :
      {outcome : Fin n → V |
        (∑ i : Fin n, ∑ w : V, (biasedSoftmaxPMF (logits i) W α w).toReal * score i w) +
          (Fintype.card (Fin n) : ℝ) * γ ≤ ∑ i : Fin n, score i (outcome i)} =
      {tokens : Fin n → V |
        (∑ i : Fin n, ∑ w ∈ W', biasedSoftmax (logits i) W α w) + (n : ℝ) * γ ≤
          (keywordCount tokens W' : ℝ)} := by
    ext tokens
    simp only [Set.mem_ofPred_eq, hcount, hmean, Fintype.card_fin]
  rw [hset, Fintype.card_fin] at hhoeff
  exact hhoeff

/-- Multi-bit decoding collision upper bound (Eq. (15), `main.tex:301`): if the embedded key `k₀`
exceeds every competing key `k ≠ k₀` in expected keyword count by at least `2 n γ` (`γ ≥ 0`), then
the probability that any competing key ties or beats `k₀` in keyword count is at most
`|K| * exp(-2 n γ²)`. -/
theorem multiBit_error_prob_le {K : Type*} [Fintype K]
    {n : ℕ} (logits : Fin n → V → ℝ) (keyset : K → Finset V) (α : ℝ) (k₀ : K)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hmargin : ∀ k : K, k ≠ k₀ →
      (∑ i : Fin n, ∑ w ∈ keyset k, biasedSoftmax (logits i) (keyset k₀) α w) +
          2 * (n : ℝ) * γ ≤
        ∑ i : Fin n, keywordMass (logits i) (keyset k₀) α) :
    ((tokenSeqPMF logits (keyset k₀) α).toOuterMeasure
        {tokens | ∃ k : K, k ≠ k₀ ∧
          keywordCount tokens (keyset k₀) ≤ keywordCount tokens (keyset k)}).toReal ≤
      (Fintype.card K : ℝ) * Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  classical
  let P : PMF (Fin n → V) := tokenSeqPMF logits (keyset k₀) α
  let M : ℝ := (∑ i : Fin n, keywordMass (logits i) (keyset k₀) α) - (n : ℝ) * γ
  let E : K → Set (Fin n → V) := fun k ↦
    if k = k₀ then {tokens | (keywordCount tokens (keyset k₀) : ℝ) ≤ M}
    else {tokens | M ≤ (keywordCount tokens (keyset k) : ℝ)}
  have hsub : {tokens | ∃ k : K, k ≠ k₀ ∧
        keywordCount tokens (keyset k₀) ≤ keywordCount tokens (keyset k)} ⊆
      ⋃ k ∈ (Finset.univ : Finset K), E k := by
    intro tokens ⟨k, hk, hle⟩
    have hleR : (keywordCount tokens (keyset k₀) : ℝ) ≤ (keywordCount tokens (keyset k) : ℝ) := by
      exact_mod_cast hle
    by_cases hM : (keywordCount tokens (keyset k₀) : ℝ) ≤ M
    · exact Set.mem_biUnion (Finset.mem_univ k₀) (by simp [E, hM])
    · exact Set.mem_biUnion (Finset.mem_univ k) (by simp [E, hk]; linarith)
  have hfin : ∀ k : K, P.toOuterMeasure (E k) ≠ ⊤ := fun k ↦ by
    have hle : P.toOuterMeasure (E k) ≤ 1 := by
      calc
        P.toOuterMeasure (E k) ≤ P.toOuterMeasure Set.univ :=
          P.toOuterMeasure.mono (Set.subset_univ (E k))
        _ = 1 := by
          rw [PMF.toOuterMeasure_apply, Set.indicator_univ, P.tsum_coe]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hbound_k : ∀ k : K, (P.toOuterMeasure (E k)).toReal ≤ Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      have hsub₀ : E k ⊆ {tokens | (keywordCount tokens (keyset k) : ℝ) ≤
          (∑ i : Fin n, keywordMass (logits i) (keyset k) α) - (n : ℝ) * γ} := by
        intro tokens htok
        simp only [E, ite_true, Set.mem_ofPred_eq] at htok ⊢
        exact htok
      exact le_trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsub₀)
        (tokenSeqPMF_count_le_mean_sub_le logits (keyset k) α hγ)
    · have hsubk : E k ⊆ {tokens |
          (∑ i : Fin n, ∑ w ∈ keyset k, biasedSoftmax (logits i) (keyset k₀) α w) + (n : ℝ) * γ ≤
            (keywordCount tokens (keyset k) : ℝ)} := by
        intro tokens htok
        simp only [E, hk, ite_false, Set.mem_ofPred_eq] at htok ⊢
        have hmk := hmargin k hk
        dsimp [M] at htok
        linarith
      exact le_trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsubk)
        (tokenSeqPMF_count_ge_mean_add_le logits (keyset k₀) α (keyset k) hγ)
  have hunion : P.toOuterMeasure (⋃ k ∈ (Finset.univ : Finset K), E k) ≤
      ∑ k : K, P.toOuterMeasure (E k) :=
    MeasureTheory.measure_biUnion_finset_le (μ := P.toOuterMeasure) Finset.univ E
  have hsum_ne_top : (∑ k : K, P.toOuterMeasure (E k)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ ↦ hfin k
  calc
    (P.toOuterMeasure {tokens | ∃ k : K, k ≠ k₀ ∧
        keywordCount tokens (keyset k₀) ≤ keywordCount tokens (keyset k)}).toReal
      ≤ (P.toOuterMeasure (⋃ k ∈ (Finset.univ : Finset K), E k)).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsub
    _ ≤ (∑ k : K, P.toOuterMeasure (E k)).toReal :=
        ENNReal.toReal_mono hsum_ne_top hunion
    _ = ∑ k : K, (P.toOuterMeasure (E k)).toReal :=
        ENNReal.toReal_sum fun k _ ↦ hfin k
    _ ≤ ∑ _k : K, Real.exp (-2 * (n : ℝ) * γ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hbound_k k
    _ = (Fintype.card K : ℝ) * Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
        simp

/-- Capacity–BER trade-off corollary for `b`-bit multi-bit steganography with `|K| = 2^b` keys
(`main.tex:301`): the decoding collision probability is bounded by `2^b * exp(-2 n γ²)`. -/
theorem multiBit_error_prob_le_two_pow {K : Type*} [Fintype K]
    {b n : ℕ} (hcard : Fintype.card K = 2 ^ b)
    (logits : Fin n → V → ℝ) (keyset : K → Finset V) (α : ℝ) (k₀ : K)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hmargin : ∀ k : K, k ≠ k₀ →
      (∑ i : Fin n, ∑ w ∈ keyset k, biasedSoftmax (logits i) (keyset k₀) α w) +
          2 * (n : ℝ) * γ ≤
        ∑ i : Fin n, keywordMass (logits i) (keyset k₀) α) :
    ((tokenSeqPMF logits (keyset k₀) α).toOuterMeasure
        {tokens | ∃ k : K, k ≠ k₀ ∧
          keywordCount tokens (keyset k₀) ≤ keywordCount tokens (keyset k)}).toReal ≤
      (2 : ℝ) ^ b * Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  have h := multiBit_error_prob_le logits keyset α k₀ hγ hmargin
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end TokenSequenceProbability

end Papers.arxiv_2502_18547

end
