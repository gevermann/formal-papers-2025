module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moongyu Jeon, Sangwoo Shin, Dongjae Jeon,
   Albert No, "Information-Theoretic Discrete Diffusion", arXiv:2510.24088 (v1),
   https://arxiv.org/abs/2510.24088v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24088.MaskedDiffusion
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Time-Free Likelihood Estimation via I-MDCE

This module formalizes Section 4.1 and Appendix C.4 of *Information-Theoretic Discrete Diffusion*
(`arXiv:2510.24088v1`): the exact combinatorial Beta–harmonic identity for proper subsets, the
proper-subset sampling PMF `timeFreeMaskPMF`, and the time-free unconditional negative
log-likelihood identity `nll_timeFree` (`theorem NLL time-free`).

## Main declarations

* `Papers.arxiv_2510_24088.timeFreeMaskPMF`: canonical `PMF` on proper unmasked subsets
  `I ⊂ Finset.univ` (`I ≠ Finset.univ`) with weights
  `ProbabilityTheory.beta (L - I.card) (I.card + 1) / (harmonic L : ℝ)`.
* `Papers.arxiv_2510_24088.nll_timeFree`: time-free unconditional NLL formula.

## Source correspondence

* Section 4.1 (`theorem NLL time-free`) and Appendix C.4 (`proof theorem NLL time free`) in
  `main.tex`.

## Formalization Notes

* None in this module; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2510_24088

section TimeFreeLikelihood

/-- The `L`-th harmonic number `harmonic L` is strictly positive in `ℝ` for `0 < L`. -/
lemma harmonic_pos {L : ℕ} (hL : 0 < L) : (0 : ℝ) < (harmonic L : ℝ) := by
  have hq : (0 : ℚ) < harmonic L := by
    unfold harmonic
    refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.nonempty_range_iff.mpr hL.ne')
    positivity
  exact Rat.cast_pos.mpr hq

/-- Closed-form Beta identity `B(L - k, k + 1) = 1 / ((L - k) * L.choose k)` for `k < L`. -/
lemma beta_nat_sub_eq {L k : ℕ} (hk : k < L) :
    ProbabilityTheory.beta ((L - k : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) =
      1 / ((L - k : ℕ) * (Nat.choose L k : ℝ)) := by
  have hsub_add : (L - k - 1) + 1 = L - k := Nat.sub_add_cancel (Nat.sub_pos_of_lt hk)
  have hΓ_sub : Real.Gamma ((L - k : ℕ) : ℝ) = ((L - k - 1).factorial : ℝ) := by
    conv_lhs => rw [← hsub_add]
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hΓ_k1 : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hΓ_L1 : Real.Gamma ((L + 1 : ℕ) : ℝ) = (L.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hadd : ((L - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) := by
    norm_cast
    omega
  rw [ProbabilityTheory.beta, hadd, hΓ_sub, hΓ_k1, hΓ_L1]
  have hchoose_real : (Nat.choose L k : ℝ) * (k.factorial : ℝ) * ((L - k).factorial : ℝ) =
      (L.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk.le
  have hLk_split : ((L - k : ℕ) : ℝ) * ((L - k - 1).factorial : ℝ) =
      ((L - k).factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.sub_pos_of_lt hk).ne'
  have h1_ne : ((L - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk).ne'
  have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hLk_fac : ((L - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (L - k))
  have hch_ne : (Nat.choose L k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk.le).ne'
  have hΓ1 : ((L - k - 1).factorial : ℝ) = ((L - k).factorial : ℝ) / ((L - k : ℕ) : ℝ) := by
    rw [eq_div_iff h1_ne, mul_comm, hLk_split]
  rw [hΓ1, ← hchoose_real]
  field_simp

/-- Binomial–Beta cancellation `(L.choose k) * B(L - k, k + 1) = 1 / (L - k)` for `k < L`. -/
theorem beta_nat_sub_eq_harmonic_weight {L k : ℕ} (hk : k < L) :
    (Nat.choose L k : ℝ) *
        ProbabilityTheory.beta ((L - k : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) =
      1 / ((L - k : ℕ) : ℝ) := by
  rw [beta_nat_sub_eq hk]
  have hch_ne : (Nat.choose L k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk.le).ne'
  have h1_ne : ((L - k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk).ne'
  field_simp

/-- Sum of `B(L - |I|, |I| + 1)` over all proper subsets `I ⊂ Finset.univ` equals `harmonic L`. -/
lemma sum_beta_proper_subsets (L : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
        ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) =
      (harmonic L : ℝ) := by
  have hcard : ∀ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
      I.card ∈ Finset.range L := by
    intro I hI
    rw [Finset.mem_range]
    have hne : I ≠ Finset.univ := (Finset.mem_erase.mp hI).1
    have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
    simpa [Fintype.card_fin] using Finset.card_lt_card hsub
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  have hfib : ∀ k ∈ Finset.range L,
      ∑ I ∈ ((Finset.univ : Finset (Finset (Fin L))).erase Finset.univ).filter
          (fun I ↦ I.card = k),
        ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) =
      1 / ((L - k : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hterm : ∑ I ∈ ((Finset.univ : Finset (Finset (Fin L))).erase Finset.univ).filter
          (fun I ↦ I.card = k),
        ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) =
        ∑ _I ∈ ((Finset.univ : Finset (Finset (Fin L))).erase Finset.univ).filter
          (fun I ↦ I.card = k),
        ProbabilityTheory.beta ((L - k : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [(Finset.mem_filter.mp hI).2]
    rw [hterm, Finset.sum_const, nsmul_eq_mul]
    have hpowerset : (((Finset.univ : Finset (Finset (Fin L))).erase Finset.univ).filter
        (fun I ↦ I.card = k)).card = Nat.choose L k := by
      have heq : (((Finset.univ : Finset (Finset (Fin L))).erase Finset.univ).filter
          (fun I ↦ I.card = k)) = Finset.powersetCard k (Finset.univ : Finset (Fin L)) := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro rfl
          exact ⟨fun h ↦ by simp [h] at hk, rfl⟩
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hpowerset, beta_nat_sub_eq_harmonic_weight hk]
  rw [Finset.sum_congr rfl hfib]
  have href : ∑ k ∈ Finset.range L, (1 : ℝ) / ((L - k : ℕ) : ℝ) =
      ∑ j ∈ Finset.range L, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) L]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hnat : L - 1 - k + 1 = L - k := by omega
    rw [hnat]
  rw [href]
  unfold harmonic
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_div]

/-- Euler Beta integral on `[0, 1]` for natural exponents `λ ^ a * (1 - λ) ^ b`. -/
lemma integral_lam_pow_mul_one_sub_pow {a b : ℕ} :
    ∫ lam in (0 : ℝ)..1, lam ^ a * (1 - lam) ^ b =
      ProbabilityTheory.beta ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) := by
  have ha : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hb : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  refine intervalIntegral.integral_congr_ae ?_
  have hne0 : ∀ᵐ (z : ℝ) ∂volume, z ≠ 0 := mem_ae_iff.mpr (by simp)
  have hne1 : ∀ᵐ (z : ℝ) ∂volume, z ≠ 1 := mem_ae_iff.mpr (by simp)
  filter_upwards [hne0, hne1] with t _ _ _
  have ha' : ((a + 1 : ℕ) : ℝ) - 1 = (a : ℝ) := by push_cast; ring
  have hb' : ((b + 1 : ℕ) : ℝ) - 1 = (b : ℝ) := by push_cast; ring
  rw [ha', hb', Real.rpow_natCast, Real.rpow_natCast]

/-- Proper-subset sampling distribution `p(I) = B(L - |I|, |I| + 1) / H_L` for
`I ⊂ Finset.univ` (`I ≠ Finset.univ`) used in the time-free NLL estimator. -/
noncomputable def timeFreeMaskPMF {L : ℕ} (hL : 0 < L) : PMF (Finset (Fin L)) :=
  PMF.ofFintype (fun I ↦
    if I ≠ Finset.univ then
      ENNReal.ofReal
        (ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) / (harmonic L : ℝ))
    else 0)
    (by
      have hH : (0 : ℝ) < (harmonic L : ℝ) := harmonic_pos hL
      have hnonneg : ∀ I : Finset (Fin L),
          0 ≤ if I ≠ Finset.univ then
            ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) /
              (harmonic L : ℝ)
          else 0 := by
        intro I
        split_ifs with hI
        · have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hI⟩
          have hlt : I.card < L := by simpa [Fintype.card_fin] using Finset.card_lt_card hsub
          exact div_nonneg (ProbabilityTheory.beta_pos (by exact_mod_cast Nat.sub_pos_of_lt hlt)
            (by positivity)).le hH.le
        · exact le_rfl
      have heq_enn : (fun I : Finset (Fin L) ↦
          if I ≠ Finset.univ then
            ENNReal.ofReal
              (ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) /
                (harmonic L : ℝ))
          else 0) =
          fun I ↦ ENNReal.ofReal
            (if I ≠ Finset.univ then
              ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) /
                (harmonic L : ℝ)
            else 0) := by
        ext I
        split_ifs <;> simp
      rw [heq_enn, ← ENNReal.ofReal_sum_of_nonneg (fun I _ ↦ hnonneg I)]
      have hsum_real : (∑ I : Finset (Fin L),
          if I ≠ Finset.univ then
            ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) /
              (harmonic L : ℝ)
          else 0) = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hcongr : ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
            (if I ≠ Finset.univ then
              ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) /
                (harmonic L : ℝ)
            else 0) =
            (∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
              ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ)) /
              (harmonic L : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun I hI ↦ ?_
          rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_erase.mp hI).1).elim]
        rw [hcongr, sum_beta_proper_subsets L, div_self hH.ne']
      rw [hsum_real, ENNReal.ofReal_one])

@[simp]
theorem timeFreeMaskPMF_apply {L : ℕ} (hL : 0 < L) (I : Finset (Fin L)) :
    (timeFreeMaskPMF hL I).toReal =
      if I ≠ Finset.univ then
        ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) / (harmonic L : ℝ)
      else 0 := by
  rw [timeFreeMaskPMF, PMF.ofFintype_apply]
  split_ifs with hI
  · have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hI⟩
    have hlt : I.card < L := by simpa [Fintype.card_fin] using Finset.card_lt_card hsub
    exact ENNReal.toReal_ofReal (div_nonneg
      (ProbabilityTheory.beta_pos (by exact_mod_cast Nat.sub_pos_of_lt hlt)
        (by positivity)).le (harmonic_pos hL).le)
  · simp

/-- **Time-Free Likelihood via I-MDCE**:
For any positive-length sequence `x₀ : Fin L → A` with `(p₀ x₀).toReal > 0`,
`-log p₀(x₀) = H_L * 𝔼_{p(I)}[∑_{i ∉ I} log (1 / p₀(x₀^i | x₀^I))]`,
where `p(I) = timeFreeMaskPMF hL I`. -/
theorem nll_timeFree {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ} (hL : 0 < L)
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (hx₀ : 0 < (p₀ x₀).toReal) :
    - Real.log (p₀ x₀).toReal =
      (harmonic L : ℝ) * ∑ I : Finset (Fin L),
        (timeFreeMaskPMF hL I).toReal *
          ∑ i ∈ Finset.univ \ I, Real.log (1 / condTokenProb p₀ (maskOnSet x₀ I) i (x₀ i)) := by
  have hnll := nll_decomposition_iMDCE_full p₀ x₀ hx₀
  have hint_eq : (∫ lam in (0 : ℝ)..1,
      if h : 0 ≤ lam ∧ lam ≤ 1 then (1 / lam) * pointwiseMDCE p₀ lam h.1 h.2 x₀ else 0) =
      ∫ lam in (0 : ℝ)..1,
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
          (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) *
            pointwiseDCE x₀ (maskOnSet x₀ I) (optimalCondPredictor p₀) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ (z : ℝ) ∂volume, z ≠ 0 := mem_ae_iff.mpr (by simp)
    have hne1 : ∀ᵐ (z : ℝ) ∂volume, z ≠ 1 := mem_ae_iff.mpr (by simp)
    filter_upwards [hne0, hne1] with lam hlam0 hlam1 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have h0' : 0 < lam := lt_of_le_of_ne hmem.1.le hlam0.symm
    have h1' : lam < 1 := lt_of_le_of_ne hmem.2 hlam1
    have h01 : 0 ≤ lam ∧ lam ≤ 1 := ⟨h0'.le, h1'.le⟩
    split_ifs
    exact pointwiseMDCE_div_eq_poly p₀ x₀ lam h0' h1'
  have hint_swap : (∫ lam in (0 : ℝ)..1,
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
        (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) *
          pointwiseDCE x₀ (maskOnSet x₀ I) (optimalCondPredictor p₀)) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
        ProbabilityTheory.beta ((L - I.card : ℕ) : ℝ) ((I.card + 1 : ℕ) : ℝ) *
          pointwiseDCE x₀ (maskOnSet x₀ I) (optimalCondPredictor p₀) := by
    have hint_term : ∀ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
        IntervalIntegrable (fun lam : ℝ ↦
          (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) *
            pointwiseDCE x₀ (maskOnSet x₀ I) (optimalCondPredictor p₀)) volume 0 1 := by
      intro I _
      exact (((continuous_pow _).mul
        ((continuous_const.sub continuous_id).pow _)).mul continuous_const).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_finsetSum hint_term]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [intervalIntegral.integral_mul_const]
    have hne : I ≠ Finset.univ := (Finset.mem_erase.mp hI).1
    have hlt : I.card < L := by
      have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
      simpa [Fintype.card_fin] using Finset.card_lt_card hsub
    have hexp : L - I.card - 1 + 1 = L - I.card := Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)
    rw [integral_lam_pow_mul_one_sub_pow, hexp]
  rw [hnll, hint_eq, hint_swap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
  have hfull_zero : (timeFreeMaskPMF hL Finset.univ).toReal *
      ∑ i ∈ Finset.univ \ Finset.univ,
        Real.log (1 / condTokenProb p₀ (maskOnSet x₀ Finset.univ) i (x₀ i)) = 0 := by
    simp
  rw [hfull_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hne : I ≠ Finset.univ := (Finset.mem_erase.mp hI).1
  rw [timeFreeMaskPMF_apply, ite_eq_left_iff.mpr (fun h ↦ (h hne).elim),
    pointwiseDCE_def, maskedSet_maskOnSet]
  have hH_ne : (harmonic L : ℝ) ≠ 0 := (harmonic_pos hL).ne'
  simp_rw [optimalCondPredictor_def]
  field_simp

end TimeFreeLikelihood

end Papers.arxiv_2510_24088
