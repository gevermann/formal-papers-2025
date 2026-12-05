module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17877.SupportBound

/-!
# Discrete Numerical Unified Boundary and Crossover Witnesses

This module formalizes the discrete numerical unified boundary metric from Appendix A.3
(lines 440–442) and the Section 8.1 (line 376) crossover regime benchmarks of
`arXiv:2505.17877v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17877.discreteUnifiedBoundDB`: discrete numerical unified performance
  boundary $\max(\mathrm{infoBoundDB}, \mathrm{discreteSupportBoundDB}(P, S, \tau))$ in decibels.
- `Papers.arxiv_2505_17877.discreteUnifiedBoundDB_eq_support_of_le`,
  `Papers.arxiv_2505_17877.discreteUnifiedBoundDB_eq_info_of_le`: low-reverberation
  (support-dominated) and high-reverberation (information-dominated) crossover regimes.
- `Papers.arxiv_2505_17877.benchmarkPrimarySpectrum`,
  `Papers.arxiv_2505_17877.benchmarkSecondarySpectrum`,
  `Papers.arxiv_2505_17877.exists_nontrivial_discrete_support_and_unified_witness`,
  `Papers.arxiv_2505_17877.exists_nontrivial_dftMagnitude_support_and_unified_witness`: concrete
  4-bin FFT benchmark and 4-tap real impulse response DFT witness (`45` dB threshold, Appendix A.2)
  demonstrating both crossover regimes.

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`, Section 8.1 (line 376)
and Appendix A.2–A.3 (lines 436–442).
-/

public section

open Finset Real

namespace Papers.arxiv_2505_17877

/-! ### Discrete Numerical Unified Boundary (Appendix A.3) and Crossover Regimes -/

section DiscreteUnifiedBoundary

/-- Discrete numerical unified performance boundary in decibels, defined as the maximum of the
estimated information-theoretic decibel bound `infoBoundDB` and the thresholded $N$-bin FFT support
boundary score `discreteSupportBoundDB P S τ`. -/
@[expose] noncomputable def discreteUnifiedBoundDB {N : ℕ} (infoBoundDB : ℝ) (P S : Fin N → ℝ)
    (τ : ℝ) : ℝ :=
  max infoBoundDB (discreteSupportBoundDB P S τ)

/-- Definitional equality for `discreteUnifiedBoundDB`. -/
lemma discreteUnifiedBoundDB_def {N : ℕ} (infoBoundDB : ℝ) (P S : Fin N → ℝ) (τ : ℝ) :
    discreteUnifiedBoundDB infoBoundDB P S τ =
      max infoBoundDB (discreteSupportBoundDB P S τ) := rfl

/-- Pointwise evaluation of `discreteUnifiedBoundDB`. -/
@[simp, grind =]
lemma discreteUnifiedBoundDB_apply {N : ℕ} (infoBoundDB : ℝ) (P S : Fin N → ℝ) (τ : ℝ) :
    discreteUnifiedBoundDB infoBoundDB P S τ =
      max infoBoundDB (discreteSupportBoundDB P S τ) := rfl

/-- The discrete unified boundary is at least the information-theoretic boundary score. -/
theorem le_discreteUnifiedBoundDB_left {N : ℕ} (infoBoundDB : ℝ) (P S : Fin N → ℝ) (τ : ℝ) :
    infoBoundDB ≤ discreteUnifiedBoundDB infoBoundDB P S τ :=
  le_max_left _ _

/-- The discrete unified boundary is at least the discrete support boundary score. -/
theorem le_discreteUnifiedBoundDB_right {N : ℕ} (infoBoundDB : ℝ) (P S : Fin N → ℝ) (τ : ℝ) :
    discreteSupportBoundDB P S τ ≤ discreteUnifiedBoundDB infoBoundDB P S τ :=
  le_max_right _ _

/-- An observed decibel NMSE exceeds `discreteUnifiedBoundDB` if and only if it simultaneously
exceeds both the information-theoretic boundary and the discrete support boundary. -/
theorem discreteUnifiedBoundDB_le_iff {N : ℕ} {infoBoundDB : ℝ} {P S : Fin N → ℝ} {τ x : ℝ} :
    discreteUnifiedBoundDB infoBoundDB P S τ ≤ x ↔
      infoBoundDB ≤ x ∧ discreteSupportBoundDB P S τ ≤ x :=
  max_le_iff

/-- **Low-reverberation (support-dominated) regime.**
When the information-theoretic bound does not exceed the discrete support bound, the unified
boundary coincides with `discreteSupportBoundDB P S τ`. -/
theorem discreteUnifiedBoundDB_eq_support_of_le {N : ℕ} {infoBoundDB : ℝ} {P S : Fin N → ℝ}
    {τ : ℝ} (h : infoBoundDB ≤ discreteSupportBoundDB P S τ) :
    discreteUnifiedBoundDB infoBoundDB P S τ = discreteSupportBoundDB P S τ :=
  max_eq_right h

/-- **High-reverberation (information-dominated) regime.**
When the discrete support bound does not exceed the information-theoretic bound, the unified
boundary coincides with `infoBoundDB`. -/
theorem discreteUnifiedBoundDB_eq_info_of_le {N : ℕ} {infoBoundDB : ℝ} {P S : Fin N → ℝ}
    {τ : ℝ} (h : discreteSupportBoundDB P S τ ≤ infoBoundDB) :
    discreteUnifiedBoundDB infoBoundDB P S τ = infoBoundDB :=
  max_eq_left h

/-- Concrete 4-bin primary FFT magnitude spectrum $P = (2, 2, 0, 0)$ on `Fin 4`. -/
@[expose] def benchmarkPrimarySpectrum (k : Fin 4) : ℝ :=
  if k.1 < 2 then 2 else 0

/-- Concrete 4-bin secondary FFT magnitude spectrum $S = (2, 0, 2, 0)$ on `Fin 4`. -/
@[expose] def benchmarkSecondarySpectrum (k : Fin 4) : ℝ :=
  if k.1 = 0 ∨ k.1 = 2 then 2 else 0

/-- **Concrete 4-Bin FFT Benchmark for Discrete Support and Unified Crossover Regimes.**
On `Fin 4` with threshold $\tau = 1$, $P = (2, 2, 0, 0)$ and $S = (2, 0, 2, 0)$ satisfy:
- $|\mathrm{supp}_1(P)| = 2$ and $|\mathrm{supp}_1(P) \setminus \mathrm{supp}_1(S)| = 1$,
- $\mathrm{discreteSupportRatio}(P, S, 1) = 1/2 \in (0, 1)$,
- $\mathrm{discreteSupportBoundDB}(P, S, 1) = 10 \log_{10}(1/2) < 0$,
- In the low-$t_{60}$ regime $\mathrm{infoBoundDB}_{\mathrm{low}} = 10 \log_{10}(1/4)$, the
  support bound strictly dominates the unified boundary,
- In the high-$t_{60}$ regime $\mathrm{infoBoundDB}_{\mathrm{high}} = 10 \log_{10}(3/4)$, the
  information bound strictly dominates the unified boundary. -/
theorem exists_nontrivial_discrete_support_and_unified_witness :
    ∃ (P S : Fin 4 → ℝ) (τ infoLowDB infoHighDB : ℝ),
      discreteSupportRatio P S τ = 1 / 2 ∧
        0 < discreteSupportRatio P S τ ∧
        discreteSupportRatio P S τ < 1 ∧
        discreteSupportBoundDB P S τ < 0 ∧
        infoLowDB < discreteSupportBoundDB P S τ ∧
        discreteUnifiedBoundDB infoLowDB P S τ = discreteSupportBoundDB P S τ ∧
        discreteSupportBoundDB P S τ < infoHighDB ∧
        discreteUnifiedBoundDB infoHighDB P S τ = infoHighDB := by
  let P := benchmarkPrimarySpectrum
  let S := benchmarkSecondarySpectrum
  let τ : ℝ := 1
  let infoLowDB : ℝ := toDecibels (1 / 4)
  let infoHighDB : ℝ := toDecibels (3 / 4)
  have hP_supp : discreteFreqSupport P τ = {(0 : Fin 4), (1 : Fin 4)} := by
    ext k; fin_cases k <;> simp [P, benchmarkPrimarySpectrum, τ]
  have hU_supp : discreteUncancelableSupport P S τ = {(1 : Fin 4)} := by
    ext k; fin_cases k <;> simp [P, S, benchmarkPrimarySpectrum, benchmarkSecondarySpectrum, τ]
  have hP_card : (discreteFreqSupport P τ).card = 2 := by
    rw [hP_supp]; decide
  have hU_card : (discreteUncancelableSupport P S τ).card = 1 := by
    rw [hU_supp, Finset.card_singleton]
  have hrat : discreteSupportRatio P S τ = 1 / 2 := by
    rw [discreteSupportRatio_apply, hU_card, hP_card]; norm_num
  have hDB_eq : discreteSupportBoundDB P S τ = toDecibels (1 / 2) := by
    rw [discreteSupportBoundDB_apply, hrat, ← toDecibels_apply]
  have hDB_neg : discreteSupportBoundDB P S τ < 0 := by
    rw [hDB_eq, toDecibels_apply]
    have hlog : Real.logb 10 (1 / 2 : ℝ) < Real.logb 10 1 :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_one] at hlog; linarith
  have hlow_lt : infoLowDB < discreteSupportBoundDB P S τ := by
    rw [hDB_eq]; dsimp only [infoLowDB]; rw [toDecibels_apply, toDecibels_apply]
    have hlog := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
      (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
    linarith
  have hhigh_gt : discreteSupportBoundDB P S τ < infoHighDB := by
    rw [hDB_eq]; dsimp only [infoHighDB]; rw [toDecibels_apply, toDecibels_apply]
    have hlog := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
    linarith
  exact ⟨P, S, τ, infoLowDB, infoHighDB, hrat, by rw [hrat]; norm_num, by rw [hrat]; norm_num,
    hDB_neg, hlow_lt, discreteUnifiedBoundDB_eq_support_of_le hlow_lt.le,
    hhigh_gt, discreteUnifiedBoundDB_eq_info_of_le hhigh_gt.le⟩

/-- **Concrete 4-Tap Impulse Response DFT Witness for Appendix A.2 (`45` dB) and Unified
Crossover Regimes.**
For real 4-tap impulse responses $p = (1000, 0, 0, 0)$ and $s = (501, 0, 499, 0)$ on `Fin 4`:
- Every DFT bin satisfies $|P[k]| = 1000 > 0$ ($20 \log_{10}|P[k]| = 60 > 45$ dB),
- $|S[0]| = |S[2]| = 1000$ ($20 \log_{10}|S[k]| = 60 > 45$ dB) while $|S[1]| = |S[3]| = 2 > 0$
  ($20 \log_{10}|S[k]| < 20 \le 45$ dB),
- At Appendix A.2's threshold $\tau = 45$ dB,
  $\mathrm{discreteSupportRatio}(\mathrm{dftMagnitudeDB}\,p, \mathrm{dftMagnitudeDB}\,s, 45) =
  1 / 2 \in (0, 1)$ and
  $\mathrm{discreteSupportBoundDB}(\mathrm{dftMagnitudeDB}\,p, \mathrm{dftMagnitudeDB}\,s, 45) =
  10 \log_{10}(1 / 2) < 0$,
- In the low-$t_{60}$ regime $\mathrm{infoBoundDB}_{\mathrm{low}} = 10 \log_{10}(1 / 4)$, the
  support bound strictly dominates the unified boundary,
- In the high-$t_{60}$ regime $\mathrm{infoBoundDB}_{\mathrm{high}} = 10 \log_{10}(3 / 4)$, the
  information bound strictly dominates the unified boundary. -/
theorem exists_nontrivial_dftMagnitude_support_and_unified_witness :
    ∃ (p s : Fin 4 → ℝ) (infoLowDB infoHighDB : ℝ),
      (∀ k : Fin 4, 0 < dftMagnitude p k) ∧
        (∀ k : Fin 4, 0 < dftMagnitude s k) ∧
        discreteSupportRatio (dftMagnitudeDB p) (dftMagnitudeDB s) 45 = 1 / 2 ∧
        0 < discreteSupportRatio (dftMagnitudeDB p) (dftMagnitudeDB s) 45 ∧
        discreteSupportRatio (dftMagnitudeDB p) (dftMagnitudeDB s) 45 < 1 ∧
        discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 < 0 ∧
        infoLowDB < discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 ∧
        discreteUnifiedBoundDB infoLowDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 =
          discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 ∧
        discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 < infoHighDB ∧
        discreteUnifiedBoundDB infoHighDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 =
          infoHighDB := by
  let p : Fin 4 → ℝ := fun k ↦ if k.1 = 0 then (1000 : ℝ) else 0
  let s : Fin 4 → ℝ :=
    fun k ↦ if k.1 = 0 then (501 : ℝ) else if k.1 = 2 then (499 : ℝ) else 0
  let infoLowDB : ℝ := toDecibels (1 / 4)
  let infoHighDB : ℝ := toDecibels (3 / 4)
  have hp_spec : ∀ k : Fin 4, dftSpectrum p k = (1000 : ℂ) := fun k ↦ by
    rw [dftSpectrum_apply, Fin.sum_univ_four]
    simp [p]
  have hp_mag : ∀ k : Fin 4, dftMagnitude p k = 1000 := fun k ↦ by
    rw [dftMagnitude_apply, hp_spec k]
    norm_num
  have hp_pos : ∀ k : Fin 4, 0 < dftMagnitude p k := fun k ↦ by
    rw [hp_mag k]; norm_num
  have h60 : (20 : ℝ) * Real.logb 10 1000 = 60 := by
    have h1000 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h1000, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hp_db : ∀ k : Fin 4, dftMagnitudeDB p k = 60 := fun k ↦ by
    rw [dftMagnitudeDB_apply, hp_mag k, h60]
  have hs_spec : ∀ k : Fin 4,
      dftSpectrum s k =
        (501 : ℂ) + (499 : ℂ) * Complex.exp (-((k.1 : ℂ) * (Real.pi : ℂ) * Complex.I)) :=
    fun k ↦ by
      rw [dftSpectrum_apply, Fin.sum_univ_four]
      simp [s]
      congr 1
      ring
  have hexp2 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hexp3 : Complex.exp (-(3 * (Real.pi : ℂ) * Complex.I)) = -1 := by
    have hsplit : -(3 * (Real.pi : ℂ) * Complex.I) =
        -(2 * (Real.pi : ℂ) * Complex.I) + -((Real.pi : ℂ) * Complex.I) := by ring
    rw [hsplit, Complex.exp_add, hexp2, one_mul, Complex.exp_neg_pi_mul_I]
  have hs_spec0 : dftSpectrum s 0 = (1000 : ℂ) := by
    rw [hs_spec 0]; norm_num
  have hs_spec1 : dftSpectrum s 1 = (2 : ℂ) := by
    rw [hs_spec 1]
    simp only [Fin.val_one, Nat.cast_one, one_mul, Complex.exp_neg_pi_mul_I]
    norm_num
  have hs_spec2 : dftSpectrum s 2 = (1000 : ℂ) := by
    rw [hs_spec 2]
    have harg : -(((2 : Fin 4).1 : ℂ) * (Real.pi : ℂ) * Complex.I) =
        -(2 * (Real.pi : ℂ) * Complex.I) := by norm_num
    rw [harg, hexp2]
    norm_num
  have hs_spec3 : dftSpectrum s 3 = (2 : ℂ) := by
    rw [hs_spec 3]
    have harg : -(((3 : Fin 4).1 : ℂ) * (Real.pi : ℂ) * Complex.I) =
        -(3 * (Real.pi : ℂ) * Complex.I) := by norm_num
    rw [harg, hexp3]
    norm_num
  have hs_mag0 : dftMagnitude s 0 = 1000 := by rw [dftMagnitude_apply, hs_spec0]; norm_num
  have hs_mag1 : dftMagnitude s 1 = 2 := by rw [dftMagnitude_apply, hs_spec1]; norm_num
  have hs_mag2 : dftMagnitude s 2 = 1000 := by rw [dftMagnitude_apply, hs_spec2]; norm_num
  have hs_mag3 : dftMagnitude s 3 = 2 := by rw [dftMagnitude_apply, hs_spec3]; norm_num
  have hs_pos : ∀ k : Fin 4, 0 < dftMagnitude s k := fun k ↦ by
    fin_cases k
    · change 0 < dftMagnitude s 0; rw [hs_mag0]; norm_num
    · change 0 < dftMagnitude s 1; rw [hs_mag1]; norm_num
    · change 0 < dftMagnitude s 2; rw [hs_mag2]; norm_num
    · change 0 < dftMagnitude s 3; rw [hs_mag3]; norm_num
  have hs_db0 : dftMagnitudeDB s 0 = 60 := by rw [dftMagnitudeDB_apply, hs_mag0, h60]
  have hs_db2 : dftMagnitudeDB s 2 = 60 := by rw [dftMagnitudeDB_apply, hs_mag2, h60]
  have hlog2_lt : Real.logb 10 2 < 1 := by
    have hlt := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
      (show (2 : ℝ) < 10 by norm_num)
    rwa [Real.logb_self_eq_one (by norm_num)] at hlt
  have hs_db1_lt : dftMagnitudeDB s 1 < 20 := by
    rw [dftMagnitudeDB_apply, hs_mag1]; linarith
  have hs_db3_lt : dftMagnitudeDB s 3 < 20 := by
    rw [dftMagnitudeDB_apply, hs_mag3]; linarith
  have hs_db1_not : ¬ (45 < dftMagnitudeDB s 1) := by linarith
  have hs_db3_not : ¬ (45 < dftMagnitudeDB s 3) := by linarith
  have hP_supp : discreteFreqSupport (dftMagnitudeDB p) 45 = Finset.univ := by
    ext k
    simp only [mem_discreteFreqSupport_iff, Finset.mem_univ, iff_true, hp_db k]
    norm_num
  have hS_supp : discreteFreqSupport (dftMagnitudeDB s) 45 = {(0 : Fin 4), (2 : Fin 4)} := by
    ext k
    simp only [mem_discreteFreqSupport_iff]
    fin_cases k
    · change 45 < dftMagnitudeDB s 0 ↔ (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))
      rw [hs_db0]; exact ⟨fun _ ↦ by decide, fun _ ↦ by norm_num⟩
    · change 45 < dftMagnitudeDB s 1 ↔ (1 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))
      exact ⟨fun h ↦ absurd h hs_db1_not, fun h ↦ absurd h (by decide)⟩
    · change 45 < dftMagnitudeDB s 2 ↔ (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))
      rw [hs_db2]; exact ⟨fun _ ↦ by decide, fun _ ↦ by norm_num⟩
    · change 45 < dftMagnitudeDB s 3 ↔ (3 : Fin 4) ∈ ({0, 2} : Finset (Fin 4))
      exact ⟨fun h ↦ absurd h hs_db3_not, fun h ↦ absurd h (by decide)⟩
  have hU_supp :
      discreteUncancelableSupport (dftMagnitudeDB p) (dftMagnitudeDB s) 45 =
        {(1 : Fin 4), (3 : Fin 4)} := by
    rw [discreteUncancelableSupport_def, hP_supp, hS_supp]
    decide
  have hP_card : (discreteFreqSupport (dftMagnitudeDB p) 45).card = 4 := by
    rw [hP_supp, Finset.card_univ, Fintype.card_fin]
  have hU_card :
      (discreteUncancelableSupport (dftMagnitudeDB p) (dftMagnitudeDB s) 45).card = 2 := by
    rw [hU_supp]; decide
  have hrat : discreteSupportRatio (dftMagnitudeDB p) (dftMagnitudeDB s) 45 = 1 / 2 := by
    rw [discreteSupportRatio_apply, hU_card, hP_card]; norm_num
  have hDB_eq :
      discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 = toDecibels (1 / 2) := by
    rw [discreteSupportBoundDB_apply, hrat, ← toDecibels_apply]
  have hDB_neg : discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 < 0 := by
    rw [hDB_eq, toDecibels_apply]
    have hlog : Real.logb 10 (1 / 2 : ℝ) < Real.logb 10 1 :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_one] at hlog; linarith
  have hlow_lt :
      infoLowDB < discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 := by
    rw [hDB_eq]; dsimp only [infoLowDB]; rw [toDecibels_apply, toDecibels_apply]
    have hlog := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
      (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
    linarith
  have hhigh_gt :
      discreteSupportBoundDB (dftMagnitudeDB p) (dftMagnitudeDB s) 45 < infoHighDB := by
    rw [hDB_eq]; dsimp only [infoHighDB]; rw [toDecibels_apply, toDecibels_apply]
    have hlog := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
    linarith
  exact ⟨p, s, infoLowDB, infoHighDB, hp_pos, hs_pos, hrat, by rw [hrat]; norm_num,
    by rw [hrat]; norm_num, hDB_neg, hlow_lt, discreteUnifiedBoundDB_eq_support_of_le hlow_lt.le,
    hhigh_gt, discreteUnifiedBoundDB_eq_info_of_le hhigh_gt.le⟩

end DiscreteUnifiedBoundary

end Papers.arxiv_2505_17877
