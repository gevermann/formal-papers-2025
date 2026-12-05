module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalWaveletDuality

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Fractional Wavelet Synthesis Continuity and Kernel-Transpose CLMs

This module formalizes Repaired Theorem 4.2 of Section 4.1 (*Continuity theorems for the FRWT of
distributions*) of Snježana Maksimović, *Asymptotic results for the distributional
fractional Stockwell and fractional wavelet transforms* (`arXiv:2509.17909v1`) under standard Lean
axioms, together with the repairs documented in `README.md#formalization-notes`. Dual
continuity, kernel pairings, and distributional inversion (Theorems 4.3–4.4) live in
`Papers.arxiv_2509_17909.FractionalWaveletDistInversion`.

## Main declarations

* **Repaired Theorem 4.2**: `waveletFullSynthSchwartzCLM` and `rpowMulYPlusCLM`,
  together with the `Real.sin α ≠ 0`-guarded FRWT operators `frwtFullSynthSchwartzCLM`,
  `frwtHalfSynthRepairedCLM`, `frwtSynthSchwartzCLM`, `frwtFullKernelTransposeCLM`,
  `frwtKernelTransposeCLM`, and the Lizorkin-valued CLMs `frwtFullSynthLizorkinCLM`,
  `frwtHalfSynthRepairedLizorkinCLM`, `frwtSynthLizorkinCLM`,
  `frwtFullKernelTransposeLizorkinCLM`, `frwtKernelTransposeLizorkinCLM`, along with
  `iteratedDeriv_waveletFullSynthSchwartzCLM` and `waveletFullSynthIntegrand_bound`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 4.1 (Theorem 4.2 `\label{wte2}`, lines 362–381).

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2509_17909/Errata.lean`, and
`Papers/arxiv_2509_17909/ErrataWavelet.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform LineDeriv NNReal RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Repaired Theorem 4.2: Wavelet synthesis & kernel-transpose CLMs -/

private theorem chirpCLM_chirpCLM_neg (c : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    chirpCLM (-c) (chirpCLM c φ) = φ := by
  ext t
  simp only [chirpCLM_apply, ← mul_assoc]
  rw [mul_comm (chirpFun (-c) t) (chirpFun c t), chirpFun_mul_chirpFun_neg, one_mul]

private theorem chirpCLM_neg_chirpCLM (c : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    chirpCLM c (chirpCLM (-c) φ) = φ := by
  simpa using chirpCLM_chirpCLM_neg (-c) φ

private def waveletSynthIntegrand (g : 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule) (n : ℕ) (t : ℝ)
    (p : ℝ × ℝ) : ℂ :=
  if p.2 ≠ 0 then
    (Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
      (((p.2⁻¹ : ℝ) : ℂ) ^ n) * iteratedDeriv n (g : ℝ → ℂ) ((t - p.1) / p.2)
  else 0

private theorem waveletSynthIntegrand_aestronglyMeasurable (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYSubmodule) (n : ℕ) (t : ℝ) :
    AEStronglyMeasurable (waveletSynthIntegrand g Φ n t) volume := by
  have hy_open : IsOpen ySpace := by
    rw [show ySpace = {p : ℝ × ℝ | p.2 ≠ 0} from Set.ext mem_ySpace_iff]
    exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      (Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
        (((p.2⁻¹ : ℝ) : ℂ) ^ n) * iteratedDeriv n (g : ℝ → ℂ) ((t - p.1) / p.2)) ySpace := by
    intro p hp
    have hp0 : p.2 ≠ 0 := (mem_ySpace_iff p).mp hp
    have hsqrt_ne : Real.sqrt |p.2| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hp0)).ne'
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ (Φ : 𝓢(ℝ × ℝ, ℂ)) q) p :=
      (Φ : 𝓢(ℝ × ℝ, ℂ)).continuous.continuousAt
    have hc2 : ContinuousAt
        (fun q : ℝ × ℝ ↦ (((Real.sqrt |q.2|)⁻¹ * (q.2 ^ 2)⁻¹ : ℝ) : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp
        (((continuous_abs.comp continuous_snd).sqrt.continuousAt.inv₀ hsqrt_ne).mul
          ((continuous_snd.pow 2).continuousAt.inv₀ (pow_ne_zero 2 hp0)))
    have hc3 : ContinuousAt (fun q : ℝ × ℝ ↦ (((q.2⁻¹ : ℝ) : ℂ) ^ n)) p :=
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_snd.inv₀ hp0)).pow n
    have hc4 : ContinuousAt
        (fun q : ℝ × ℝ ↦ iteratedDeriv n (g : ℝ → ℂ) ((t - q.1) / q.2)) p :=
      ((g.smooth n).continuous_iteratedDeriv' n).continuousAt.comp
        ((continuousAt_const.sub continuousAt_fst).div continuousAt_snd hp0)
    exact (((hc1.mul hc2).mul hc3).mul hc4).continuousWithinAt
  have hind : waveletSynthIntegrand g Φ n t = ySpace.indicator (fun p : ℝ × ℝ ↦
      (Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
        (((p.2⁻¹ : ℝ) : ℂ) ^ n) * iteratedDeriv n (g : ℝ → ℂ) ((t - p.1) / p.2)) := by
    ext p
    by_cases hp : p.2 ≠ 0
    · simp [waveletSynthIntegrand, hp, mem_ySpace_iff]
    · simp [waveletSynthIntegrand, hp, mem_ySpace_iff]
  rw [hind, aestronglyMeasurable_indicator_iff hy_open.measurableSet]
  exact hcont.aestronglyMeasurable hy_open.measurableSet

private theorem waveletSynthIntegrand_bound (g : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (Φ : schwartzYSubmodule) (t : ℝ) (p : ℝ × ℝ),
        |t| ^ k * ‖waveletSynthIntegrand g Φ n t p‖ ≤
          C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) *
            ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
  let I : Finset (ℕ × ℕ) :=
    {(k, n + 3), (k + 2, n + 3), (0, n + 3), (2, n + 3), (k, 0), (k + 4, 0)}
  let G : ℝ := SchwartzMap.seminorm ℂ 0 n g + SchwartzMap.seminorm ℂ k n g
  let C : ℝ := 2 ^ (k + 3) * G
  have hG0 : 0 ≤ G := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  refine ⟨I, C, by positivity, fun Φ t ⟨x, ξ⟩ ↦ ?_⟩
  let S : ℝ := I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))
  have hS0 : 0 ≤ S := apply_nonneg _ _
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp only [waveletSynthIntegrand, ne_eq, not_true_eq_false, ↓reduceIte, norm_zero, mul_zero]
    positivity
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  have hwt_pos : 0 < (1 + x ^ 2) * (1 + ξ ^ 2) := by positivity
  have ht_le : |t| ^ k ≤ (2 ^ k : ℝ) * (|x| ^ k + |ξ| ^ k * |(t - x) / ξ| ^ k) := by
    have heq : t = x + ξ * ((t - x) / ξ) := by field_simp [hξ0]; ring
    have htri : |t| ≤ |x| + |ξ| * |(t - x) / ξ| := by
      calc |t| = |x + ξ * ((t - x) / ξ)| := congrArg abs heq
        _ ≤ |x| + |ξ * ((t - x) / ξ)| := abs_add_le _ _
        _ = |x| + |ξ| * |(t - x) / ξ| := by rw [abs_mul]
    have hpow : (|x| + |ξ| * |(t - x) / ξ|) ^ k ≤
        (2 ^ k : ℝ) * (|x| ^ k + (|ξ| * |(t - x) / ξ|) ^ k) := by
      rcases le_total |x| (|ξ| * |(t - x) / ξ|) with h | h
      · calc (|x| + |ξ| * |(t - x) / ξ|) ^ k
            ≤ (2 * (|ξ| * |(t - x) / ξ|)) ^ k := by gcongr; linarith
          _ = 2 ^ k * (|ξ| * |(t - x) / ξ|) ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (|x| ^ k + (|ξ| * |(t - x) / ξ|) ^ k) := by
              gcongr; linarith [pow_nonneg (abs_nonneg x) k]
      · calc (|x| + |ξ| * |(t - x) / ξ|) ^ k ≤ (2 * |x|) ^ k := by gcongr; linarith
          _ = 2 ^ k * |x| ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (|x| ^ k + (|ξ| * |(t - x) / ξ|) ^ k) := by
              have h0 : 0 ≤ (|ξ| * |(t - x) / ξ|) ^ k :=
                pow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) k
              gcongr
              linarith
    calc |t| ^ k ≤ (|x| + |ξ| * |(t - x) / ξ|) ^ k := pow_le_pow_left₀ (abs_nonneg t) htri k
      _ ≤ 2 ^ k * (|x| ^ k + (|ξ| * |(t - x) / ξ|) ^ k) := hpow
      _ = 2 ^ k * (|x| ^ k + |ξ| ^ k * |(t - x) / ξ| ^ k) := by rw [mul_pow]
  have hnorm_w : ‖waveletSynthIntegrand g Φ n t (x, ξ)‖ =
      ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n) *
        ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖ := by
    simp only [waveletSynthIntegrand, hξ0, ne_eq, not_false_eq_true, ↓reduceIte, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg ξ)]
    have hsq : (ξ ^ 2)⁻¹ = |ξ|⁻¹ ^ 2 := by rw [← sq_abs ξ, inv_pow]
    rw [hsq]
    ring
  have hg0 : ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖ ≤ G := by
    have h0 : ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖ ≤ SchwartzMap.seminorm ℂ 0 n g := by
      simpa using g.le_seminorm' ℂ 0 n ((t - x) / ξ)
    linarith [apply_nonneg (SchwartzMap.seminorm ℂ k n) g]
  have hgk : |(t - x) / ξ| ^ k * ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖ ≤ G := by
    have hk : |(t - x) / ξ| ^ k * ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖ ≤
        SchwartzMap.seminorm ℂ k n g := g.le_seminorm' ℂ k n ((t - x) / ξ)
    linarith [apply_nonneg (SchwartzMap.seminorm ℂ 0 n) g]
  have hsplit : |t| ^ k * ‖waveletSynthIntegrand g Φ n t (x, ξ)‖ ≤
      2 ^ k * G * (|x| ^ k + |ξ| ^ k) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
        ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n) := by
    rw [hnorm_w]
    calc |t| ^ k * (‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
            ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n) *
            ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖)
        ≤ (2 ^ k * (|x| ^ k + |ξ| ^ k * |(t - x) / ξ| ^ k)) *
            (‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n) *
              ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖) := by gcongr
      _ = 2 ^ k * (|x| ^ k * ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖ +
            |ξ| ^ k * (|(t - x) / ξ| ^ k * ‖iteratedDeriv n (g : ℝ → ℂ) ((t - x) / ξ)‖)) *
            ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n) := by ring
      _ ≤ 2 ^ k * (|x| ^ k * G + |ξ| ^ k * G) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
            ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n) := by gcongr
      _ = _ := by ring
  have hsem_le : ∀ p₀ ∈ I,
      SchwartzMap.seminorm ℂ p₀.1 p₀.2 (Φ : 𝓢(ℝ × ℝ, ℂ)) ≤ S := fun p₀ hp₀ ↦ by
    rw [← SchwartzMap.schwartzSeminormFamily_apply ℂ (ℝ × ℝ) ℂ]
    exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) hp₀)
      (Φ : 𝓢(ℝ × ℝ, ℂ))
  have hwt_core : (1 + x ^ 2) * (1 + ξ ^ 2) *
      ((|x| ^ k + |ξ| ^ k) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
        ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n)) ≤ 8 * S := by
    by_cases hξ1 : |ξ| ≤ 1
    · have hsqrt_le : |ξ| ≤ Real.sqrt |ξ| := by
        have hsq : |ξ| ^ 2 ≤ |ξ| := by
          calc |ξ| ^ 2 = |ξ| * |ξ| := sq _
            _ ≤ 1 * |ξ| := by gcongr
            _ = |ξ| := one_mul _
        calc |ξ| = Real.sqrt (|ξ| ^ 2) := (Real.sqrt_sq (abs_nonneg ξ)).symm
          _ ≤ Real.sqrt |ξ| := Real.sqrt_le_sqrt hsq
      have hinv_le : (Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n ≤ |ξ|⁻¹ ^ (n + 3) := by
        have hs_inv : (Real.sqrt |ξ|)⁻¹ ≤ |ξ|⁻¹ := inv_anti₀ hξ_pos hsqrt_le
        have heq : |ξ|⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n = |ξ|⁻¹ ^ (n + 3) := by
          rw [pow_add, pow_succ _ 2]; ring
        calc (Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n
            ≤ |ξ|⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n := by gcongr
          _ = |ξ|⁻¹ ^ (n + 3) := heq
      have hxik : |ξ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg ξ) hξ1
      have hxi2 : 1 + ξ ^ 2 ≤ 2 := by
        have hsq : ξ ^ 2 ≤ 1 := by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
        linarith
      have hmvt (j : ℕ) (hj : (j, n + 3) ∈ I) :
          |x| ^ j * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3) ≤ S := by
        have hv := vertical_mvt_bound Φ.2 j 0 (n + 3) x ξ
        rw [zero_add, norm_iteratedFDeriv_zero] at hv
        have hsem := hsem_le (j, n + 3) hj
        calc |x| ^ j * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3)
            ≤ (SchwartzMap.seminorm ℂ j (n + 3) (Φ : 𝓢(ℝ × ℝ, ℂ)) * |ξ| ^ (n + 3)) *
                |ξ|⁻¹ ^ (n + 3) := by gcongr
          _ = SchwartzMap.seminorm ℂ j (n + 3) (Φ : 𝓢(ℝ × ℝ, ℂ)) *
                ((|ξ| * |ξ|⁻¹) ^ (n + 3)) := by rw [mul_pow]; ring
          _ = SchwartzMap.seminorm ℂ j (n + 3) (Φ : 𝓢(ℝ × ℝ, ℂ)) := by
              rw [mul_inv_cancel₀ hξ_pos.ne', one_pow, mul_one]
          _ ≤ S := hsem
      have hk0 := hmvt k (by simp [I])
      have hk2 := hmvt (k + 2) (by simp [I])
      have h00 := hmvt 0 (by simp [I])
      have h02 := hmvt 2 (by simp [I])
      simp only [pow_zero, one_mul] at h00
      have hx_alg : (1 + x ^ 2) * (|x| ^ k + |ξ| ^ k) ≤
          (|x| ^ k + |x| ^ (k + 2)) + (1 + |x| ^ 2) := by
        have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        have hpow_k2 : |x| ^ (k + 2) = |x| ^ 2 * |x| ^ k := by rw [pow_add]; ring
        have h1 : (1 + |x| ^ 2) * |ξ| ^ k ≤ (1 + |x| ^ 2) * 1 := by gcongr
        nlinarith [pow_nonneg (abs_nonneg x) k]
      calc (1 + x ^ 2) * (1 + ξ ^ 2) *
            ((|x| ^ k + |ξ| ^ k) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
              ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n))
          ≤ (1 + x ^ 2) * 2 *
              ((|x| ^ k + |ξ| ^ k) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3)) := by gcongr
        _ = 2 * (((1 + x ^ 2) * (|x| ^ k + |ξ| ^ k)) *
              ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3)) := by ring
        _ ≤ 2 * (((|x| ^ k + |x| ^ (k + 2)) + (1 + |x| ^ 2)) *
              ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3)) := by gcongr
        _ = 2 * ((|x| ^ k * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3)) +
              (|x| ^ (k + 2) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3)) +
              (‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3)) +
              (|x| ^ 2 * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * |ξ|⁻¹ ^ (n + 3))) := by ring
        _ ≤ 2 * (S + S + S + S) := by gcongr
        _ = 8 * S := by ring
    · have hgt : 1 < |ξ| := lt_of_not_ge hξ1
      have hsqrt1 : 1 ≤ Real.sqrt |ξ| := Real.one_le_sqrt.mpr hgt.le
      have hinv1 : (Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n ≤ 1 := by
        have h1 : (Real.sqrt |ξ|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt1
        have h2 : |ξ|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
        have h3 : |ξ|⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
        have h4 : |ξ|⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) h2
        calc (Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by norm_num
      have hx_n : |x| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have hxi_n : |ξ| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
      have hsum_k : |x| ^ k + |ξ| ^ k ≤ 2 * ‖((x, ξ) : ℝ × ℝ)‖ ^ k := by
        have h1 : |x| ^ k ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ k := pow_le_pow_left₀ (abs_nonneg x) hx_n k
        have h2 : |ξ| ^ k ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ k := pow_le_pow_left₀ (abs_nonneg ξ) hxi_n k
        linarith
      have hwt_n : (1 + x ^ 2) * (1 + ξ ^ 2) ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4) := by
        have hx2 : x ^ 2 ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_n 2
        have hxi2 : ξ ^ 2 ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ 2 := by
          rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg ξ) hxi_n 2
        have hsq : (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4) := by
          have hu : 0 ≤ (‖((x, ξ) : ℝ × ℝ)‖ ^ 2 - 1) ^ 2 := sq_nonneg _
          have hu4 : ‖((x, ξ) : ℝ × ℝ)‖ ^ 4 = (‖((x, ξ) : ℝ × ℝ)‖ ^ 2) ^ 2 := by ring
          nlinarith
        calc (1 + x ^ 2) * (1 + ξ ^ 2)
            ≤ (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) := by gcongr
          _ = (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 2) ^ 2 := by ring
          _ ≤ 2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4) := hsq
      have hpk0 : ‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ ≤ S := by
        simpa only [norm_iteratedFDeriv_zero] using
          ((Φ : 𝓢(ℝ × ℝ, ℂ)).le_seminorm ℂ k 0 (x, ξ)).trans (hsem_le (k, 0) (by simp [I]))
      have hpk4 : ‖((x, ξ) : ℝ × ℝ)‖ ^ (k + 4) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ ≤ S := by
        simpa only [norm_iteratedFDeriv_zero] using
          ((Φ : 𝓢(ℝ × ℝ, ℂ)).le_seminorm ℂ (k + 4) 0 (x, ξ)).trans
            (hsem_le (k + 4, 0) (by simp [I]))
      calc (1 + x ^ 2) * (1 + ξ ^ 2) *
            ((|x| ^ k + |ξ| ^ k) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
              ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n))
          ≤ (2 * (1 + ‖((x, ξ) : ℝ × ℝ)‖ ^ 4)) *
              ((2 * ‖((x, ξ) : ℝ × ℝ)‖ ^ k) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * 1) := by gcongr
        _ = 4 * (‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ +
              ‖((x, ξ) : ℝ × ℝ)‖ ^ (k + 4) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖) := by
            rw [pow_add]; ring
        _ ≤ 4 * (S + S) := by gcongr
        _ = 8 * S := by ring
  have hmul_bd : (1 + x ^ 2) * (1 + ξ ^ 2) *
      (|t| ^ k * ‖waveletSynthIntegrand g Φ n t (x, ξ)‖) ≤ C * S := by
    calc (1 + x ^ 2) * (1 + ξ ^ 2) * (|t| ^ k * ‖waveletSynthIntegrand g Φ n t (x, ξ)‖)
        ≤ (1 + x ^ 2) * (1 + ξ ^ 2) * (2 ^ k * G * (|x| ^ k + |ξ| ^ k) *
            ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ * ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n)) := by
            gcongr
      _ = 2 ^ k * G * ((1 + x ^ 2) * (1 + ξ ^ 2) *
            ((|x| ^ k + |ξ| ^ k) * ‖(Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)‖ *
              ((Real.sqrt |ξ|)⁻¹ * |ξ|⁻¹ ^ 2 * |ξ|⁻¹ ^ n))) := by ring
      _ ≤ 2 ^ k * G * (8 * S) := by gcongr
      _ = C * S := by dsimp [C]; ring
  calc |t| ^ k * ‖waveletSynthIntegrand g Φ n t (x, ξ)‖
      ≤ (C * S) / ((1 + x ^ 2) * (1 + ξ ^ 2)) := (le_div_iff₀' hwt_pos).mpr hmul_bd
    _ = C * S * ((1 + x ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹) := by rw [div_eq_mul_inv, mul_inv]

private theorem integrable_inv_one_add_sq_prod :
    Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) volume := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  exact integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq

private theorem waveletSynthIntegrand_integrable (g : 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule)
    (n : ℕ) (t : ℝ) :
    Integrable (waveletSynthIntegrand g Φ n t) volume := by
  obtain ⟨I, C, _, hC⟩ := waveletSynthIntegrand_bound g 0 n
  refine (integrable_inv_one_add_sq_prod.const_mul
    (C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))))).mono'
    (waveletSynthIntegrand_aestronglyMeasurable g Φ n t) (.of_forall fun p ↦ ?_)
  have h := hC Φ t p
  simp only [pow_zero, one_mul] at h
  exact h

private theorem hasDerivAt_waveletSynthIntegral (g : 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n u p)
      (∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ (n + 1) t p) t := by
  obtain ⟨I, C, hC0, hC⟩ := waveletSynthIntegrand_bound g 0 (n + 1)
  let B : ℝ := C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ)))
  have hpair := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (bound := fun p : ℝ × ℝ ↦ B * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹))
    (F := fun u p ↦ waveletSynthIntegrand g Φ n u p)
    (F' := fun u p ↦ waveletSynthIntegrand g Φ (n + 1) u p)
    (x₀ := t) (s := Set.univ) Filter.univ_mem
    (.of_forall fun u ↦ waveletSynthIntegrand_aestronglyMeasurable g Φ n u)
    (waveletSynthIntegrand_integrable g Φ n t)
    (waveletSynthIntegrand_aestronglyMeasurable g Φ (n + 1) t)
    (.of_forall fun p u _ ↦ by
      have h := hC Φ u p
      simp only [pow_zero, one_mul] at h
      exact h)
    (integrable_inv_one_add_sq_prod.const_mul B)
    (.of_forall fun p u _ ↦ by
      by_cases hp : p.2 ≠ 0
      · simp only [waveletSynthIntegrand, hp, ne_eq, not_false_eq_true, ↓reduceIte]
        have harg : HasDerivAt (fun y : ℝ ↦ (y - p.1) / p.2) p.2⁻¹ u := by
          simpa using ((hasDerivAt_id u).sub_const p.1).div_const p.2
        have hg_deriv : HasDerivAt (iteratedDeriv n (g : ℝ → ℂ))
            (iteratedDeriv (n + 1) (g : ℝ → ℂ) ((u - p.1) / p.2)) ((u - p.1) / p.2) := by
          rw [iteratedDeriv_succ]
          exact ((g.smooth (n + 1)).differentiable_iteratedDeriv' n _).hasDerivAt
        have hcomp : HasDerivAt
            (fun y : ℝ ↦ iteratedDeriv n (g : ℝ → ℂ) ((y - p.1) / p.2))
            (((p.2⁻¹ : ℝ) : ℂ) * iteratedDeriv (n + 1) (g : ℝ → ℂ) ((u - p.1) / p.2)) u := by
          simpa [Complex.real_smul, Function.comp_def] using hg_deriv.scomp u harg
        refine (hcomp.const_mul _).congr_deriv ?_
        rw [pow_succ]
        ring
      · simp only [waveletSynthIntegrand, hp, ↓reduceIte]
        exact hasDerivAt_const u (0 : ℂ))
  exact hpair.2

private theorem contDiff_of_forall_hasDerivAt {F : ℕ → ℝ → ℂ}
    (hF : ∀ m t, HasDerivAt (F m) (F (m + 1) t) t) (n m : ℕ) :
    ContDiff ℝ n (F m) := by
  induction n generalizing m with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦ (hF m t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hF m t).differentiableAt, by simp, ?_⟩
    have hdrv : deriv (F m) = F (m + 1) := funext fun t ↦ (hF m t).deriv
    rw [hdrv]
    exact ih (m + 1)

private theorem iteratedDeriv_of_forall_hasDerivAt {F : ℕ → ℝ → ℂ}
    (hF : ∀ m t, HasDerivAt (F m) (F (m + 1) t) t) (n : ℕ) :
    iteratedDeriv n (F 0) = F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t ↦ (hF n t).deriv

private def waveletFullSynthFun (g : 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule) (t : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 t p

private def waveletFullSynthToSchwartz (g : 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule) : 𝓢(ℝ, ℂ) where
  toFun := waveletFullSynthFun g Φ
  smooth' := by
    have hF : ∀ m t, HasDerivAt (fun u : ℝ ↦ ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ m u p)
        (∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ (m + 1) t p) t :=
      fun m t ↦ hasDerivAt_waveletSynthIntegral g Φ m t
    have hcd : ContDiff ℝ ∞ (fun t ↦ ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 t p) :=
      contDiff_infty.mpr fun n ↦ contDiff_of_forall_hasDerivAt hF n 0
    exact contDiff_const.mul hcd
  decay' k n := by
    obtain ⟨I, C, hC0, hC⟩ := waveletSynthIntegrand_bound g k n
    let I₂ : ℝ := ∫ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹
    have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
    let S : ℝ := I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))
    refine ⟨((2 * Real.pi)⁻¹ * C * I₂) * S, fun t ↦ ?_⟩
    have hF : ∀ m u, HasDerivAt (fun s : ℝ ↦ ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ m s p)
        (∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ (m + 1) u p) u :=
      fun m u ↦ hasDerivAt_waveletSynthIntegral g Φ m u
    have hid : iteratedDeriv n (waveletFullSynthFun g Φ) t =
        (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p := by
      change iteratedDeriv n (fun s : ℝ ↦ (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 s p) t = _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_of_forall_hasDerivAt hF n]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hid, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_bd : |t| ^ k * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖ ≤
        C * S * I₂ := by
      calc |t| ^ k * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖
          ≤ |t| ^ k * ∫ p : ℝ × ℝ, ‖waveletSynthIntegrand g Φ n t p‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ p : ℝ × ℝ, |t| ^ k * ‖waveletSynthIntegrand g Φ n t p‖ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ p : ℝ × ℝ, (C * S) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
              (integrable_inv_one_add_sq_prod.const_mul _)
              (.of_forall fun p ↦ hC Φ t p)
        _ = C * S * I₂ := integral_const_mul _ _
    calc |t| ^ k * ((2 * Real.pi)⁻¹ * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖)
        = (2 * Real.pi)⁻¹ * (|t| ^ k * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖) := by
          ring
      _ ≤ (2 * Real.pi)⁻¹ * (C * S * I₂) := by gcongr
      _ = ((2 * Real.pi)⁻¹ * C * I₂) * S := by ring

/-- Base (un-chirped) wavelet synthesis CLM `schwartzYSubmodule →L[ℂ] 𝓢(ℝ, ℂ)`. -/
def waveletFullSynthSchwartzCLM (g : 𝓢(ℝ, ℂ)) : schwartzYSubmodule →L[ℂ] 𝓢(ℝ, ℂ) :=
  let L : schwartzYSubmodule →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun := waveletFullSynthToSchwartz g
      map_add' := fun Φ₁ Φ₂ ↦ by
        ext t
        change waveletFullSynthFun g (Φ₁ + Φ₂) t =
          waveletFullSynthFun g Φ₁ t + waveletFullSynthFun g Φ₂ t
        simp only [waveletFullSynthFun, ← mul_add]
        congr 1
        have hadd : (fun p : ℝ × ℝ ↦ waveletSynthIntegrand g (Φ₁ + Φ₂) 0 t p) =
            fun p : ℝ × ℝ ↦
              waveletSynthIntegrand g Φ₁ 0 t p + waveletSynthIntegrand g Φ₂ 0 t p := by
          ext p
          by_cases hp : p.2 ≠ 0 <;>
            simp [waveletSynthIntegrand, hp, add_mul]
        rw [hadd, integral_add (waveletSynthIntegrand_integrable g Φ₁ 0 t)
          (waveletSynthIntegrand_integrable g Φ₂ 0 t)]
      map_smul' := fun c Φ ↦ by
        ext t
        change waveletFullSynthFun g (c • Φ) t = c * waveletFullSynthFun g Φ t
        simp only [waveletFullSynthFun]
        have hsmul : (fun p : ℝ × ℝ ↦ waveletSynthIntegrand g (c • Φ) 0 t p) =
            fun p : ℝ × ℝ ↦ c * waveletSynthIntegrand g Φ 0 t p := by
          ext p
          by_cases hp : p.2 ≠ 0
          · simp [waveletSynthIntegrand, hp]; ring
          · simp [waveletSynthIntegrand, hp]
        rw [hsmul, integral_const_mul]
        ring }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ)
          (f := schwartzYSubmodule.subtype) .subtypeVal)
        (schwartz_withSeminorms ℂ ℝ ℂ) L fun ⟨k, n⟩ ↦ ?_
      obtain ⟨I, C, hC0, hC⟩ := waveletSynthIntegrand_bound g k n
      let I₂ : ℝ := ∫ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹
      have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
      let K : ℝ := (2 * Real.pi)⁻¹ * C * I₂
      have hK0 : 0 ≤ K := by positivity
      refine ⟨I, ⟨K, hK0⟩, fun Φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, SchwartzMap.schwartzSeminormFamily_apply,
        ← SeminormFamily.finset_sup_comp]
      refine SchwartzMap.seminorm_le_bound ℂ k n (L Φ) (mul_nonneg hK0 (apply_nonneg _ _))
        fun t ↦ ?_
      change ‖t‖ ^ k * ‖iteratedFDeriv ℝ n (L Φ : ℝ → ℂ) t‖ ≤
        K * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ)))
      have hF : ∀ m u, HasDerivAt (fun s : ℝ ↦ ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ m s p)
          (∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ (m + 1) u p) u :=
        fun m u ↦ hasDerivAt_waveletSynthIntegral g Φ m u
      have hid : iteratedDeriv n (L Φ : ℝ → ℂ) t =
          (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p := by
        change iteratedDeriv n (fun s : ℝ ↦ (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 s p) t = _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_of_forall_hasDerivAt hF n]
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hid, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have hint_bd : ‖t‖ ^ k * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖ ≤
          C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) * I₂ := by
        rw [Real.norm_eq_abs]
        calc |t| ^ k * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖
            ≤ |t| ^ k * ∫ p : ℝ × ℝ, ‖waveletSynthIntegrand g Φ n t p‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
          _ = ∫ p : ℝ × ℝ, |t| ^ k * ‖waveletSynthIntegrand g Φ n t p‖ :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ p : ℝ × ℝ,
                (C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ)))) *
                  ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
                (integrable_inv_one_add_sq_prod.const_mul _)
                (.of_forall fun p ↦ hC Φ t p)
          _ = C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) * I₂ :=
              integral_const_mul _ _
      calc ‖t‖ ^ k * ((2 * Real.pi)⁻¹ * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖)
          = (2 * Real.pi)⁻¹ * (‖t‖ ^ k * ‖∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ n t p‖) := by
            ring
        _ ≤ (2 * Real.pi)⁻¹ * (C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
              (Φ : 𝓢(ℝ × ℝ, ℂ))) * I₂) := by gcongr
        _ = K * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) := by
            dsimp only [K]; ring }

theorem waveletFullSynthSchwartzCLM_apply (g : 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule) (t : ℝ) :
    waveletFullSynthSchwartzCLM g Φ t =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
        (if p.2 ≠ 0 then
          (Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
            g ((t - p.1) / p.2)
        else 0) := by
  rw [waveletFullSynthSchwartzCLM]
  change waveletFullSynthFun g Φ t = _
  simp [waveletFullSynthFun, waveletSynthIntegrand]

/-- `n`-th derivative of `waveletFullSynthSchwartzCLM g Φ` obtained by differentiating under
the integral sign. -/
theorem iteratedDeriv_waveletFullSynthSchwartzCLM (g : 𝓢(ℝ, ℂ)) (Φ : schwartzYSubmodule)
    (n : ℕ) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      if p.2 ≠ 0 then
        (Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
          (((p.2⁻¹ : ℝ) : ℂ) ^ n) * iteratedDeriv n (g : ℝ → ℂ) ((t - p.1) / p.2)
      else 0) volume ∧
    iteratedDeriv n (waveletFullSynthSchwartzCLM g Φ : ℝ → ℂ) t =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
        (if p.2 ≠ 0 then
          (Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
            (((p.2⁻¹ : ℝ) : ℂ) ^ n) * iteratedDeriv n (g : ℝ → ℂ) ((t - p.1) / p.2)
        else 0) := by
  refine ⟨waveletSynthIntegrand_integrable g Φ n t, ?_⟩
  have hF : ∀ m u, HasDerivAt (fun s : ℝ ↦ ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ m s p)
      (∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ (m + 1) u p) u :=
    fun m u ↦ hasDerivAt_waveletSynthIntegral g Φ m u
  have hfun : (waveletFullSynthSchwartzCLM g Φ : ℝ → ℂ) =
      fun s : ℝ ↦ (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 s p := by
    ext s
    rw [waveletFullSynthSchwartzCLM_apply]
    congr 2
    ext p
    simp [waveletSynthIntegrand]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_of_forall_hasDerivAt hF n]
  rfl

/-- Uniform `(1 + x^2)⁻¹ * (1 + ξ^2)⁻¹` decay bound for derivatives of the wavelet synthesis
integrand on `schwartzYSubmodule`. -/
theorem waveletFullSynthIntegrand_bound (g : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (Φ : schwartzYSubmodule) (t : ℝ) (p : ℝ × ℝ),
        |t| ^ k * ‖if p.2 ≠ 0 then
            (Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
              (((p.2⁻¹ : ℝ) : ℂ) ^ n) * iteratedDeriv n (g : ℝ → ℂ) ((t - p.1) / p.2)
          else 0‖ ≤
          C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) *
            ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) :=
  waveletSynthIntegrand_bound g k n

/-- **Repaired Theorem 4.2 (`\label{wte2}`, full plane)**: for `Real.sin α ≠ 0`, the continuous
linear fractional wavelet synthesis operator `schwartzYSubmodule →L[ℂ] 𝓢(ℝ, ℂ)` agreeing pointwise
with `frwtFullSynthFun α g`. -/
def frwtFullSynthSchwartzCLM (α : ℝ) (_hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    schwartzYSubmodule →L[ℂ] 𝓢(ℝ, ℂ) :=
  (chirpCLM (-frftCot α)).comp ((waveletFullSynthSchwartzCLM g).comp (chirpMultYCLM (frftCot α)))

theorem frwtFullSynthSchwartzCLM_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    frwtFullSynthSchwartzCLM α hsin g =
      (chirpCLM (-frftCot α)).comp
        ((waveletFullSynthSchwartzCLM g).comp (chirpMultYCLM (frftCot α))) := by
  rw [frwtFullSynthSchwartzCLM]

@[simp]
theorem frwtFullSynthSchwartzCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYSubmodule) (t : ℝ) :
    frwtFullSynthSchwartzCLM α hsin g Φ t = frwtFullSynthFun α g (Φ : 𝓢(ℝ × ℝ, ℂ)) t := by
  rw [frwtFullSynthSchwartzCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, chirpCLM_apply, waveletFullSynthSchwartzCLM_apply,
    frwtFullSynthFun_def]
  rw [show chirpFun (-frftCot α) t * ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ, _) = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
      (chirpFun (-frftCot α) t * ∫ p : ℝ × ℝ, _) by ring, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hp : p.2 ≠ 0
  · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte, chirpMultYCLM_apply_coe]
    push_cast
    ring
  · simp [hp]

/-- Continuous linear multiplication on `schwartzYPlusSubmodule` by `p ↦ |p.2|^r`. -/
def rpowMulYPlusCLM (r : ℝ) : schwartzYPlusSubmodule →L[ℂ] schwartzYPlusSubmodule :=
  schwartzYToPlusCLM.comp ((rpowMulYCLM r).comp schwartzYPlusToYCLM)

theorem rpowMulYPlusCLM_def (r : ℝ) :
    rpowMulYPlusCLM r = schwartzYToPlusCLM.comp ((rpowMulYCLM r).comp schwartzYPlusToYCLM) := by
  rw [rpowMulYPlusCLM]

@[simp]
theorem rpowMulYPlusCLM_apply_coe (r : ℝ) (Φ : schwartzYPlusSubmodule) (p : ℝ × ℝ) :
    ((rpowMulYPlusCLM r Φ : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      ((|p.2| ^ r : ℝ) : ℂ) * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
  rw [rpowMulYPlusCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    schwartzYToPlusCLM_apply_coe, rpowMulYCLM_apply_coe, schwartzYPlusToYCLM_apply_coe]
  by_cases hp : 0 < p.2
  · simp [hp]
  · have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
      rw [← schwartzYPlusSubmodule_def]; exact Φ.2
    have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
    simp [hp, h0]

/-- **Repaired Theorem 4.2 (`\label{wte2}`, half-plane repaired)**: for `Real.sin α ≠ 0`, the
continuous linear fractional wavelet synthesis operator `schwartzYPlusSubmodule →L[ℂ] 𝓢(ℝ, ℂ)`
agreeing pointwise with `frwtHalfSynthRepairedFun α g`. -/
def frwtHalfSynthRepairedCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    schwartzYPlusSubmodule →L[ℂ] 𝓢(ℝ, ℂ) :=
  (frwtFullSynthSchwartzCLM α hsin g).comp schwartzYPlusToYCLM

theorem frwtHalfSynthRepairedCLM_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    frwtHalfSynthRepairedCLM α hsin g =
      (frwtFullSynthSchwartzCLM α hsin g).comp schwartzYPlusToYCLM := by
  rw [frwtHalfSynthRepairedCLM]

@[simp]
theorem frwtHalfSynthRepairedCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) (t : ℝ) :
    frwtHalfSynthRepairedCLM α hsin g Φ t = frwtHalfSynthRepairedFun α g (Φ : 𝓢(ℝ × ℝ, ℂ)) t := by
  rw [frwtHalfSynthRepairedCLM_def, ContinuousLinearMap.comp_apply,
    frwtFullSynthSchwartzCLM_apply, frwtFullSynthFun_def, frwtHalfSynthRepairedFun_def,
    schwartzYPlusToYCLM_apply_coe]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hp : 0 < p.2
  · simp [hp, hp.ne', abs_of_pos hp]
  · have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
      rw [← schwartzYPlusSubmodule_def]; exact Φ.2
    have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
    simp [hp, h0]

/-- **Repaired Theorem 4.2 (`\label{wte2}`, unscaled half-plane)**: for `Real.sin α ≠ 0`, the
continuous linear original fractional wavelet synthesis operator
`schwartzYPlusSubmodule →L[ℂ] 𝓢(ℝ, ℂ)` agreeing pointwise with `frwtSynthFun α g`. -/
def frwtSynthSchwartzCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    schwartzYPlusSubmodule →L[ℂ] 𝓢(ℝ, ℂ) :=
  (frwtHalfSynthRepairedCLM α hsin g).comp (rpowMulYPlusCLM (1 / 2 : ℝ))

theorem frwtSynthSchwartzCLM_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    frwtSynthSchwartzCLM α hsin g =
      (frwtHalfSynthRepairedCLM α hsin g).comp (rpowMulYPlusCLM (1 / 2 : ℝ)) := by
  rw [frwtSynthSchwartzCLM]

@[simp]
theorem frwtSynthSchwartzCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) (t : ℝ) :
    frwtSynthSchwartzCLM α hsin g Φ t = frwtSynthFun α g (Φ : 𝓢(ℝ × ℝ, ℂ)) t := by
  rw [frwtSynthSchwartzCLM_def, ContinuousLinearMap.comp_apply,
    frwtHalfSynthRepairedCLM_apply, frwtHalfSynthRepairedFun_def, frwtSynthFun_def]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hp : 0 < p.2
  · simp only [hp, ↓reduceIte, rpowMulYPlusCLM_apply_coe, abs_of_pos hp, ← Real.sqrt_eq_rpow]
    have hs : (Real.sqrt p.2 : ℂ) * ((Real.sqrt p.2)⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne'
    calc ((Real.sqrt p.2 : ℝ) : ℂ) * (Φ : 𝓢(ℝ × ℝ, ℂ)) p * ((Real.sqrt p.2)⁻¹ : ℂ) *
          g ((t - p.1) / p.2) * chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 *
          ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
        = (((Real.sqrt p.2 : ℝ) : ℂ) * ((Real.sqrt p.2)⁻¹ : ℂ)) *
            ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * g ((t - p.1) / p.2) * chirpFun (-frftCot α) t *
              chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)) := by ring
      _ = _ := by rw [hs, one_mul]
  · simp [hp]

/-- For `Real.sin α ≠ 0`, the full-plane kernel-transpose operator
`schwartzYSubmodule →L[ℂ] 𝓢(ℝ, ℂ)` satisfying
`⟨W_g^α f, Φ⟩ = ⟨f, frwtFullKernelTransposeCLM α hsin g Φ⟩`. -/
def frwtFullKernelTransposeCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    schwartzYSubmodule →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((2 * Real.pi : ℝ) : ℂ) •
    ((frwtFullSynthSchwartzCLM (-α) (by simpa [Real.sin_neg] using hsin)
      (conjSchwartz g)).comp (rpowMulYCLM (2 : ℝ)))

theorem frwtFullKernelTransposeCLM_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    frwtFullKernelTransposeCLM α hsin g =
      ((2 * Real.pi : ℝ) : ℂ) •
        ((frwtFullSynthSchwartzCLM (-α) (by simpa [Real.sin_neg] using hsin)
          (conjSchwartz g)).comp (rpowMulYCLM (2 : ℝ))) := by
  rw [frwtFullKernelTransposeCLM]

theorem frwtFullKernelTransposeCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYSubmodule) (t : ℝ) :
    frwtFullKernelTransposeCLM α hsin g Φ t =
      ∫ p : ℝ × ℝ, (if p.2 ≠ 0 then
        (Φ : 𝓢(ℝ × ℝ, ℂ)) p * ((Real.sqrt |p.2|)⁻¹ : ℂ) * star (g ((t - p.1) / p.2)) *
          chirpFun (frftCot α) t * chirpFun (-frftCot α) p.1
      else 0) := by
  rw [frwtFullKernelTransposeCLM_def, smul_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, frwtFullSynthSchwartzCLM_apply, frwtFullSynthFun_def,
    ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hp : p.2 ≠ 0
  · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte, rpowMulYCLM_apply_coe,
      Real.rpow_two, sq_abs, conjSchwartz_apply, frftCot_neg, neg_neg]
    have hp2 : ((p.2 ^ 2 : ℝ) : ℂ) * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (pow_ne_zero 2 hp)
    calc ((p.2 ^ 2 : ℝ) : ℂ) * (Φ : 𝓢(ℝ × ℝ, ℂ)) p * ((Real.sqrt |p.2|)⁻¹ : ℂ) *
          star (g ((t - p.1) / p.2)) * chirpFun (frftCot α) t * chirpFun (-frftCot α) p.1 *
          ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
        = (((p.2 ^ 2 : ℝ) : ℂ) * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)) *
            ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * ((Real.sqrt |p.2|)⁻¹ : ℂ) * star (g ((t - p.1) / p.2)) *
              chirpFun (frftCot α) t * chirpFun (-frftCot α) p.1) := by ring
      _ = _ := by rw [hp2, one_mul]
  · simp [hp]

/-- For `Real.sin α ≠ 0`, the half-plane kernel-transpose operator
`schwartzYPlusSubmodule →L[ℂ] 𝓢(ℝ, ℂ)` satisfying
`⟨W_g^α f, Φ⟩ = ⟨f, frwtKernelTransposeCLM α hsin g Φ⟩`. -/
def frwtKernelTransposeCLM (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    schwartzYPlusSubmodule →L[ℂ] 𝓢(ℝ, ℂ) :=
  (frwtFullKernelTransposeCLM α hsin g).comp schwartzYPlusToYCLM

theorem frwtKernelTransposeCLM_def (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    frwtKernelTransposeCLM α hsin g =
      (frwtFullKernelTransposeCLM α hsin g).comp schwartzYPlusToYCLM := by
  rw [frwtKernelTransposeCLM]

theorem frwtKernelTransposeCLM_apply (α : ℝ) (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (Φ : schwartzYPlusSubmodule) (t : ℝ) :
    frwtKernelTransposeCLM α hsin g Φ t =
      ∫ p : ℝ × ℝ, (if 0 < p.2 then
        frwtKernelSchwartz α g p.1 p.2 t * (Φ : 𝓢(ℝ × ℝ, ℂ)) p
      else 0) := by
  rw [frwtKernelTransposeCLM_def, ContinuousLinearMap.comp_apply,
    frwtFullKernelTransposeCLM_apply, schwartzYPlusToYCLM_apply_coe]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases hp : 0 < p.2
  · simp only [hp, hp.ne', ne_eq, not_false_eq_true, ↓reduceIte,
      frwtKernelSchwartz_apply_of_pos α g p.1 hp t, abs_of_pos hp, Complex.ofReal_inv]
    ring
  · have hmem : (Φ : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
      rw [← schwartzYPlusSubmodule_def]; exact Φ.2
    have h0 := SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)
    simp [hp, h0]

theorem waveletFullSynthSchwartzCLM_mem_lizorkinSubmodule {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYSubmodule) :
    waveletFullSynthSchwartzCLM g Φ ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rw [SchwartzMap.mem_lizorkinSubmodule_iff]
  intro n v
  let a : ℂ := ∏ i, (v i : ℂ)
  have hprod (t : ℝ) : (∏ i, (⟪t, v i⟫ : ℂ)) = a * (t : ℂ) ^ n := by
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, a]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm]
  have hwf_eq (t : ℝ) : waveletFullSynthSchwartzCLM g Φ t =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 t p := by
    rw [waveletFullSynthSchwartzCLM_apply]
    congr 2
    ext p
    simp [waveletSynthIntegrand]
  simp_rw [hprod, hwf_eq]
  have hrew : (fun t : ℝ ↦ a * (t : ℂ) ^ n *
      ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 t p)) =
      fun t : ℝ ↦ (a * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)) *
        ∫ p : ℝ × ℝ, (t : ℂ) ^ n * waveletSynthIntegrand g Φ 0 t p := by
    ext t
    calc a * (t : ℂ) ^ n * ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 t p)
        = (a * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)) *
            ((t : ℂ) ^ n * ∫ p : ℝ × ℝ, waveletSynthIntegrand g Φ 0 t p) := by ring
      _ = (a * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)) *
            ∫ p : ℝ × ℝ, (t : ℂ) ^ n * waveletSynthIntegrand g Φ 0 t p := by
          rw [integral_const_mul]
  rw [hrew, integral_const_mul]
  suffices hzero : ∫ t : ℝ, ∫ p : ℝ × ℝ, (t : ℂ) ^ n * waveletSynthIntegrand g Φ 0 t p = 0 by
    rw [hzero, mul_zero]
  let F : ℝ × (ℝ × ℝ) → ℂ := fun q ↦ (q.1 : ℂ) ^ n * waveletSynthIntegrand g Φ 0 q.1 q.2
  have hy_open : IsOpen ({q : ℝ × (ℝ × ℝ) | q.2.2 ≠ 0}) :=
    isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp continuous_snd)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    let S : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | q.2.2 ≠ 0}
    have hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 : ℂ) ^ n *
        ((Φ : 𝓢(ℝ × ℝ, ℂ)) q.2 * (((Real.sqrt |q.2.2|)⁻¹ * (q.2.2 ^ 2)⁻¹ : ℝ) : ℂ) *
          g ((q.1 - q.2.1) / q.2.2))) S := by
      intro q hq
      have hq0 : q.2.2 ≠ 0 := hq
      have hsqrt_ne : Real.sqrt |q.2.2| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hq0)).ne'
      have hc0 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) ↦ (r.1 : ℂ) ^ n) q :=
        (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).pow n
      have hc1 : ContinuousAt (fun r : ℝ × (ℝ × ℝ) ↦ (Φ : 𝓢(ℝ × ℝ, ℂ)) r.2) q :=
        (Φ : 𝓢(ℝ × ℝ, ℂ)).continuous.continuousAt.comp continuousAt_snd
      have hc2 : ContinuousAt
          (fun r : ℝ × (ℝ × ℝ) ↦ (((Real.sqrt |r.2.2|)⁻¹ * (r.2.2 ^ 2)⁻¹ : ℝ) : ℂ)) q :=
        Complex.continuous_ofReal.continuousAt.comp
          ((((continuous_abs.comp (continuous_snd.comp continuous_snd)).sqrt.continuousAt).inv₀
            hsqrt_ne).mul (((continuous_snd.comp continuous_snd).pow 2).continuousAt.inv₀
              (pow_ne_zero 2 hq0)))
      have hc3 : ContinuousAt
          (fun r : ℝ × (ℝ × ℝ) ↦ g ((r.1 - r.2.1) / r.2.2)) q :=
        g.continuous.continuousAt.comp
          ((continuousAt_fst.sub (continuousAt_fst.comp continuousAt_snd)).div
            (continuousAt_snd.comp continuousAt_snd) hq0)
      exact (hc0.mul ((hc1.mul hc2).mul hc3)).continuousWithinAt
    have hind : F = S.indicator (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 : ℂ) ^ n *
        ((Φ : 𝓢(ℝ × ℝ, ℂ)) q.2 * (((Real.sqrt |q.2.2|)⁻¹ * (q.2.2 ^ 2)⁻¹ : ℝ) : ℂ) *
          g ((q.1 - q.2.1) / q.2.2))) := by
      ext q
      by_cases hq : q.2.2 ≠ 0
      · simp [F, S, waveletSynthIntegrand, hq]
      · simp [F, S, waveletSynthIntegrand, hq]
    rw [hind, aestronglyMeasurable_indicator_iff hy_open.measurableSet]
    exact hcont.aestronglyMeasurable hy_open.measurableSet
  obtain ⟨In, Cn, hCn0, hCn⟩ := waveletSynthIntegrand_bound g n 0
  obtain ⟨In2, Cn2, hCn20, hCn2⟩ := waveletSynthIntegrand_bound g (n + 2) 0
  let B : ℝ :=
    Cn * (In.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) +
      Cn2 * (In2.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ)))
  have hF_int : Integrable F (volume.prod volume) := by
    refine ((integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq_prod).const_mul B).mono'
      hF_meas (.of_forall fun ⟨t, p⟩ ↦ ?_)
    have h1 := hCn Φ t p
    have h2 := hCn2 Φ t p
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsum : (1 + t ^ 2) * ‖F (t, p)‖ ≤ B * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
      have hnorm : ‖F (t, p)‖ = |t| ^ n * ‖waveletSynthIntegrand g Φ 0 t p‖ := by
        simp [F, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hpow2 : (1 + t ^ 2) * |t| ^ n = |t| ^ n + |t| ^ (n + 2) := by
        rw [← sq_abs t, pow_add]; ring
      rw [hnorm, ← mul_assoc, hpow2, add_mul]
      calc |t| ^ n * ‖waveletSynthIntegrand g Φ 0 t p‖ +
            |t| ^ (n + 2) * ‖waveletSynthIntegrand g Φ 0 t p‖
          ≤ Cn * (In.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) *
              ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) +
            Cn2 * (In2.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))) *
              ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := add_le_add h1 h2
        _ = B * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by dsimp [B]; ring
    calc ‖F (t, p)‖ = (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) * ‖F (t, p)‖) := by
          field_simp [hpos.ne']
      _ ≤ (1 + t ^ 2)⁻¹ * (B * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by gcongr
      _ = B * ((1 + t ^ 2)⁻¹ * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by ring
  rw [MeasureTheory.integral_integral_swap (f := fun t p ↦ F (t, p)) hF_int]
  refine integral_eq_zero_of_ae (.of_forall fun p ↦ ?_)
  simp only [Pi.zero_apply]
  by_cases hp : p.2 ≠ 0
  · simp only [F, waveletSynthIntegrand, hp, ne_eq, not_false_eq_true, ↓reduceIte, pow_zero,
      mul_one, iteratedDeriv_zero]
    have hre : (fun t : ℝ ↦ (t : ℂ) ^ n * ((Φ : 𝓢(ℝ × ℝ, ℂ)) p *
        (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ) * g ((t - p.1) / p.2))) =
        fun t : ℝ ↦ ((Φ : 𝓢(ℝ × ℝ, ℂ)) p * (((Real.sqrt |p.2|)⁻¹ * (p.2 ^ 2)⁻¹ : ℝ) : ℂ)) *
          ((t : ℂ) ^ n * g ((t - p.1) / p.2)) := funext fun _ ↦ by ring
    rw [hre, integral_const_mul]
    have hmom : ∫ t : ℝ, (t : ℂ) ^ n * g ((t - p.1) / p.2) = 0 := by
      have hsh := integral_sub_right_eq_self (μ := volume)
        (fun s : ℝ ↦ ((s + p.1 : ℝ) : ℂ) ^ n * g (s / p.2)) p.1
      have h1 : ∫ t : ℝ, (t : ℂ) ^ n * g ((t - p.1) / p.2) =
          ∫ s : ℝ, ((s + p.1 : ℝ) : ℂ) ^ n * g (s / p.2) := by
        rw [← hsh]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp [sub_add_cancel]
      rw [h1]
      have hsc := Measure.integral_comp_mul_left
        (fun u : ℝ ↦ (((p.2 * u + p.1 : ℝ) : ℂ) ^ n * g u)) p.2⁻¹
      simp only [inv_inv, Complex.real_smul] at hsc
      have h2 : ∫ s : ℝ, ((s + p.1 : ℝ) : ℂ) ^ n * g (s / p.2) =
          ((|p.2| : ℝ) : ℂ) * ∫ u : ℝ, ((p.2 : ℂ) * (u : ℂ) + (p.1 : ℂ)) ^ n * g u := by
        have heq : (fun s : ℝ ↦ ((s + p.1 : ℝ) : ℂ) ^ n * g (s / p.2)) =
            fun s : ℝ ↦ (((p.2 * (p.2⁻¹ * s) + p.1 : ℝ) : ℂ) ^ n * g (p.2⁻¹ * s)) := by
          ext s; rw [mul_inv_cancel_left₀ hp, div_eq_inv_mul]
        rw [heq, hsc]
        congr 1
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        push_cast; ring
      rw [h2]
      have hbin : (fun u : ℝ ↦ ((p.2 : ℂ) * (u : ℂ) + (p.1 : ℂ)) ^ n * g u) =
          fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) * (p.2 : ℂ) ^ j * (p.1 : ℂ) ^ (n - j)) *
              ((u : ℂ) ^ j * g u) := by
        ext u
        rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow]; ring
      have hint_j (j : ℕ) : Integrable (fun u : ℝ ↦ (u : ℂ) ^ j * g u) volume := by
        have htg : (fun u : ℝ ↦ (u : ℂ) ^ j).HasTemperateGrowth := by fun_prop
        exact ((SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ) ^ j) g).integrable
          (μ := volume)).congr (.of_forall fun u ↦ by
            simp [SchwartzMap.smulLeftCLM_apply_apply htg])
      have hg0 (j : ℕ) : ∫ u : ℝ, (u : ℂ) ^ j * g u = 0 := by
        simpa [RCLike.inner_apply] using (SchwartzMap.mem_lizorkinSubmodule_iff.mp hg) j (fun _ ↦ 1)
      rw [hbin, integral_finsetSum _ fun j _ ↦ (hint_j j).const_mul _]
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hg0 j, mul_zero], mul_zero]
    rw [hmom, mul_zero]
  · have hp0 : p.2 = 0 := not_not.mp hp
    simp [F, waveletSynthIntegrand, hp0]

/-- Lizorkin-valued full-plane synthesis CLM `schwartzYSubmodule →L[ℂ] chirpLizorkinSubmodule α`
for `Real.sin α ≠ 0` and `g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtFullSynthLizorkinCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    schwartzYSubmodule →L[ℂ] chirpLizorkinSubmodule α where
  toFun Φ := ⟨frwtFullSynthSchwartzCLM α hsin g Φ, by
    rw [mem_chirpLizorkinSubmodule_iff, frwtFullSynthSchwartzCLM_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, chirpCLM_neg_chirpCLM]
    exact waveletFullSynthSchwartzCLM_mem_lizorkinSubmodule hg _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c _ := Subtype.ext (map_smul _ c _)
  cont := (frwtFullSynthSchwartzCLM α hsin g).continuous.subtype_mk _

@[simp]
theorem frwtFullSynthLizorkinCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYSubmodule) :
    ((frwtFullSynthLizorkinCLM α hsin hg Φ : chirpLizorkinSubmodule α) : 𝓢(ℝ, ℂ)) =
      frwtFullSynthSchwartzCLM α hsin g Φ := by
  rw [frwtFullSynthLizorkinCLM]
  rfl

/-- Lizorkin-valued half-plane repaired synthesis CLM
`schwartzYPlusSubmodule →L[ℂ] chirpLizorkinSubmodule α` for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtHalfSynthRepairedLizorkinCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    schwartzYPlusSubmodule →L[ℂ] chirpLizorkinSubmodule α :=
  (frwtFullSynthLizorkinCLM α hsin hg).comp schwartzYPlusToYCLM

@[simp]
theorem frwtHalfSynthRepairedLizorkinCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYPlusSubmodule) :
    ((frwtHalfSynthRepairedLizorkinCLM α hsin hg Φ : chirpLizorkinSubmodule α) : 𝓢(ℝ, ℂ)) =
      frwtHalfSynthRepairedCLM α hsin g Φ := by
  rw [frwtHalfSynthRepairedLizorkinCLM]
  rfl

/-- Lizorkin-valued unscaled half-plane synthesis CLM
`schwartzYPlusSubmodule →L[ℂ] chirpLizorkinSubmodule α` for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtSynthLizorkinCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    schwartzYPlusSubmodule →L[ℂ] chirpLizorkinSubmodule α :=
  (frwtHalfSynthRepairedLizorkinCLM α hsin hg).comp (rpowMulYPlusCLM (1 / 2 : ℝ))

@[simp]
theorem frwtSynthLizorkinCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYPlusSubmodule) :
    ((frwtSynthLizorkinCLM α hsin hg Φ : chirpLizorkinSubmodule α) : 𝓢(ℝ, ℂ)) =
      frwtSynthSchwartzCLM α hsin g Φ := by
  rw [frwtSynthLizorkinCLM]
  rfl

/-- Lizorkin-valued full-plane kernel-transpose CLM
`schwartzYSubmodule →L[ℂ] chirpLizorkinSubmodule (-α)` for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtFullKernelTransposeLizorkinCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    schwartzYSubmodule →L[ℂ] chirpLizorkinSubmodule (-α) :=
  ((2 * Real.pi : ℝ) : ℂ) •
    ((frwtFullSynthLizorkinCLM (-α) (by simpa [Real.sin_neg] using hsin)
      (conjSchwartz_mem_lizorkinSubmodule hg)).comp (rpowMulYCLM (2 : ℝ)))

@[simp]
theorem frwtFullKernelTransposeLizorkinCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYSubmodule) :
    ((frwtFullKernelTransposeLizorkinCLM α hsin hg Φ : chirpLizorkinSubmodule (-α)) : 𝓢(ℝ, ℂ)) =
      frwtFullKernelTransposeCLM α hsin g Φ := by
  rw [frwtFullKernelTransposeLizorkinCLM]
  rfl

/-- Lizorkin-valued half-plane kernel-transpose CLM
`schwartzYPlusSubmodule →L[ℂ] chirpLizorkinSubmodule (-α)` for `Real.sin α ≠ 0` and
`g ∈ SchwartzMap.lizorkinSubmodule ℝ`. -/
def frwtKernelTransposeLizorkinCLM (α : ℝ) (hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    schwartzYPlusSubmodule →L[ℂ] chirpLizorkinSubmodule (-α) :=
  (frwtFullKernelTransposeLizorkinCLM α hsin hg).comp schwartzYPlusToYCLM

@[simp]
theorem frwtKernelTransposeLizorkinCLM_apply_coe (α : ℝ) (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ∈ SchwartzMap.lizorkinSubmodule ℝ) (Φ : schwartzYPlusSubmodule) :
    ((frwtKernelTransposeLizorkinCLM α hsin hg Φ : chirpLizorkinSubmodule (-α)) : 𝓢(ℝ, ℂ)) =
      frwtKernelTransposeCLM α hsin g Φ := by
  rw [frwtKernelTransposeLizorkinCLM]
  rfl

end Papers.arxiv_2509_17909
