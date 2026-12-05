module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.IntermediateValue

/-!
# Seasonal Residue Cardinality, Reference Median Tail, and Anticoncentration

This module formalizes Section 8.6 (`\label{sec:proofSeasonality}`, Parts 1–4) of the STAD paper
(`arXiv:2508.21128v1`) under standard Lean axioms: Gaussian density and cumulative distribution
lower bounds (`Lemma 21` and `Lemma 22`), residue-class cardinality bounds (`Lemma 20`), sample
median and Hoeffding helpers, and reference median concentration and anticoncentration (`Lemma 23`
and `Lemma 24`).
-/

public section

namespace Papers.arxiv_2508_21128

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

/-! ### Part 1: Gaussian Density and Cumulative Distribution Bounds (`Lemma 21` & `Lemma 22`) -/

section GaussianBounds

private lemma continuous_gaussianPDFReal : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).continuousAt

/-- Standard Gaussian density quadratic lower bound (`Lemma 21`):
`φ(x) ≥ (2π)^{-1/2} (1 - x^2 / 2)` for all `x : ℝ` (including all `x ≤ 1`). -/
theorem lemma_boundphi (x : ℝ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * (1 - x ^ 2 / 2) ≤ gaussianPDFReal 0 1 x := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(x ^ 2 / 2))])
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Standard Gaussian CDF linear lower bound on `[0, 1]` (`Lemma 22`,
with explicit nonnegativity `0 ≤ x` noted in `README.md`). -/
theorem lemma_boundPhi {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    1 / 2 + 5 / (6 * Real.sqrt (2 * Real.pi)) * x ≤ cdf (gaussianReal 0 1) x := by
  have hint := (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
    (continuous_gaussianPDFReal.intervalIntegrable 0 x)).symm
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hint
  have hc : Continuous (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (1 - t ^ 2 / 2)) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hx₀ (hc.intervalIntegrable 0 x)
    (continuous_gaussianPDFReal.intervalIntegrable 0 x) fun t _ ↦ lemma_boundphi t
  have hpoly := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
    (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv
      (by ring)).const_mul (Real.sqrt (2 * Real.pi))⁻¹) (hc.intervalIntegrable 0 x)
  have hx3 : x ^ 3 ≤ x := by nlinarith [show x ^ 2 ≤ 1 by nlinarith]
  have := mul_le_mul_of_nonneg_left (show (5 / 6 : ℝ) * x ≤ x - x ^ 3 / 6 by linarith)
    (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
  dsimp only [Pi.sub_apply, id_eq] at hpoly
  linarith [show 5 / (6 * Real.sqrt (2 * Real.pi)) * x =
    (Real.sqrt (2 * Real.pi))⁻¹ * ((5 / 6 : ℝ) * x) by ring]

lemma cdf_three_quarters_ge : (17 / 24 : ℝ) ≤ cdf (gaussianReal 0 1) (3 / 4) := by
  have h0 := lemma_boundPhi (x := 3 / 4) (by norm_num) (by norm_num)
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrt : Real.sqrt (2 * Real.pi) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have : (5 / 24 : ℝ) ≤ 5 / (6 * Real.sqrt (2 * Real.pi)) * (3 / 4) := by
    rw [show 5 / (6 * Real.sqrt (2 * Real.pi)) * (3 / 4 : ℝ) = 5 / (8 * Real.sqrt (2 * Real.pi))
      by ring, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

lemma cdf_diff_ge_one_fifth {a b : ℝ} (hab : a ≤ b) (ha : -(17 / 20) ≤ a)
    (hb : b ≤ 17 / 20) :
    (1 / 5 : ℝ) * (b - a) ≤ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := by
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hsp
      ((Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])).le
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
    (continuous_gaussianPDFReal.intervalIntegrable a b)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ (1 / 5 : ℝ)) hab
    intervalIntegrable_const (continuous_gaussianPDFReal.intervalIntegrable a b) fun t ht ↦ by
      have ht1 := ha.trans ht.1; have ht2 := ht.2.trans hb
      linarith [lemma_boundphi t, mul_le_mul hinv (show (511 / 800 : ℝ) ≤ 1 - t ^ 2 / 2 by
        nlinarith) (by norm_num) (inv_nonneg.mpr hsp.le)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith

lemma noise_prob_le_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {n : ℕ} (model : STADNoiseModel μP n) (j : Fin n) (x : ℝ) :
    μP.real {ω | model.ε ω j ≤ x} = cdf (gaussianReal 0 1) (x / model.σ₀) := by
  let v : ℝ≥0 := ⟨model.σ₀ ^ 2, sq_nonneg model.σ₀⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 model.hσ₀.ne' (congrArg NNReal.toReal h)
  rw [TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal 0 hv (model.hlaw j) x,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  congr 3; rw [sub_zero, show (v : ℝ) = model.σ₀ ^ 2 from rfl, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq model.hσ₀.le, div_div, mul_comm]

end GaussianBounds

/-! ### Part 2: Seasonal Residue Cardinality Bounds (`Lemma 20`) -/

section SeasonCardinality

private def rawSeasonIndices (n P : ℕ) [NeZero P] (p : Fin P) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ seasonIndex P (i.1 + 1) = p

private def seasonPos (n P : ℕ) [NeZero P] (p : Fin P) (m : Fin (n / P)) : Fin n :=
  ⟨m.1 * P + (if p.1 = 0 then P else p.1) - 1, by
    have := NeZero.pos P; have := Nat.mul_le_mul_right P m.2
    have := Nat.div_mul_le_self n P; have := Nat.succ_mul m.1 P; split_ifs <;> omega⟩

private lemma seasonPos_injective (n P : ℕ) [NeZero P] (p : Fin P) :
    Function.Injective (seasonPos n P p) := fun _ _ h ↦ by
  have hP := NeZero.pos P; have hv := congrArg Fin.val h; dsimp only [seasonPos] at hv
  split_ifs at hv <;> exact Fin.ext (Nat.eq_of_mul_eq_mul_right hP (by omega))

private lemma seasonIndex_seasonPos (n P : ℕ) [NeZero P] (p : Fin P) (m : Fin (n / P)) :
    seasonIndex P ((seasonPos n P p m).1 + 1) = p := by
  ext; simp only [seasonIndex_val, seasonPos]; have := NeZero.pos P; split_ifs with hp
  · rw [Nat.sub_add_cancel (by omega), ← Nat.succ_mul, Nat.mul_mod_left, hp]
  · rw [Nat.sub_add_cancel (by omega), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]

private lemma rawSeasonIndices_interval_le (n P : ℕ) [NeZero P] (p : Fin P) (a b : ℕ) :
    ((rawSeasonIndices n P p).filter fun i ↦ a ≤ i.1 ∧ i.1 < b).card ≤ (b - a) / P + 1 := by
  let S := (rawSeasonIndices n P p).filter fun i ↦ a ≤ i.1 ∧ i.1 < b
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [S, hS]
  · let i₀ := S.min' hS
    have hmem : ∀ i ∈ S, (i.1 + 1) % P = p.1 ∧ a ≤ i.1 ∧ i.1 < b := fun i hi ↦ by
      simpa [S, rawSeasonIndices, Fin.ext_iff, seasonIndex_val] using hi
    have hi₀ := hmem i₀ (Finset.min'_mem S hS)
    simpa [S] using Finset.card_le_card_of_injOn (s := S) (t := Finset.range ((b - a) / P + 1))
      (fun i ↦ (i.1 - i₀.1) / P) (fun i hi ↦ by
        have := Finset.min'_le S i hi; have := hmem i hi
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.div_le_div_right (by omega))
      fun i₁ hi₁ i₂ hi₂ hq ↦ by
        rw [Finset.mem_coe] at hi₁ hi₂
        have hdvd : ∀ {i}, i ∈ S → P ∣ i.1 - i₀.1 := fun {i} hi ↦
          ⟨(i.1 + 1) / P - (i₀.1 + 1) / P, by
            have := Finset.min'_le S i hi; have := hmem i hi
            have := (Nat.div_add_mod (i.1 + 1) P).symm
            have := (Nat.div_add_mod (i₀.1 + 1) P).symm
            have := Nat.mul_le_mul_left P (Nat.div_le_div_right (c := P) (by omega))
            rw [Nat.mul_sub]; omega⟩
        dsimp only at hq
        have hsub_eq : i₁.1 - i₀.1 = i₂.1 - i₀.1 := by
          rw [← Nat.div_mul_cancel (hdvd hi₁), hq, Nat.div_mul_cancel (hdvd hi₂)]
        have := Finset.min'_le S i₁ hi₁; have := Finset.min'_le S i₂ hi₂
        exact Fin.ext (by omega)

private lemma card_rawSeasonIndices_bounds (n P : ℕ) [NeZero P] (p : Fin P) :
    n / P ≤ (rawSeasonIndices n P p).card ∧ (rawSeasonIndices n P p).card ≤ n / P + 1 :=
  ⟨by rw [← Fintype.card_fin (n / P), ← Finset.card_univ,
        ← Finset.card_image_of_injective _ (seasonPos_injective n P p)]
      exact Finset.card_le_card fun i hi ↦ by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
        simp [rawSeasonIndices, seasonIndex_seasonPos],
   by simpa [show ((rawSeasonIndices n P p).filter fun i ↦ 0 ≤ i.1 ∧ i.1 < n) =
        rawSeasonIndices n P p by ext i; simp] using rawSeasonIndices_interval_le n P p 0 n⟩

private lemma rawSeasonIndices_zero_eq (n P : ℕ) [NeZero P] :
    rawSeasonIndices n P 0 = Finset.univ.image (seasonPos n P 0) := by
  refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by
    rw [Finset.card_image_of_injective _ (seasonPos_injective n P 0), Finset.card_univ,
      Fintype.card_fin]; exact (card_rawSeasonIndices_bounds n P 0).1)
  simp only [rawSeasonIndices, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
    seasonIndex_val, Fin.val_zero] at hi
  have hdvd := Nat.dvd_of_mod_eq_zero hi
  have hq_pos : 0 < (i.1 + 1) / P := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (NeZero.pos P)
  refine Finset.mem_image.mpr ⟨⟨(i.1 + 1) / P - 1, by
    have hdiv : (i.1 + 1) / P ≤ n / P := Nat.div_le_div_right (by omega : i.1 + 1 ≤ n)
    omega⟩,
    Finset.mem_univ _, Fin.ext ?_⟩
  simp only [seasonPos, Fin.val_zero, ↓reduceIte]
  rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left P hq_pos),
    Nat.div_mul_cancel hdvd]; omega

/-- Under `SegmentLengthTrendAssump`, `AnomalyLengthSeasonAssump`, and `A.K ≤ K_bound`, for all
sufficiently large `n` the total changepoint tolerance `∑ k, 2 * kappaBound C₁ σ₀ (μ k) δ n Q`
is bounded by `n / 24`. -/
theorem sum_two_mul_kappaBound_le {n Q K_bound : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {C₁ σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthTrendAssump A μ σ₀ δ deltaTilde n) (hlen : AnomalyLengthSeasonAssump A)
    (hK : A.K ≤ K_bound) (hn2 : 2 ≤ n) (hlog : 48 * max C₁ 0 ≤ (Real.log n) ^ deltaTilde)
    (hnK : 55 * (K_bound : ℝ) * (1 + ((4 ^ (Q + 1) : ℕ) : ℝ)) ≤ (n : ℝ)) :
    ∑ k : Fin A.K, 2 * kappaBound C₁ σ₀ (μ k) δ n Q ≤ (n : ℝ) / 24 := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hsum_stop : ∑ k : Fin A.K, ((A.stop k : ℝ) - (A.start k : ℝ)) = (A.totalLength : ℝ) := by
    simp_rw [AnomalyPartition.totalLength_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (Nat.cast_sub (A.lt_of k).le).symm
  have hterm : ∀ k : Fin A.K, kappaBound C₁ σ₀ (μ k) δ n Q ≤
      (1 / 48 : ℝ) * (A.stop k - A.start k : ℝ) + (1 + ((4 ^ (Q + 1) : ℕ) : ℝ)) := fun k ↦ by
    rw [kappaBound_def]; let x := C₁ * (σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ)
    have hx_le : x ≤ (1 / 48 : ℝ) * (A.stop k - A.start k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right ((le_max_left C₁ 0).trans
        (by linarith : max C₁ 0 ≤ (1 / 48 : ℝ) * Real.log n ^ deltaTilde))
        (by positivity : 0 ≤ (σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ))
      have h2 : (1 / 48 : ℝ) * (Real.log n) ^ deltaTilde *
          ((σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ)) =
          (1 / 48 : ℝ) * ((σ₀ ^ 2 / μ k ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde)) := by
        rw [mul_assoc, mul_left_comm (Real.log n ^ deltaTilde), ← Real.rpow_add hlog_pos,
          add_comm deltaTilde, ← mul_assoc]
      dsimp only [x]; rw [mul_assoc]; exact h1.trans (h2.trans_le (by gcongr; exact hseg.hlen k))
    have := (Int.ceil_lt_add_one x).le; have : (0 : ℝ) ≤ ((4 ^ (Q + 1) : ℕ) : ℝ) := by positivity
    have : (0 : ℝ) ≤ (A.stop k - A.start k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (A.lt_of k).le)
    exact max_le (by linarith) (by linarith)
  have hsum_le : ∑ k : Fin A.K, kappaBound C₁ σ₀ (μ k) δ n Q ≤
      (1 / 48 : ℝ) * (A.totalLength : ℝ) + (A.K : ℝ) * (1 + ((4 ^ (Q + 1) : ℕ) : ℝ)) :=
    (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
      (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_stop]; ring)
  have : (A.K : ℝ) * (1 + ((4 ^ (Q + 1) : ℕ) : ℝ)) ≤
      (K_bound : ℝ) * (1 + ((4 ^ (Q + 1) : ℕ) : ℝ)) := by gcongr
  rw [← Finset.mul_sum]; linarith [hlen.htotal.le]

private lemma card_biUnion_interval_le {n P K : ℕ} [NeZero P] (p : Fin P)
    (a b : Fin K → ℕ) (S : Finset (Fin n))
    (hS : S ⊆ Finset.univ.biUnion fun k : Fin K ↦
      (rawSeasonIndices n P p).filter fun i ↦ a k ≤ i.1 ∧ i.1 < b k) :
    (S.card : ℝ) ≤ (∑ k : Fin K, ((b k - a k : ℕ) : ℝ)) / (P : ℝ) + (K : ℝ) :=
  ((Nat.cast_le.mpr ((Finset.card_le_card hS).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun k _ ↦ rawSeasonIndices_interval_le n P p (a k) (b k))))).trans
      (by push_cast; exact Finset.sum_le_sum fun k _ ↦
        add_le_add (Nat.cast_div_le (m := b k - a k) (n := P)) le_rfl)).trans_eq
          (by simp [Finset.sum_add_distrib, ← Finset.sum_div])

/-- Cardinality bounds for seasonal residue classes `V_p = seasonIndices n P Ahat p` (`Lemma
20`): for `C₂₁ = 2 * A.K + 1`, every `V_p` has at least
`(5 / 6) * (n / P) - C₂₁` non-anomalous observations (and total observations), at most
`(1 / 8) * (n / P) + 2 * A.K ≤ (1 / 6) * (n / P) + C₂₁` anomalous observations, `V_0` has at
most `n / P` observations, and `V_p` has at most `n / P + 1` observations. -/
theorem lemma_sizeOfV0 {n : ℕ} (P : ℕ) [NeZero P] {A Ahat : AnomalyPartition n} {κ : Fin A.K → ℝ}
    (hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (p : Fin P) :
    (5 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) - (2 * (A.K : ℝ) + 1) ≤
        ((seasonIndices n P Ahat p).card : ℝ) ∧
      ((seasonIndices n P Ahat 0).card : ℝ) ≤ (n : ℝ) / (P : ℝ) ∧
      ((seasonIndices n P Ahat p).card : ℝ) ≤ (n : ℝ) / (P : ℝ) + 1 ∧
      (((seasonIndices n P Ahat p).filter A.mem).card : ℝ) ≤
        (1 / 8 : ℝ) * ((n : ℝ) / (P : ℝ)) + 2 * (A.K : ℝ) ∧
      (((seasonIndices n P Ahat p).filter A.mem).card : ℝ) ≤
        (1 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) + (2 * (A.K : ℝ) + 1) ∧
      (5 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) - (2 * (A.K : ℝ) + 1) ≤
        (((seasonIndices n P Ahat p).filter fun i ↦ ¬ A.mem i).card : ℝ) := by
  classical
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hK_nn : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
  have hsub_raw : ∀ q, seasonIndices n P Ahat q ⊆ rawSeasonIndices n P q := fun q i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_seasonIndices Ahat q i).mp hi).2⟩
  have hraw0_le : ((seasonIndices n P Ahat 0).card : ℝ) ≤ (n : ℝ) / (P : ℝ) :=
    ((Nat.cast_le.mpr (Finset.card_le_card (hsub_raw 0))).trans (by
      rw [rawSeasonIndices_zero_eq, Finset.card_image_of_injective _ (seasonPos_injective n P 0),
        Finset.card_univ, Fintype.card_fin])).trans (Nat.cast_div_le (α := ℝ))
  have hrawp_le : ((seasonIndices n P Ahat p).card : ℝ) ≤ (n : ℝ) / (P : ℝ) + 1 :=
    (Nat.cast_le.mpr ((Finset.card_le_card (hsub_raw p)).trans
      (card_rawSeasonIndices_bounds n P p).2)).trans (by
        push_cast; linarith [Nat.cast_div_le (m := n) (n := P) (α := ℝ)])
  have hanom_raw : (((rawSeasonIndices n P p).filter A.mem).card : ℝ) ≤
      (1 / 8 : ℝ) * ((n : ℝ) / (P : ℝ)) + (A.K : ℝ) := by
    have hb := card_biUnion_interval_le p A.start A.stop ((rawSeasonIndices n P p).filter A.mem)
      fun i hi ↦ by
        obtain ⟨k, hk⟩ := (A.mem_def i).mp (Finset.mem_filter.mp hi).2
        exact Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hk⟩⟩
    rw [← Nat.cast_sum, ← AnomalyPartition.totalLength_def] at hb
    have hdiv8 : ((n : ℝ) / 8) / (P : ℝ) = (1 / 8 : ℝ) * ((n : ℝ) / (P : ℝ)) := by ring
    linarith [div_le_div_of_nonneg_right hlen.htotal.le hP_pos.le]
  have hanom_le_8 : (((seasonIndices n P Ahat p).filter A.mem).card : ℝ) ≤
      (1 / 8 : ℝ) * ((n : ℝ) / (P : ℝ)) + 2 * (A.K : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (hsub_raw p)))).trans
      (by linarith)
  have hunion_le : (((rawSeasonIndices n P p).filter fun i ↦ A.mem i ∨ Ahat.mem i).card : ℝ) ≤
      (1 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) + (A.K : ℝ) := by
    rcases hAhat with rfl | hgood
    · simpa [AnomalyPartition.mem_def] using
        hanom_raw.trans (by linarith [div_nonneg (Nat.cast_nonneg n) hP_pos.le])
    · obtain ⟨hK_eq, hbounds⟩ := (mem_goodAnomalySet_iff A κ Ahat).mp hgood
      let a_k : Fin A.K → ℕ := fun k ↦ min (A.start k) (Ahat.start (k.cast hK_eq.symm))
      let b_k : Fin A.K → ℕ := fun k ↦ max (A.stop k) (Ahat.stop (k.cast hK_eq.symm))
      have hb := card_biUnion_interval_le p a_k b_k
        ((rawSeasonIndices n P p).filter fun i ↦ A.mem i ∨ Ahat.mem i) fun i hi ↦ by
          rcases (Finset.mem_filter.mp hi).2 with hAm | hAhatm
          · obtain ⟨k, hk⟩ := (A.mem_def i).mp hAm
            exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hi).1, (min_le_left _ _).trans hk.1,
                hk.2.trans_le (le_max_left _ _)⟩⟩
          · obtain ⟨k', hk'⟩ := (Ahat.mem_def i).mp hAhatm
            exact Finset.mem_biUnion.mpr ⟨k'.cast hK_eq, Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hi).1, by simp [a_k, b_k, (min_le_right _ _).trans hk'.1,
                hk'.2.trans_le (le_max_right _ _)]⟩⟩
      have hsum_ba : ∑ k : Fin A.K, ((b_k k - a_k k : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        have hterm : ∀ k : Fin A.K,
            ((b_k k - a_k k : ℕ) : ℝ) ≤ ((A.stop k : ℝ) - (A.start k : ℝ)) + 2 * κ k := by
          intro k; have hk := hbounds k
          have hle_ba : a_k k ≤ b_k k :=
            (min_le_left _ _).trans ((A.lt_of k).le.trans (le_max_left _ _))
          rw [Nat.cast_sub hle_ba]
          have hlo : (A.start k : ℝ) - κ k ≤ (a_k k : ℝ) := by
            rw [Nat.cast_min]
            exact le_min (by linarith [(abs_lt.mp hk.1).1, (abs_lt.mp hk.1).2])
              (by linarith [(abs_lt.mp hk.1).1])
          have hhi : (b_k k : ℝ) ≤ (A.stop k : ℝ) + κ k := by
            rw [Nat.cast_max]
            exact max_le (by linarith [(abs_lt.mp hk.2).1, (abs_lt.mp hk.2).2])
              (by linarith [(abs_lt.mp hk.2).2])
          linarith
        have hsum1 : ∑ k : Fin A.K, ((b_k k - a_k k : ℕ) : ℝ) ≤
            ∑ k : Fin A.K, (((A.stop k : ℝ) - (A.start k : ℝ)) + 2 * κ k) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
        rw [Finset.sum_add_distrib, ← Finset.sum_congr rfl fun k _ ↦
          Nat.cast_sub (A.lt_of k).le] at hsum1
        rw [show ∑ k : Fin A.K, ((A.stop k - A.start k : ℕ) : ℝ) = (A.totalLength : ℝ) by
          rw [← Nat.cast_sum, AnomalyPartition.totalLength_def]] at hsum1
        linarith [hlen.htotal.le]
      have hdiv6 : ((n : ℝ) / 6) / (P : ℝ) = (1 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) := by ring
      linarith [div_le_div_of_nonneg_right hsum_ba hP_pos.le]
  have hnonanom_ge : (5 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) - (2 * (A.K : ℝ) + 1) ≤
      (((seasonIndices n P Ahat p).filter fun i ↦ ¬ A.mem i).card : ℝ) := by
    let G := (seasonIndices n P Ahat p).filter fun i ↦ ¬ A.mem i
    let U := (rawSeasonIndices n P p).filter fun i ↦ A.mem i ∨ Ahat.mem i
    have hsub_gu : rawSeasonIndices n P p ⊆ G ∪ U := fun i hi ↦ by
      by_cases h : A.mem i ∨ Ahat.mem i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
      · push Not at h; exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨(mem_seasonIndices Ahat p i).mpr ⟨h.2, (Finset.mem_filter.mp hi).2⟩, h.1⟩)
    have hcard_r : ((n / P : ℕ) : ℝ) ≤ (G.card : ℝ) + (U.card : ℝ) := by
      exact_mod_cast (card_rawSeasonIndices_bounds n P p).1.trans
        ((Finset.card_le_card hsub_gu).trans (Finset.card_union_le G U))
    have : (n : ℝ) / (P : ℝ) - 1 ≤ ((n / P : ℕ) : ℝ) := sub_le_iff_le_add.mpr <|
      (div_le_iff₀ hP_pos).mpr (by
        have hdm : (n : ℝ) = (P : ℝ) * ((n / P : ℕ) : ℝ) + ((n % P : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod n P).symm
        have hlt : ((n % P : ℕ) : ℝ) < (P : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n (NeZero.pos P))
        linarith)
    linarith
  exact ⟨hnonanom_ge.trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)), hraw0_le, hrawp_le,
    hanom_le_8, by linarith [div_nonneg (Nat.cast_nonneg n) hP_pos.le], hnonanom_ge⟩

lemma abs_sum_seasonIndices_sub_zero_le {n P : ℕ} [NeZero P]
    {A Ahat : AnomalyPartition n} (_hK_le : Ahat.K ≤ A.K) (p : Fin P)
    (g : Fin n → ℝ) (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1)
    (hgA : ∀ i j : Fin n, (∀ k : Fin A.K, (A.start k ≤ i.1 ∧ i.1 < A.stop k) ↔
      (A.start k ≤ j.1 ∧ j.1 < A.stop k)) → g i = g j) :
    |(∑ i ∈ seasonIndices n P Ahat p, g i) - (∑ i ∈ seasonIndices n P Ahat 0, g i)| ≤
      4 * (A.K : ℝ) + 1 := by
  classical
  let ip := seasonPos n P p; let i0 := seasonPos n P 0
  let rem := seasonIndices n P Ahat p \ Finset.univ.image ip
  have hip_sub : Finset.univ.image ip ⊆ rawSeasonIndices n P p := fun i hi ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi; simp [ip, rawSeasonIndices, seasonIndex_seasonPos]
  have hrem_card : rem.card ≤ 1 := by
    have hsub : rem ⊆ rawSeasonIndices n P p \ Finset.univ.image ip :=
      Finset.sdiff_subset_sdiff (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((mem_seasonIndices (P := P) Ahat p i).mp hi).2⟩)
        (Finset.Subset.rfl : Finset.univ.image ip ⊆ Finset.univ.image ip)
    have hdiff := Finset.card_sdiff_add_card_inter (rawSeasonIndices n P p) (Finset.univ.image ip)
    rw [Finset.inter_eq_right.mpr hip_sub, Finset.card_image_of_injective _
      (seasonPos_injective n P p), Finset.card_univ, Fintype.card_fin] at hdiff
    have h1 := Finset.card_le_card hsub
    have h2 := (card_rawSeasonIndices_bounds n P p).2
    omega
  let term (q : Fin P) (m : Fin (n / P)) : ℝ :=
    if ¬ Ahat.mem (seasonPos n P q m) then g (seasonPos n P q m) else 0
  have hsum0 : ∑ i ∈ seasonIndices n P Ahat 0, g i = ∑ m, term 0 m := by
    rw [show seasonIndices n P Ahat 0 = (rawSeasonIndices n P 0).filter fun i ↦ ¬ Ahat.mem i by
        ext i; simp [mem_seasonIndices, rawSeasonIndices, and_comm], rawSeasonIndices_zero_eq,
      Finset.sum_filter, Finset.sum_image fun _ _ _ _ h ↦ seasonPos_injective n P 0 h]
  have hsump : ∑ i ∈ seasonIndices n P Ahat p, g i = (∑ m, term p m) + ∑ i ∈ rem, g i := by
    rw [show seasonIndices n P Ahat p = ((Finset.univ.image ip).filter fun i ↦ ¬ Ahat.mem i) ∪
        rem by
      ext i; simp only [rem, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      refine ⟨fun hi ↦ by by_cases hm : i ∈ Finset.univ.image ip <;>
          simp [hm, (mem_seasonIndices Ahat p i).mp hi |>.1, hi], ?_⟩
      rintro (⟨hm, hna⟩ | ⟨hi, _⟩)
      · exact (mem_seasonIndices Ahat p i).mpr ⟨hna, (Finset.mem_filter.mp (hip_sub hm)).2⟩
      · exact hi,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ hi hr ↦
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mp hi).1), Finset.sum_filter,
      Finset.sum_image fun _ _ _ _ h ↦ seasonPos_injective n P p h]
  let hit (t : ℕ) : Finset (Fin (n / P)) := Finset.univ.filter fun m ↦ (ip m).1 < t ∧ t ≤ (i0 m).1
  have hhit_le : ∀ t, (hit t).card ≤ 1 := fun t ↦ Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ by
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, ip, i0, seasonPos,
      Fin.val_zero, ↓reduceIte] at hm₁ hm₂
    rcases lt_trichotomy m₁.1 m₂.1 with hlt | heq | hgt
    · have := Nat.succ_mul m₁.1 P; have := Nat.mul_le_mul_right P hlt
      split_ifs at hm₁ hm₂ <;> omega
    · exact Fin.ext heq
    · have := Nat.succ_mul m₂.1 P; have := Nat.mul_le_mul_right P hgt
      split_ifs at hm₁ hm₂ <;> omega
  let hits {K} (s e : Fin K → ℕ) := Finset.univ.biUnion fun k ↦ hit (s k) ∪ hit (e k)
  have hhits : ∀ {K} (s e : Fin K → ℕ), (hits s e).card ≤ 2 * K := fun s e ↦
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun k _ ↦ (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hhit_le _) (hhit_le _))).trans (by simp [Nat.mul_comm]))
  let badM := hits A.start A.stop ∪ hits Ahat.start Ahat.stop
  have hbad_card : badM.card ≤ 4 * A.K := by
    have := (Finset.card_union_le _ _).trans (Nat.add_le_add (hhits A.start A.stop)
      (hhits Ahat.start Ahat.stop)); change badM.card ≤ _ at this; omega
  have hsum_diff : |(∑ m, term p m) - (∑ m, term 0 m)| ≤ 4 * (A.K : ℝ) := by
    rw [← Finset.sum_sub_distrib, show ∑ m, (term p m - term 0 m) =
        ∑ m ∈ badM, (term p m - term 0 m) from (Finset.sum_subset (Finset.subset_univ _)
          fun m _ hm ↦ sub_eq_zero.mpr (by
            have hle_m : (ip m).1 ≤ (i0 m).1 := by
              dsimp only [ip, i0, seasonPos]; simp only [Fin.val_zero, ↓reduceIte]
              split_ifs <;> omega
            simp only [badM, hits, hit, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
              true_and, Finset.mem_filter, not_or, not_exists] at hm
            have hAhat_iff : Ahat.mem (ip m) ↔ Ahat.mem (i0 m) := by
              simp only [AnomalyPartition.mem_def]
              refine exists_congr fun k ↦ ?_
              have h1 := (hm.2 k).1; have h2 := (hm.2 k).2; omega
            by_cases ha : Ahat.mem (ip m)
            · exact (ite_eq_right (not_not_intro ha)).trans
                (ite_eq_right (not_not_intro (hAhat_iff.mp ha))).symm
            · simp only [term]; rw [ite_eq_left ha, ite_eq_left (mt hAhat_iff.mpr ha)]
              refine hgA _ _ fun k ↦ ?_
              have h1 := (hm.1 k).1; have h2 := (hm.1 k).2
              dsimp only [ip, i0] at hle_m h1 h2; omega)).symm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun m _ ↦ by
        have ht : ∀ q, 0 ≤ term q m ∧ term q m ≤ 1 := fun q ↦ by
          by_cases ha : Ahat.mem (seasonPos n P q m) <;> simp [term, ha, hg0 _, hg1 _]
        exact abs_le.mpr ⟨by linarith [ht p, ht 0], by linarith [ht p, ht 0]⟩).trans
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hbad_card))
  have hrem_abs : |∑ i ∈ rem, g i| ≤ 1 :=
    (abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hg0 i)).symm ▸
      (Finset.sum_le_sum fun i _ ↦ hg1 i).trans (by simpa using hrem_card)
  rw [hsump, hsum0, add_sub_right_comm]; exact (abs_add_le _ _).trans (by linarith)

end SeasonCardinality

/-! ### Part 3: Sample Median Properties and Indicator Hoeffding Bounds -/

section MedianAndHoeffding

/-- Embedding indexing elements of `S : Finset (Fin n)` by `Fin S.card`. -/
noncomputable def idxOf {n : ℕ} (S : Finset (Fin n)) (k : Fin S.card) : Fin n :=
  ((Fintype.equivFin S).symm (k.cast (Fintype.card_coe S).symm)).1

lemma medianSeasonParam_eq_of_pos {n P : ℕ} [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) (p : Fin P) (hc : 0 < (seasonIndices n P Ahat p).card) :
    have : NeZero (seasonIndices n P Ahat p).card := ⟨hc.ne'⟩; medianSeasonParam z Ahat p =
      centralSampleMedian (fun k : Fin (seasonIndices n P Ahat p).card ↦
        z (idxOf (seasonIndices n P Ahat p) k)) :=
  medianSeasonParam_def z Ahat p ▸ dite_eq_left_of_eq_true (eq_true hc)

lemma medianSeasonParam_add_const_on {n P : ℕ} [NeZero P] {z z' : Fin n → ℝ}
    {Ahat : AnomalyPartition n} {p : Fin P} {c : ℝ} (hc : 0 < (seasonIndices n P Ahat p).card)
    (h : ∀ i ∈ seasonIndices n P Ahat p, z' i = z i + c) :
    medianSeasonParam z' Ahat p = medianSeasonParam z Ahat p + c := by
  have : NeZero (seasonIndices n P Ahat p).card := ⟨hc.ne'⟩
  rw [medianSeasonParam_eq_of_pos z' Ahat p hc, medianSeasonParam_eq_of_pos z Ahat p hc,
    show (fun k : Fin (seasonIndices n P Ahat p).card ↦ z' (idxOf _ k)) =
      (fun k ↦ z (idxOf _ k) + c) from
        funext fun k ↦ h _ ((Fintype.equivFin _).symm (k.cast (Fintype.card_coe _).symm)).2]
  exact centralSampleMedian_add_const _ c

lemma abs_medianSeasonParam_sub_le {n P : ℕ} [NeZero P] {z₁ z₂ : Fin n → ℝ}
    {Ahat : AnomalyPartition n} {p : Fin P} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ seasonIndices n P Ahat p, |z₁ i - z₂ i| ≤ B) :
    |medianSeasonParam z₁ Ahat p - medianSeasonParam z₂ Ahat p| ≤ B := by
  by_cases hc : 0 < (seasonIndices n P Ahat p).card
  · have mono : ∀ {u v : Fin n → ℝ}, (∀ i ∈ seasonIndices n P Ahat p, u i ≤ v i) →
        medianSeasonParam u Ahat p ≤ medianSeasonParam v Ahat p := fun {u v} huv ↦ by
      have : NeZero (seasonIndices n P Ahat p).card := ⟨hc.ne'⟩
      rw [medianSeasonParam_eq_of_pos u Ahat p hc, medianSeasonParam_eq_of_pos v Ahat p hc]
      exact centralSampleMedian_mono fun k ↦
        huv _ ((Fintype.equivFin _).symm (k.cast (Fintype.card_coe _).symm)).2
    have h1 := mono (u := z₁) (v := fun i ↦ z₂ i + B) fun i hi ↦
      by linarith [(abs_sub_le_iff.mp (h i hi)).1]
    have h2 := mono (u := z₂) (v := fun i ↦ z₁ i + B) fun i hi ↦
      by linarith [(abs_sub_le_iff.mp (h i hi)).2]
    rw [medianSeasonParam_add_const_on hc fun _ _ ↦ rfl] at h1 h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · simp [medianSeasonParam_def, hc, hB]

private lemma card_filter_equivFin {n : ℕ} (S : Finset (Fin n)) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun k : Fin S.card ↦ P (idxOf S k)).card = (S.filter P).card := by
  let e := Fintype.equivFin S; refine Finset.card_bij (fun k _ ↦ idxOf S k)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨(e.symm _).2, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (e.symm.injective (Subtype.ext h))))
    fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  exact ⟨(e ⟨j, hj.1⟩).cast (Fintype.card_coe S), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [idxOf, e] using hj.2⟩, by simp [idxOf, e]⟩

lemma medianSeasonParam_le_of_half_lt_count {n P : ℕ} [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) (p : Fin P) (t : ℝ)
    (hcount : ((seasonIndices n P Ahat p).card : ℝ) / 2 <
      (((seasonIndices n P Ahat p).filter fun j ↦ z j ≤ t).card : ℝ)) :
    medianSeasonParam z Ahat p ≤ t := by
  let Vp := seasonIndices n P Ahat p; have hpos : 0 < Vp.card := by
    exact_mod_cast (show (0 : ℝ) < (Vp.card : ℝ) by
      linarith [Nat.cast_le (α := ℝ).mpr (Finset.card_filter_le Vp (fun j ↦ z j ≤ t))])
  have : NeZero Vp.card := ⟨hpos.ne'⟩
  rw [medianSeasonParam_eq_of_pos z Ahat p hpos, centralSampleMedian_def]
  have hcnt : Vp.card / 2 <
      (Finset.univ.filter fun k : Fin Vp.card ↦ z (idxOf Vp k) ≤ t).card := by
    rw [card_filter_equivFin Vp (fun j ↦ z j ≤ t)]
    have : Vp.card < 2 * (Vp.filter fun j ↦ z j ≤ t).card := by
      exact_mod_cast (show (Vp.card : ℝ) < 2 * ((Vp.filter fun j ↦ z j ≤ t).card : ℝ) by linarith)
    omega
  have hc : ∀ k : Fin Vp.card, k.1 ≤ Vp.card / 2 →
      TauCeti.orderStatistic k (fun k ↦ z (idxOf Vp k)) ≤ t := fun k hk ↦
    (TauCeti.orderStatistic_le_iff _ _ _).mpr (Nat.lt_of_le_of_lt hk hcnt)
  have hlo : (Vp.card - 1) / 2 < Vp.card := by dsimp only [Vp] at hpos ⊢; omega
  have hhi : Vp.card / 2 < Vp.card := by dsimp only [Vp] at hpos ⊢; omega
  linarith [hc ⟨(Vp.card - 1) / 2, hlo⟩ (Nat.div_le_div_right (by omega)),
    hc ⟨Vp.card / 2, hhi⟩ le_rfl]

lemma le_medianSeasonParam_of_lt_count {n P : ℕ} [NeZero P] (z : Fin n → ℝ)
    (Ahat : AnomalyPartition n) (p : Fin P) (t : ℝ)
    (hpos : 0 < (seasonIndices n P Ahat p).card)
    (hcount : ((seasonIndices n P Ahat p).filter fun j ↦ z j < t).card ≤
      ((seasonIndices n P Ahat p).card - 1) / 2) :
    t ≤ medianSeasonParam z Ahat p := by
  let Vp := seasonIndices n P Ahat p; have : NeZero Vp.card := ⟨hpos.ne'⟩
  rw [medianSeasonParam_eq_of_pos z Ahat p hpos, centralSampleMedian_def]
  have hc : ∀ k : Fin Vp.card, (Vp.card - 1) / 2 ≤ k.1 →
      t ≤ TauCeti.orderStatistic k (fun k ↦ z (idxOf Vp k)) := fun k hk ↦ by
    rw [← not_lt, TauCeti.orderStatistic_lt_iff, card_filter_equivFin Vp (fun j ↦ z j < t)]
    exact not_lt_of_ge (hcount.trans hk)
  have hlo : (Vp.card - 1) / 2 < Vp.card := by dsimp only [Vp] at hpos ⊢; omega
  have hhi : Vp.card / 2 < Vp.card := by dsimp only [Vp] at hpos ⊢; omega
  linarith [hc ⟨(Vp.card - 1) / 2, hlo⟩ le_rfl,
    hc ⟨Vp.card / 2, hhi⟩ (Nat.div_le_div_right (by omega))]

lemma measurable_medianSeasonParam {Ω : Type*} [MeasurableSpace Ω] {n P : ℕ} [NeZero P]
    {Z : Ω → Fin n → ℝ} (hZ : ∀ i : Fin n, Measurable fun ω ↦ Z ω i)
    (Ahat : AnomalyPartition n) (p : Fin P) :
    Measurable fun ω ↦ medianSeasonParam (Z ω) Ahat p := by
  by_cases hc : 0 < (seasonIndices n P Ahat p).card
  · have : NeZero (seasonIndices n P Ahat p).card := ⟨hc.ne'⟩
    simp_rw [medianSeasonParam_eq_of_pos _ Ahat p hc]
    exact measurable_centralSampleMedian.comp (measurable_pi_iff.mpr fun _ ↦ hZ _)
  · rw [show (fun ω ↦ medianSeasonParam (Z ω) Ahat p) = fun _ ↦ 0 from funext fun ω ↦ by
      rw [medianSeasonParam_def]; exact dite_eq_right fun h ↦ absurd h hc]; exact measurable_const

lemma measurable_median_add {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {n P : ℕ} [NeZero P] (model : STADNoiseModel μP n) (a : Fin n → ℝ)
    (Ahat : AnomalyPartition n) (p : Fin P) :
    Measurable fun ω ↦ medianSeasonParam (fun j ↦ a j + model.ε ω j) Ahat p :=
  measurable_medianSeasonParam (fun j ↦ measurable_const.add (model.hmeas j)) Ahat p

lemma indicator_sum_hoeffding {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (model : STADNoiseModel μP n)
    (S : Finset (Fin n)) (E : Fin n → Set ℝ) (hE : ∀ j, MeasurableSet (E j)) {η : ℝ}
    (hη : 0 < η) :
    μP.real {ω | η ≤ (∑ j ∈ S, (E j).indicator (fun _ ↦ (1 : ℝ)) (model.ε ω j)) -
        ∑ j ∈ S, μP.real {ω | model.ε ω j ∈ E j}} ≤ Real.exp (-2 * η ^ 2 / (S.card : ℝ)) ∧
    μP.real {ω | η ≤ (∑ j ∈ S, μP.real {ω | model.ε ω j ∈ E j}) -
        ∑ j ∈ S, (E j).indicator (fun _ ↦ (1 : ℝ)) (model.ε ω j)} ≤
      Real.exp (-2 * η ^ 2 / (S.card : ℝ)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [show {ω : Ω | η ≤ 0} = ∅ by ext ω; simp [not_le.mpr hη]]
  · have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    let X : Fin n → Ω → ℝ := fun j ω ↦ (E j).indicator (fun _ ↦ (1 : ℝ)) (model.ε ω j)
    have hX_meas : ∀ j : Fin n, Measurable (X j) := fun j ↦
      (measurable_const.indicator (hE j)).comp (model.hmeas j)
    have hX_exp : ∀ j : Fin n, μP[X j] = μP.real {ω | model.ε ω j ∈ E j} := fun j ↦ by
      change ∫ ω, ((fun ω' ↦ model.ε ω' j) ⁻¹' E j).indicator (1 : Ω → ℝ) ω ∂μP = _
      rw [integral_indicator_one ((hE j).preimage (model.hmeas j))]; rfl
    let Y : Fin n → Ω → ℝ := fun j ω ↦ X j ω - μP[X j]; have hY_indep : iIndepFun Y μP :=
      model.hindep.comp _ fun j ↦ (measurable_const.indicator (hE j)).sub measurable_const
    have hc_eq : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; simp; norm_num
    have hY_subG : ∀ j ∈ S, HasSubgaussianMGF (Y j) (1 / 4 : ℝ≥0) μP := fun j _ ↦ by
      rw [← hc_eq]; refine hasSubgaussianMGF_of_mem_Icc (hX_meas j).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [X]; by_cases hm : model.ε ω j ∈ E j <;> simp [hm])
    have hexp_rw : -η ^ 2 / (2 * ↑(∑ _j ∈ S, (1 / 4 : ℝ≥0))) = -2 * η ^ 2 / (S.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; push_cast; field_simp [hScard_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG hη.le
      rw [hexp_rw] at hb; convert hb using 2; ext ω
      simp only [Set.mem_ofPred_eq, Y, X, Finset.sum_sub_distrib, hX_exp]
    · have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        (hY_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
        (fun j hj ↦ (hY_subG j hj).neg) hη.le
      rw [hexp_rw] at hb; convert hb using 2; ext ω
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Y, X, hX_exp, Finset.sum_sub_distrib,
        neg_sub]

end MedianAndHoeffding

/-! ### Part 4: Reference Median Tail & Anticoncentration (`Lemma 23` & `Lemma 24`) -/

section TildeQBounds

/-- Reference median `q̃ = median({a_j + ε_j : j ∈ V_0})` (`eq:definitionTildeq`). -/
noncomputable def tildeQ {n : ℕ} (P : ℕ) [NeZero P] (A : AnomalyPartition n) (μ : Fin A.K → ℝ)
    (Ahat : AnomalyPartition n) (ε : Fin n → ℝ) : ℝ :=
  medianSeasonParam (fun j ↦ A.signal μ j + ε j) Ahat (0 : Fin P)

lemma tildeQ_def {n : ℕ} (P : ℕ) [NeZero P] (A : AnomalyPartition n) (μ : Fin A.K → ℝ)
    (Ahat : AnomalyPartition n) (ε : Fin n → ℝ) :
    tildeQ P A μ Ahat ε =
      medianSeasonParam (fun j ↦ A.signal μ j + ε j) Ahat (0 : Fin P) := by rfl

private lemma subset_orderStat_tail_prob {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n P : ℕ} (model : STADNoiseModel μP n)
    (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (S : Finset (Fin n)) (k : Fin S.card)
    (hk_lo : S.card ≤ 2 * (k.1 + 1)) (hk_hi : 2 * k.1 ≤ S.card)
    (hG_ge : (5 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) - (2 * (A.K : ℝ) + 2) ≤
      ((S.filter fun j ↦ ¬ A.mem j).card : ℝ))
    (hG_le : ((S.filter fun j ↦ ¬ A.mem j).card : ℝ) ≤ (n : ℝ) / (P : ℝ))
    (hB_le : ((S.filter A.mem).card : ℝ) ≤ (1 / 8 : ℝ) * ((n : ℝ) / (P : ℝ)) + 2 * (A.K : ℝ))
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ)) :
    let stat : Ω → ℝ := fun ω ↦ TauCeti.orderStatistic k
      (fun r : Fin S.card ↦ A.signal μ (idxOf S r) + model.ε ω (idxOf S r))
    μP.real {ω | (3 / 4 : ℝ) * model.σ₀ < stat ω} ≤ Real.exp (-((n : ℝ) / (P : ℝ)) / 2592) ∧
      μP.real {ω | stat ω < -(3 / 4 : ℝ) * model.σ₀} ≤
        Real.exp (-((n : ℝ) / (P : ℝ)) / 2592) := by
  classical
  intro stat; have hσ₀ := model.hσ₀; have hK_nn : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
  let G := S.filter fun j ↦ ¬ A.mem j; let B := S.filter A.mem
  have hS_r : (S.card : ℝ) = (G.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast ((congrArg Finset.card (show S = G ∪ B by
      ext j; simp only [G, B, Finset.mem_union, Finset.mem_filter]; tauto)).trans
        (Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)))
  have hG_pos : 0 < (G.card : ℝ) := by linarith
  let η : ℝ := (1 / 36 : ℝ) * ((n : ℝ) / (P : ℝ)); have hη_pos : 0 < η := by dsimp [η]; linarith
  have hexp_le : Real.exp (-2 * η ^ 2 / (G.card : ℝ)) ≤ Real.exp (-((n : ℝ) / (P : ℝ)) / 2592) :=
    Real.exp_le_exp.mpr (by
      rw [div_le_div_iff₀ hG_pos (by norm_num)]; dsimp [η]
      nlinarith [sq_nonneg ((n : ℝ) / (P : ℝ))])
  refine ⟨?_, ?_⟩
  · refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μP _)).trans
      ((indicator_sum_hoeffding model G (fun _ ↦ Set.Iic ((3 / 4 : ℝ) * model.σ₀))
        (fun _ ↦ measurableSet_Iic) hη_pos).2.trans hexp_le)
    have hnot := not_le.mpr (by simpa using hω)
    rw [TauCeti.orderStatistic_le_iff] at hnot
    have hce1 : (Finset.univ.filter fun k : Fin S.card ↦
        A.signal μ (idxOf S k) + model.ε ω (idxOf S k) ≤ (3 / 4 : ℝ) * model.σ₀).card =
        (S.filter fun j ↦ A.signal μ j + model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀).card := by
      convert card_filter_equivFin S (fun j ↦ A.signal μ j + model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀)
    rw [hce1] at hnot
    have hcard_g : 2 * ((G.filter fun j ↦ model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀).card : ℝ) ≤
        (S.card : ℝ) := by
      have hsub := Nat.cast_le (α := ℝ).mpr <| Finset.card_le_card
        (show (G.filter fun j ↦ model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀) ⊆
            S.filter fun j ↦ A.signal μ j + model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀ from
          fun j hj ↦ by
            simp only [G, Finset.mem_filter] at hj ⊢
            rw [A.signal_of_not_mem μ hj.1.2, zero_add]; exact ⟨hj.1.1, hj.2⟩)
      have hSc : 2 * ((S.filter fun j ↦ A.signal μ j + model.ε ω j ≤
          (3 / 4 : ℝ) * model.σ₀).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast (by have := Nat.le_of_not_lt hnot; omega :
          2 * (S.filter fun j ↦ A.signal μ j + model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀).card ≤
            S.card)
      linarith
    have hsum_exp : (17 / 24 : ℝ) * (G.card : ℝ) ≤
        ∑ j ∈ G, μP.real {ω | model.ε ω j ∈ Set.Iic ((3 / 4 : ℝ) * model.σ₀)} :=
      (by simp [mul_comm] : _ = ∑ _j ∈ G, (17 / 24 : ℝ)).trans_le (Finset.sum_le_sum fun j _ ↦ by
        change _ ≤ μP.real {ω | model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀}
        rw [noise_prob_le_eq_cdf model j, mul_div_cancel_right₀ _ hσ₀.ne']
        exact cdf_three_quarters_ge)
    have hind_hi : ∑ j ∈ G, (Set.Iic ((3 / 4 : ℝ) * model.σ₀)).indicator (fun _ ↦ (1 : ℝ))
        (model.ε ω j) = ((G.filter fun j ↦ model.ε ω j ≤ (3 / 4 : ℝ) * model.σ₀).card : ℝ) := by
      simp [Set.indicator_apply, Set.mem_Iic, Finset.sum_boole]
    simp only [Set.mem_ofPred_eq]; dsimp only [η] at *; linarith [hB_le, hG_ge, hnP]
  · refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μP _)).trans
      ((indicator_sum_hoeffding model G (fun _ ↦ Set.Iic (-(3 / 4 : ℝ) * model.σ₀))
        (fun _ ↦ measurableSet_Iic) hη_pos).1.trans hexp_le)
    have hlt : TauCeti.orderStatistic k (fun r : Fin S.card ↦
        A.signal μ (idxOf S r) + model.ε ω (idxOf S r)) < -(3 / 4 : ℝ) * model.σ₀ := hω
    rw [TauCeti.orderStatistic_lt_iff] at hlt
    have hlt_le := Finset.card_le_card (show (Finset.univ.filter fun r : Fin S.card ↦
        A.signal μ (idxOf S r) + model.ε ω (idxOf S r) < -(3 / 4 : ℝ) * model.σ₀) ⊆
      Finset.univ.filter fun r : Fin S.card ↦
        A.signal μ (idxOf S r) + model.ε ω (idxOf S r) ≤ -(3 / 4 : ℝ) * model.σ₀ from
          fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.le⟩)
    have hce2 : (Finset.univ.filter fun r : Fin S.card ↦
        A.signal μ (idxOf S r) + model.ε ω (idxOf S r) ≤ -(3 / 4 : ℝ) * model.σ₀).card =
        (S.filter fun j ↦ A.signal μ j + model.ε ω j ≤ -(3 / 4 : ℝ) * model.σ₀).card := by
      convert card_filter_equivFin S (fun j ↦ A.signal μ j + model.ε ω j ≤ -(3 / 4 : ℝ) * model.σ₀)
    rw [hce2] at hlt_le
    have hS_cnt : (S.card : ℝ) ≤ 2 * ((G.filter fun j ↦ model.ε ω j ≤
        -(3 / 4 : ℝ) * model.σ₀).card : ℝ) + 2 * (B.card : ℝ) := by
      have h1 : (S.card : ℝ) ≤ 2 * ((S.filter fun j ↦ A.signal μ j + model.ε ω j ≤
          -(3 / 4 : ℝ) * model.σ₀).card : ℝ) := by
        exact_mod_cast (by have := hlt.trans_le hlt_le; omega :
          S.card ≤ 2 * (S.filter fun j ↦ A.signal μ j + model.ε ω j ≤
            -(3 / 4 : ℝ) * model.σ₀).card)
      have h2 : ((S.filter fun j ↦ A.signal μ j + model.ε ω j ≤
          -(3 / 4 : ℝ) * model.σ₀).card : ℝ) ≤ ((G.filter fun j ↦ model.ε ω j ≤
            -(3 / 4 : ℝ) * model.σ₀).card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card fun j hj ↦ by
          simp only [G, B, Finset.mem_union, Finset.mem_filter] at hj ⊢; by_cases hAm : A.mem j
          · exact Or.inr ⟨hj.1, hAm⟩
          · rw [A.signal_of_not_mem μ hAm, zero_add] at hj
            exact Or.inl ⟨⟨hj.1, hAm⟩, hj.2⟩).trans (Finset.card_union_le _ _)
      linarith
    have hsum_exp : ∑ j ∈ G, μP.real {ω | model.ε ω j ∈ Set.Iic (-(3 / 4 : ℝ) * model.σ₀)} ≤
        (7 / 24 : ℝ) * (G.card : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (7 / 24 : ℝ)) fun j _ ↦ by
        change μP.real {ω | model.ε ω j ≤ -(3 / 4 : ℝ) * model.σ₀} ≤ _
        rw [noise_prob_le_eq_cdf model j, mul_div_cancel_right₀ _ hσ₀.ne',
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
        linarith [cdf_three_quarters_ge]).trans_eq (by simp [mul_comm])
    have hind_lo : ∑ j ∈ G, (Set.Iic (-(3 / 4 : ℝ) * model.σ₀)).indicator (fun _ ↦ (1 : ℝ))
        (model.ε ω j) = ((G.filter fun j ↦ model.ε ω j ≤ -(3 / 4 : ℝ) * model.σ₀).card : ℝ) := by
      simp [Set.indicator_apply, Set.mem_Iic, Finset.sum_boole]
    simp only [Set.mem_ofPred_eq]; dsimp only [η] at *; linarith [hB_le, hG_ge, hnP]

/-- Exponential two-sided tail bound for `|tildeQ|` (`Lemma 23` core bound):
`P(|q̃| > (3 / 4) * σ₀) ≤ 2 * exp (- (n / P) / 2592)`. -/
theorem lemma_boundTildeq_abs {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (P : ℕ) [NeZero P] (model : STADNoiseModel μP n)
    {A Ahat : AnomalyPartition n} (μ : Fin A.K → ℝ) {κ : Fin A.K → ℝ}
    (hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ)) :
    μP.real {ω | (3 / 4 : ℝ) * model.σ₀ < |tildeQ P A μ Ahat (model.ε ω)|} ≤
      2 * Real.exp (-((n : ℝ) / (P : ℝ)) / 2592) := by
  have hK_nn : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
  have hsz := lemma_sizeOfV0 P hAhat hlen hκ 0; let V0 := seasonIndices n P Ahat 0
  have hV0_pos : 0 < V0.card := by
    exact_mod_cast (show (0 : ℝ) < (V0.card : ℝ) by linarith [hsz.1])
  have hG_le : ((V0.filter fun j ↦ ¬ A.mem j).card : ℝ) ≤ (n : ℝ) / (P : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hsz.2.1
  have hG_ge : (5 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) - (2 * (A.K : ℝ) + 2) ≤
      ((V0.filter fun j ↦ ¬ A.mem j).card : ℝ) := by linarith [hsz.2.2.2.2.2]
  have h1 := subset_orderStat_tail_prob model A μ V0 ⟨(V0.card - 1) / 2, by omega⟩
    (by dsimp; omega) (by dsimp; omega) hG_ge hG_le hsz.2.2.2.1 hnP
  have h2 := subset_orderStat_tail_prob model A μ V0 ⟨V0.card / 2, by omega⟩
    (by dsimp; omega) (by dsimp; omega) hG_ge hG_le hsz.2.2.2.1 hnP
  have : NeZero V0.card := ⟨hV0_pos.ne'⟩
  let xV : Ω → Fin V0.card → ℝ := fun ω r ↦ A.signal μ (idxOf V0 r) + model.ε ω (idxOf V0 r)
  have hunion : {ω | (3 / 4 : ℝ) * model.σ₀ < |tildeQ P A μ Ahat (model.ε ω)|} ⊆
      {ω | (3 / 4 : ℝ) * model.σ₀ < TauCeti.orderStatistic ⟨V0.card / 2, by omega⟩ (xV ω)} ∪
      {ω | TauCeti.orderStatistic ⟨(V0.card - 1) / 2, by omega⟩ (xV ω) <
        -(3 / 4 : ℝ) * model.σ₀} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, tildeQ_def] at hω ⊢
    rw [medianSeasonParam_eq_of_pos _ Ahat (0 : Fin P) hV0_pos, centralSampleMedian_def] at hω
    have hle : TauCeti.orderStatistic ⟨(V0.card - 1) / 2, by omega⟩ (xV ω) ≤
        TauCeti.orderStatistic ⟨V0.card / 2, by omega⟩ (xV ω) := by
      rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort (xV ω) (Fin.mk_le_mk.mpr (by omega))
    exact hω.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  exact (measureReal_mono hunion (measure_ne_top μP _)).trans
    (((measureReal_union_le _ _).trans (add_le_add h2.1 h1.2)).trans_eq (by ring))

private lemma two_mul_exp_tail_le {n P : ℕ} [NeZero P]
    (hn : 8 * (2592 * (P : ℝ)) ^ 2 ≤ (n : ℝ)) :
    2 * Real.exp (-((n : ℝ) / (P : ℝ)) / 2592) ≤ (1 / 2 : ℝ) / (n : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  let x : ℝ := ((n : ℝ) / (P : ℝ)) / 2592; have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hquad : 4 * (n : ℝ) ≤ x ^ 2 / 2 := by
    rw [show x ^ 2 / 2 = (n : ℝ) ^ 2 / (2 * (2592 * (P : ℝ)) ^ 2) by dsimp [x]; ring,
      le_div_iff₀ (by positivity)]; nlinarith
  have hexp_ge : 4 * (n : ℝ) ≤ Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx_nn]
  rw [show -((n : ℝ) / (P : ℝ)) / 2592 = -x by dsimp [x]; ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos x) hn_pos]; linarith

/-- Upper tail bound `P(q̃ > C₂₂ σ₀) ≤ C₂₃ / n` (`Lemma 23`) with
explicit constants `C₂₂ = 3 / 4 < 0.752` and `C₂₃ = 1 / 2 < 1`. -/
theorem lemma_boundTildeq {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (P : ℕ) [NeZero P] (model : STADNoiseModel μP n)
    {A Ahat : AnomalyPartition n} (μ : Fin A.K → ℝ) {κ : Fin A.K → ℝ}
    (hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    (hn : 8 * (2592 * (P : ℝ)) ^ 2 ≤ (n : ℝ)) :
    μP.real {ω | (3 / 4 : ℝ) * model.σ₀ < tildeQ P A μ Ahat (model.ε ω)} ≤
      (1 / 2 : ℝ) / (n : ℝ) :=
  (measureReal_mono (fun _ hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact lt_of_lt_of_le hω (le_abs_self _))
    (measure_ne_top μP _)).trans
    ((lemma_boundTildeq_abs P model μ hAhat hlen hκ hnP).trans (two_mul_exp_tail_le hn))

private lemma prob_between_of_indep_gaussian {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (model : STADNoiseModel μP n) (i₀ : Fin n)
    (R : Ω → ℝ) (hR_meas : Measurable R) (hR_indep : IndepFun R (fun ω ↦ model.ε ω i₀) μP)
    (hR_prob : (1 / 2 : ℝ) ≤ μP.real {ω | |R ω| ≤ (3 / 4 : ℝ) * model.σ₀})
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ (1 / 10 : ℝ) * model.σ₀) :
    (1 / 10 : ℝ) * (γ / model.σ₀) ≤
      μP.real {ω | R ω ≤ model.ε ω i₀ ∧ model.ε ω i₀ ≤ R ω + γ} := by
  have hσ₀ := model.hσ₀; let νR := μP.map R; let v : ℝ≥0 := ⟨model.σ₀ ^ 2, sq_nonneg model.σ₀⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ₀.ne' (congrArg NNReal.toReal h)
  let νE : Measure ℝ := gaussianReal 0 v
  have : IsProbabilityMeasure νR :=
    (Measure.isProbabilityMeasure_map_iff hR_meas.aemeasurable).mpr inferInstance
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + γ}
  have hS_meas : MeasurableSet S := (measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  rw [show μP.real {ω | R ω ≤ model.ε ω i₀ ∧ model.ε ω i₀ ≤ R ω + γ} = (νR.prod νE).real S by
      dsimp only [νR, νE, v]
      rw [← (model.hlaw i₀).map_eq, ← (indepFun_iff_map_prod_eq_prod_map_map hR_meas.aemeasurable
        (model.hmeas i₀).aemeasurable).mp hR_indep, Measure.real, Measure.real,
        Measure.map_apply (hR_meas.prodMk (model.hmeas i₀)) hS_meas]
      rfl, Measure.real, Measure.prod_apply hS_meas]
  let B : Set ℝ := {u | |u| ≤ (3 / 4 : ℝ) * model.σ₀}
  have hB_meas : MeasurableSet B := measurableSet_Iic.preimage measurable_norm
  have hinner : ∀ u ∈ B, ENNReal.ofReal ((1 / 5 : ℝ) * (γ / model.σ₀)) ≤ νE (Prod.mk u ⁻¹' S) :=
    fun u hu ↦ by
      rw [show Prod.mk u ⁻¹' S = Set.Icc u (u + γ) from rfl,
        ← ENNReal.ofReal_toReal (measure_ne_top νE _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change (1 / 5 : ℝ) * (γ / model.σ₀) ≤ νE.real (Set.Icc u (u + γ))
      rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv (by linarith)
        Set.Ioo_subset_Icc_self Set.Subset.rfl, sub_zero, sub_zero]
      change (1 / 5 : ℝ) * (γ / model.σ₀) ≤
        cdf (gaussianReal 0 1) ((u + γ) / Real.sqrt (model.σ₀ ^ 2)) -
          cdf (gaussianReal 0 1) (u / Real.sqrt (model.σ₀ ^ 2))
      rw [Real.sqrt_sq hσ₀.le]
      have hu_b := abs_le.mp (show |u| ≤ (3 / 4 : ℝ) * model.σ₀ from hu)
      have hd := cdf_diff_ge_one_fifth (a := u / model.σ₀) (b := (u + γ) / model.σ₀)
        (div_le_div_of_nonneg_right (by linarith) hσ₀.le)
        (by rw [le_div_iff₀ hσ₀]; linarith) (by rw [div_le_iff₀ hσ₀]; linarith)
      rwa [show (u + γ) / model.σ₀ - u / model.σ₀ = γ / model.σ₀ by ring] at hd
  have hνR_B : ENNReal.ofReal (1 / 2 : ℝ) ≤ νR B := by
    rw [Measure.map_apply hR_meas hB_meas, ← ENNReal.ofReal_toReal (measure_ne_top μP _)]
    exact ENNReal.ofReal_le_ofReal hR_prob
  have hprod_ge : ENNReal.ofReal ((1 / 10 : ℝ) * (γ / model.σ₀)) ≤
      ∫⁻ u, νE (Prod.mk u ⁻¹' S) ∂νR := calc
    ENNReal.ofReal ((1 / 10 : ℝ) * (γ / model.σ₀))
        = ENNReal.ofReal ((1 / 5 : ℝ) * (γ / model.σ₀)) * ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal ((1 / 5 : ℝ) * (γ / model.σ₀)) * νR B :=
          mul_le_mul_of_nonneg_left hνR_B bot_le
    _ = ∫⁻ _u in B, ENNReal.ofReal ((1 / 5 : ℝ) * (γ / model.σ₀)) ∂νR := by
          rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ u, νE (Prod.mk u ⁻¹' S) ∂νR :=
          (setLIntegral_mono' hB_meas hinner).trans (setLIntegral_le_lintegral B _)
  have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (by
    rw [← Measure.prod_apply hS_meas]; exact measure_ne_top _ _)).mpr hprod_ge
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Anticoncentration of `ε_1` in `[q̃, q̃ + γ]` (`Lemma 24`), holding for all `0 ≤ γ ≤ (1 / 10)
* σ₀` with universal
constant `C₂₄ = 1 / 10 > 0`, including when `P = 1` (`0 ∈ V_0`). -/
theorem lemma_boundSuccessProbability {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (P : ℕ) [NeZero P] (model : STADNoiseModel μP n)
    {A Ahat : AnomalyPartition n} (μ : Fin A.K → ℝ) {κ : Fin A.K → ℝ}
    {δ deltaTilde : ℝ} (hseg : SegmentLengthTrendAssump A μ model.σ₀ δ deltaTilde n)
    (hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    (hn : 8 * (2592 * (P : ℝ)) ^ 2 ≤ (n : ℝ))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ (1 / 10 : ℝ) * model.σ₀) :
    let i₀ : Fin n := ⟨0, by
      have : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
      exact_mod_cast (show (0 : ℝ) < (n : ℝ) from (div_pos_iff_of_pos_right this).mp (by
        have : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _; linarith))⟩
    (1 / 10 : ℝ) * (γ / model.σ₀) ≤
      μP.real {ω | tildeQ P A μ Ahat (model.ε ω) ≤ model.ε ω i₀ ∧
        model.ε ω i₀ ≤ tildeQ P A μ Ahat (model.ε ω) + γ} := by
  classical
  intro i₀; have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hK_nn : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast NeZero.pos P
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by nlinarith [sq_nonneg (P : ℝ)]
  have hsig0 : A.signal μ i₀ = 0 := A.signal_of_not_mem μ fun hm ↦ by
    obtain ⟨k, hk⟩ := (A.mem_def i₀).mp hm
    have hk_pos : 0 < A.K := Nat.pos_of_ne_zero fun hK0 ↦ by rw [hK0] at k; exact Fin.elim0 k
    have hstart0 : A.start ⟨0, hk_pos⟩ ≤ A.start k := by
      rcases eq_or_lt_of_le (Fin.mk_le_mk.mpr k.1.zero_le : ⟨0, hk_pos⟩ ≤ k) with h0 | hlt
      · exact (congrArg A.start h0).le
      · exact (A.lt_of ⟨0, hk_pos⟩).le.trans (A.start_lt_stop_of_lt hlt)
    have hmul_pos : 0 < (model.σ₀ ^ 2 / μ ⟨0, hk_pos⟩ ^ 2) *
        (Real.log n) ^ (1 + δ + deltaTilde) :=
      mul_pos (div_pos (sq_pos_of_pos model.hσ₀) (sq_pos_of_ne_zero (hseg.hμ_ne ⟨0, hk_pos⟩)))
        (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
    have hgap_lt := Nat.cast_lt.mp (sub_pos.mp (hmul_pos.trans_le (hseg.hgap_left ⟨0, hk_pos⟩)))
    rw [AnomalyPartition.gapStart_zero, AnomalyPartition.gapStop_lt A hk_pos] at hgap_lt
    have hi0_val : i₀.1 = 0 := rfl; omega
  have h2exp_le : 2 * Real.exp (-((n : ℝ) / (P : ℝ)) / 2592) ≤ 1 / 2 :=
    (two_mul_exp_tail_le hn).trans (div_le_self (by norm_num) (by linarith))
  by_cases hi₀_mem : i₀ ∈ seasonIndices n P Ahat (0 : Fin P)
  · let V0 := seasonIndices n P Ahat (0 : Fin P); let W := V0.erase i₀
    have hsz := lemma_sizeOfV0 P hAhat hlen hκ 0
    have hV0_4 : 4 ≤ V0.card := by exact_mod_cast (show (4 : ℝ) ≤ V0.card by linarith [hsz.1])
    have hW_card : W.card = V0.card - 1 := Finset.card_erase_of_mem hi₀_mem
    have hkW_lt : W.card / 2 < W.card := Nat.div_lt_self (by omega) (by decide)
    let r : Ω → ℝ := fun ω ↦ TauCeti.orderStatistic ⟨W.card / 2, hkW_lt⟩
      (fun k ↦ A.signal μ (idxOf W k) + model.ε ω (idxOf W k))
    have hr_meas : Measurable r := (TauCeti.measurable_orderStatistic _).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.add (model.hmeas _))
    let fW : (W → ℝ) → ℝ := fun v ↦ TauCeti.orderStatistic ⟨W.card / 2, hkW_lt⟩
      (fun k ↦ A.signal μ (idxOf W k) +
        v ((Fintype.equivFin W).symm (k.cast (Fintype.card_coe W).symm)))
    have hfW : Measurable fW := (TauCeti.measurable_orderStatistic _).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.add (measurable_pi_apply _))
    have hr_indep : IndepFun r (fun ω ↦ model.ε ω i₀) μP := by
      change IndepFun (fW ∘ fun ω (j : W) ↦ model.ε ω j.1)
        ((fun v : ({i₀} : Finset (Fin n)) → ℝ ↦ v ⟨i₀, Finset.mem_singleton_self i₀⟩) ∘
          fun ω (j : ({i₀} : Finset (Fin n))) ↦ model.ε ω j.1) μP
      exact (model.hindep.indepFun_finset W {i₀}
        (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase i₀ V0)) model.hmeas).comp
        hfW (measurable_pi_apply _)
    have hr_prob : (1 / 2 : ℝ) ≤ μP.real {ω | |r ω| ≤ (3 / 4 : ℝ) * model.σ₀} := by
      have hGW_ge : (5 / 6 : ℝ) * ((n : ℝ) / (P : ℝ)) - (2 * (A.K : ℝ) + 2) ≤
          ((W.filter fun j ↦ ¬ A.mem j).card : ℝ) := by
        have hVsub : ((V0.filter fun j ↦ ¬ A.mem j).card : ℝ) ≤
            ((W.filter fun j ↦ ¬ A.mem j).card : ℝ) + 1 := by
          exact_mod_cast (Finset.card_le_card
            (show (V0.filter fun j ↦ ¬ A.mem j) ⊆ insert i₀ (W.filter fun j ↦ ¬ A.mem j) from
              fun j hj ↦ by
                by_cases hji : j = i₀
                · exact Finset.mem_insert.mpr (Or.inl hji)
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨hji, (Finset.mem_filter.mp hj).1⟩,
                      (Finset.mem_filter.mp hj).2⟩)))).trans (Finset.card_insert_le _ _)
        linarith [hsz.2.2.2.2.2]
      have htail := subset_orderStat_tail_prob model A μ W ⟨W.card / 2, hkW_lt⟩
        (by dsimp only; omega) (by dsimp only; omega) hGW_ge
        ((Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans Finset.card_erase_le)).trans hsz.2.1)
        ((Nat.cast_le.mpr (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))).trans hsz.2.2.2.1) hnP
      have hc : μP.real {ω | |r ω| ≤ (3 / 4 : ℝ) * model.σ₀}ᶜ ≤ 1 / 2 :=
        (measureReal_mono (show {ω | |r ω| ≤ (3 / 4 : ℝ) * model.σ₀}ᶜ ⊆
          {ω | (3 / 4 : ℝ) * model.σ₀ < r ω} ∪ {ω | r ω < -(3 / 4 : ℝ) * model.σ₀} from
            fun _ hω ↦ by
              simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, lt_abs, Set.mem_union]
                at hω ⊢
              exact hω.imp id fun h ↦ by linarith) (measure_ne_top μP _)).trans
            ((measureReal_union_le _ _).trans (by linarith [htail.1, htail.2]))
      have hr_set : MeasurableSet {ω | |r ω| ≤ (3 / 4 : ℝ) * model.σ₀} :=
        measurableSet_le (continuous_abs.measurable.comp hr_meas) measurable_const
      rw [probReal_compl_eq_one_sub hr_set] at hc; linarith
    refine (prob_between_of_indep_gaussian model i₀ r hr_meas hr_indep hr_prob hγ₀ hγ₁).trans
      (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μP _))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    let z : Fin n → ℝ := fun j ↦ A.signal μ j + model.ε ω j
    have hz0 : z i₀ = model.ε ω i₀ := by simp [z, hsig0]
    have hr_lo : r ω ≤ z i₀ := hz0 ▸ hω.1
    have hr_le_cnt : W.card / 2 < (W.filter fun j ↦ z j ≤ r ω).card := by
      have hle : TauCeti.orderStatistic ⟨W.card / 2, hkW_lt⟩ (fun k ↦ z (idxOf W k)) ≤ r ω :=
        le_rfl
      rw [TauCeti.orderStatistic_le_iff] at hle
      have hce : (Finset.univ.filter fun k : Fin W.card ↦ z (idxOf W k) ≤ r ω).card =
          (W.filter fun j ↦ z j ≤ r ω).card := by convert card_filter_equivFin W (fun j ↦ z j ≤ r ω)
      exact hce ▸ hle
    have hr_lt_cnt : (W.filter fun j ↦ z j < r ω).card ≤ W.card / 2 := by
      have hlt : ¬ (TauCeti.orderStatistic ⟨W.card / 2, hkW_lt⟩ (fun k ↦ z (idxOf W k)) < r ω) :=
        lt_irrefl _
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hce : (Finset.univ.filter fun k : Fin W.card ↦ z (idxOf W k) < r ω).card =
          (W.filter fun j ↦ z j < r ω).card := by convert card_filter_equivFin W (fun j ↦ z j < r ω)
      rw [hce] at hlt; exact Nat.le_of_not_lt hlt
    have hmed_le : medianSeasonParam z Ahat (0 : Fin P) ≤ z i₀ := by
      refine medianSeasonParam_le_of_half_lt_count z Ahat (0 : Fin P) (z i₀) ?_
      have h1 := Finset.card_le_card (show insert i₀ (W.filter fun j ↦ z j ≤ r ω) ⊆
          V0.filter fun j ↦ z j ≤ z i₀ from fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjW
        · exact Finset.mem_filter.mpr ⟨hi₀_mem, le_rfl⟩
        · obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hjW
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hm, hz.trans hr_lo⟩)
      rw [Finset.card_insert_of_notMem fun h ↦
        Finset.notMem_erase i₀ V0 (Finset.mem_filter.mp h).1] at h1
      change (W.filter fun j ↦ z j ≤ r ω).card + 1 ≤
        (V0.filter fun j ↦ z j ≤ z i₀).card at h1
      have h2 : V0.card < 2 * (V0.filter fun j ↦ z j ≤ z i₀).card := by
        rw [hW_card] at hr_le_cnt; omega
      exact_mod_cast (by linarith [Nat.cast_lt (α := ℝ).mpr h2 |>.trans_eq (by push_cast; rfl)] :
        (V0.card : ℝ) / 2 < ((V0.filter fun j ↦ z j ≤ z i₀).card : ℝ))
    have hr_le_med : r ω ≤ medianSeasonParam z Ahat (0 : Fin P) :=
      le_medianSeasonParam_of_lt_count z Ahat (0 : Fin P) (r ω) (by change 0 < V0.card; omega)
        ((Finset.card_le_card fun j hj ↦ by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_erase.mpr ⟨by rintro rfl; linarith, hj.1⟩, hj.2⟩).trans
            (hr_lt_cnt.trans (by change W.card / 2 ≤ (V0.card - 1) / 2; rw [hW_card])))
    rw [tildeQ_def]; exact ⟨hz0 ▸ hmed_le, by linarith⟩
  · let V0 := seasonIndices n P Ahat (0 : Fin P)
    have hq_meas := measurable_median_add model (A.signal μ) Ahat (0 : Fin P)
    let Z : (V0 → ℝ) → Fin n → ℝ := fun v j ↦ if hj : j ∈ V0 then A.signal μ j + v ⟨j, hj⟩ else 0
    have hZ_meas : ∀ j : Fin n, Measurable fun v : V0 → ℝ ↦ Z v j := fun j ↦ by
      by_cases hj : j ∈ V0
      · simp only [Z, hj, ↓reduceDIte]; exact measurable_const.add (measurable_pi_apply _)
      · simp only [Z, hj, ↓reduceDIte]; exact measurable_const
    have hq_indep : IndepFun (fun ω ↦ tildeQ P A μ Ahat (model.ε ω)) (fun ω ↦ model.ε ω i₀) μP :=
      by
      convert (model.hindep.indepFun_finset V0 {i₀}
        (Finset.disjoint_singleton_right.mpr hi₀_mem) model.hmeas).comp
        (measurable_medianSeasonParam hZ_meas Ahat (0 : Fin P))
        (measurable_pi_apply (⟨i₀, Finset.mem_singleton_self i₀⟩ : ({i₀} : Finset (Fin n))))
        using 1
      · ext ω; dsimp only [Function.comp_apply, tildeQ]
        rw [medianSeasonParam_def, medianSeasonParam_def]; dsimp only
        split_ifs
        · congr 1; ext k; dsimp only [Z, idxOf]
          split_ifs with h
          · rfl
          · exact absurd ((Fintype.equivFin V0).symm (k.cast (Fintype.card_coe V0).symm)).2 h
        · rfl
      · rfl
    have hq_prob : (1 / 2 : ℝ) ≤
        μP.real {ω | |tildeQ P A μ Ahat (model.ε ω)| ≤ (3 / 4 : ℝ) * model.σ₀} := by
      have hc : μP.real {ω | |tildeQ P A μ Ahat (model.ε ω)| ≤ (3 / 4 : ℝ) * model.σ₀}ᶜ ≤
          1 / 2 := by
        rw [show {ω | |tildeQ P A μ Ahat (model.ε ω)| ≤ (3 / 4 : ℝ) * model.σ₀}ᶜ =
          {ω | (3 / 4 : ℝ) * model.σ₀ < |tildeQ P A μ Ahat (model.ε ω)|} by ext ω; simp]
        exact (lemma_boundTildeq_abs P model μ hAhat hlen hκ hnP).trans h2exp_le
      have hq_set : MeasurableSet {ω | |tildeQ P A μ Ahat (model.ε ω)| ≤ (3 / 4 : ℝ) * model.σ₀} :=
        measurableSet_le (continuous_abs.measurable.comp hq_meas) measurable_const
      rw [probReal_compl_eq_one_sub hq_set] at hc; linarith
    exact prob_between_of_indep_gaussian model i₀ _ hq_meas hq_indep hq_prob hγ₀ hγ₁
end TildeQBounds

end Papers.arxiv_2508_21128

