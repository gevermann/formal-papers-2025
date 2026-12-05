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
public import Papers.arxiv_2508_21128.SeasonalityMedian
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Seasonal Median Intervals and `L²` Estimation (`Lemma 19` and `Proposition 4`)

This module formalizes the seasonal median interval theorem (`Lemma 19`) and `L²` seasonal
estimation bounds (`Proposition 4`, both for fixed `(Ahat, R, b)` and uniformly over all baseline
shifts `b`, bounded remainders `R`, and candidate partitions `Ahat ∈ {empty} ∪ goodAnomalySet A κ`)
of `arXiv:2508.21128v1` (Section 8.6) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_21128

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

/-! ### Part 5: Seasonal Median Intervals and `L²` Estimation (`Lemma 19` & `Proposition 4`) -/

section SeasonalEstimationBounds

private lemma season_quantile_gap {n P : ℕ} [NeZero P] (A Ahat : AnomalyPartition n)
    (μ : Fin A.K → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {κ : Fin A.K → ℝ}
    (hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10 : ℝ) * σ₀) :
    ∃ q_star : ℝ, ∀ p : Fin P,
      let Vp := seasonIndices n P Ahat p
      (3 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * (u / σ₀) - (6 * (A.K : ℝ) + 2) ≤
          (∑ j ∈ Vp, cdf (gaussianReal 0 1) ((q_star + u - A.signal μ j) / σ₀)) -
            (Vp.card : ℝ) / 2 ∧
        (3 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * (u / σ₀) - (6 * (A.K : ℝ) + 2) ≤
          (Vp.card : ℝ) / 2 -
            ∑ j ∈ Vp, cdf (gaussianReal 0 1) ((q_star - u - A.signal μ j) / σ₀) := by
  classical
  have hK_nn : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
  let V0 := seasonIndices n P Ahat (0 : Fin P)
  let G0 := V0.filter fun j ↦ ¬ A.mem j; let B0 := V0.filter A.mem
  have hdisj : Disjoint G0 B0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hu : V0 = G0 ∪ B0 := by
    ext j; simp only [G0, B0, Finset.mem_union, Finset.mem_filter]; tauto
  have hV0_card : (V0.card : ℝ) = (G0.card : ℝ) + (B0.card : ℝ) := by
    exact_mod_cast (congrArg Finset.card hu).trans (Finset.card_union_of_disjoint hdisj)
  have hsz := lemma_sizeOfV0 P hAhat hlen hκ 0; have hG_nn : 0 ≤ (G0.card : ℝ) := Nat.cast_nonneg _
  let F : ℝ → ℝ := fun t ↦ ∑ j ∈ V0, cdf (gaussianReal 0 1) ((t - A.signal μ j) / σ₀)
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hF_split : ∀ t : ℝ, F t = (G0.card : ℝ) * cdf (gaussianReal 0 1) (t / σ₀) +
      ∑ j ∈ B0, cdf (gaussianReal 0 1) ((t - A.signal μ j) / σ₀) := fun t ↦ by
    dsimp only [F]; rw [hu, Finset.sum_union hdisj]; congr 1
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [A.signal_of_not_mem μ (Finset.mem_filter.mp hj).2, sub_zero]]; simp
  have hF_lo : F (-(3 / 4 : ℝ) * σ₀) ≤ (V0.card : ℝ) / 2 := by
    rw [hF_split, mul_div_cancel_right₀ _ hσ₀.ne',
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    have := mul_le_mul_of_nonneg_left (by linarith [cdf_three_quarters_ge] :
      1 - cdf (gaussianReal 0 1) (3 / 4) ≤ 7 / 24) hG_nn
    have := (Finset.sum_le_sum (s := B0) (g := fun _ ↦ (1 : ℝ)) fun j _ ↦
      cdf_le_one (gaussianReal 0 1) ((-(3 / 4 : ℝ) * σ₀ - A.signal μ j) / σ₀)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    linarith [hsz.2.2.2.1]
  have hF_hi : (V0.card : ℝ) / 2 ≤ F ((3 / 4 : ℝ) * σ₀) := by
    rw [hF_split, mul_div_cancel_right₀ _ hσ₀.ne']
    have := mul_le_mul_of_nonneg_left cdf_three_quarters_ge hG_nn
    have := Finset.sum_nonneg (s := B0) fun j _ ↦
      cdf_nonneg (gaussianReal 0 1) (((3 / 4 : ℝ) * σ₀ - A.signal μ j) / σ₀)
    linarith [hsz.2.2.2.1]
  obtain ⟨q_star, hq_mem, hq_eq⟩ := intermediate_value_Icc
    (by linarith : -(3 / 4 : ℝ) * σ₀ ≤ (3 / 4 : ℝ) * σ₀)
    (by dsimp only [F]; fun_prop : Continuous F).continuousOn ⟨hF_lo, hF_hi⟩
  refine ⟨q_star, fun p ↦ ?_⟩
  let Vp := seasonIndices n P Ahat p
  have hK_le : Ahat.K ≤ A.K := match hAhat with
    | Or.inl h => by rw [h, AnomalyPartition.empty_K]; exact Nat.zero_le _
    | Or.inr hg => ((mem_goodAnomalySet_iff A κ Ahat).mp hg).1.le
  have hV0_step : ∀ {a b : ℝ}, a ≤ b → -(17 / 20 : ℝ) * σ₀ ≤ a → b ≤ (17 / 20 : ℝ) * σ₀ →
      (3 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * ((b - a) / σ₀) ≤ F b - F a := fun {a b} hab ha hb ↦ by
    dsimp only [F]; rw [← Finset.sum_sub_distrib]
    have hsubG : ∑ j ∈ G0, (cdf (gaussianReal 0 1) ((b - A.signal μ j) / σ₀) -
          cdf (gaussianReal 0 1) ((a - A.signal μ j) / σ₀)) ≤
        ∑ j ∈ V0, (cdf (gaussianReal 0 1) ((b - A.signal μ j) / σ₀) -
          cdf (gaussianReal 0 1) ((a - A.signal μ j) / σ₀)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        sub_nonneg.mpr (monotone_cdf _ (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hσ₀.le))
    have hG_lo : (1 / 5 : ℝ) * ((b - a) / σ₀) * (G0.card : ℝ) ≤
        ∑ j ∈ G0, (cdf (gaussianReal 0 1) ((b - A.signal μ j) / σ₀) -
          cdf (gaussianReal 0 1) ((a - A.signal μ j) / σ₀)) := by
      calc (1 / 5 : ℝ) * ((b - a) / σ₀) * (G0.card : ℝ)
          = ∑ _j ∈ G0, (1 / 5 : ℝ) * ((b - a) / σ₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ j ∈ G0, (cdf (gaussianReal 0 1) ((b - A.signal μ j) / σ₀) -
              cdf (gaussianReal 0 1) ((a - A.signal μ j) / σ₀)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [A.signal_of_not_mem μ (Finset.mem_filter.mp hj).2, sub_zero, sub_zero]
            have hd := cdf_diff_ge_one_fifth (div_le_div_of_nonneg_right hab hσ₀.le)
              (by rw [le_div_iff₀ hσ₀]; linarith) (by rw [div_le_iff₀ hσ₀]; linarith)
            rwa [show b / σ₀ - a / σ₀ = (b - a) / σ₀ by ring] at hd
    have hnn : 0 ≤ (b - a) / σ₀ := div_nonneg (sub_nonneg.mpr hab) hσ₀.le
    have hG0_ge : (3 / 4 : ℝ) * ((n : ℝ) / (P : ℝ)) ≤ (G0.card : ℝ) := by linarith [hsz.2.2.2.2.2]
    have h1 := mul_le_mul_of_nonneg_left hG0_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) hnn)
    have h2 : (3 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * ((b - a) / σ₀) =
        (1 / 5 : ℝ) * ((b - a) / σ₀) * ((3 / 4 : ℝ) * ((n : ℝ) / (P : ℝ))) := by ring
    exact h2.trans_le (h1.trans (hG_lo.trans hsubG))
  have hV0_hi := hV0_step (a := q_star) (b := q_star + u) (by linarith) (by linarith [hq_mem.1])
    (by linarith [hq_mem.2])
  have hV0_lo := hV0_step (a := q_star - u) (b := q_star) (by linarith) (by linarith [hq_mem.1])
    (by linarith [hq_mem.2])
  rw [hq_eq, show q_star + u - q_star = u by ring] at hV0_hi
  rw [hq_eq, show q_star - (q_star - u) = u by ring] at hV0_lo
  have hcard_diff := abs_sub_le_iff.mp (by
    simpa using abs_sum_seasonIndices_sub_zero_le (A := A) hK_le p (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ _ ↦ rfl) :
      |(Vp.card : ℝ) - (V0.card : ℝ)| ≤ 4 * (A.K : ℝ) + 1)
  have hcdf_diff : ∀ t : ℝ,
      |(∑ j ∈ Vp, cdf (gaussianReal 0 1) ((t - A.signal μ j) / σ₀)) -
        ∑ j ∈ V0, cdf (gaussianReal 0 1) ((t - A.signal μ j) / σ₀)| ≤ 4 * (A.K : ℝ) + 1 :=
    fun t ↦ abs_sum_seasonIndices_sub_zero_le (A := A) hK_le p
      (fun j ↦ cdf (gaussianReal 0 1) ((t - A.signal μ j) / σ₀))
      (fun _ ↦ cdf_nonneg _ _) (fun _ ↦ cdf_le_one _ _) fun i j hij ↦ by
        rw [show A.signal μ i = A.signal μ j by
          rw [AnomalyPartition.signal_def, AnomalyPartition.signal_def]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [hij k]]
  have hd_hi := abs_sub_le_iff.mp (hcdf_diff (q_star + u))
  have hd_lo := abs_sub_le_iff.mp (hcdf_diff (q_star - u)); exact ⟨by linarith, by linarith⟩

private lemma median_noise_hoeffding_bound {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n P : ℕ} [NeZero P] (model : STADNoiseModel μP n)
    {A Ahat : AnomalyPartition n} (μ : Fin A.K → ℝ) {κ : Fin A.K → ℝ}
    (hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    {u η : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (1 / 10 : ℝ) * model.σ₀) (hη : 0 < η)
    (hgap_cond : 6 * (A.K : ℝ) + 2 + η < (3 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * (u / model.σ₀)) :
    μP.real {ω | ¬ ∀ p : Fin P,
        |medianSeasonParam (fun j ↦ A.signal μ j + model.ε ω j) Ahat p -
          tildeQ P A μ Ahat (model.ε ω)| ≤ 2 * u} ≤
      2 * (P : ℝ) * Real.exp (-η ^ 2 / ((n : ℝ) / (P : ℝ))) := by
  classical
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hK_nn : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
  have hnP_pos : (0 : ℝ) < (n : ℝ) / (P : ℝ) := by linarith
  obtain ⟨q_star, hgap0⟩ := season_quantile_gap A Ahat μ model.hσ₀ hAhat hlen hκ hnP hu0 hu1
  let Ehi (p : Fin P) : Set Ω := {ω | η ≤ (∑ j ∈ seasonIndices n P Ahat p,
      μP.real {ω' | model.ε ω' j ≤ q_star + u - A.signal μ j}) - ∑ j ∈ seasonIndices n P Ahat p,
        (Set.Iic (q_star + u - A.signal μ j)).indicator (fun _ ↦ (1 : ℝ)) (model.ε ω j)}
  let Elo (p : Fin P) : Set Ω := {ω | η ≤ (∑ j ∈ seasonIndices n P Ahat p,
      (Set.Iic (q_star - u - A.signal μ j)).indicator (fun _ ↦ (1 : ℝ)) (model.ε ω j)) -
        ∑ j ∈ seasonIndices n P Ahat p, μP.real {ω' | model.ε ω' j ≤ q_star - u - A.signal μ j}}
  have hbad_sub : {ω | ¬ ∀ p : Fin P,
        |medianSeasonParam (fun j ↦ A.signal μ j + model.ε ω j) Ahat p -
          tildeQ P A μ Ahat (model.ε ω)| ≤ 2 * u} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin P)), (Ehi p ∪ Elo p) := fun ω hω ↦ by
    by_contra hnot
    simp only [Ehi, Elo, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_union,
      Set.mem_ofPred_eq, not_exists, not_or, not_le] at hnot
    have hp_med : ∀ p : Fin P,
        |medianSeasonParam (fun j ↦ A.signal μ j + model.ε ω j) Ahat p - q_star| ≤ u := fun p ↦ by
      let Vp := seasonIndices n P Ahat p; have hsz := lemma_sizeOfV0 P hAhat hlen hκ p
      have hVp_pos : 0 < Vp.card := by
        exact_mod_cast (show (0 : ℝ) < (Vp.card : ℝ) by linarith [hsz.1])
      have hhi := (hnot p).1; have hlo := (hnot p).2; have hgp := hgap0 p
      simp_rw [noise_prob_le_eq_cdf model] at hhi hlo
      have hind : ∀ t : ℝ, ∑ j ∈ Vp, (Set.Iic (t - A.signal μ j)).indicator (fun _ ↦ (1 : ℝ))
          (model.ε ω j) = ((Vp.filter fun j ↦ A.signal μ j + model.ε ω j ≤ t).card : ℝ) :=
        fun t ↦ by
          simp_rw [Set.indicator_apply, Set.mem_Iic, ← Finset.sum_filter]
          rw [show (Vp.filter fun j ↦ model.ε ω j ≤ t - A.signal μ j) =
            Vp.filter fun j ↦ A.signal μ j + model.ε ω j ≤ t from
            Finset.filter_congr fun _ _ ↦ le_sub_iff_add_le']; simp
      rw [hind] at hhi hlo
      have h_le := medianSeasonParam_le_of_half_lt_count (fun j ↦ A.signal μ j + model.ε ω j)
        Ahat p (q_star + u) (by linarith [hgp.1])
      have hlt_le := Finset.card_le_card (show (Vp.filter fun j ↦ A.signal μ j + model.ε ω j <
          q_star - u) ⊆ Vp.filter fun j ↦ A.signal μ j + model.ε ω j ≤ q_star - u from
        fun _ hj ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.le⟩)
      have h2lt : 2 * (Vp.filter fun j ↦ A.signal μ j + model.ε ω j < q_star - u).card <
          Vp.card := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hlt_le)
        (by exact_mod_cast (show 2 * ((Vp.filter fun j ↦ _).card : ℝ) < (Vp.card : ℝ) by
          linarith [hgp.2]))
      have h_ge := le_medianSeasonParam_of_lt_count (fun j ↦ A.signal μ j + model.ε ω j)
        Ahat p (q_star - u) hVp_pos (by dsimp only [Vp] at h2lt hVp_pos; omega)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have h0 := abs_sub_le_iff.mp (hp_med 0); rw [← tildeQ_def] at h0
    exact hω fun p ↦ abs_sub_le_iff.mpr
      ⟨by linarith [(abs_sub_le_iff.mp (hp_med p)).1],
       by linarith [(abs_sub_le_iff.mp (hp_med p)).2]⟩
  have hp_bd : ∀ p : Fin P, μP.real (Ehi p ∪ Elo p) ≤
      2 * Real.exp (-η ^ 2 / ((n : ℝ) / (P : ℝ))) := fun p ↦ by
    let Vp := seasonIndices n P Ahat p; have hsz := lemma_sizeOfV0 P hAhat hlen hκ p
    have hVp_pos : (0 : ℝ) < (Vp.card : ℝ) := by linarith [hsz.1]
    have hVp_le : (Vp.card : ℝ) ≤ 2 * ((n : ℝ) / (P : ℝ)) := by linarith [hsz.2.2.1]
    have h1 := (indicator_sum_hoeffding model Vp
      (fun j ↦ Set.Iic (q_star + u - A.signal μ j)) (fun _ ↦ measurableSet_Iic) hη).2
    have h2 := (indicator_sum_hoeffding model Vp
      (fun j ↦ Set.Iic (q_star - u - A.signal μ j)) (fun _ ↦ measurableSet_Iic) hη).1
    have hexp : Real.exp (-2 * η ^ 2 / (Vp.card : ℝ)) ≤ Real.exp (-η ^ 2 / ((n : ℝ) / (P : ℝ))) :=
      Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ hVp_pos hnP_pos]; nlinarith [sq_nonneg η])
    exact (measureReal_union_le _ _).trans ((add_le_add (h1.trans hexp) (h2.trans hexp)).trans_eq
      (by ring))
  exact (measureReal_mono hbad_sub (measure_ne_top μP _)).trans
    (((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun p _ ↦ hp_bd p)).trans_eq (by simp [nsmul_eq_mul]; ring))

private lemma centeredSeasonVector_sq_sum_le {n P : ℕ} [NeZero P] (Y : Fin n → ℝ)
    (Ahat : AnomalyPartition n) {S : Fin n → ℝ} {θ : Fin P → ℝ} (hS : S = seasonVector n P θ)
    (hS_zero : IsZeroMeanSeason S) {c B : ℝ} (hn_pos : 0 < n)
    (hmed : ∀ p : Fin P, |medianSeasonParam Y Ahat p - (θ p + c)| ≤ B) :
    ∑ i : Fin n, (centeredSeasonVector P Y Ahat i - S i) ^ 2 ≤ (n : ℝ) * B ^ 2 := by
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let δv : Fin n → ℝ := fun i ↦ medianSeasonParam Y Ahat (seasonIndex P (i.1 + 1)) - (S i + c)
  have hδ_le : ∀ i : Fin n, |δv i| ≤ B := fun i ↦ by
    dsimp only [δv]; rw [hS, seasonVector_apply]; exact hmed (seasonIndex P (i.1 + 1))
  let mδ : ℝ := (∑ j : Fin n, δv j) / (n : ℝ)
  have hcent : ∀ i : Fin n, centeredSeasonVector P Y Ahat i - S i = δv i - mδ := fun i ↦ by
    rw [centeredSeasonVector_apply]; dsimp only [δv, mδ]
    have hsum : ∑ j : Fin n, medianSeasonParam Y Ahat (seasonIndex P (j.1 + 1)) =
        (∑ j : Fin n, (medianSeasonParam Y Ahat (seasonIndex P (j.1 + 1)) - (S j + c))) +
          (∑ j : Fin n, S j) + (n : ℝ) * c := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum, (isZeroMeanSeason_iff S).mp hS_zero, add_zero]; field_simp [hn_pos_r.ne']; ring
  simp_rw [hcent]; have hsum_δ : ∑ j : Fin n, δv j = (n : ℝ) * mδ := by
    dsimp only [mδ]; field_simp [hn_pos_r.ne']
  have horth : ∑ i : Fin n, (δv i - mδ) ^ 2 = (∑ i : Fin n, δv i ^ 2) - (n : ℝ) * mδ ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_δ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hsq : ∑ i : Fin n, δv i ^ 2 ≤ (n : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun i _ ↦ by
      rw [← sq_abs (δv i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ_le i) 2).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  linarith [mul_nonneg hn_pos_r.le (sq_nonneg mδ)]

private lemma deterministic_season_perturbation {n P : ℕ} [NeZero P]
    {A Ahat : AnomalyPartition n} {μ : Fin A.K → ℝ} {S R ε : Fin n → ℝ}
    {θ : Fin P → ℝ} (hS : S = seasonVector n P θ) (hS_zero : IsZeroMeanSeason S)
    {b ρ_R τ : ℝ} (hρ : 0 ≤ ρ_R) (hR : ∀ i : Fin n, |R i| ≤ ρ_R)
    (hVp_pos : ∀ p : Fin P, 0 < (seasonIndices n P Ahat p).card)
    (hmed_noise : ∀ p : Fin P,
      |medianSeasonParam (fun j ↦ A.signal μ j + ε j) Ahat p - tildeQ P A μ Ahat ε| ≤ τ) :
    let Y : Fin n → ℝ := fun j ↦ A.signal μ j + S j + b + R j + ε j
    (∀ p : Fin P, |medianSeasonParam Y Ahat p - (θ p + b + tildeQ P A μ Ahat ε)| ≤ τ + ρ_R) ∧
      (0 < n → ∑ i : Fin n, (centeredSeasonVector P Y Ahat i - S i) ^ 2 ≤
        (n : ℝ) * (τ + ρ_R) ^ 2) := by
  intro Y; let baseP : Fin P → Fin n → ℝ := fun p j ↦ A.signal μ j + ε j + (θ p + b)
  have hint : ∀ p : Fin P,
      |medianSeasonParam Y Ahat p - (θ p + b + tildeQ P A μ Ahat ε)| ≤ τ + ρ_R := fun p ↦ by
    have h1 : |medianSeasonParam Y Ahat p - medianSeasonParam (baseP p) Ahat p| ≤ ρ_R :=
      abs_medianSeasonParam_sub_le hρ fun j hj ↦ by
        dsimp only [Y, baseP]
        rw [hS, seasonVector_apply, ((mem_seasonIndices Ahat p j).mp hj).2]
        simpa [show A.signal μ j + θ p + b + R j + ε j -
          (A.signal μ j + ε j + (θ p + b)) = R j by ring] using hR j
    rw [medianSeasonParam_add_const_on (hVp_pos p) (fun _ _ ↦ rfl)] at h1
    have h1' := abs_sub_le_iff.mp h1; have h3' := abs_sub_le_iff.mp (hmed_noise p)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨hint, fun hn_pos ↦ centeredSeasonVector_sq_sum_le Y Ahat hS hS_zero hn_pos
    (c := b + tildeQ P A μ Ahat ε) fun p ↦ by simpa [add_assoc] using hint p⟩

private lemma params_pos_of_bounds {n P : ℕ} [NeZero P] {K : ℝ} (hK : 0 ≤ K)
    (hnP : 48 * (2 * K + 2) ≤ (n : ℝ) / (P : ℝ))
    (hlog_lo : (6 * K + 3) ^ 2 ≤ ((n : ℝ) / (P : ℝ)) * Real.log n) :
    (0 : ℝ) < (P : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧ 0 < n ∧ 0 < Real.log n := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := (div_pos_iff_of_pos_right hP_pos).mp (by linarith)
  exact ⟨hP_pos, hn_pos_r, by exact_mod_cast hn_pos_r, (mul_pos_iff_of_pos_left
    (div_pos hn_pos_r hP_pos)).mp (lt_of_lt_of_le (by positivity) hlog_lo)⟩

private lemma median_interval_of_thresholds {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (P : ℕ) [NeZero P] (model : STADNoiseModel μP n)
    {A Ahat : AnomalyPartition n} (μ : Fin A.K → ℝ) {κ : Fin A.K → ℝ}
    (hAhat : Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    (hlog_lo : (6400 : ℝ) * ((P : ℝ) * (6 * (A.K : ℝ) + 3) ^ 2) ≤
      ((n : ℝ) / (P : ℝ)) * Real.log n)
    (hlog_hi : 25 * Real.log n ≤ (n : ℝ)) :
    μP.real {ω | ¬ ∀ p : Fin P,
        |medianSeasonParam (fun j ↦ A.signal μ j + model.ε ω j) Ahat p -
          tildeQ P A μ Ahat (model.ε ω)| ≤ Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀} ≤
      (6400 * (P : ℝ) ^ 2) / Real.log n := by
  have hK_nn : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
  obtain ⟨hP_pos, hn_pos_r, _, hlog_pos⟩ := params_pos_of_bounds hK_nn hnP (by
    nlinarith [show (1 : ℝ) ≤ (P : ℝ) from by exact_mod_cast NeZero.pos P,
      sq_nonneg (6 * (A.K : ℝ) + 3)])
  have hσ₀ := model.hσ₀; let u : ℝ := Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀ / 2
  have hu1 : u ≤ (1 / 10 : ℝ) * model.σ₀ := by
    have hsq := (Real.sqrt_le_left (by norm_num)).mpr
      (show Real.log n / (n : ℝ) ≤ (1 / 5 : ℝ) ^ 2 by rw [div_le_iff₀ hn_pos_r]; linarith)
    dsimp only [u]; nlinarith
  let η : ℝ := (1 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * Real.sqrt (Real.log n / (n : ℝ))
  have hgap_cond :
      6 * (A.K : ℝ) + 2 + η < (3 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * (u / model.σ₀) := by
    rw [show u / model.σ₀ = (1 / 2 : ℝ) * Real.sqrt (Real.log n / (n : ℝ)) by
      dsimp only [u]; field_simp [hσ₀.ne']]
    have hsq : (6 * (A.K : ℝ) + 3) ^ 2 ≤
        ((1 / 40 : ℝ) * ((n : ℝ) / (P : ℝ)) * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 := by
      rw [show ((1 / 40 : ℝ) * ((n : ℝ) / (P : ℝ)) * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 =
          (((n : ℝ) / (P : ℝ)) * Real.log n) / (1600 * (P : ℝ)) by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos_r.le)]
          field_simp [hn_pos_r.ne', hP_pos.ne']; ring,
        le_div_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ (P : ℝ) := hP_pos.le; nlinarith [sq_nonneg (6 * (A.K : ℝ) + 3)]
    have := (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    dsimp only [η] at *; linarith
  have hexp_le : 2 * (P : ℝ) * Real.exp (-η ^ 2 / ((n : ℝ) / (P : ℝ))) ≤
      (6400 * (P : ℝ) ^ 2) / Real.log n := by
    rw [show -η ^ 2 / ((n : ℝ) / (P : ℝ)) = -(Real.log n / (400 * (P : ℝ))) by
      dsimp only [η]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos_r.le)]
      field_simp [hn_pos_r.ne', hP_pos.ne']; ring, Real.exp_neg, ← one_div]
    have hinv : 1 / Real.exp (Real.log n / (400 * (P : ℝ))) ≤ (400 * (P : ℝ)) / Real.log n :=
      (one_div_le_one_div_of_le (by positivity)
        (by linarith [Real.add_one_le_exp (Real.log n / (400 * (P : ℝ)))])).trans_eq
          (one_div_div _ _)
    have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * (P : ℝ))
    have h2 : 2 * (P : ℝ) * ((400 * (P : ℝ)) / Real.log n) ≤ (6400 * (P : ℝ) ^ 2) / Real.log n := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (P : ℝ)]) hlog_pos.le
    linarith
  rw [show {ω | ¬ ∀ p : Fin P,
      |medianSeasonParam (fun j ↦ A.signal μ j + model.ε ω j) Ahat p -
        tildeQ P A μ Ahat (model.ε ω)| ≤ Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀} =
    {ω | ¬ ∀ p : Fin P,
      |medianSeasonParam (fun j ↦ A.signal μ j + model.ε ω j) Ahat p -
        tildeQ P A μ Ahat (model.ε ω)| ≤ 2 * u} by
      ext ω; dsimp only [u]; simp only [Set.mem_ofPred_eq]; rw [show 2 * (Real.sqrt (Real.log n /
        (n : ℝ)) * model.σ₀ / 2) = Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀ by ring]]
  exact (median_noise_hoeffding_bound model μ hAhat hlen hκ hnP (by dsimp [u]; positivity) hu1
    (by dsimp [η]; positivity) hgap_cond).trans hexp_le

/-- Finite-sample seasonal median interval bound (`Lemma 19`):
for `γ = √(log n / n) * σ₀` and `Y_j = a_j + s_j + b + r_j + ε_j` under `SeasonalitySetting`,
the probability that `medianSeasonParam (Y ω) Ahat p` fails to lie within
`γ + C₁₉ * √(log n / n) * σ₀` of `θ p + b + tildeQ P A μ Ahat (model.ε ω)` for some `p : Fin P`
is at most `(6400 * P ^ 2) / log n`. -/
theorem lemma_medianInterval_bound {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (P : ℕ) [NeZero P] (model : STADNoiseModel μP n)
    {A Ahat : AnomalyPartition n} (μ : Fin A.K → ℝ) {S R : Fin n → ℝ}
    {θ : Fin P → ℝ} (hS : S = seasonVector n P θ) {b C₁₉ : ℝ} {κ : Fin A.K → ℝ}
    (hset : SeasonalitySetting (P := P) A Ahat S R b model.σ₀ C₁₉ κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    (hlog_lo : (6400 : ℝ) * ((P : ℝ) * (6 * (A.K : ℝ) + 3) ^ 2) ≤
      ((n : ℝ) / (P : ℝ)) * Real.log n)
    (hlog_hi : 25 * Real.log n ≤ (n : ℝ)) :
    let γ : ℝ := Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀
    let Y : Ω → Fin n → ℝ := fun ω j ↦ A.signal μ j + S j + b + R j + model.ε ω j
    μP.real {ω | ¬ ∀ p : Fin P,
        |medianSeasonParam (Y ω) Ahat p - (θ p + b + tildeQ P A μ Ahat (model.ε ω))| ≤
          γ + C₁₉ * γ} ≤ (6400 * (P : ℝ) ^ 2) / Real.log n := by
  intro γ Y
  have hVp_pos : ∀ p : Fin P, 0 < (seasonIndices n P Ahat p).card := fun p ↦ by
    exact_mod_cast (show (0 : ℝ) < ((seasonIndices n P Ahat p).card : ℝ) by
      have : (0 : ℝ) ≤ (A.K : ℝ) := Nat.cast_nonneg _
      linarith [(lemma_sizeOfV0 P hset.hAhat hlen hκ p).1])
  refine (measureReal_mono (fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact fun hgood ↦ hω (deterministic_season_perturbation hS hset.hS_zero
      (mul_nonneg hset.hC₁₉.le (by dsimp [γ]; exact mul_nonneg (Real.sqrt_nonneg _) model.hσ₀.le))
      (fun i ↦ by simpa [γ, mul_assoc] using hset.hR_sup i) hVp_pos hgood).1)
    (measure_ne_top μP _)).trans
    (median_interval_of_thresholds P model μ hset.hAhat hlen hκ hnP hlog_lo hlog_hi)

/-- Finite-sample `L²` seasonal estimation bound (`Proposition 4`): under `SeasonalitySetting`,
`∑ i, (centeredSeasonVector P (Y ω) Ahat i - S i) ^ 2 ≤ (1 + C₁₉) ^ 2 * σ₀ ^ 2 * log n`
holds outside an event of probability at most `(6400 * P ^ 2) / log n`. -/
theorem proposition_estSeasonality_bound {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (P : ℕ) [NeZero P] (model : STADNoiseModel μP n)
    {A Ahat : AnomalyPartition n} (μ : Fin A.K → ℝ) {S R : Fin n → ℝ}
    {b C₁₉ : ℝ} {κ : Fin A.K → ℝ}
    (hset : SeasonalitySetting (P := P) A Ahat S R b model.σ₀ C₁₉ κ)
    (hlen : AnomalyLengthSeasonAssump A) (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    (hlog_lo : (6400 : ℝ) * ((P : ℝ) * (6 * (A.K : ℝ) + 3) ^ 2) ≤
      ((n : ℝ) / (P : ℝ)) * Real.log n)
    (hlog_hi : 25 * Real.log n ≤ (n : ℝ)) :
    let Y : Ω → Fin n → ℝ := fun ω j ↦ A.signal μ j + S j + b + R j + model.ε ω j
    μP.real {ω | (1 + C₁₉) ^ 2 * model.σ₀ ^ 2 * Real.log n <
        ∑ i : Fin n, (centeredSeasonVector P (Y ω) Ahat i - S i) ^ 2} ≤
      (6400 * (P : ℝ) ^ 2) / Real.log n := by
  intro Y; obtain ⟨θ, hS⟩ := hset.hS_per
  obtain ⟨_, hn_pos_r, hn_pos, hlog_pos⟩ := params_pos_of_bounds (Nat.cast_nonneg A.K) hnP (by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast NeZero.pos P
    nlinarith [sq_nonneg (6 * (A.K : ℝ) + 3)])
  refine (measureReal_mono (fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hgood
    let γ : ℝ := Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀
    have hsq := centeredSeasonVector_sq_sum_le (Y ω) Ahat hS hset.hS_zero hn_pos
      (c := b + tildeQ P A μ Ahat (model.ε ω)) (B := γ + C₁₉ * γ)
      fun p ↦ by have hp := hgood p; dsimp only [γ]; rw [← add_assoc]; exact hp
    have hrhs : (n : ℝ) * (γ + C₁₉ * γ) ^ 2 = (1 + C₁₉) ^ 2 * model.σ₀ ^ 2 * Real.log n := by
      dsimp only [γ]; rw [show (n : ℝ) * (Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀ +
        C₁₉ * (Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀)) ^ 2 =
        (1 + C₁₉) ^ 2 * model.σ₀ ^ 2 * ((n : ℝ) * Real.sqrt (Real.log n / (n : ℝ)) ^ 2) by ring,
        Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos_r.le), mul_div_cancel₀ _ hn_pos_r.ne']
    linarith) (measure_ne_top μP _)).trans
    (lemma_medianInterval_bound P model μ hS hset hlen hκ hnP hlog_lo hlog_hi)

private lemma eventually_seasonality_thresholds (P Q K_bound : ℕ) [NeZero P]
    {A : ∀ m, AnomalyPartition m} (μ : ∀ m, Fin (A m).K → ℝ) (σ₀ : ℕ → ℝ)
    {C₁ δ deltaTilde : ℝ} (hdeltaTilde : 0 < deltaTilde)
    (hseg : ∀ᶠ m in Filter.atTop, SegmentLengthTrendAssump (A m) (μ m) (σ₀ m) δ deltaTilde m)
    (hlen : ∀ᶠ m in Filter.atTop, AnomalyLengthSeasonAssump (A m))
    (hK : ∀ᶠ m in Filter.atTop, (A m).K ≤ K_bound) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ k : Fin (A n).K, 2 * kappaBound C₁ (σ₀ n) (μ n k) δ n Q ≤ (n : ℝ) / 24) ∧
      (48 * (2 * ((A n).K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ)) ∧
      ((6400 : ℝ) * ((P : ℝ) * (6 * ((A n).K : ℝ) + 3) ^ 2) ≤ ((n : ℝ) / (P : ℝ)) * Real.log n) ∧
      (25 * Real.log n ≤ (n : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  filter_upwards [(((tendsto_rpow_atTop hdeltaTilde).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (48 * max C₁ 0),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (max (max 2 (55 * (K_bound : ℝ) * (1 + ((4 ^ (Q + 1) : ℕ) : ℝ))))
        (max (48 * (2 * (K_bound : ℝ) + 2) * (P : ℝ))
          ((6400 : ℝ) * ((P : ℝ) * (6 * (K_bound : ℝ) + 3) ^ 2) * (P : ℝ) + 2500))),
    hseg, hlen, hK]
    with n hlog hlg1 hn hseg_n hlen_n hK_n
  have hn2 : 2 ≤ n := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnK := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnP_b := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_big := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hKr : ((A n).K : ℝ) ≤ (K_bound : ℝ) := Nat.cast_le.mpr hK_n
  refine ⟨sum_two_mul_kappaBound_le (Q := Q) (C₁ := C₁) hseg_n hlen_n hK_n hn2 hlog hnK,
    by rw [le_div_iff₀ hP_pos]; nlinarith, ?_, ?_⟩
  · have : (6400 : ℝ) * ((P : ℝ) * (6 * ((A n).K : ℝ) + 3) ^ 2) ≤
        (6400 : ℝ) * ((P : ℝ) * (6 * (K_bound : ℝ) + 3) ^ 2) := by gcongr
    have : (6400 : ℝ) * ((P : ℝ) * (6 * (K_bound : ℝ) + 3) ^ 2) ≤ (n : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]; linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log n := hlg1
    nlinarith [div_nonneg (Nat.cast_nonneg n) hP_pos.le]
  · have hsq_lt := Real.log_le_rpow_div (Nat.cast_nonneg n) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hsq_lt
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hn_ge : (2500 : ℝ) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ (6400 : ℝ) * ((P : ℝ) * (6 * (K_bound : ℝ) + 3) ^ 2) * (P : ℝ) := by
        positivity
      linarith
    have hrt50 : (50 : ℝ) ≤ Real.sqrt n :=
      (Real.sqrt_sq (show (0 : ℝ) ≤ 50 by norm_num)).symm ▸ Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg n]

private lemma tendsto_prob_one_of_compl_le_inv_log {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {μP : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (μP m)] (P : ℕ)
    (E : ∀ m, Set (Ω m)) (hE : ∀ᶠ n in Filter.atTop, MeasurableSet (E n) ∧
      (μP n).real (E n)ᶜ ≤ (6400 * (P : ℝ) ^ 2) / Real.log n) :
    Filter.Tendsto (fun m ↦ (μP m).real (E m)) Filter.atTop (𝓝 1) := by
  have h_inv : Filter.Tendsto (fun n : ℕ ↦ (6400 * (P : ℝ) ^ 2) / Real.log n)
      Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (6400 * (P : ℝ) ^ 2 : ℝ))).mul
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hc : Filter.Tendsto (fun n ↦ 1 - (μP n).real (E n)) Filter.atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun n ↦ sub_nonneg.mpr <|
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by
        simp [Measure.real]))
      (hE.mono fun n ⟨hm, hle⟩ ↦ by rwa [← probReal_compl_eq_one_sub hm]) h_inv
  simpa using hc.const_sub 1

/-- Asymptotic seasonal median interval theorem (`Lemma 19`):
under `SeasonalitySetting`, `SegmentLengthTrendAssump`, and `AnomalyLengthSeasonAssump` with
bounded `A.K ≤ K_bound`, the seasonal sample medians `medianSeasonParam (Y_n ω) Ahat_n p` lie in
`[θ_n p + b_n + q̃_n - γ_n - C₁₉ γ_n, θ_n p + b_n + q̃_n + γ_n + C₁₉ γ_n]` for all `p : Fin P`
with probability converging to `1` as `n → ∞`, where `γ_n = √(log n / n) * σ₀`. -/
theorem lemma_medianInterval {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {μP : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (μP m)]
    (P Q K_bound : ℕ) [NeZero P] (model : ∀ m, STADNoiseModel (μP m) m)
    {A Ahat : ∀ m, AnomalyPartition m} (μ : ∀ m, Fin (A m).K → ℝ)
    {S R : ∀ m, Fin m → ℝ} {θ : ℕ → Fin P → ℝ}
    (hS : ∀ᶠ m in Filter.atTop, S m = seasonVector m P (θ m))
    {b : ℕ → ℝ} {C₁ C₁₉ δ deltaTilde : ℝ} (hdeltaTilde : 0 < deltaTilde)
    (hseg : ∀ᶠ m in Filter.atTop,
      SegmentLengthTrendAssump (A m) (μ m) (model m).σ₀ δ deltaTilde m)
    (hlen : ∀ᶠ m in Filter.atTop, AnomalyLengthSeasonAssump (A m))
    (hK : ∀ᶠ m in Filter.atTop, (A m).K ≤ K_bound)
    (hset : ∀ᶠ m in Filter.atTop, SeasonalitySetting (P := P) (A m) (Ahat m) (S m) (R m) (b m)
      (model m).σ₀ C₁₉ (fun k ↦ kappaBound C₁ (model m).σ₀ (μ m k) δ m Q)) :
    Filter.Tendsto (fun m ↦ (μP m).real {ω | ∀ p : Fin P,
        let γ := Real.sqrt (Real.log m / (m : ℝ)) * (model m).σ₀
        let Y : Fin m → ℝ := fun j ↦ (A m).signal (μ m) j + S m j + b m + R m j + (model m).ε ω j
        |medianSeasonParam Y (Ahat m) p - (θ m p + b m + tildeQ P (A m) (μ m) (Ahat m)
          ((model m).ε ω))| ≤ γ + C₁₉ * γ}) Filter.atTop (𝓝 1) := by
  refine tendsto_prob_one_of_compl_le_inv_log P _ ?_
  filter_upwards [eventually_seasonality_thresholds (C₁ := C₁) (δ := δ) P Q K_bound μ
    (fun m ↦ (model m).σ₀) hdeltaTilde hseg hlen hK, hS, hlen, hset]
    with n ⟨hκ, hnP, hlog_lo, hlog_hi⟩ hS_n hlen_n hset_n
  refine ⟨?_, lemma_medianInterval_bound P (model n) (μ n) hS_n hset_n hlen_n hκ hnP
    hlog_lo hlog_hi⟩
  rw [show {ω : Ω n | ∀ p : Fin P, _} = ⋂ p : Fin P, {ω : Ω n |
      |medianSeasonParam (fun j ↦ (A n).signal (μ n) j + S n j + b n + R n j +
        (model n).ε ω j) (Ahat n) p - (θ n p + b n + tildeQ P (A n) (μ n) (Ahat n)
        ((model n).ε ω))| ≤ Real.sqrt (Real.log n / (n : ℝ)) * (model n).σ₀ +
        C₁₉ * (Real.sqrt (Real.log n / (n : ℝ)) * (model n).σ₀)} by ext ω; simp]
  refine MeasurableSet.iInter fun p ↦ measurableSet_le ?_ measurable_const
  simp_rw [tildeQ_def]
  exact continuous_abs.measurable.comp
    ((measurable_median_add (model n) (fun j ↦ (A n).signal (μ n) j + S n j + b n + R n j)
      (Ahat n) p).sub
      (measurable_const.add (measurable_median_add (model n) ((A n).signal (μ n)) (Ahat n) 0)))

/-- Asymptotic seasonal estimation bound (`Proposition 4`,
with squared noise scale `σ₀ ^ 2` noted in `README.md`): under `SeasonalitySetting`,
`SegmentLengthTrendAssump`, and `AnomalyLengthSeasonAssump` with bounded `A.K ≤ K_bound`,
`P(∑ i, (ŝ_i - s_i)^2 ≤ C₂₀ σ₀^2 log n) → 1` as `n → ∞` with `C₂₀ = (1 + C₁₉) ^ 2 > 0`. -/
theorem proposition_estSeasonality {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {μP : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (μP m)]
    (P Q K_bound : ℕ) [NeZero P] (model : ∀ m, STADNoiseModel (μP m) m)
    {A Ahat : ∀ m, AnomalyPartition m} (μ : ∀ m, Fin (A m).K → ℝ)
    {S R : ∀ m, Fin m → ℝ} {b : ℕ → ℝ} {C₁ C₁₉ δ deltaTilde : ℝ}
    (hC₁₉ : 0 < C₁₉) (hdeltaTilde : 0 < deltaTilde)
    (hseg : ∀ᶠ m in Filter.atTop,
      SegmentLengthTrendAssump (A m) (μ m) (model m).σ₀ δ deltaTilde m)
    (hlen : ∀ᶠ m in Filter.atTop, AnomalyLengthSeasonAssump (A m))
    (hK : ∀ᶠ m in Filter.atTop, (A m).K ≤ K_bound)
    (hset : ∀ᶠ m in Filter.atTop, SeasonalitySetting (P := P) (A m) (Ahat m) (S m) (R m) (b m)
      (model m).σ₀ C₁₉ (fun k ↦ kappaBound C₁ (model m).σ₀ (μ m k) δ m Q)) :
    ∃ C₂₀ : ℝ, 0 < C₂₀ ∧
      Filter.Tendsto (fun m ↦ (μP m).real {ω |
        let Y : Fin m → ℝ := fun j ↦ (A m).signal (μ m) j + S m j + b m + R m j + (model m).ε ω j
        ∑ i : Fin m, (centeredSeasonVector P Y (Ahat m) i - S m i) ^ 2 ≤
          C₂₀ * (model m).σ₀ ^ 2 * Real.log m}) Filter.atTop (𝓝 1) := by
  refine ⟨(1 + C₁₉) ^ 2, by positivity, tendsto_prob_one_of_compl_le_inv_log P _ ?_⟩
  filter_upwards [eventually_seasonality_thresholds (C₁ := C₁) (δ := δ) P Q K_bound μ
    (fun m ↦ (model m).σ₀) hdeltaTilde hseg hlen hK, hlen, hset]
    with n ⟨hκ, hnP, hlog_lo, hlog_hi⟩ hlen_n hset_n
  have hmeas_Y : ∀ i : Fin n, Measurable fun ω : Ω n ↦ centeredSeasonVector P
      (fun j ↦ (A n).signal (μ n) j + S n j + b n + R n j + (model n).ε ω j) (Ahat n) i :=
    fun i ↦ by
      simp_rw [centeredSeasonVector_apply]
      exact (measurable_median_add (model n) _ (Ahat n) _).sub
        ((Finset.measurable_sum Finset.univ fun _ _ ↦
          measurable_median_add (model n) _ (Ahat n) _).div_const _)
  refine ⟨measurableSet_Iic.preimage (Finset.measurable_sum Finset.univ fun i _ ↦
    ((hmeas_Y i).sub measurable_const).pow_const 2), ?_⟩
  rw [show {ω : Ω n | _ ≤ _}ᶜ = {ω : Ω n | (1 + C₁₉) ^ 2 * (model n).σ₀ ^ 2 * Real.log n <
    ∑ i : Fin n, (centeredSeasonVector P (fun j ↦ (A n).signal (μ n) j + S n j + b n + R n j +
      (model n).ε ω j) (Ahat n) i - S n i) ^ 2} by ext ω; simp]
  exact proposition_estSeasonality_bound P (model n) (μ n) hset_n hlen_n hκ hnP
    hlog_lo hlog_hi

/-- Uniform high-probability seasonal estimation bound (`Proposition 4`, uniform over random
`(b, R, Ahat)` for `Theorem 1`): on a single noise event `E_ok` of probability at least
`1 - (4 * P * 4 ^ K_bound) / n`, for **every** baseline `b : ℝ`, **every** remainder
`R : Fin n → ℝ` satisfying `∀ i, |R i| ≤ C₁₉ * √(log n / n) * σ₀`, and **every** candidate
partition `Ahat` satisfying `Ahat = empty ∨ Ahat ∈ goodAnomalySet A κ`,
`∑ i, (centeredSeasonVector P (A.signal μ + S + b + R + ε ω) Ahat i - S i) ^ 2 ≤
  (40 * √((K_bound + 1) * P) + C₁₉) ^ 2 * σ₀ ^ 2 * log n`. -/
theorem proposition_estSeasonality_uniform {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} (P K_bound : ℕ) [NeZero P]
    (model : STADNoiseModel μP n) {A : AnomalyPartition n} (μ : Fin A.K → ℝ)
    {S : Fin n → ℝ} {C₁₉ : ℝ} (hC₁₉ : 0 ≤ C₁₉) {κ : Fin A.K → ℝ}
    (hS_zero : IsZeroMeanSeason S) (hS_per : ∃ θ : Fin P → ℝ, S = seasonVector n P θ)
    (hlen : AnomalyLengthSeasonAssump A) (hK : A.K ≤ K_bound)
    (hκ : ∑ k : Fin A.K, 2 * κ k ≤ (n : ℝ) / 24)
    (hnP : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P : ℝ))
    (hlog_lo : (6 * (A.K : ℝ) + 3) ^ 2 ≤ ((n : ℝ) / (P : ℝ)) * Real.log n)
    (hlog_hi : 40000 * ((K_bound + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n ≤ (n : ℝ)) :
    let C_unif : ℝ := (40 * Real.sqrt (((K_bound + 1 : ℕ) : ℝ) * (P : ℝ)) + C₁₉) ^ 2
    ∃ E_ok : Set Ω, MeasurableSet E_ok ∧
      1 - (4 * (P : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ) ≤ μP.real E_ok ∧
      ∀ ω ∈ E_ok, ∀ (b : ℝ) (R : Fin n → ℝ),
        (∀ i : Fin n, |R i| ≤ C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀) →
        ∀ Ahat : AnomalyPartition n,
          (Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ) →
          ∑ i : Fin n, (centeredSeasonVector P
              (fun j ↦ A.signal μ j + S j + b + R j + model.ε ω j) Ahat i - S i) ^ 2 ≤
            C_unif * model.σ₀ ^ 2 * Real.log n := by
  classical
  intro C_unif; obtain ⟨θ, hS⟩ := hS_per
  obtain ⟨hP_pos, hn_pos_r, hn_pos, hlog_pos⟩ :=
    params_pos_of_bounds (Nat.cast_nonneg A.K) hnP hlog_lo
  have hσ₀ := model.hσ₀; let K1 : ℝ := ((K_bound + 1 : ℕ) : ℝ)
  let u : ℝ := 20 * Real.sqrt (K1 * (P : ℝ)) * Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀
  have hu1 : u ≤ (1 / 10 : ℝ) * model.σ₀ := by
    have hsq := (Real.sqrt_le_left (by norm_num)).mpr (show K1 * (P : ℝ) * Real.log n / (n : ℝ) ≤
      (1 / 200 : ℝ) ^ 2 by rw [div_le_iff₀ hn_pos_r]; dsimp [K1]; linarith)
    have hu_eq : u = 20 * Real.sqrt (K1 * (P : ℝ) * Real.log n / (n : ℝ)) * model.σ₀ := by
      dsimp only [u]; rw [mul_assoc 20, ← Real.sqrt_mul (by positivity), ← mul_div_assoc]
    nlinarith
  let cand := (allPartitionsFin n).filter fun Ahat ↦
    Ahat = AnomalyPartition.empty n ∨ Ahat ∈ goodAnomalySet A κ
  have hcand_card : (cand.card : ℝ) ≤ 2 * (4 : ℝ) ^ K_bound * (n : ℝ) ^ (2 * K_bound) := by
    let candK := (allPartitionsFin n).filter fun Ahat ↦ Ahat.K = A.K
    have hcandK_le : candK.card ≤ (n + 1) ^ (2 * A.K) := by
      rw [← show Fintype.card ((Fin A.K → Fin (n + 1)) × (Fin A.K → Fin (n + 1))) =
        (n + 1) ^ (2 * A.K) by simp [Fintype.card_prod, two_mul, pow_add], ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun Ahat ↦ if h : Ahat.K = A.K then
          (fun k ↦ ⟨Ahat.start (k.cast h.symm),
              Nat.lt_succ_of_le ((Ahat.lt_of _).le.trans (Ahat.stop_le _))⟩,
           fun k ↦ ⟨Ahat.stop (k.cast h.symm), Nat.lt_succ_of_le (Ahat.stop_le _)⟩)
        else (fun _ ↦ 0, fun _ ↦ 0))
        (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) fun A₁ h₁ A₂ h₂ heq ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
      rcases A₁ with ⟨K₁, s₁, e₁, _, _, _⟩; rcases A₂ with ⟨K₂, s₂, e₂, _, _, _⟩
      dsimp only at h₁ h₂; obtain ⟨_, hK1⟩ := h₁; obtain ⟨_, hK2⟩ := h₂; subst hK1; subst hK2
      congr 1 <;> funext k <;> [exact congrArg Fin.val (congrFun (congrArg Prod.fst heq) k);
        exact congrArg Fin.val (congrFun (congrArg Prod.snd heq) k)]
    have hsub : cand ⊆ insert (AnomalyPartition.empty n) candK := fun Ahat hA ↦ by
      rcases (Finset.mem_filter.mp hA).2 with rfl | hg
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hA).1, ((mem_goodAnomalySet_iff A κ Ahat).mp hg).1⟩)
    have hpow_le : (n + 1) ^ (2 * A.K) ≤ (2 * n) ^ (2 * K_bound) :=
      (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hK))
    have hcast : (cand.card : ℝ) ≤ 1 + ((2 : ℝ) * (n : ℝ)) ^ (2 * K_bound) := by
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
        (by have := hcandK_le.trans hpow_le; omega))
    rw [mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hcast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn_pos
    have h4p : (1 : ℝ) ≤ (4 : ℝ) ^ K_bound := one_le_pow₀ (by norm_num)
    have hnp : (1 : ℝ) ≤ (n : ℝ) ^ (2 * K_bound) := one_le_pow₀ hn1
    linarith [one_le_mul_of_one_le_of_one_le h4p hnp]
  let E_ok : Set Ω := ⋂ Ahat ∈ cand, ⋂ p : Fin P, {ω | |medianSeasonParam
    (fun j ↦ A.signal μ j + model.ε ω j) Ahat p - tildeQ P A μ Ahat (model.ε ω)| ≤ 2 * u}
  have hE_meas : MeasurableSet E_ok := Finset.measurableSet_biInter cand fun Ahat _ ↦
    MeasurableSet.iInter fun p ↦ by
      refine measurableSet_le ?_ measurable_const
      simp_rw [tildeQ_def]
      exact continuous_abs.measurable.comp
        ((measurable_median_add model (A.signal μ) Ahat p).sub
          (measurable_median_add model (A.signal μ) Ahat (0 : Fin P)))
  let η : ℝ := 2 * Real.sqrt (K1 * ((n : ℝ) / (P : ℝ)) * Real.log n)
  have hper_Ahat : ∀ Ahat ∈ cand, μP.real {ω | ¬ ∀ p : Fin P, |medianSeasonParam
      (fun j ↦ A.signal μ j + model.ε ω j) Ahat p - tildeQ P A μ Ahat (model.ε ω)| ≤ 2 * u} ≤
      (2 * (P : ℝ)) / (n : ℝ) ^ (2 * K_bound + 1) := fun Ahat hA ↦ by
    have hterm_eq : (3 / 20 : ℝ) * ((n : ℝ) / (P : ℝ)) * (u / model.σ₀) = (3 / 2 : ℝ) * η := by
      dsimp only [u, η]; rw [mul_div_cancel_right₀ _ hσ₀.ne']
      have hsq_eq : ((n : ℝ) / (P : ℝ)) * Real.sqrt (K1 * (P : ℝ)) *
          Real.sqrt (Real.log n / (n : ℝ)) =
          Real.sqrt (K1 * ((n : ℝ) / (P : ℝ)) * Real.log n) := by
        have hnP_nn := div_nonneg hn_pos_r.le hP_pos.le
        rw [← Real.sqrt_sq hnP_nn, ← Real.sqrt_mul (sq_nonneg _),
          ← Real.sqrt_mul (by dsimp [K1]; positivity)]
        congr 1; rw [Real.sqrt_sq hnP_nn]; field_simp [hn_pos_r.ne', hP_pos.ne']
      linarith
    have hη_ge : 2 * (6 * (A.K : ℝ) + 3) ≤ η := by
      have hk1 : (1 : ℝ) ≤ K1 := by dsimp [K1]; exact_mod_cast Nat.succ_pos K_bound
      have hsq := Real.le_sqrt_of_sq_le (show (6 * (A.K : ℝ) + 3) ^ 2 ≤
        K1 * ((n : ℝ) / (P : ℝ)) * Real.log n by
          nlinarith [mul_nonneg (div_nonneg hn_pos_r.le hP_pos.le) hlog_pos.le])
      dsimp only [η]; linarith
    have hexp_le :
        Real.exp (-η ^ 2 / ((n : ℝ) / (P : ℝ))) ≤ 1 / (n : ℝ) ^ (2 * K_bound + 1) := by
      have hη2 : η ^ 2 / ((n : ℝ) / (P : ℝ)) = 4 * K1 * Real.log n := by
        dsimp only [η, K1]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hn_pos_r.ne', hP_pos.ne']; ring
      have hm1 : ((2 * K_bound + 1 : ℕ) : ℝ) ≤ 4 * K1 := by dsimp [K1]; push_cast; linarith
      rw [show -η ^ 2 / ((n : ℝ) / (P : ℝ)) = -(η ^ 2 / ((n : ℝ) / (P : ℝ))) by ring, hη2,
        ← show Real.exp (-(((2 * K_bound + 1 : ℕ) : ℝ) * Real.log n)) =
          1 / (n : ℝ) ^ (2 * K_bound + 1) by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos_r, one_div]]
      exact Real.exp_le_exp.mpr (neg_le_neg (by nlinarith))
    exact (median_noise_hoeffding_bound model μ (Finset.mem_filter.mp hA).2 hlen hκ hnP
      (by dsimp [u]; positivity) hu1 (by dsimp [η, K1]; positivity) (by linarith)).trans
        ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring))
  have hcompl_le : μP.real E_okᶜ ≤ (4 * (P : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ) := by
    have hsub : E_okᶜ ⊆ ⋃ Ahat ∈ cand, {ω | ¬ ∀ p : Fin P, |medianSeasonParam
        (fun j ↦ A.signal μ j + model.ε ω j) Ahat p - tildeQ P A μ Ahat (model.ε ω)| ≤ 2 * u} :=
      fun ω hω ↦ by
        by_contra hnot; apply hω
        refine Set.mem_iInter₂.mpr fun Ahat hA ↦ Set.mem_iInter.mpr fun p ↦ ?_
        by_contra hp; exact hnot (Set.mem_iUnion₂.mpr ⟨Ahat, hA, fun hall ↦ hp (hall p)⟩)
    calc μP.real E_okᶜ ≤ _ := measureReal_mono hsub (measure_ne_top μP _)
      _ ≤ ∑ Ahat ∈ cand, (2 * (P : ℝ)) / (n : ℝ) ^ (2 * K_bound + 1) :=
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hper_Ahat)
      _ = (cand.card : ℝ) * ((2 * (P : ℝ)) / (n : ℝ) ^ (2 * K_bound + 1)) := by simp
      _ ≤ (2 * (4 : ℝ) ^ K_bound * (n : ℝ) ^ (2 * K_bound)) *
            ((2 * (P : ℝ)) / (n : ℝ) ^ (2 * K_bound + 1)) :=
          mul_le_mul_of_nonneg_right hcand_card (by positivity)
      _ = (4 * (P : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ) := by
          rw [pow_succ]; field_simp [hn_pos_r.ne']; ring
  refine ⟨E_ok, hE_meas, by linarith [probReal_compl_eq_one_sub (μ := μP) hE_meas],
    fun ω hω b R hR Ahat hAhat ↦ ?_⟩
  have hVp_pos : ∀ p : Fin P, 0 < (seasonIndices n P Ahat p).card := fun p ↦ by
    exact_mod_cast (show (0 : ℝ) < ((seasonIndices n P Ahat p).card : ℝ) by
      linarith [(lemma_sizeOfV0 P hAhat hlen hκ p).1])
  have hsq_le := (deterministic_season_perturbation (b := b) hS hS_zero (by positivity) hR hVp_pos
    fun p ↦ Set.mem_iInter.mp (Set.mem_iInter₂.mp hω Ahat
      (Finset.mem_filter.mpr ⟨mem_allPartitionsFin Ahat, hAhat⟩)) p).2 hn_pos
  have hrhs_eq : (n : ℝ) * (2 * u + C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀) ^ 2 =
      C_unif * model.σ₀ ^ 2 * Real.log n := by
    dsimp only [u, K1, C_unif]
    rw [show (n : ℝ) * (2 * (20 * Real.sqrt (((K_bound + 1 : ℕ) : ℝ) * (P : ℝ)) *
      Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀) + C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) *
        model.σ₀) ^ 2 = (40 * Real.sqrt (((K_bound + 1 : ℕ) : ℝ) * (P : ℝ)) + C₁₉) ^ 2 *
          model.σ₀ ^ 2 * ((n : ℝ) * Real.sqrt (Real.log n / (n : ℝ)) ^ 2) by ring,
      Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos_r.le), mul_div_cancel₀ _ hn_pos_r.ne']
  exact hrhs_eq ▸ hsq_le

end SeasonalEstimationBounds

end Papers.arxiv_2508_21128
