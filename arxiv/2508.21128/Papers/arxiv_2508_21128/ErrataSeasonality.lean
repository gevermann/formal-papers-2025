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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Formalized Seasonality Variance-Scaling Counterexamples

This module provides compiling asymptotic counterexamples accompanying Item 7 of
`## Formalization Notes` in `Papers/arxiv_2508_21128/README.md` (`arXiv:2508.21128v1`),
illustrating why the squared `L²`
seasonal estimation bound in `Proposition 4` (`\label{proposition:estSeasonality}`, `main.tex:2349`)
and `Theorem 1` (`main.tex:2675`) requires quadratic variance scaling `σ₀ ^ 2` rather than linear
`σ₀`.

## Main declarations

- `Papers.arxiv_2508_21128.stdScaledNoiseModel`: canonical product-space i.i.d. `N(0, σ₀²)`
  noise model on `Fin n → ℝ`.
- `Papers.arxiv_2508_21128.altRemainder`: alternating period-2 remainder vector `± amp`.
- `Papers.arxiv_2508_21128.counterexample_prop4_unsquared_sigma0`: fixed-`σ₀` asymptotic
  refutation of the unsquared `C₂₀ log(n) σ₀` bound in Proposition 4.
- `Papers.arxiv_2508_21128.counterexample_prop4_unsquared_varying_sigma0`: growing-`σ₀(n)`
  asymptotic refutation valid simultaneously for every constant `C₂₀ > 0`.
- `Papers.arxiv_2508_21128.counterexample_thm1_unsquared_sigma0_step`: small-`σ₀` refutation of
  the `main.tex:2675 → 2685` implication from `C₂₀ log(n) σ₀` to `C₃ σ₀² log(n)`.
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

/-- Canonical product-space `STADNoiseModel` with standard deviation `σ₀ > 0` on
`Ω = Fin n → ℝ` equipped with i.i.d. `N(0, 1)` coordinates scaled by `σ₀`. -/
noncomputable def stdScaledNoiseModel (n : ℕ) (σ₀ : ℝ) (hσ₀ : 0 < σ₀) :
    STADNoiseModel (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) n where
  σ₀ := σ₀
  hσ₀ := hσ₀
  ε ω i := σ₀ * ω i
  hmeas i := measurable_const.mul (measurable_pi_apply i)
  hlaw i := by
    have hproj : HasLaw (fun ω : Fin n → ℝ ↦ ω i) (gaussianReal 0 1)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
      ⟨(measurable_pi_apply i).aemeasurable, by simp [Measure.pi_map_eval]⟩
    have hscale : HasLaw (fun x : ℝ ↦ σ₀ * x)
        (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) (gaussianReal 0 1) :=
      ⟨(measurable_const_mul σ₀).aemeasurable, by
        simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) σ₀⟩
    exact hscale.comp hproj
  hindep := by
    have hid : iIndepFun (fun i (ω : Fin n → ℝ) ↦ ω i)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hid.comp (fun _ x ↦ σ₀ * x) fun _ ↦ measurable_const_mul σ₀

/-- Alternating period-2 remainder vector taking value `+amp` on even 1-based indices and `-amp` on
odd 1-based indices. -/
noncomputable def altRemainder (n : ℕ) (amp : ℝ) : Fin n → ℝ :=
  fun i ↦ if (i.1 + 1) % 2 = 0 then amp else -amp

@[simp]
lemma altRemainder_apply (n : ℕ) (amp : ℝ) (i : Fin n) :
    altRemainder n amp i = if (i.1 + 1) % 2 = 0 then amp else -amp := by rfl

/-- Canonical empty parameter vector indexed by `Fin (AnomalyPartition.empty n).K`. -/
def emptyAnomalyParam (n : ℕ) : Fin (AnomalyPartition.empty n).K → ℝ :=
  fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0

private noncomputable def altDetVal (amp : ℝ) : Fin 2 → ℝ :=
  fun p ↦ if p = 0 then amp else -amp

private noncomputable def altDetCentered (n : ℕ) (amp : ℝ) : Fin n → ℝ :=
  fun i ↦ altDetVal amp (seasonIndex 2 (i.1 + 1)) -
    (∑ j : Fin n, altDetVal amp (seasonIndex 2 (j.1 + 1))) / (n : ℝ)

private lemma altRemainder_abs_eq (n : ℕ) {amp : ℝ} (hamp : 0 ≤ amp) (i : Fin n) :
    |altRemainder n amp i| = amp := by
  rw [altRemainder_apply]
  split_ifs
  · exact abs_of_nonneg hamp
  · rw [abs_neg]; exact abs_of_nonneg hamp

private lemma empty_seasonIndices_two_pos {n : ℕ} (hn : 2 ≤ n) (p : Fin 2) :
    0 < (seasonIndices n 2 (AnomalyPartition.empty n) p).card := by
  rw [Finset.card_pos]
  fin_cases p
  · refine ⟨⟨1, by omega⟩, (mem_seasonIndices _ _ _).mpr
      ⟨fun h ↦ AnomalyPartition.mem_empty _ h, ?_⟩⟩
    ext; simp [seasonIndex_val]
  · refine ⟨⟨0, by omega⟩, (mem_seasonIndices _ _ _).mpr
      ⟨fun h ↦ AnomalyPartition.mem_empty _ h, ?_⟩⟩
    ext; simp [seasonIndex_val]

private lemma centeredSeasonVector_add_altRemainder {n : ℕ} (hn : 2 ≤ n) (amp : ℝ)
    (z : Fin n → ℝ) (i : Fin n) :
    centeredSeasonVector 2 (fun j ↦ altRemainder n amp j + z j) (AnomalyPartition.empty n) i =
      altDetCentered n amp i + centeredSeasonVector 2 z (AnomalyPartition.empty n) i := by
  have hmed : ∀ p : Fin 2,
      medianSeasonParam (fun j ↦ altRemainder n amp j + z j) (AnomalyPartition.empty n) p =
        medianSeasonParam z (AnomalyPartition.empty n) p + altDetVal amp p := fun p ↦ by
    refine medianSeasonParam_add_const_on (empty_seasonIndices_two_pos hn p) fun j hj ↦ ?_
    have hp := ((mem_seasonIndices (P := 2) (AnomalyPartition.empty n) p j).mp hj).2
    dsimp only [altDetVal]
    rw [altRemainder_apply]
    fin_cases p
    · have hmod : (j.1 + 1) % 2 = 0 := by
        have := congrArg Fin.val hp
        simpa [seasonIndex_val] using this
      simp [hmod, add_comm]
    · have hmod : (j.1 + 1) % 2 = 1 := by
        have := congrArg Fin.val hp
        simpa [seasonIndex_val] using this
      simp [hmod, add_comm]
  rw [centeredSeasonVector_apply, centeredSeasonVector_apply]
  simp_rw [hmed]
  dsimp only [altDetCentered]
  rw [Finset.sum_add_distrib, add_div]
  ring

private lemma altDetCentered_sum_sq_bounds {n : ℕ} (hn : 2 ≤ n) (amp : ℝ) :
    ((n : ℝ) / 2) * amp ^ 2 ≤ ∑ i : Fin n, altDetCentered n amp i ^ 2 ∧
      ∑ i : Fin n, altDetCentered n amp i ^ 2 ≤ (n : ℝ) * amp ^ 2 := by
  let v : Fin n → ℝ := fun i ↦ altDetVal amp (seasonIndex 2 (i.1 + 1))
  let m : ℝ := (∑ j : Fin n, v j) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hv_sq : ∀ i : Fin n, v i ^ 2 = amp ^ 2 := fun i ↦ by
    dsimp only [v, altDetVal]
    split_ifs <;> ring
  have hsum_v : ∑ j : Fin n, v j = (n : ℝ) * m := by
    dsimp only [m]; field_simp [hn_pos.ne']
  have horth : ∑ i : Fin n, altDetCentered n amp i ^ 2 =
      (∑ i : Fin n, v i ^ 2) - (n : ℝ) * m ^ 2 := by
    change ∑ i : Fin n, (v i - m) ^ 2 = _
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hup : ∑ i : Fin n, altDetCentered n amp i ^ 2 ≤ (n : ℝ) * amp ^ 2 := by
    have hsum_sq : ∑ i : Fin n, v i ^ 2 = (n : ℝ) * amp ^ 2 := by
      simp_rw [hv_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_nonneg hn_pos.le (sq_nonneg m)]
  let evenIdx : Fin (n / 2) → Fin n := fun k ↦ ⟨2 * k.1, by omega⟩
  let oddIdx : Fin (n / 2) → Fin n := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  have heven_inj : Function.Injective evenIdx := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [evenIdx] at this; omega)
  have hodd_inj : Function.Injective oddIdx := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [oddIdx] at this; omega)
  have hdisj : Disjoint (Finset.univ.image evenIdx) (Finset.univ.image oddIdx) :=
    Finset.disjoint_left.mpr fun x hxe hxo ↦ by
      rcases Finset.mem_image.mp hxe with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hxo with ⟨k₂, _, h⟩
      have := congrArg Fin.val h
      dsimp [evenIdx, oddIdx] at this
      omega
  have hsub_sum : ∑ i ∈ Finset.univ.image evenIdx ∪ Finset.univ.image oddIdx,
      altDetCentered n amp i ^ 2 ≤ ∑ i : Fin n, altDetCentered n amp i ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  rw [Finset.sum_union hdisj, Finset.sum_image fun _ _ _ _ h ↦ heven_inj h,
    Finset.sum_image fun _ _ _ _ h ↦ hodd_inj h, ← Finset.sum_add_distrib] at hsub_sum
  have hpair_ge : ∀ k : Fin (n / 2),
      2 * amp ^ 2 ≤ altDetCentered n amp (evenIdx k) ^ 2 + altDetCentered n amp (oddIdx k) ^ 2 :=
    fun k ↦ by
      have hs0 : seasonIndex 2 ((evenIdx k).1 + 1) = (1 : Fin 2) := by
        ext; simp [seasonIndex_val, evenIdx]
      have hs1 : seasonIndex 2 ((oddIdx k).1 + 1) = (0 : Fin 2) := by
        ext; simp [seasonIndex_val, oddIdx]; omega
      dsimp only [altDetCentered]
      rw [hs0, hs1]
      have hd1 : altDetVal amp (1 : Fin 2) = -amp := by simp [altDetVal]
      have hd0 : altDetVal amp (0 : Fin 2) = amp := by simp [altDetVal]
      rw [hd1, hd0]
      change 2 * amp ^ 2 ≤ (-amp - m) ^ 2 + (amp - m) ^ 2
      linarith [show (-amp - m) ^ 2 + (amp - m) ^ 2 = 2 * amp ^ 2 + 2 * m ^ 2 by ring, sq_nonneg m]
  have hsum_pairs : ((n / 2 : ℕ) : ℝ) * (2 * amp ^ 2) ≤
      ∑ i : Fin n, altDetCentered n amp i ^ 2 :=
    ((Finset.sum_le_sum fun k _ ↦ hpair_ge k).trans_eq' (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])).trans hsub_sum
  have hn_half : (n : ℝ) / 2 ≤ ((n / 2 : ℕ) : ℝ) * 2 := by
    have hnat : n ≤ 4 * (n / 2) := by omega
    have hR : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlo : ((n : ℝ) / 2) * amp ^ 2 ≤ ∑ i : Fin n, altDetCentered n amp i ^ 2 := by
    calc
      ((n : ℝ) / 2) * amp ^ 2 ≤ (((n / 2 : ℕ) : ℝ) * 2) * amp ^ 2 :=
        mul_le_mul_of_nonneg_right hn_half (sq_nonneg amp)
      _ = ((n / 2 : ℕ) : ℝ) * (2 * amp ^ 2) := by ring
      _ ≤ ∑ i : Fin n, altDetCentered n amp i ^ 2 := hsum_pairs
  exact ⟨hlo, hup⟩

private lemma alternating_season_noise_tail {n : ℕ} (hn : 12 ≤ n) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    let μP := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let model := stdScaledNoiseModel n σ₀ hσ₀
    let A := AnomalyPartition.empty n
    μP.real {ω | 4 * σ₀ ^ 2 * Real.sqrt (Real.log n) <
        ∑ i : Fin n, centeredSeasonVector 2 (model.ε ω) A i ^ 2} ≤
      4 * Real.exp (-(1 / 24 : ℝ) * Real.sqrt (Real.log n)) := by
  intro μP model A
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hsqrt_log_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hlog_pos.le, by nlinarith⟩
  let uRatio : ℝ := Real.sqrt (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ))
  have huRatio_pos : 0 < uRatio :=
    Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hlog_pos) hn_pos)
  have huRatio_le1 : uRatio ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by
      rw [one_pow, div_le_one hn_pos]; linarith⟩
  let u : ℝ := σ₀ * uRatio
  have hsqrt_lt3 : Real.sqrt (2 * Real.pi) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hc_ge : (1 / 4 : ℝ) ≤ 5 / (6 * Real.sqrt (2 * Real.pi)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcdf_hi : (1 / 2 : ℝ) + (1 / 4 : ℝ) * uRatio ≤ cdf (gaussianReal 0 1) (u / σ₀) := by
    have hphi := lemma_boundPhi (x := uRatio) huRatio_pos.le huRatio_le1
    have hdiv : u / σ₀ = uRatio := by dsimp [u]; field_simp [hσ₀.ne']
    have hmul := mul_le_mul_of_nonneg_right hc_ge huRatio_pos.le
    rw [hdiv]
    linarith
  have hcdf_lo : cdf (gaussianReal 0 1) (-u / σ₀) ≤ (1 / 2 : ℝ) - (1 / 4 : ℝ) * uRatio := by
    have hdiv : -u / σ₀ = -uRatio := by dsimp [u]; field_simp [hσ₀.ne']
    rw [hdiv, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    have hdiv2 : u / σ₀ = uRatio := by dsimp [u]; field_simp [hσ₀.ne']
    rw [hdiv2] at hcdf_hi
    linarith
  have hlen : AnomalyLengthSeasonAssump A :=
    ⟨by simp only [A, AnomalyPartition.totalLength_empty, CharP.cast_eq_zero]; positivity⟩
  have hκ : ∑ k : Fin A.K, 2 * ((k.cast (AnomalyPartition.empty_K n)).elim0 : ℝ) ≤
      (n : ℝ) / 24 := by
    have hzero : ∑ k : Fin A.K, 2 * ((k.cast (AnomalyPartition.empty_K n)).elim0 : ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (k.cast (AnomalyPartition.empty_K n)).elim0
    rw [hzero]
    positivity
  have hp_bd : ∀ p : Fin 2,
      μP.real {ω | u < |medianSeasonParam (model.ε ω) A p|} ≤
        2 * Real.exp (-(1 / 24 : ℝ) * Real.sqrt (Real.log n)) := fun p ↦ by
    let Vp := seasonIndices n 2 A p
    have hsz := lemma_sizeOfV0 2 (A := A) (Ahat := A)
      (κ := fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0) (Or.inl rfl) hlen hκ p
    have hVp_ge : (1 / 3 : ℝ) * (n : ℝ) ≤ (Vp.card : ℝ) := by
      have h12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsz1 : (5 / 6 : ℝ) * ((n : ℝ) / 2) - 1 ≤ (Vp.card : ℝ) := by
        simpa [A, Vp] using hsz.1
      linarith
    have hVp_pos : 0 < Vp.card := by
      exact_mod_cast (show (0 : ℝ) < (Vp.card : ℝ) by linarith)
    let η : ℝ := (1 / 4 : ℝ) * (Vp.card : ℝ) * uRatio
    have hη_pos : 0 < η := by positivity
    have hexp_le : Real.exp (-2 * η ^ 2 / (Vp.card : ℝ)) ≤
        Real.exp (-(1 / 24 : ℝ) * Real.sqrt (Real.log n)) := by
      refine Real.exp_le_exp.mpr ?_
      have hu_sq : uRatio ^ 2 = Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) :=
        Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) hn_pos.le)
      have hVp_pos_r : (0 : ℝ) < (Vp.card : ℝ) := Nat.cast_pos.mpr hVp_pos
      have hcalc : -2 * η ^ 2 / (Vp.card : ℝ) =
          -(1 / 8 : ℝ) * (Vp.card : ℝ) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ)) := by
        dsimp only [η]
        rw [mul_pow, mul_pow, hu_sq]
        field_simp [hVp_pos_r.ne']
        ring
      rw [hcalc]
      have hmul : (1 / 24 : ℝ) * Real.sqrt (Real.log n) ≤
          (1 / 8 : ℝ) * (Vp.card : ℝ) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ)) := by
        rw [show (1 / 8 : ℝ) * (Vp.card : ℝ) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ)) =
          ((1 / 8 : ℝ) * (Vp.card : ℝ) / (n : ℝ)) * Real.sqrt (Real.log n) by ring]
        have hcoef : (1 / 24 : ℝ) ≤ (1 / 8 : ℝ) * (Vp.card : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; linarith
        exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
      linarith
    have h_hi : μP.real {ω | u < medianSeasonParam (model.ε ω) A p} ≤
        Real.exp (-(1 / 24 : ℝ) * Real.sqrt (Real.log n)) := by
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μP _)).trans
        ((indicator_sum_hoeffding model Vp (fun _ ↦ Set.Iic u)
          (fun _ ↦ measurableSet_Iic) hη_pos).2.trans hexp_le)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcnt : ((Vp.filter fun j ↦ model.ε ω j ≤ u).card : ℝ) ≤ (Vp.card : ℝ) / 2 := by
        by_contra hlt
        exact absurd (medianSeasonParam_le_of_half_lt_count (model.ε ω) A p u (not_le.mp hlt))
          (not_le.mpr hω)
      have hind : ∑ j ∈ Vp, (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (model.ε ω j) =
          ((Vp.filter fun j ↦ model.ε ω j ≤ u).card : ℝ) := by
        simp [Set.indicator_apply, Set.mem_Iic, Finset.sum_boole]
      have hexp : (Vp.card : ℝ) / 2 + η ≤
          ∑ j ∈ Vp, μP.real {ω' | model.ε ω' j ∈ Set.Iic u} := by
        have hsum := Finset.sum_le_sum (s := Vp)
          (f := fun _ ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * uRatio)
          (g := fun j ↦ μP.real {ω' | model.ε ω' j ∈ Set.Iic u}) fun j _ ↦ by
            change (1 / 2 : ℝ) + (1 / 4 : ℝ) * uRatio ≤ μP.real {ω' | model.ε ω' j ≤ u}
            rwa [noise_prob_le_eq_cdf model j u]
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        dsimp only [η]
        linarith
      rw [hind]
      linarith
    have h_lo : μP.real {ω | medianSeasonParam (model.ε ω) A p < -u} ≤
        Real.exp (-(1 / 24 : ℝ) * Real.sqrt (Real.log n)) := by
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μP _)).trans
        ((indicator_sum_hoeffding model Vp (fun _ ↦ Set.Iic (-u))
          (fun _ ↦ measurableSet_Iic) hη_pos).1.trans hexp_le)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcnt_lt : (Vp.card - 1) / 2 < (Vp.filter fun j ↦ model.ε ω j < -u).card := by
        by_contra hle
        exact absurd (le_medianSeasonParam_of_lt_count (model.ε ω) A p (-u) hVp_pos
          (Nat.le_of_not_lt hle)) (not_le.mpr hω)
      have hcnt_le : (Vp.card : ℝ) / 2 ≤
          ((Vp.filter fun j ↦ model.ε ω j ≤ -u).card : ℝ) := by
        have hsub : (Vp.filter fun j ↦ model.ε ω j < -u) ⊆
            Vp.filter fun j ↦ model.ε ω j ≤ -u := fun j hj ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.le⟩
        have hnat : Vp.card ≤ 2 * (Vp.filter fun j ↦ model.ε ω j ≤ -u).card := by
          have := Finset.card_le_card hsub
          omega
        have hR : (Vp.card : ℝ) ≤ 2 * ((Vp.filter fun j ↦ model.ε ω j ≤ -u).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hind : ∑ j ∈ Vp, (Set.Iic (-u)).indicator (fun _ ↦ (1 : ℝ)) (model.ε ω j) =
          ((Vp.filter fun j ↦ model.ε ω j ≤ -u).card : ℝ) := by
        simp [Set.indicator_apply, Set.mem_Iic, Finset.sum_boole]
      have hexp : ∑ j ∈ Vp, μP.real {ω' | model.ε ω' j ∈ Set.Iic (-u)} ≤
          (Vp.card : ℝ) / 2 - η := by
        have hsum := Finset.sum_le_sum (s := Vp)
          (f := fun j ↦ μP.real {ω' | model.ε ω' j ∈ Set.Iic (-u)})
          (g := fun _ ↦ (1 / 2 : ℝ) - (1 / 4 : ℝ) * uRatio) fun j _ ↦ by
            change μP.real {ω' | model.ε ω' j ≤ -u} ≤ (1 / 2 : ℝ) - (1 / 4 : ℝ) * uRatio
            rwa [noise_prob_le_eq_cdf model j (-u)]
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        dsimp only [η]
        linarith
      rw [hind]
      linarith
    have hunion : {ω | u < |medianSeasonParam (model.ε ω) A p|} ⊆
        {ω | u < medianSeasonParam (model.ε ω) A p} ∪
        {ω | medianSeasonParam (model.ε ω) A p < -u} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs] at hω ⊢
      exact hω.imp id fun h ↦ by linarith
    exact (measureReal_mono hunion (measure_ne_top μP _)).trans
      ((measureReal_union_le _ _).trans (by linarith))
  have hsub_all : {ω | 4 * σ₀ ^ 2 * Real.sqrt (Real.log n) <
        ∑ i : Fin n, centeredSeasonVector 2 (model.ε ω) A i ^ 2} ⊆
      {ω | u < |medianSeasonParam (model.ε ω) A 0|} ∪
      {ω | u < |medianSeasonParam (model.ε ω) A 1|} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hmed_all : ∀ p : Fin 2, |medianSeasonParam (model.ε ω) A p| ≤ u := fun p ↦ by
      fin_cases p
      · exact hnot.1
      · exact hnot.2
    have hpt : ∀ i : Fin n, |centeredSeasonVector 2 (model.ε ω) A i| ≤ 2 * u := fun i ↦ by
      rw [centeredSeasonVector_apply]
      have hmed_i : |medianSeasonParam (model.ε ω) A (seasonIndex 2 (i.1 + 1))| ≤ u :=
        hmed_all _
      have hsum_le : |∑ j : Fin n, medianSeasonParam (model.ε ω) A (seasonIndex 2 (j.1 + 1))| ≤
          (n : ℝ) * u :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hmed_all _).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      have hmean_le :
          |(∑ j : Fin n, medianSeasonParam (model.ε ω) A (seasonIndex 2 (j.1 + 1))) / (n : ℝ)| ≤
            u := by
        rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
        linarith
      exact (abs_sub _ _).trans (by linarith)
    have hsum_sq : ∑ i : Fin n, centeredSeasonVector 2 (model.ε ω) A i ^ 2 ≤
        (n : ℝ) * (2 * u) ^ 2 := by
      calc ∑ i : Fin n, centeredSeasonVector 2 (model.ε ω) A i ^ 2
          ≤ ∑ _i : Fin n, (2 * u) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (centeredSeasonVector 2 (model.ε ω) A i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2
        _ = (n : ℝ) * (2 * u) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrhs_eq : (n : ℝ) * (2 * u) ^ 2 = 4 * σ₀ ^ 2 * Real.sqrt (Real.log n) := by
      dsimp only [u, uRatio]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) hn_pos.le)]
      field_simp [hn_pos.ne']
      ring
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  exact (measureReal_mono hsub_all (measure_ne_top μP _)).trans
    ((measureReal_union_le _ _).trans (by linarith [hp_bd 0, hp_bd 1]))

private lemma tendsto_sqrt_log_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [hlog.eventually_ge_atTop (max b 0 ^ 2)] with n hn
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hn)

private lemma tendsto_four_exp_neg_sqrt_log_zero :
    Filter.Tendsto (fun n : ℕ ↦ 4 * Real.exp (-(1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ))))
      Filter.atTop (𝓝 0) := by
  have hbot : Filter.Tendsto (fun n : ℕ ↦ -(1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    filter_upwards [tendsto_sqrt_log_atTop.eventually_ge_atTop (-24 * b)] with n hn
    linarith
  simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul 4

private lemma empty_setting2_assumps {n : ℕ} {C₁₉ σ₀ c : ℝ} (hC₁₉ : 0 < C₁₉) (hσ₀ : 0 < σ₀)
    (hc0 : 0 ≤ c) (hc : c ≤ C₁₉) :
    let A := AnomalyPartition.empty n
    let R : Fin n → ℝ := altRemainder n (c * Real.sqrt (Real.log n / (n : ℝ)) * σ₀)
    SeasonalitySetting (P := 2) A A 0 R 0 σ₀ C₁₉ (emptyAnomalyParam n) ∧
      SegmentLengthTrendAssump A (emptyAnomalyParam n) σ₀ 1 1 n ∧
      (1 ≤ n → AnomalyLengthSeasonAssump A) := by
  refine ⟨⟨hC₁₉, (isZeroMeanSeason_iff _).mpr (by simp),
      ⟨0, by ext i; simp [seasonVector_apply]⟩, fun i ↦ ?_, Or.inl rfl⟩,
    ⟨zero_lt_one, zero_lt_one,
      fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0,
      fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0,
      fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0,
      fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0⟩,
    fun hn1 ↦ ⟨?_⟩⟩
  · rw [altRemainder_abs_eq n (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) hσ₀.le
  · rw [AnomalyPartition.totalLength_empty, CharP.cast_eq_zero]
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    linarith

private lemma alternating_season_prob_tendsto_zero {C₁₉ C₂₀ : ℝ} (hC₁₉ : 0 < C₁₉)
    (σ₀ : ℕ → ℝ) (hσ₀_pos : ∀ n, 0 < σ₀ n)
    (hσ₀_ge : ∀ᶠ n : ℕ in Filter.atTop, 8 * C₂₀ / C₁₉ ^ 2 + 1 ≤ σ₀ n) :
    let P : ℕ := 2
    let A := fun n ↦ AnomalyPartition.empty n
    let R : ∀ n, Fin n → ℝ := fun n ↦
      altRemainder n (C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀ n)
    let Y : ∀ n, (Fin n → ℝ) → Fin n → ℝ := fun n ω j ↦ R n j + (σ₀ n) * ω j
    let μP := fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    Filter.Tendsto (fun n ↦ (μP n).real {ω |
        ∑ i : Fin n, (centeredSeasonVector P (Y n ω) (A n) i - 0) ^ 2 ≤
          C₂₀ * Real.log n * σ₀ n})
      Filter.atTop (𝓝 0) := by
  intro P A R Y μP
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ (μP n).real {ω | 4 * σ₀ n ^ 2 * Real.sqrt (Real.log n) <
        ∑ i : Fin n, centeredSeasonVector 2 ((stdScaledNoiseModel n (σ₀ n) (hσ₀_pos n)).ε ω)
          (A n) i ^ 2})
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      tendsto_four_exp_neg_sqrt_log_zero
    filter_upwards [Filter.eventually_atTop.mpr ⟨12, fun _ hn ↦ hn⟩,
      hlog_atTop.eventually_ge_atTop 1] with n hn hlg1
    exact alternating_season_noise_tail hn hlg1 (hσ₀_pos n)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hratio
  filter_upwards [Filter.eventually_atTop.mpr ⟨12, fun _ hn ↦ hn⟩,
    hlog_atTop.eventually_ge_atTop 1,
    tendsto_sqrt_log_atTop.eventually_gt_atTop (32 / C₁₉ ^ 2), hσ₀_ge] with n hn hlg1 hsqrt hσn
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (μP n) _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnoise
  rw [not_lt] at hnoise
  let amp : ℝ := C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀ n
  have hcent : ∀ i : Fin n,
      centeredSeasonVector 2 (Y n ω) (A n) i - 0 =
        altDetCentered n amp i +
          centeredSeasonVector 2 ((stdScaledNoiseModel n (σ₀ n) (hσ₀_pos n)).ε ω) (A n) i :=
    fun i ↦ by
      rw [sub_zero]
      exact centeredSeasonVector_add_altRemainder (by omega : 2 ≤ n) amp _ i
  have hsq_half : ∀ a b : ℝ, a ^ 2 / 2 - b ^ 2 ≤ (a + b) ^ 2 := fun a b ↦ by
    linarith [sq_nonneg (a + 2 * b)]
  have hsum_ge :
      (1 / 2 : ℝ) * (∑ i : Fin n, altDetCentered n amp i ^ 2) -
          (∑ i : Fin n, centeredSeasonVector 2
            ((stdScaledNoiseModel n (σ₀ n) (hσ₀_pos n)).ε ω) (A n) i ^ 2) ≤
        ∑ i : Fin n, (centeredSeasonVector 2 (Y n ω) (A n) i - 0) ^ 2 := by
    calc
      (1 / 2 : ℝ) * (∑ i : Fin n, altDetCentered n amp i ^ 2) -
          (∑ i : Fin n, centeredSeasonVector 2
            ((stdScaledNoiseModel n (σ₀ n) (hσ₀_pos n)).ε ω) (A n) i ^ 2)
          = ∑ i : Fin n, (altDetCentered n amp i ^ 2 / 2 -
              centeredSeasonVector 2
                ((stdScaledNoiseModel n (σ₀ n) (hσ₀_pos n)).ε ω) (A n) i ^ 2) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin n, (centeredSeasonVector 2 (Y n ω) (A n) i - 0) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by rw [hcent i]; exact hsq_half _ _
  have hdet_ge := (altDetCentered_sum_sq_bounds (by omega : 2 ≤ n) amp).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hamp_sq : ((n : ℝ) / 2) * amp ^ 2 = (1 / 2 : ℝ) * C₁₉ ^ 2 * σ₀ n ^ 2 * Real.log n := by
    dsimp only [amp]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le)]
    field_simp [hn_pos.ne']
  have hσ_pos := hσ₀_pos n
  have hdet_lead : C₂₀ * Real.log n * σ₀ n + (1 / 4 : ℝ) * C₁₉ ^ 2 * σ₀ n ^ 2 * Real.log n / 2 ≤
      (1 / 4 : ℝ) * C₁₉ ^ 2 * σ₀ n ^ 2 * Real.log n := by
    have hmul : 8 * C₂₀ ≤ C₁₉ ^ 2 * σ₀ n := by
      have h1 : 8 * C₂₀ / C₁₉ ^ 2 ≤ σ₀ n := by linarith
      exact (div_le_iff₀ (sq_pos_of_pos hC₁₉)).mp h1 |>.trans_eq (mul_comm _ _)
    have h2 : C₂₀ ≤ (1 / 8 : ℝ) * C₁₉ ^ 2 * σ₀ n := by linarith
    have hpos_f : 0 < Real.log (n : ℝ) * σ₀ n := mul_pos (by linarith) hσ_pos
    nlinarith
  have hnoise_lt : 4 * σ₀ n ^ 2 * Real.sqrt (Real.log n) <
      (1 / 8 : ℝ) * C₁₉ ^ 2 * σ₀ n ^ 2 * Real.log n := by
    have h1 : 32 / C₁₉ ^ 2 * Real.sqrt (Real.log n) <
        Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
      mul_lt_mul_of_pos_right hsqrt (Real.sqrt_pos.mpr (by linarith))
    rw [Real.mul_self_sqrt (by linarith)] at h1
    have h2 : 32 * Real.sqrt (Real.log n) < C₁₉ ^ 2 * Real.log n := by
      have h1m := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hC₁₉)
      field_simp [hC₁₉.ne'] at h1m
      linarith
    nlinarith [sq_pos_of_pos hσ_pos]
  linarith

/-- Replacing `σ₀ ^ 2` by unsquared `σ₀` in `Proposition 4`
breaks scale homogeneity asymptotically as `n → ∞`: for any remainder constant `C₁₉ > 0` and any
`σ₀`-independent threshold constant `C₂₀ > 0` (such as `C₂₀ := 1 + C₁₉` in `main.tex:2557`),
choosing fixed `σ₀ := 8 * C₂₀ / C₁₉ ^ 2 + 1 > 0`, `P = 2`, `A_n = AnomalyPartition.empty n`,
`S_n = 0`, `b_n = 0`, and the alternating remainder `R n i = ± C₁₉ √(log n / n) σ₀` satisfies
`SeasonalitySetting`, `SegmentLengthTrendAssump`, and `AnomalyLengthSeasonAssump` (`1 ≤ n`), yet
the probability of `∑ i, (ŝ_i - S_i) ^ 2 ≤ C₂₀ log(n) σ₀` converges to `0` as `n → ∞`. -/
theorem counterexample_prop4_unsquared_sigma0 {C₁₉ C₂₀ : ℝ} (hC₁₉ : 0 < C₁₉) (hC₂₀ : 0 < C₂₀) :
    ∃ (σ₀ : ℝ) (hσ₀ : 0 < σ₀),
      let A := fun n ↦ AnomalyPartition.empty n
      let R : ∀ n, Fin n → ℝ := fun n ↦ altRemainder n (C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀)
      let μP := fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
      let model := fun n ↦ stdScaledNoiseModel n σ₀ hσ₀
      (∀ n, IsProbabilityMeasure (μP n)) ∧
      (∀ n, SeasonalitySetting (P := 2) (A n) (A n) 0 (R n) 0 σ₀ C₁₉ (emptyAnomalyParam n)) ∧
      (∀ n, SegmentLengthTrendAssump (A n) (emptyAnomalyParam n) σ₀ 1 1 n) ∧
      (∀ n, 1 ≤ n → AnomalyLengthSeasonAssump (A n)) ∧
      Filter.Tendsto (fun n ↦ (μP n).real {ω |
          let Y : Fin n → ℝ := fun j ↦ (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j +
            (model n).ε ω j
          ∑ i : Fin n, (centeredSeasonVector 2 Y (A n) i - 0) ^ 2 ≤
            C₂₀ * Real.log n * σ₀})
        Filter.atTop (𝓝 0) := by
  let σ₀ : ℝ := 8 * C₂₀ / C₁₉ ^ 2 + 1
  have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; positivity
  refine ⟨σ₀, hσ₀, fun _ ↦ inferInstance,
    fun n ↦ (empty_setting2_assumps hC₁₉ hσ₀ hC₁₉.le le_rfl).1,
    fun n ↦ (empty_setting2_assumps hC₁₉ hσ₀ hC₁₉.le le_rfl).2.1,
    fun n hn1 ↦ (empty_setting2_assumps hC₁₉ hσ₀ hC₁₉.le le_rfl).2.2 hn1, ?_⟩
  have hY : ∀ n ω, (fun j ↦ (AnomalyPartition.empty n).signal (emptyAnomalyParam n) j + 0 + 0 +
      altRemainder n (C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀) j +
      (stdScaledNoiseModel n σ₀ hσ₀).ε ω j) =
      fun j ↦ altRemainder n (C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀) j + σ₀ * ω j :=
    fun n ω ↦ funext fun j ↦ by simp [AnomalyPartition.signal_empty, stdScaledNoiseModel]
  simpa only [hY] using alternating_season_prob_tendsto_zero hC₁₉ (fun _ ↦ σ₀) (fun _ ↦ hσ₀)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- Even if the constant `C₂₀ > 0` in the unrepaired linear-in-`σ₀` bound of `Proposition 4` is
allowed to vary freely after fixing the model, for any noise sequence with growing `σ₀ n = n + 1`
(`STADNoiseModel` varying with `n`) and any `C₁₉ > 0`, all `Setting 2` assumptions hold while for
every `C₂₀ > 0` the probability of `∑ i, (ŝ_i - S_i) ^ 2 ≤ C₂₀ log(n) σ₀(n)` converges to `0`. -/
theorem counterexample_prop4_unsquared_varying_sigma0 {C₁₉ : ℝ} (hC₁₉ : 0 < C₁₉) :
    let σ₀ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hσ₀ : ∀ n, 0 < σ₀ n := fun n ↦ by dsimp [σ₀]; positivity
    let A := fun n ↦ AnomalyPartition.empty n
    let R : ∀ n, Fin n → ℝ := fun n ↦
      altRemainder n (C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀ n)
    let μP := fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let model := fun n ↦ stdScaledNoiseModel n (σ₀ n) (hσ₀ n)
    (∀ n, IsProbabilityMeasure (μP n)) ∧
    (∀ n, SeasonalitySetting (P := 2) (A n) (A n) 0 (R n) 0 (σ₀ n) C₁₉ (emptyAnomalyParam n)) ∧
    (∀ n, SegmentLengthTrendAssump (A n) (emptyAnomalyParam n) (σ₀ n) 1 1 n) ∧
    (∀ n, 1 ≤ n → AnomalyLengthSeasonAssump (A n)) ∧
    ∀ {C₂₀ : ℝ}, 0 < C₂₀ →
      Filter.Tendsto (fun n ↦ (μP n).real {ω |
          let Y : Fin n → ℝ := fun j ↦ (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j +
            (model n).ε ω j
          ∑ i : Fin n, (centeredSeasonVector 2 Y (A n) i - 0) ^ 2 ≤
            C₂₀ * Real.log n * σ₀ n})
        Filter.atTop (𝓝 0) := by
  intro σ₀ hσ₀ A R μP model
  refine ⟨fun _ ↦ inferInstance,
    fun n ↦ (empty_setting2_assumps hC₁₉ (hσ₀ n) hC₁₉.le le_rfl).1,
    fun n ↦ (empty_setting2_assumps hC₁₉ (hσ₀ n) hC₁₉.le le_rfl).2.1,
    fun n hn1 ↦ (empty_setting2_assumps hC₁₉ (hσ₀ n) hC₁₉.le le_rfl).2.2 hn1,
    fun {C₂₀} _ ↦ ?_⟩
  have hY : ∀ n ω, (fun j ↦ (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j +
      (model n).ε ω j) = fun j ↦ R n j + σ₀ n * ω j :=
    fun n ω ↦ funext fun j ↦ by
      dsimp only [A, model]
      simp [AnomalyPartition.signal_empty, stdScaledNoiseModel]
  simpa only [hY] using alternating_season_prob_tendsto_zero hC₁₉ σ₀ hσ₀
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * C₂₀ / C₁₉ ^ 2 + 1)).mono
      fun n hn ↦ by dsimp only [σ₀]; linarith)

/-- In `Theorem 1` (`main.tex:2675→2685`), combining `∑ (ŝ_i - S_i)^2 ≤ C₂₀ log(n) σ₀` from
unrepaired `Proposition 4` into `Theorem 1`'s quadratic bound `C₃ σ₀ ^ 2 log n` fails when `σ₀`
is small relative to `C₂₀ / C₃`: for any `C₂₀ > 0` and `C₃ > 0`, choosing
`σ₀ := C₂₀ / (16 * C₃) > 0`, `C₁₉ := √(5 * C₃) + 1`, `P = 2`, `A_n = AnomalyPartition.empty n`,
`S_n = 0`, `b_n = 0`, and `R n i = ± √(5 * C₃) √(log n / n) σ₀` satisfies all `Setting 2`
assumptions (`1 ≤ n`), yet with probability converging to `1` as `n → ∞` the estimate satisfies
`∑ i, (ŝ_i - S_i)^2 ≤ C₂₀ log(n) σ₀` while simultaneously violating `C₃ σ₀ ^ 2 log n`
(`C₃ σ₀ ^ 2 log n < ∑ i, (ŝ_i - S_i)^2`). -/
theorem counterexample_thm1_unsquared_sigma0_step {C₂₀ C₃ : ℝ} (hC₂₀ : 0 < C₂₀) (hC₃ : 0 < C₃) :
    let σ₀ : ℝ := C₂₀ / (16 * C₃)
    have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; positivity
    let C₁₉ : ℝ := Real.sqrt (5 * C₃) + 1
    let A := fun n ↦ AnomalyPartition.empty n
    let R : ∀ n, Fin n → ℝ := fun n ↦
      altRemainder n (Real.sqrt (5 * C₃) * Real.sqrt (Real.log n / (n : ℝ)) * σ₀)
    let μP := fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let model := fun n ↦ stdScaledNoiseModel n σ₀ hσ₀
    (∀ n, IsProbabilityMeasure (μP n)) ∧
    (∀ n, SeasonalitySetting (P := 2) (A n) (A n) 0 (R n) 0 σ₀ C₁₉ (emptyAnomalyParam n)) ∧
    (∀ n, SegmentLengthTrendAssump (A n) (emptyAnomalyParam n) σ₀ 1 1 n) ∧
    (∀ n, 1 ≤ n → AnomalyLengthSeasonAssump (A n)) ∧
    Filter.Tendsto (fun n ↦ (μP n).real {ω |
        let Y : Fin n → ℝ := fun j ↦ (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j +
          (model n).ε ω j
        ∑ i : Fin n, (centeredSeasonVector 2 Y (A n) i - 0) ^ 2 ≤ C₂₀ * Real.log n * σ₀ ∧
          C₃ * σ₀ ^ 2 * Real.log n <
            ∑ i : Fin n, (centeredSeasonVector 2 Y (A n) i - 0) ^ 2})
      Filter.atTop (𝓝 1) := by
  intro σ₀ hσ₀ C₁₉ A R μP model
  have hC₁₉ : 0 < C₁₉ := by dsimp [C₁₉]; positivity
  have hle : Real.sqrt (5 * C₃) ≤ C₁₉ := by dsimp [C₁₉]; linarith
  refine ⟨fun _ ↦ inferInstance,
    fun n ↦ (empty_setting2_assumps hC₁₉ hσ₀ (Real.sqrt_nonneg _) hle).1,
    fun n ↦ (empty_setting2_assumps hC₁₉ hσ₀ (Real.sqrt_nonneg _) hle).2.1,
    fun n hn1 ↦ (empty_setting2_assumps hC₁₉ hσ₀ (Real.sqrt_nonneg _) hle).2.2 hn1, ?_⟩
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let E : ∀ n : ℕ, Set (Fin n → ℝ) := fun n ↦ {ω |
    let Y : Fin n → ℝ := fun j ↦ (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j +
      (model n).ε ω j
    ∑ i : Fin n, (centeredSeasonVector 2 Y (A n) i - 0) ^ 2 ≤ C₂₀ * Real.log n * σ₀ ∧
      C₃ * σ₀ ^ 2 * Real.log n <
        ∑ i : Fin n, (centeredSeasonVector 2 Y (A n) i - 0) ^ 2}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
    have hcoord : ∀ j : Fin n, Measurable fun ω : Fin n → ℝ ↦
        (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j + (model n).ε ω j := fun j ↦
      measurable_const.add ((model n).hmeas j)
    have hcent : ∀ i : Fin n, Measurable fun ω : Fin n → ℝ ↦
        centeredSeasonVector 2 (fun j ↦
          (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j + (model n).ε ω j) (A n) i - 0 :=
      fun i ↦ by
        simp_rw [centeredSeasonVector_apply]
        exact ((measurable_medianSeasonParam hcoord (A n) _).sub
          ((Finset.measurable_sum Finset.univ fun _ _ ↦
            measurable_medianSeasonParam hcoord (A n) _).div_const _)).sub measurable_const
    have hsum : Measurable fun ω : Fin n → ℝ ↦ ∑ i : Fin n,
        (centeredSeasonVector 2 (fun j ↦
          (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j + (model n).ε ω j)
            (A n) i - 0) ^ 2 :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (hcent i).pow_const 2
    exact (measurableSet_le hsum measurable_const).inter (measurableSet_lt measurable_const hsum)
  have hcompl : ∀ᶠ n : ℕ in Filter.atTop,
      (μP n).real (E n)ᶜ ≤ 4 * Real.exp (-(1 / 24 : ℝ) * Real.sqrt (Real.log n)) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨12, fun _ hn ↦ hn⟩,
      hlog_atTop.eventually_ge_atTop 1,
      tendsto_sqrt_log_atTop.eventually_gt_atTop (16 / C₃)] with n hn hlg1 hsqrt
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (μP n) _)).trans
      (alternating_season_noise_tail hn hlg1 hσ₀)
    rw [Set.mem_compl_iff] at hω
    simp only [E, Set.mem_ofPred_eq, not_and_or, not_le, not_lt] at hω
    by_contra hnoise
    rw [Set.mem_ofPred_eq, not_lt] at hnoise
    let amp : ℝ := Real.sqrt (5 * C₃) * Real.sqrt (Real.log n / (n : ℝ)) * σ₀
    have hcent : ∀ i : Fin n,
        centeredSeasonVector 2 (fun j ↦
          (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j + (model n).ε ω j) (A n) i - 0 =
          altDetCentered n amp i + centeredSeasonVector 2 ((model n).ε ω) (A n) i :=
      fun i ↦ by
        have hY : (fun j ↦ (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j + (model n).ε ω j) =
            fun j ↦ altRemainder n amp j + (model n).ε ω j := by
          ext j
          dsimp only [A, R, amp]
          simp [AnomalyPartition.signal_empty]
        rw [sub_zero, hY]
        exact centeredSeasonVector_add_altRemainder (by omega : 2 ≤ n) amp _ i
    have hsq_half : ∀ a b : ℝ, a ^ 2 / 2 - b ^ 2 ≤ (a + b) ^ 2 := fun a b ↦ by
      linarith [sq_nonneg (a + 2 * b)]
    have hsq_two : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
      linarith [sq_nonneg (a - b)]
    obtain ⟨hdet_ge, hdet_le⟩ := altDetCentered_sum_sq_bounds (by omega : 2 ≤ n) amp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hamp_sq : (n : ℝ) * amp ^ 2 = 5 * C₃ * σ₀ ^ 2 * Real.log n := by
      dsimp only [amp]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le)]
      field_simp [hn_pos.ne']
    have hsum_lo :
        (1 / 2 : ℝ) * (∑ i : Fin n, altDetCentered n amp i ^ 2) -
            (∑ i : Fin n, centeredSeasonVector 2 ((model n).ε ω) (A n) i ^ 2) ≤
          ∑ i : Fin n, (centeredSeasonVector 2 (fun j ↦
            (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j + (model n).ε ω j)
              (A n) i - 0) ^ 2 := by
      calc
        (1 / 2 : ℝ) * (∑ i : Fin n, altDetCentered n amp i ^ 2) -
            (∑ i : Fin n, centeredSeasonVector 2 ((model n).ε ω) (A n) i ^ 2)
            = ∑ i : Fin n, (altDetCentered n amp i ^ 2 / 2 -
                centeredSeasonVector 2 ((model n).ε ω) (A n) i ^ 2) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by rw [hcent i]; exact hsq_half _ _
    have hsum_hi :
        ∑ i : Fin n, (centeredSeasonVector 2 (fun j ↦
            (A n).signal (emptyAnomalyParam n) j + 0 + 0 + R n j + (model n).ε ω j)
              (A n) i - 0) ^ 2 ≤
          2 * (∑ i : Fin n, altDetCentered n amp i ^ 2) +
            2 * (∑ i : Fin n, centeredSeasonVector 2 ((model n).ε ω) (A n) i ^ 2) := by
      calc
        _ ≤ ∑ i : Fin n, (2 * altDetCentered n amp i ^ 2 +
              2 * centeredSeasonVector 2 ((model n).ε ω) (A n) i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by rw [hcent i]; exact hsq_two _ _
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hnoise_bd : 4 * σ₀ ^ 2 * Real.sqrt (Real.log n) <
        (1 / 4 : ℝ) * C₃ * σ₀ ^ 2 * Real.log n := by
      have h1 : 16 / C₃ * Real.sqrt (Real.log n) <
          Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
        mul_lt_mul_of_pos_right hsqrt (Real.sqrt_pos.mpr (by linarith))
      rw [Real.mul_self_sqrt (by linarith)] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hC₃
      field_simp [hC₃.ne'] at h2
      nlinarith [sq_pos_of_pos hσ₀]
    have hC₂₀_eq : C₂₀ * Real.log n * σ₀ = 16 * C₃ * σ₀ ^ 2 * Real.log n := by
      dsimp only [σ₀]
      field_simp [hC₃.ne']
    rcases hω with h1 | h2
    · linarith
    · linarith
  have hc : Filter.Tendsto (fun n ↦ 1 - (μP n).real (E n)) Filter.atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun n ↦ sub_nonneg.mpr <|
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by
        simp [Measure.real]))
      (hcompl.mono fun n hle ↦ by rwa [← probReal_compl_eq_one_sub (hE_meas n)])
      tendsto_four_exp_neg_sqrt_log_zero
  simpa [E] using hc.const_sub 1

end Papers.arxiv_2508_21128
