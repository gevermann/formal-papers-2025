module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.RefutedAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Refutations of `Lemma B.2`, `Lemma B.4`, `Thm 4.1 (4.5)`, and `Thm 4.2` (`arxiv-2508.11619`)

This module formalizes standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`)
refutations of `Lemma B.2` (`MainScript-July.tex` L1500–1503), `Lemma B.4` (`L1586–1590`),
`Theorem 4.1` eq. `(4.5)` (`L553–560`), and `Theorem 4.2` eq. `(4.8)` (`L639–648`) under all
standing and local hypotheses (`IsMarkovianSVineModel`, `Assumption1`–`Assumption3`, `IsPCAFactors`,
and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$).
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Analytic, CDF, and Shared `K = 1` Helpers -/

private lemma integral_abs_nuBump : ∫ x : ℝ, |x| ∂nuBump = 35 / 128 := by
  let fn : ℝ → ℝ := fun x ↦ |x| * rhoBump x
  have hm : Measurable (fun x ↦ ENNReal.ofReal (rhoBump x)) :=
    ENNReal.measurable_ofReal.comp continuous_rhoBump.measurable
  have hnu : ∫ x : ℝ, |x| ∂nuBump = ∫ x : ℝ, fn x ∂volume := by
    rw [nuBump_def, integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only [fn]; rw [smul_eq_mul, ENNReal.toReal_ofReal (rhoBump_nonneg x), mul_comm])
  have hint_eq : ∫ x : ℝ, fn x ∂volume = ∫ x in (-1 : ℝ)..1, fn x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · rcases eq_or_lt_of_le hx with rfl | _
      · norm_num [fn, rhoBump_apply]
      · dsimp [fn]
        rw [rhoBump_eq_zero_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith), mul_zero]
    · dsimp [fn]; rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (Or.inl hx)), mul_zero]
  have h01 : ∫ x in (0 : ℝ)..1, fn x = 35 / 256 := by
    have hcongr : ∫ x in (0 : ℝ)..1, fn x =
        ∫ x in (0 : ℝ)..1, (35 / 32 : ℝ) * x * (1 - x ^ 2) ^ 3 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        dsimp only [fn]; rw [abs_of_nonneg hx.1, rhoBump_apply,
          ite_eq_left_iff.mpr fun hn ↦ (hn (by rw [abs_of_nonneg hx.1]; exact hx.2)).elim]; ring
    let F : ℝ → ℝ := fun x ↦ -(35 / 256 : ℝ) * (1 - x ^ 2) ^ 4
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := F) (f' := fun x ↦ (35 / 32 : ℝ) * x * (1 - x ^ 2) ^ 3)
      (fun x _ ↦ ((((hasDerivAt_id' x).fun_pow 2 |>.const_sub 1).fun_pow 4).const_mul
        (-(35 / 256 : ℝ))).congr_deriv (by simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hcongr, hFTC]; norm_num [F]
  have hm10 : ∫ x in (-1 : ℝ)..0, fn x = ∫ x in (0 : ℝ)..1, fn x := by
    simpa [fn, abs_neg, rhoBump_neg] using
      (intervalIntegral.integral_comp_neg fn (a := 0) (b := 1)).symm
  have hfc : Continuous fn := continuous_abs.mul continuous_rhoBump
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable (μ := volume) (-1 : ℝ) 0)
    (hfc.intervalIntegrable (μ := volume) (0 : ℝ) 1)).symm
  rw [hnu, hint_eq, hsplit, hm10, h01]; norm_num

private lemma cdf_nuBump_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : cdf nuBump x = 0 := by
  have := isProbabilityMeasure_nuBump
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  have hsub : Set.Iic x ⊆ {y : ℝ | 1 < |y|} ∪ {-1} := fun y hy ↦ by
    rcases eq_or_lt_of_le ((Set.mem_Iic.mp hy).trans hx) with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (show 1 < |y| by rw [abs_of_neg (by linarith)]; linarith)
  have h1 : nuBump {y : ℝ | 1 < |y|} = 0 := by
    rw [show {y : ℝ | 1 < |y|} = {y : ℝ | ¬ |y| ≤ 1} from by ext; simp, ← ae_iff]
    exact nuBump_ae_abs_le_one
  have h0 : nuBump ({y : ℝ | 1 < |y|} ∪ {-1}) = 0 := le_antisymm
    ((measure_union_le _ _).trans (by rw [h1, nullSingletonClass_nuBump.1 _, add_zero])) bot_le
  rw [measure_mono_null hsub h0, ENNReal.toReal_zero]

private lemma nuBump_real_Ioc_eq {a b : ℝ} (hab : a ≤ b) :
    nuBump.real (Set.Ioc a b) = cdf nuBump b - cdf nuBump a := by
  have := isProbabilityMeasure_nuBump
  have hdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by ext t; simp [Set.mem_Ioc, and_comm]
  rw [← hdiff, measureReal_sdiff (fun _ ht ↦ (Set.mem_Iic.mp ht).trans hab) measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real]

private lemma cdf_nuBump_sub_eq_integral {a b : ℝ} (hab : a ≤ b) :
    cdf nuBump b - cdf nuBump a = ∫ t in a..b, rhoBump t := by
  have := isProbabilityMeasure_nuBump
  rw [← nuBump_real_Ioc_eq hab, measureReal_def, nuBump_def,
    withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal continuous_rhoBump.integrableOn_Ioc
      (.of_forall rhoBump_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ rhoBump_nonneg _),
    ← intervalIntegral.integral_of_le hab]

private lemma cdf_nuBump_sub_zero_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (35 / 32 : ℝ) * (1 - 3 * y ^ 2) * y ≤ cdf nuBump y - cdf nuBump 0 ∧
      cdf nuBump y - cdf nuBump 0 ≤ (35 / 32 : ℝ) * y := by
  rw [cdf_nuBump_sub_eq_integral hy0]; constructor
  · have hlb := intervalIntegral.integral_mono_on (μ := volume) hy0
      (intervalIntegrable_const (μ := volume) (c := (35 / 32 : ℝ) * (1 - 3 * y ^ 2)))
      (continuous_rhoBump.intervalIntegrable _ _) fun t ht ↦ by
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ht_sq : t ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
        have hdiff : (1 - t ^ 2) ^ 3 - (1 - 3 * t ^ 2) = t ^ 4 * (3 - t ^ 2) := by ring
        have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr ht1
        have hpoly : 1 - 3 * t ^ 2 ≤ (1 - t ^ 2) ^ 3 := by
          linarith [mul_nonneg (pow_nonneg ht.1 4) (by linarith : (0 : ℝ) ≤ 3 - t ^ 2)]
        rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ht1).elim]
        have h32 : (35 / 32 : ℝ) * (1 - 3 * y ^ 2) ≤ (35 / 32 : ℝ) * (1 - 3 * t ^ 2) := by
          nlinarith
        nlinarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlb; linarith
  · have hub := intervalIntegral.integral_mono_on (μ := volume) hy0
      (continuous_rhoBump.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := (35 / 32 : ℝ))) fun t _ ↦ rhoBump_le t
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub; linarith

private lemma hasDerivAt_cdf_nuBump (x : ℝ) : HasDerivAt (cdf nuBump) (rhoBump x) x := by
  have heq : ∀ t : ℝ, cdf nuBump t = ∫ s in (-1 : ℝ)..t, rhoBump s := fun t ↦ by
    by_cases ht : t ≤ -1
    · rw [cdf_nuBump_eq_zero_of_le_neg_one ht, intervalIntegral.integral_symm]
      have h0 : ∫ s in t..(-1 : ℝ), rhoBump s = ∫ _ in t..(-1 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le ht] at hs
          rcases eq_or_lt_of_le hs.2 with rfl | _
          · norm_num [rhoBump_apply]
          · exact rhoBump_eq_zero_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith)
      rw [h0, intervalIntegral.integral_zero, neg_zero]
    · rw [← sub_zero (cdf nuBump t), ← cdf_nuBump_eq_zero_of_le_neg_one (le_refl (-1 : ℝ)),
        cdf_nuBump_sub_eq_integral (not_le.mp ht).le]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_rhoBump.intervalIntegrable _ _)
    continuous_rhoBump.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_rhoBump.continuousAt).congr_of_eventuallyEq (.of_forall heq)

private lemma k1Affine_rot_cdf_eq (c : ℝ) (h : Fin 1 → ℝ) (hh : h 0 = 1) (x : ℝ) :
    k1Mu.real {ω | (∑ k : Fin 1, h k * ∑ l : Fin 1,
      (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l * (k1AffineModel c).F 1 ω l) ≤ x} =
      cdf nuBump (x / 3 - c) := by
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have hset : {ω : k1Omega | (∑ k : Fin 1, h k * ∑ l : Fin 1,
      (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l * (k1AffineModel c).F 1 ω l) ≤ x} =
      (fun ω : k1Omega ↦ (ω 1).1) ⁻¹' Set.Iic (x / 3 - c) := by
    ext ω
    simp only [Fin.sum_univ_one, hh, one_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, k1AffineModel_F_apply, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_Iic]
    constructor <;> intro <;> linarith
  have hm : Measurable (fun ω : k1Omega ↦ (ω 1).1) := measurable_fst.comp (measurable_pi_apply 1)
  rw [hset, measureReal_def, ← Measure.map_apply hm measurableSet_Iic, k1_coord_map 1,
    ← measureReal_def, ← ProbabilityTheory.cdf_eq_real]

private lemma k1Affine_rot_cdf_witness (c : ℝ) :
    ∀ (θH : Fin 1 → Fin (1 - 1) → ℝ) (j : Fin 1) (x : ℝ),
      cdf nuBump (x / 3 - c) = k1Mu.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1) k l *
            (k1AffineModel c).F 1 ω l) ≤ x} := by
  have hw := k1Affine_joint_witness c; intro θH j x; fin_cases j
  have : Subsingleton (Fin 1 → Fin (1 - 1) → ℝ) :=
    inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
  have hcol : (fun k : Fin 1 ↦ sphericalRotMatrix 1 θH k 0) 0 = 1 := by
    rw [Subsingleton.elim θH 0, hw.2.2.2.2.2.2.2.2.2.1]; rfl
  rw [hw.2.2.2.2.2.2.2.2.2.2.1]
  exact (k1Affine_rot_cdf_eq c (fun k ↦ sphericalRotMatrix 1 θH k 0) hcol x).symm

private lemma k1_TSeq_ge_32 (m : ℕ) : 32 ≤ TSeq m := by
  rw [TSeq_def]; exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ m + 2) 5)

private lemma k1_sqrt_TSeq_gt_4 (m : ℕ) : 4 < Real.sqrt (TSeq m : ℝ) := by
  simpa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
    Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 16)
      (lt_of_lt_of_le (by norm_num : (16 : ℝ) < 32) (Nat.cast_le.mpr (k1_TSeq_ge_32 m)))

private lemma sqrt_mul_inv_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * x⁻¹ = (Real.sqrt x)⁻¹ := by
  have hne := (Real.sqrt_pos.mpr hx).ne'
  calc Real.sqrt x * x⁻¹ = Real.sqrt x * (Real.sqrt x * Real.sqrt x)⁻¹ := by
        rw [Real.mul_self_sqrt hx.le]
    _ = (Real.sqrt x)⁻¹ := by field_simp

private lemma half_sqrt_eq_inv_sqrt_mul {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) * Real.sqrt x = (Real.sqrt x)⁻¹ * ((1 / 2 : ℝ) * x) := by
  have hne := (Real.sqrt_pos.mpr hx).ne'
  calc (1 / 2 : ℝ) * Real.sqrt x
      = (Real.sqrt x)⁻¹ * ((1 / 2 : ℝ) * (Real.sqrt x * Real.sqrt x)) := by field_simp
    _ = (Real.sqrt x)⁻¹ * ((1 / 2 : ℝ) * x) := by rw [Real.mul_self_sqrt hx.le]

private lemma hatG_mem_Icc {T K : ℕ} (hT : 1 ≤ T) (h : Fin K → ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) : hatG h F x ∈ Set.Icc (0 : ℝ) 1 := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; rw [hatG_def]
  refine ⟨mul_nonneg (inv_nonneg.mpr hTpos.le)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  rw [← div_eq_inv_mul, div_le_one hTpos]
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
    split_ifs <;> norm_num).trans_eq (by simp)

private lemma tildeG_mem_Icc {T K : ℕ} (hT : 1 ≤ T) (h : Fin K → ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) : tildeG h F x ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [tildeG_def, hatG_def] using hatG_mem_Icc hT h F x

private lemma aTerm_abs_le_two {K : ℕ} {G : ℝ → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (h : Fin K → ℝ) (R0 : Matrix (Fin K) (Fin K) ℝ) (x z : ℝ) (Ft : Fin K → ℝ) :
    |aTerm G h R0 x z Ft| ≤ 2 := by
  rw [aTerm_def]
  have hb (u y : ℝ) : |(if u ≤ y then (1 : ℝ) else 0) - G y| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hG0 y, hG1 y]
  exact (abs_sub _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by norm_num))

private lemma abs_sSup_ge_of_mem {S : Set ℝ} {b x : ℝ} (hb : BddAbove S)
    (hx : x ∈ S) (h0 : 0 ≤ x) (hbx : b ≤ x) : b ≤ |sSup S| := by
  rw [abs_of_nonneg (h0.trans (le_csSup hb hx))]; exact hbx.trans (le_csSup hb hx)

private lemma sum_sq_filter_card_le {T : ℕ} {f : Fin T → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hsq : ∑ t : Fin T, (f t) ^ 2 = T) {p : Fin T → Prop} [DecidablePred p]
    (hp : ∀ t, p t → c ≤ f t) : c ^ 2 * ((Finset.univ.filter p).card : ℝ) ≤ T := by
  calc c ^ 2 * ((Finset.univ.filter p).card : ℝ)
      = ∑ _t ∈ Finset.univ.filter p, c ^ 2 := by simp; ring
    _ ≤ ∑ t ∈ Finset.univ.filter p, (f t) ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ hc (hp t (Finset.mem_filter.mp ht).2) 2
    _ ≤ ∑ t : Fin T, (f t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = T := hsq

private lemma probReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) : μ.real {ω | P ω} = 1 := by
  have h1 : (1 : ENNReal) ≤ μ {ω | P ω} := calc
    (1 : ENNReal) = μ Set.univ := measure_univ.symm
    _ = μ ({ω | P ω} ∪ {ω | P ω}ᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ {ω | P ω} + μ {ω | P ω}ᶜ := measure_union_le _ _
    _ = μ {ω | P ω} := by rw [show {ω | P ω}ᶜ = {ω | ¬ P ω} from rfl, ae_iff.mp h, add_zero]
  rw [measureReal_def, le_antisymm prob_le_one h1, ENNReal.toReal_one]

private lemma k1Affine_iid_avg_chebyshev {T : ℕ} (hT : 1 ≤ T) (f : ℝ → ℝ)
    (hf_m : Measurable f) (hf_ae : ∀ᵐ x ∂nuBump, |f x| ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    k1Mu.real {ω | δ ≤ |(T : ℝ)⁻¹ *
      ∑ t : Fin T, f ((k1AffineModel 0).F ((t.1 : ℤ) + 1) ω 0) - ∫ x : ℝ, f x ∂nuBump|} ≤
      (T : ℝ)⁻¹ * (∫ x : ℝ, f x ^ 2 ∂nuBump) / δ ^ 2 := by
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  let Y : ℕ → k1Omega → ℝ := fun n ω ↦ f ((k1AffineModel 0).F ((n : ℤ) + 1) ω 0)
  have hY_m (n : ℕ) : Measurable (Y n) := hf_m.comp (k1Affine_F_meas 0 ((n : ℤ) + 1) 0)
  have hY_map (n : ℕ) : k1Mu.map (fun ω ↦ (k1AffineModel 0).F ((n : ℤ) + 1) ω 0) = nuBump := by
    simp only [k1AffineModel_F_apply, add_zero]; exact k1_coord_map _
  have hY_ae (n : ℕ) : ∀ᵐ ω ∂k1Mu, |Y n ω| ≤ 1 :=
    ae_of_ae_map (k1Affine_F_meas 0 ((n : ℤ) + 1) 0).aemeasurable (hY_map n ▸ hf_ae)
  have hY_mem (n : ℕ) : MemLp (Y n) 2 k1Mu := MemLp.of_bound (hY_m n).aestronglyMeasurable 1
    ((hY_ae n).mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hY_ind : iIndepFun Y k1Mu :=
    ((k1Affine_F_iIndepFun 0).precomp (g := fun n : ℕ ↦ (n : ℤ) + 1)
      fun _ _ h ↦ by dsimp at h; omega).comp (fun _ ↦ f) (fun _ ↦ hf_m)
  have hY_mean (n : ℕ) : ∫ ω, Y n ω ∂k1Mu = ∫ x : ℝ, f x ∂nuBump := by
    dsimp [Y]; rw [← integral_map (k1Affine_F_meas 0 ((n : ℤ) + 1) 0).aemeasurable
      hf_m.aestronglyMeasurable, hY_map n]
  have hY_var (n : ℕ) : variance (Y n) k1Mu ≤ ∫ x : ℝ, f x ^ 2 ∂nuBump := by
    rw [variance_eq_sub (hY_mem n)]
    have heq : ∫ ω, (Y n ^ 2) ω ∂k1Mu = ∫ x : ℝ, f x ^ 2 ∂nuBump := by
      change ∫ ω, (fun x ↦ f x ^ 2) ((k1AffineModel 0).F ((n : ℤ) + 1) ω 0) ∂k1Mu = _
      rw [← integral_map (k1Affine_F_meas 0 ((n : ℤ) + 1) 0).aemeasurable
        (hf_m.pow_const 2).aestronglyMeasurable, hY_map n]
    linarith [sq_nonneg (∫ ω, Y n ω ∂k1Mu)]
  let avg : k1Omega → ℝ := fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, Y t.1 ω
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
  have havg_mem : MemLp avg 2 k1Mu := MemLp.of_bound
    ((Finset.measurable_sum _ fun t _ ↦ hY_m t.1).const_mul _).aestronglyMeasurable 1 (by
      filter_upwards [ae_all_iff.mpr fun t : Fin T ↦ hY_ae t.1] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hTpos.le), ← div_eq_inv_mul,
        div_le_one hTpos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp)))
  have havg_mean : ∫ ω, avg ω ∂k1Mu = ∫ x : ℝ, f x ∂nuBump := by
    dsimp [avg]
    rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ (hY_mem t.1).integrable one_le_two]
    simp_rw [hY_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  have havg_var : variance avg k1Mu ≤ (T : ℝ)⁻¹ * ∫ x : ℝ, f x ^ 2 ∂nuBump := by
    rw [show avg = (T : ℝ)⁻¹ • ∑ t : Fin T, Y t.1 from by ext ω; simp [avg],
      variance_smul, IndepFun.variance_sum (fun t _ ↦ hY_mem t.1)
      (fun i _ j _ hij ↦ hY_ind.indepFun (Fin.val_ne_of_ne hij))]
    have hsum : ∑ t : Fin T, variance (Y t.1) k1Mu ≤ (T : ℝ) * ∫ x : ℝ, f x ^ 2 ∂nuBump :=
      (Finset.sum_le_sum fun t _ ↦ hY_var t.1).trans_eq (by simp)
    calc ((T : ℝ)⁻¹) ^ 2 * ∑ t : Fin T, variance (Y t.1) k1Mu
        ≤ ((T : ℝ)⁻¹) ^ 2 * ((T : ℝ) * ∫ x, f x ^ 2 ∂nuBump) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (T : ℝ)⁻¹ * ∫ x, f x ^ 2 ∂nuBump := by field_simp
  have hCheb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ProbabilityTheory.meas_ge_le_variance_div_sq havg_mem hδ)
  rw [← measureReal_def, havg_mean,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hCheb
  exact hCheb.trans (div_le_div_of_nonneg_right havg_var (sq_nonneg _))

private lemma k1_not_isSmallOProb_of_sqrt_ae {f : ℕ → k1Omega → ℝ}
    (h : ∀ m : ℕ, ∀ᵐ ω ∂k1Mu, (1 / 2 : ℝ) * Real.sqrt (TSeq m : ℝ) ≤ |f m ω|) :
    ¬ IsSmallOProb k1Mu atTop f (fun _ ↦ 1) := by
  have := isProbabilityMeasure_k1Mu; intro hsmall
  obtain ⟨m, hm⟩ := ((isSmallOProb_iff _ _ _ _).mp hsmall 1 zero_lt_one (1 / 2)
    (by norm_num)).exists
  have hm' : k1Mu.real {ω | 1 < |f m ω|} < 1 / 2 := by simpa only [abs_one, mul_one] using hm
  have h1 : k1Mu.real {ω | 1 < |f m ω|} = 1 := probReal_eq_one_of_ae
    ((h m).mono fun ω hω ↦ by have := k1_sqrt_TSeq_gt_4 m; linarith)
  linarith

private lemma k1_not_tendstoInProb_of_sqrt_ae {f : ℕ → k1Omega → ℝ}
    (h : ∀ m : ℕ, ∀ᵐ ω ∂k1Mu, (1 / 2 : ℝ) * Real.sqrt (TSeq m : ℝ) ≤ |f m ω|) :
    ¬ TendstoInProb k1Mu f atTop (fun _ ↦ 0) := by
  have := isProbabilityMeasure_k1Mu; intro htend
  obtain ⟨m, hm⟩ := (((tendstoInProb_iff_measureReal k1Mu _ _ _).mp htend 1 zero_lt_one).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have h1 : k1Mu.real {ω | 1 ≤ dist (f m ω) 0} = 1 := probReal_eq_one_of_ae
    ((h m).mono fun ω hω ↦ by
      have := k1_sqrt_TSeq_gt_4 m; rw [Real.dist_eq, sub_zero]; linarith)
  linarith

/-! ### 2. Refutation of `Lemma B.2` (`MainScript-July.tex` L1500–1503) -/

/-- Refutes `Lemma B.2` (`MainScript-July.tex` L1500–1503) under all standing and local
hypotheses (`IsMarkovianSVineModel`, `Assumption1`–`Assumption3`, `T^{4/δ_ε+1} ≪ N ≪ exp(T^{1/5})`,
and exact marginal CDF `G`): taking `ξ_R = 0` and `δ_z = 1` on `k1AffineModel 0`, at `x = 0 ∈ X^ε`
the scaled sum `(√T)⁻¹ ∑ a_t(0)` concentrates around `-1225 / 12288 ≠ 0`. -/
theorem lemmaB2_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      ∀ Δ : ℝ, 0 < Δ → ∃ (xiR : Matrix (Fin 1) (Fin 1) ℝ) (δz : ℝ),
        Matrix.spectralNorm xiR ≤ Δ ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ ThetaHEps : Finset (Fin 1 → Fin (1 - 1) → ℝ),
            (↑ThetaHEps : Set (Fin 1 → Fin (1 - 1) → ℝ)) ⊆ ThetaH →
            (∀ θ ∈ ThetaH, ∃ θ' ∈ ThetaHEps,
              vecNorm (fun k ↦ sphericalRotMatrix 1 θ' k 0 - sphericalRotMatrix 1 θ k 0) < ε) →
            ¬ IsSmallOProb μ atTop (fun m ω ↦
              sSup {d : ℝ | ∃ θ ∈ ThetaHEps, ∃ r : ℤ,
                let x := (r : ℝ) * ε / Real.sqrt (T m : ℝ)
                let h := fun k ↦ sphericalRotMatrix 1 θ k 0
                d = |(Real.sqrt (T m : ℝ))⁻¹ * ∑ t : Fin (T m),
                  aTerm (G θ 0) h (rotMatrix0 SigmaL v0 U0) x
                    (zTerm (T m) h xiR δz (M.F ((t.1 : ℤ) + 1) ω))
                    (M.F ((t.1 : ℤ) + 1) ω)|}) (fun _ ↦ 1) := by
  have hw := k1Affine_joint_witness 0
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  let M0 := k1AffineModel 0
  let G0 : (Fin 1 → Fin 0 → ℝ) → Fin 1 → ℝ → ℝ := fun _ _ x ↦ cdf nuBump (x / 3 - 0)
  refine ⟨k1Omega, ℝ, inferInstance, k1Mu, isProbabilityMeasure_k1Mu, inferInstance, inferInstance,
    M0, 1, Matrix.diagonal ![1 / 9], gAffine 0, 4, k1SVine11,
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩,
    TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1, Set.univ, Set.Icc (-1) 1, (0, 0),
    G0, _, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    k1Affine_rot_cdf_witness 0, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  intro Δ hΔ
  refine ⟨0, 1, by simp [Matrix.spectralNorm_zero, hΔ.le], ?_⟩
  intro ε _ ThetaHEps _ hnet hsmall
  obtain ⟨θ0, hθ0_mem, _⟩ := hnet 0 (Set.mem_univ _)
  have : Subsingleton (Fin 1 → Fin (1 - 1) → ℝ) :=
    inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
  have hθ0 : θ0 = 0 := Subsingleton.elim _ _
  have hrot := hw.2.2.2.2.2.2.2.2.2.2.1
  have hH0 : (fun k : Fin 1 ↦ sphericalRotMatrix 1 θ0 k 0) = ![1] := by
    ext k; fin_cases k; rw [hθ0, hw.2.2.2.2.2.2.2.2.2.1]; rfl
  let δ : ℝ := 1225 / 49152
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hev_small := (isSmallOProb_iff _ _ _ _).mp hsmall δ hδ_pos (1 / 2) (by norm_num)
  let rT : ℕ → ℝ := fun m ↦ (Real.sqrt (TSeq m : ℝ))⁻¹
  let uT : ℕ → ℝ := fun m ↦ rT m / (3 - rT m)
  let aFun : ℕ → ℝ → ℝ := fun m x ↦
    (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x -
      (cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0)
  have hT_ge := k1_TSeq_ge_32
  have hT_pos (m : ℕ) : (0 : ℝ) < TSeq m :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hT_ge m))
  have hrT_pos (m : ℕ) : 0 < rT m := inv_pos.mpr (Real.sqrt_pos.mpr (hT_pos m))
  have hrT_le (m : ℕ) : rT m ≤ 1 / 5 := by
    have h5 : (5 : ℝ) ≤ Real.sqrt (TSeq m : ℝ) := by
      simpa [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
        Real.sqrt_le_sqrt (le_trans (by norm_num : (25 : ℝ) ≤ 32) (Nat.cast_le.mpr (hT_ge m)))
    exact (inv_anti₀ (by norm_num) h5).trans (by norm_num)
  have huT_pos (m : ℕ) : 0 < uT m := div_pos (hrT_pos m) (by linarith [hrT_le m])
  have huT_le (m : ℕ) : uT m ≤ 1 :=
    (div_le_one (by linarith [hrT_le m])).mpr (by linarith [hrT_le m])
  have ha_eq (m : ℕ) (x : ℝ) :
      aTerm (G0 θ0 0) (fun k ↦ sphericalRotMatrix 1 θ0 k 0)
        (rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1) 0
        (zTerm (TSeq m) (fun k ↦ sphericalRotMatrix 1 θ0 k 0) 0 1 ![x]) ![x] = aFun m x := by
    rw [hrot, hH0, aTerm_def, zTerm_def]
    have hzn : vecNorm ![x] = |x| := by simp [vecNorm_apply, vecSqNorm_apply, Real.sqrt_sq_eq_abs]
    have hG_eq (y : ℝ) : G0 θ0 0 y = cdf nuBump (y / 3) := by simp [G0]
    simp only [hzn, Fin.sum_univ_one, Matrix.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, zero_add, hG_eq, show (0 : ℝ) / 3 = 0 by norm_num]
    change (if 3 * x ≤ rT m * (1 + |x|) then (1 : ℝ) else 0) -
        cdf nuBump (rT m * (1 + |x|) / 3) -
        ((if 3 * x ≤ 0 then (1 : ℝ) else 0) - cdf nuBump 0) = aFun m x
    suffices h_ind : (if 3 * x ≤ rT m * (1 + |x|) then (1 : ℝ) else 0) -
        (if 3 * x ≤ 0 then (1 : ℝ) else 0) =
        (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x by dsimp [aFun]; linarith
    have hr0 := hrT_pos m; have h3r : 0 < 3 - rT m := by linarith [hrT_le m]
    by_cases hx0 : x ≤ 0
    · have h1 : 3 * x ≤ rT m * (1 + |x|) := by nlinarith [abs_nonneg x]
      simp [h1, show 3 * x ≤ 0 by linarith,
        Set.indicator_of_notMem (fun h : x ∈ Set.Ioc 0 (uT m) ↦ by linarith [h.1])]
    · have hxpos : 0 < x := lt_of_not_ge hx0; rw [abs_of_pos hxpos]
      have hiff : 3 * x ≤ rT m * (1 + x) ↔ x ≤ uT m := by
        dsimp [uT]; rw [le_div_iff₀ h3r]; constructor <;> intro <;> linarith
      rw [show (if 3 * x ≤ 0 then (1 : ℝ) else 0) = 0 from
        ite_eq_right_iff.mpr (fun h ↦ by linarith), sub_zero]
      by_cases hxu : x ≤ uT m
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hxu)).elim,
          Set.indicator_of_mem (show x ∈ Set.Ioc 0 (uT m) from ⟨hxpos, hxu⟩)]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxu (hiff.mp h)).elim,
          Set.indicator_of_notMem (fun h : x ∈ Set.Ioc 0 (uT m) ↦ hxu h.2)]
  have ha_abs_le (m : ℕ) (x : ℝ) : |aFun m x| ≤ 1 := by
    have h1 : (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.indicator_apply]; split_ifs <;> norm_num
    have h20 : 0 ≤ cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0 := sub_nonneg.mpr
      (monotone_cdf nuBump (by have := hrT_pos m; have := abs_nonneg x; positivity))
    have h21 : cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0 ≤ 1 := by
      linarith [cdf_nonneg nuBump 0, cdf_le_one nuBump (rT m * (1 + |x|) / 3)]
    dsimp [aFun]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have ha_meas (m : ℕ) : Measurable (aFun m) := (measurable_const.indicator measurableSet_Ioc).sub
    (((monotone_cdf nuBump).measurable.comp (by fun_prop)).sub_const _)
  have ha_int (m : ℕ) : Integrable (aFun m) nuBump := (integrable_const 1).mono'
    (ha_meas m).aestronglyMeasurable (.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using ha_abs_le m x)
  have hi1 (m : ℕ) :
      Integrable (fun x : ℝ ↦ (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x) nuBump :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hi2 (m : ℕ) :
      Integrable (fun x : ℝ ↦ cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0) nuBump :=
    ((hi1 m).sub (ha_int m)).congr (.of_forall fun x ↦ by dsimp [aFun]; ring)
  have hy_bnd {m : ℕ} {x : ℝ} (hx : |x| ≤ 1) :
      0 ≤ rT m * (1 + |x|) / 3 ∧ rT m * (1 + |x|) / 3 ≤ 2 * rT m / 3 :=
    ⟨by have := hrT_pos m; have := abs_nonneg x; positivity, by have := hrT_pos m; nlinarith⟩
  have h_ind_ub (m : ℕ) :
      ∫ x : ℝ, (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x ∂nuBump ≤ (35 / 32 : ℝ) * uT m := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      nuBump_real_Ioc_eq (huT_pos m).le]
    exact (cdf_nuBump_sub_zero_bounds (huT_pos m).le (huT_le m)).2
  have hmean_ub (m : ℕ) : Real.sqrt (TSeq m : ℝ) * ∫ x : ℝ, aFun m x ∂nuBump ≤
      (35 / 32 : ℝ) * (1 / (3 - rT m)) -
        (35 / 32 : ℝ) * (1 - 4 / 3 * (rT m) ^ 2) * (1 / 3) * (163 / 128) := by
    have h_abs_int : Integrable (fun x : ℝ ↦ |x|) nuBump := (integrable_const (1 : ℝ)).mono'
      continuous_abs.measurable.aestronglyMeasurable
      (nuBump_ae_abs_le_one.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
    let cT : ℝ := (35 / 32 : ℝ) * (1 - 4 / 3 * (rT m) ^ 2) * (rT m / 3)
    have h_cdf_lb : cT * (163 / 128) ≤
        ∫ x : ℝ, cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0 ∂nuBump := by
      have h_ae : ∀ᵐ x ∂nuBump, cT * (1 + |x|) ≤
        cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0 := by
        filter_upwards [nuBump_ae_abs_le_one] with x hx
        have ⟨hy0, hy_ub⟩ := hy_bnd (m := m) hx
        have hbd := (cdf_nuBump_sub_zero_bounds hy0 (by linarith [hrT_le m])).1
        have hsq : 3 * (rT m * (1 + |x|) / 3) ^ 2 ≤ 4 / 3 * (rT m) ^ 2 := by
          linarith [pow_le_pow_left₀ hy0 hy_ub 2]
        have hcoef : 0 ≤ (35 / 32 : ℝ) * (rT m * (1 + |x|) / 3) := by positivity
        rw [show cT * (1 + |x|) = (35 / 32 : ℝ) * (1 - 4 / 3 * (rT m) ^ 2) *
          (rT m * (1 + |x|) / 3) by dsimp [cT]; ring]; nlinarith
      have hint_val : ∫ x : ℝ, cT * (1 + |x|) ∂nuBump = cT * (163 / 128) := by
        rw [integral_const_mul, integral_add (integrable_const 1) h_abs_int, integral_const,
          probReal_univ, one_smul, integral_abs_nuBump]; norm_num
      exact hint_val ▸ integral_mono_ae (((integrable_const 1).add h_abs_int).const_mul cT)
        (hi2 m) h_ae
    have h_sub_int : ∫ x : ℝ, aFun m x ∂nuBump ≤ (35 / 32 : ℝ) * uT m - cT * (163 / 128) := by
      change ∫ x : ℝ, (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x -
        (cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0) ∂nuBump ≤ _
      rw [integral_sub (hi1 m) (hi2 m)]; linarith [h_ind_ub m]
    have hsr : Real.sqrt (TSeq m : ℝ) * rT m = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hT_pos m)).ne'
    have hsu : Real.sqrt (TSeq m : ℝ) * uT m = 1 / (3 - rT m) := by
      dsimp [uT]; rw [← mul_div_assoc, hsr]
    calc Real.sqrt (TSeq m : ℝ) * ∫ x : ℝ, aFun m x ∂nuBump
        ≤ Real.sqrt (TSeq m : ℝ) * ((35 / 32 : ℝ) * uT m - cT * (163 / 128)) :=
          mul_le_mul_of_nonneg_left h_sub_int (Real.sqrt_nonneg _)
      _ = (35 / 32 : ℝ) * (Real.sqrt (TSeq m : ℝ) * uT m) - (35 / 32 : ℝ) *
            (1 - 4 / 3 * (rT m) ^ 2) * ((Real.sqrt (TSeq m : ℝ) * rT m) / 3) * (163 / 128) := by
          dsimp [cT]; ring
      _ = _ := by rw [hsu, hsr]
  have hrT_tendsto : Tendsto rT atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_TSeq_real)
  have hmean_ev : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (TSeq m : ℝ) * ∫ x : ℝ, aFun m x ∂nuBump ≤ -(2 * δ) := by
    have ht := (((tendsto_const_nhds (x := (1 : ℝ))).div (by
      simpa using tendsto_const_nhds.sub hrT_tendsto : Tendsto (fun m ↦ 3 - rT m) atTop (𝓝 3))
      (by norm_num)).const_mul (35 / 32 : ℝ)).sub ((((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((hrT_tendsto.pow 2).const_mul (4 / 3 : ℝ))).const_mul (35 / 32 : ℝ)).mul_const
          (1 / 3 : ℝ) |>.mul_const (163 / 128 : ℝ))
    have hlim : Tendsto (fun m ↦ (35 / 32 : ℝ) * (1 / (3 - rT m)) -
        (35 / 32 : ℝ) * (1 - 4 / 3 * (rT m) ^ 2) * (1 / 3) * (163 / 128))
        atTop (𝓝 (-(1225 / 12288 : ℝ))) := by convert ht using 2; norm_num
    filter_upwards [hlim.eventually_le_const (by norm_num [δ] : (-(1225 / 12288 : ℝ)) < -(2 * δ))]
      with m hm; exact (hmean_ub m).trans hm
  have h_sq_int_ub (m : ℕ) : ∫ x : ℝ, aFun m x ^ 2 ∂nuBump ≤ 2 * rT m := by
    have hpt (x : ℝ) : aFun m x ^ 2 ≤ (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x +
        (cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0) := by
      have h10 : 0 ≤ (Set.Ioc 0 (uT m)).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [Set.indicator_apply]; split_ifs <;> norm_num
      have h20 : 0 ≤ cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0 := sub_nonneg.mpr
        (monotone_cdf nuBump (by have := hrT_pos m; have := abs_nonneg x; positivity))
      have hsq : aFun m x ^ 2 ≤ |aFun m x| := by
        rw [sq, ← abs_mul_abs_self (aFun m x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (ha_abs_le m x)
      refine hsq.trans ?_; dsimp [aFun]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h10, abs_of_nonneg h20])
    have hmono := (integral_mono ((integrable_const 1).mono'
        ((ha_meas m).pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (ha_abs_le m x)))
        ((hi1 m).add (hi2 m)) hpt).trans_eq (integral_add (hi1 m) (hi2 m))
    have h_cdf_ub : ∫ x : ℝ, cdf nuBump (rT m * (1 + |x|) / 3) - cdf nuBump 0 ∂nuBump ≤
        (35 / 32 : ℝ) * (2 * rT m / 3) := by
      refine (integral_mono_ae (hi2 m) (integrable_const _) ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      filter_upwards [nuBump_ae_abs_le_one] with x hx
      have ⟨hy0, hy_ub⟩ := hy_bnd (m := m) hx
      exact (cdf_nuBump_sub_zero_bounds hy0 (by linarith [hrT_le m])).2.trans
        (mul_le_mul_of_nonneg_left hy_ub (by norm_num))
    have hu_ub : uT m ≤ rT m / 2 :=
      div_le_div_of_nonneg_left (hrT_pos m).le (by norm_num) (by linarith [hrT_le m])
    linarith [hmono, h_ind_ub m, h_cdf_ub, hu_ub, hrT_pos m]
  have hprob_ev : ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ k1Mu.real {ω | δ < |(Real.sqrt (TSeq m : ℝ))⁻¹ *
      ∑ t : Fin (TSeq m), aFun m (M0.F ((t.1 : ℤ) + 1) ω 0)|} := by
    have hvar_lim : Tendsto (fun m : ℕ ↦ 2 * rT m / δ ^ 2) atTop (𝓝 0) := by
      simpa using (hrT_tendsto.const_mul 2).div_const (δ ^ 2)
    filter_upwards [hmean_ev, hvar_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m hm_mean hm_var
    let ST : k1Omega → ℝ := fun ω ↦
      (Real.sqrt (TSeq m : ℝ))⁻¹ * ∑ t : Fin (TSeq m), aFun m (M0.F ((t.1 : ℤ) + 1) ω 0)
    let μT : ℝ := Real.sqrt (TSeq m : ℝ) * ∫ x : ℝ, aFun m x ∂nuBump
    have hsqrt_pos := Real.sqrt_pos.mpr (hT_pos m)
    have hCheb0 := k1Affine_iid_avg_chebyshev (le_trans (by norm_num) (hT_ge m)) (aFun m)
      (ha_meas m) (.of_forall (ha_abs_le m)) (div_pos hδ_pos hsqrt_pos)
    have hset_eq : {ω | δ ≤ |ST ω - μT|} = {ω | δ / Real.sqrt (TSeq m : ℝ) ≤
        |(TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m), aFun m (M0.F ((t.1 : ℤ) + 1) ω 0) -
          ∫ x : ℝ, aFun m x ∂nuBump|} := by
      ext ω
      have heq : ST ω - μT = Real.sqrt (TSeq m : ℝ) *
          ((TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m), aFun m (M0.F ((t.1 : ℤ) + 1) ω 0) -
            ∫ x : ℝ, aFun m x ∂nuBump) := by
        dsimp [ST, μT, M0]; rw [mul_sub, ← mul_assoc, sqrt_mul_inv_eq_inv_sqrt (hT_pos m)]
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, heq, abs_mul, abs_of_pos hsqrt_pos,
        div_le_iff₀' hsqrt_pos]
    have hrate_eq : (TSeq m : ℝ)⁻¹ * (∫ x : ℝ, aFun m x ^ 2 ∂nuBump) /
        (δ / Real.sqrt (TSeq m : ℝ)) ^ 2 = (∫ x : ℝ, aFun m x ^ 2 ∂nuBump) / δ ^ 2 := by
      have hTne : (TSeq m : ℝ) ≠ 0 := (hT_pos m).ne'
      rw [div_pow, Real.sq_sqrt (hT_pos m).le]; field_simp
    have hCheb : k1Mu.real {ω | δ ≤ |ST ω - μT|} ≤ 2 * rT m / δ ^ 2 :=
      hset_eq ▸ hCheb0.trans (hrate_eq ▸ div_le_div_of_nonneg_right (h_sq_int_ub m) (sq_nonneg _))
    have hsub_set : {ω | |ST ω| ≤ δ} ⊆ {ω | δ ≤ |ST ω - μT|} := fun ω hω ↦
      (by linarith [(abs_le.mp (Set.mem_ofPred_eq.mp hω)).1] : δ ≤ ST ω - μT).trans (le_abs_self _)
    have hm_le : MeasurableSet {ω | |ST ω| ≤ δ} := measurableSet_le
      (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun t _ ↦
        (ha_meas m).comp (k1Affine_F_meas 0 ((t.1 : ℤ) + 1) 0)).const_mul _)) measurable_const
    change 1 / 2 ≤ k1Mu.real {ω | δ < |ST ω|}
    rw [show {ω | δ < |ST ω|} = ({ω | |ST ω| ≤ δ})ᶜ from by ext; simp [not_le],
      measureReal_compl hm_le, probReal_univ]
    linarith [(measureReal_mono hsub_set).trans hCheb]
  obtain ⟨m, hm1, hm2⟩ := (hev_small.and hprob_ev).exists
  let S : k1Omega → Set ℝ := fun ω ↦
    {d : ℝ | ∃ θ ∈ ThetaHEps, ∃ r : ℤ,
      let x := (r : ℝ) * ε / Real.sqrt (TSeq m : ℝ)
      let h := fun k ↦ sphericalRotMatrix 1 θ k 0
      d = |(Real.sqrt (TSeq m : ℝ))⁻¹ * ∑ t : Fin (TSeq m),
        aTerm (G0 θ 0) h (rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1) x
          (zTerm (TSeq m) h 0 1 (M0.F ((t.1 : ℤ) + 1) ω)) (M0.F ((t.1 : ℤ) + 1) ω)|}
  have hsup_bdd (ω : k1Omega) : BddAbove (S ω) := by
    refine ⟨(Real.sqrt (TSeq m : ℝ))⁻¹ * (2 * (TSeq m : ℝ)), ?_⟩
    rintro d ⟨θ, _, r, rfl⟩
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun _ _ ↦ aTerm_abs_le_two
        (fun _ ↦ cdf_nonneg _ _) (fun _ ↦ cdf_le_one _ _) _ _ _ _ _).trans_eq
          (by simp; ring))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hterm_eq (ω : k1Omega) (t : Fin (TSeq m)) :
      aTerm (G0 θ0 0) (fun k ↦ sphericalRotMatrix 1 θ0 k 0)
        (rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1) 0
        (zTerm (TSeq m) (fun k ↦ sphericalRotMatrix 1 θ0 k 0) 0 1 (M0.F ((t.1 : ℤ) + 1) ω))
        (M0.F ((t.1 : ℤ) + 1) ω) = aFun m (M0.F ((t.1 : ℤ) + 1) ω 0) := by
    have hFt : M0.F ((t.1 : ℤ) + 1) ω = ![M0.F ((t.1 : ℤ) + 1) ω 0] := by
      ext k; fin_cases k; rfl
    rw [hFt]; exact ha_eq m _
  have hset_sub : {ω | δ < |(Real.sqrt (TSeq m : ℝ))⁻¹ *
      ∑ t : Fin (TSeq m), aFun m (M0.F ((t.1 : ℤ) + 1) ω 0)|} ⊆
      {ω | δ * |(1 : ℝ)| < |sSup (S ω)|} := fun ω hω ↦ by
    have hmem : |(Real.sqrt (TSeq m : ℝ))⁻¹ * ∑ t : Fin (TSeq m),
        aFun m (M0.F ((t.1 : ℤ) + 1) ω 0)| ∈ S ω := ⟨θ0, hθ0_mem, 0, by
      simp only [Int.cast_zero, zero_mul, zero_div]
      rw [Finset.sum_congr rfl fun t _ ↦ (hterm_eq ω t).symm]⟩
    rw [Set.mem_ofPred_eq, abs_one, mul_one]
    exact lt_of_lt_of_le hω (abs_sSup_ge_of_mem (hsup_bdd ω) hmem (abs_nonneg _) le_rfl)
  exact (not_le.mpr hm1) (hm2.trans (measureReal_mono hset_sub))

/-! ### 3. Refutations of `Lemma B.4`, `Theorem 4.1 (4.5)`, and `Theorem 4.2 (4.8)` -/

private lemma k1_exists_pca_seq (c : ℝ) :
    ∃ Fhat : ∀ m : ℕ, k1Omega → Matrix (Fin (TSeq m)) (Fin 1) ℝ,
      ∀ m ω, IsPCAFactors ((k1AffineModel c).obs (NSeq m) (TSeq m) ω)
        (le_trans (by norm_num) (k1_TSeq_ge_32 m)) (Fhat m ω) := by
  have hex : ∀ m ω, ∃ Fh : Matrix (Fin (TSeq m)) (Fin 1) ℝ,
      IsPCAFactors ((k1AffineModel c).obs (NSeq m) (TSeq m) ω)
        (le_trans (by norm_num) (k1_TSeq_ge_32 m)) Fh :=
    fun m ω ↦ exists_isPCAFactors_k1 (le_trans (by norm_num) (k1_TSeq_ge_32 m)) _
  exact ⟨fun m ω ↦ Classical.choose (hex m ω), fun m ω ↦ Classical.choose_spec (hex m ω)⟩

private lemma pca_col_sq_sum_eq {T N : ℕ} {X : Matrix (Fin T) (Fin N) ℝ} {hKT : 1 ≤ T}
    {Fhat : Matrix (Fin T) (Fin 1) ℝ} (hF : IsPCAFactors X hKT Fhat) :
    ∑ t : Fin T, (Fhat t 0) ^ 2 = T := by
  rw [isPCAFactors_def, isRawPCAFactors_def] at hF
  simpa [Matrix.mul_apply, sq] using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hF.1.2

private lemma k1_hatG_at_two_ge {T : ℕ} (hT : 1 ≤ T) {Fhat : Matrix (Fin T) (Fin 1) ℝ}
    (hsq : ∑ t : Fin T, (Fhat t 0) ^ 2 = T) : 3 / 4 ≤ hatG ![1] Fhat 2 := by
  let A : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ 2 < Fhat t 0
  have hA_sq : (4 : ℝ) * (A.card : ℝ) ≤ T := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      sum_sq_filter_card_le (by norm_num : (0 : ℝ) ≤ 2) hsq (p := fun t ↦ 2 < Fhat t 0)
        fun _ h ↦ h.le
  have hB_eq : Finset.univ.filter (fun t : Fin T ↦ Fhat t 0 ≤ 2) = Finset.univ \ A := by
    ext t; simp [A, not_lt]
  have hB_card : ((Finset.univ.filter fun t : Fin T ↦ Fhat t 0 ≤ 2).card : ℝ) =
      (T : ℝ) - (A.card : ℝ) := by
    rw [hB_eq, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub ((Finset.card_filter_le _ _).trans_eq (by simp))]
  rw [hatG_def, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr hT),
    show (∑ t : Fin T, if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * Fhat t k) ≤ 2 then (1 : ℝ)
      else 0) = ((Finset.univ.filter fun t : Fin T ↦ Fhat t 0 ≤ 2).card : ℝ) by simp, hB_card]
  linarith

private lemma k1_cdf_avg_at_Fhat_le {T : ℕ} (hT : 1 ≤ T) {Fhat : Matrix (Fin T) (Fin 1) ℝ}
    (hsq : ∑ t : Fin T, (Fhat t 0) ^ 2 = T) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, cdf nuBump (Fhat t 0 / 3 - 10) ≤ 1 / 729 := by
  let B : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ 27 ≤ Fhat t 0
  have hB_sq : (729 : ℝ) * (B.card : ℝ) ≤ T := by
    simpa [show (27 : ℝ) ^ 2 = 729 by norm_num] using
      sum_sq_filter_card_le (by norm_num : (0 : ℝ) ≤ 27) hsq (p := fun t ↦ 27 ≤ Fhat t 0)
        fun _ h ↦ h
  have hsum : ∑ t : Fin T, cdf nuBump (Fhat t 0 / 3 - 10) ≤ (B.card : ℝ) := by
    calc ∑ t : Fin T, cdf nuBump (Fhat t 0 / 3 - 10)
        ≤ ∑ t : Fin T, (if t ∈ B then (1 : ℝ) else 0) := Finset.sum_le_sum fun t _ ↦ by
          by_cases ht : t ∈ B
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact cdf_le_one _ _
          · have hlt : Fhat t 0 < 27 :=
              not_le.mp fun h ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht,
              cdf_nuBump_eq_zero_of_le_neg_one (by linarith)]
      _ = (B.card : ℝ) := by simp
  rw [← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hT)]; linarith

private lemma k1Affine_rot_tildeG_at_two_ae (m : ℕ) :
    ∀ᵐ ω ∂k1Mu, ∀ t : Fin (TSeq m),
      2 < (∑ l : Fin 1, (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) 0 l *
        (k1AffineModel 10).F ((t.1 : ℤ) + 1) ω l) := by
  filter_upwards [ae_all_iff.mpr fun t : Fin (TSeq m) ↦
    k1Affine_coord_ae_abs_le_one ((t.1 : ℤ) + 1)] with ω hω t
  have ht := (abs_le.mp (hω t)).1
  simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    k1AffineModel_F_apply]
  linarith

private lemma k1Affine_rot_tildeG_at_two_zero {m : ℕ} {ω : k1Omega}
    (hω : ∀ t : Fin (TSeq m), 2 < ∑ l : Fin 1, (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) 0 l *
      (k1AffineModel 10).F ((t.1 : ℤ) + 1) ω l) :
    tildeG ![1] (Matrix.of fun (t : Fin (TSeq m)) (k : Fin 1) ↦
      ∑ l, (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l *
        (k1AffineModel 10).F ((t.1 : ℤ) + 1) ω l) 2 = 0 := by
  rw [tildeG_def, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hlt : ¬ (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * ∑ l : Fin 1,
      (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l *
        (k1AffineModel 10).F ((t.1 : ℤ) + 1) ω l) ≤ 2 := by simpa using hω t
  exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim

/-- Refutes `Lemma B.4` (`MainScript-July.tex` L1586–1590) under all standing and local
hypotheses (`IsMarkovianSVineModel`, `Assumption1`–`Assumption3`, `IsPCAFactors`, exact marginal
CDF `G`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$): on `k1AffineModel 10`, BOTH the
literal `G_j(H_jᵀ F̂_t)`/`G_j(H_jᵀ R_0 F_t)` form and the `G_j(x)`-cancelled `√T |Ĝ_j - G̃_j|`
form are at least `(1 / 2) √T` almost surely at `x = 2` for EVERY PCA factor matrix `F̂`. -/
theorem lemmaB4_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        ¬ IsSmallOProb μ atTop (fun m ω ↦
          sSup {d : ℝ | ∃ θ ∈ ThetaH, ∃ x : ℝ,
            let h := fun k ↦ sphericalRotMatrix 1 θ k 0
            d = |(Real.sqrt (T m : ℝ))⁻¹ * ∑ t : Fin (T m),
              ((if (∑ k, h k * Fhat m ω t k) ≤ x then (1 : ℝ) else 0) -
                G θ 0 (∑ k, h k * Fhat m ω t k) -
                (if (∑ k, h k * ∑ l, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l) ≤ x
                  then 1 else 0) +
                G θ 0 (∑ k, h k * ∑ l,
                  (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l))|}) (fun _ ↦ 1) ∧
        ¬ IsSmallOProb μ atTop (fun m ω ↦
          sSup {d : ℝ | ∃ θ ∈ ThetaH, ∃ x : ℝ,
            let h := fun k ↦ sphericalRotMatrix 1 θ k 0
            let Frot := Matrix.of fun (t : Fin (T m)) (k : Fin 1) ↦
              ∑ l, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l
            d = Real.sqrt (T m : ℝ) * |hatG h (Fhat m ω) x - tildeG h Frot x|})
          (fun _ ↦ 1) := by
  have hw := k1Affine_joint_witness 10
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  let M10 := k1AffineModel 10
  let G10 : (Fin 1 → Fin 0 → ℝ) → Fin 1 → ℝ → ℝ := fun _ _ x ↦ cdf nuBump (x / 3 - 10)
  have hT_ge : ∀ m : ℕ, 1 ≤ TSeq m := fun m ↦ le_trans (by norm_num) (k1_TSeq_ge_32 m)
  refine ⟨k1Omega, ℝ, inferInstance, k1Mu, isProbabilityMeasure_k1Mu, inferInstance, inferInstance,
    M10, 1, Matrix.diagonal ![1 / 9], gAffine 10, 4, k1SVine11,
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩,
    TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1, Set.univ, Set.Icc (-1) 1, (0, 0),
    G10, _, _, hT_ge, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    k1Affine_rot_cdf_witness 10, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2, k1_exists_pca_seq 10, ?_⟩
  intro Fhat hFhat
  have hrot : rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1 = !![(3 : ℝ)] :=
    hw.2.2.2.2.2.2.2.2.2.2.1
  have hH0 : (fun k : Fin 1 ↦ sphericalRotMatrix 1 (0 : Fin 1 → Fin (1 - 1) → ℝ) k 0) = ![1] := by
    ext k; fin_cases k; rw [hw.2.2.2.2.2.2.2.2.2.1]; rfl
  constructor <;> refine k1_not_isSmallOProb_of_sqrt_ae fun m ↦ ?_ <;>
    filter_upwards [k1Affine_rot_tildeG_at_two_ae m] with ω hω
  · have hTpos : (0 : ℝ) < TSeq m := Nat.cast_pos.mpr (hT_ge m)
    have hsq := pca_col_sq_sum_eq (hFhat m ω)
    have hGhat := k1_hatG_at_two_ge (hT_ge m) hsq
    have hCdf := k1_cdf_avg_at_Fhat_le (hT_ge m) hsq
    have hbdd : BddAbove {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)), ∃ x : ℝ,
        let h := fun k ↦ sphericalRotMatrix 1 θ k 0
        d = |(Real.sqrt (TSeq m : ℝ))⁻¹ * ∑ t : Fin (TSeq m),
          ((if (∑ k, h k * Fhat m ω t k) ≤ x then (1 : ℝ) else 0) -
            G10 θ 0 (∑ k, h k * Fhat m ω t k) -
            (if (∑ k, h k * ∑ l, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l) ≤ x
              then 1 else 0) +
            G10 θ 0 (∑ k, h k * ∑ l,
              (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l))|} := by
      refine ⟨(Real.sqrt (TSeq m : ℝ))⁻¹ * (2 * (TSeq m : ℝ)), ?_⟩
      rintro d ⟨θ, _, x, rfl⟩
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun _ _ ↦ ?_).trans_eq (by simp; ring)))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hb (p : Prop) [Decidable p] (y : ℝ) :
          |(if p then (1 : ℝ) else 0) - cdf nuBump y| ≤ 1 := by
        split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [cdf_nonneg nuBump y, cdf_le_one nuBump y]
      dsimp only [G10]; rw [sub_add]
      exact (abs_sub _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by norm_num))
    have hterm : (1 / 2 : ℝ) * (TSeq m : ℝ) ≤ ∑ t : Fin (TSeq m),
        ((if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * Fhat m ω t k) ≤ 2 then (1 : ℝ) else 0) -
          G10 0 0 (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * Fhat m ω t k) -
          (if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * ∑ l : Fin 1,
            (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l * M10.F ((t.1 : ℤ) + 1) ω l) ≤ 2
            then 1 else 0) +
          G10 0 0 (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * ∑ l : Fin 1,
            (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l * M10.F ((t.1 : ℤ) + 1) ω l)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have h1 : (3 / 4 : ℝ) * (TSeq m : ℝ) ≤ ∑ t : Fin (TSeq m),
          if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * Fhat m ω t k) ≤ 2 then (1 : ℝ) else 0 := by
        rwa [hatG_def, ← div_eq_inv_mul, le_div_iff₀ hTpos] at hGhat
      have h2 : ∑ t : Fin (TSeq m), G10 0 0 (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * Fhat m ω t k) ≤
          (1 / 729 : ℝ) * (TSeq m : ℝ) := by
        simpa [Fin.sum_univ_one, one_mul, G10, ← div_eq_inv_mul, div_le_iff₀ hTpos] using hCdf
      have h3 : (∑ t : Fin (TSeq m), if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * ∑ l : Fin 1,
          (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l * M10.F ((t.1 : ℤ) + 1) ω l) ≤ 2
          then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun t _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [M10]; simpa using hω t)
      have h4 : 0 ≤ ∑ t : Fin (TSeq m), G10 0 0 (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k *
          ∑ l : Fin 1, (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l *
            M10.F ((t.1 : ℤ) + 1) ω l) := Finset.sum_nonneg fun _ _ ↦ cdf_nonneg _ _
      linarith
    refine abs_sSup_ge_of_mem hbdd ⟨0, Set.mem_univ _, 2, rfl⟩ (abs_nonneg _) ?_
    rw [hH0, hrot, half_sqrt_eq_inv_sqrt_mul hTpos]
    exact (mul_le_mul_of_nonneg_left hterm
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans (le_abs_self _)
  · have hGhat := k1_hatG_at_two_ge (hT_ge m) (pca_col_sq_sum_eq (hFhat m ω))
    have hbdd : BddAbove {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)), ∃ x : ℝ,
        let h := fun k ↦ sphericalRotMatrix 1 θ k 0
        let Frot := Matrix.of fun (t : Fin (TSeq m)) (k : Fin 1) ↦
          ∑ l, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l
        d = Real.sqrt (TSeq m : ℝ) * |hatG h (Fhat m ω) x - tildeG h Frot x|} := by
      refine ⟨Real.sqrt (TSeq m : ℝ) * 2, ?_⟩
      rintro d ⟨θ, _, x, rfl⟩
      have ha := hatG_mem_Icc (hT_ge m) (fun k ↦ sphericalRotMatrix 1 θ k 0) (Fhat m ω) x
      have hb := tildeG_mem_Icc (hT_ge m) (fun k ↦ sphericalRotMatrix 1 θ k 0) (Matrix.of
        fun (t : Fin (TSeq m)) (k : Fin 1) ↦ ∑ l, (rotMatrix0 1 ![1 / 9] 1) k l *
          M10.F ((t.1 : ℤ) + 1) ω l) x
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩) (Real.sqrt_nonneg _)
    refine abs_sSup_ge_of_mem hbdd ⟨0, Set.mem_univ _, 2, rfl⟩ (by positivity) ?_
    rw [hH0, hrot, k1Affine_rot_tildeG_at_two_zero hω, sub_zero, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((by linarith : (1 / 2 : ℝ) ≤ 3 / 4).trans (hGhat.trans (le_abs_self _))) (Real.sqrt_nonneg _)

/-- Refutes `Theorem 4.1` eq. `(4.5)` (`MainScript-July.tex` L553–560) under all standing and
local hypotheses (`IsMarkovianSVineModel`, `Assumption1`–`Assumption3`, `IsPCAFactors`, exact
marginal CDF `G` and density `g = G'`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$):
on `k1AffineModel 10`, at `x = 2`, `g(2) = 0`, `G̃(2) = 0` a.s., and `Ĝ(2) ≥ 3/4`
deterministically, so `√T |Ĝ(2) - G̃(2) + T⁻¹ ∑ g(2) z_t| ≥ (3/4) √T` a.s. for EVERY PCA factor
matrix `F̂`. -/
theorem thm4_1_eq4_5_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G g : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      (∀ θH j x, HasDerivAt (G θH j) (g θH j x) x) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        ¬ TendstoInProb μ (fun m ω ↦
          sSup {d : ℝ | ∃ θ ∈ ThetaH, ∃ x : ℝ,
            let h := fun k ↦ sphericalRotMatrix 1 θ k 0
            let Frot := Matrix.of fun (t : Fin (T m)) (k : Fin 1) ↦
              ∑ l, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l
            let z := fun t : Fin (T m) ↦
              ∑ k, h k * (Fhat m ω t k - Frot t k)
            d = Real.sqrt (T m : ℝ) *
              |hatG h (Fhat m ω) x - tildeG h Frot x +
                (T m : ℝ)⁻¹ * ∑ t : Fin (T m), g θ 0 x * z t|}) atTop (fun _ ↦ 0) := by
  have hw := k1Affine_joint_witness 10
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  let M10 := k1AffineModel 10
  let G10 : (Fin 1 → Fin 0 → ℝ) → Fin 1 → ℝ → ℝ := fun _ _ x ↦ cdf nuBump (x / 3 - 10)
  let g10 : (Fin 1 → Fin 0 → ℝ) → Fin 1 → ℝ → ℝ := fun _ _ x ↦ (1 / 3 : ℝ) * rhoBump (x / 3 - 10)
  have hT_ge : ∀ m : ℕ, 1 ≤ TSeq m := fun m ↦ le_trans (by norm_num) (k1_TSeq_ge_32 m)
  refine ⟨k1Omega, ℝ, inferInstance, k1Mu, isProbabilityMeasure_k1Mu, inferInstance, inferInstance,
    M10, 1, Matrix.diagonal ![1 / 9], gAffine 10, 4, k1SVine11,
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩,
    TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1, Set.univ, Set.Icc (-1) 1, (0, 0),
    G10, g10, _, _, hT_ge, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    k1Affine_rot_cdf_witness 10, ?_, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2, k1_exists_pca_seq 10, ?_⟩
  · intro _ _ x
    exact ((hasDerivAt_cdf_nuBump (x / 3 - 10)).comp x (by
      simpa using ((hasDerivAt_id' x).div_const (3 : ℝ)).sub_const 10)).congr_deriv
      (by simp [g10, mul_comm])
  · intro Fhat hFhat
    have hrot : rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1 = !![(3 : ℝ)] :=
      hw.2.2.2.2.2.2.2.2.2.2.1
    have hH0 : (fun k : Fin 1 ↦ sphericalRotMatrix 1 (0 : Fin 1 → Fin (1 - 1) → ℝ) k 0) = ![1] :=
      by ext k; fin_cases k; rw [hw.2.2.2.2.2.2.2.2.2.1]; rfl
    have hg2 : g10 0 0 2 = 0 := by
      dsimp [g10]; rw [rhoBump_eq_zero_of_one_lt_abs (by norm_num [abs_of_neg])]; ring
    refine k1_not_tendstoInProb_of_sqrt_ae fun m ↦ ?_
    filter_upwards [k1Affine_rot_tildeG_at_two_ae m] with ω hω
    have hGhat := k1_hatG_at_two_ge (hT_ge m) (pca_col_sq_sum_eq (hFhat m ω))
    have hbdd : BddAbove {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)), ∃ x : ℝ,
        let h := fun k ↦ sphericalRotMatrix 1 θ k 0
        let Frot := Matrix.of fun (t : Fin (TSeq m)) (k : Fin 1) ↦
          ∑ l, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l
        let z := fun t : Fin (TSeq m) ↦ ∑ k, h k * (Fhat m ω t k - Frot t k)
        d = Real.sqrt (TSeq m : ℝ) * |hatG h (Fhat m ω) x - tildeG h Frot x +
          (TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m), g10 θ 0 x * z t|} := by
      let zMax : ℝ := ∑ t : Fin (TSeq m), (|Fhat m ω t 0| + 3 * |M10.F ((t.1 : ℤ) + 1) ω 0|)
      refine ⟨Real.sqrt (TSeq m : ℝ) * (2 + (TSeq m : ℝ)⁻¹ * (35 / 96 * zMax)), ?_⟩
      rintro d ⟨θ, _, x, rfl⟩
      have : Subsingleton (Fin 1 → Fin (1 - 1) → ℝ) :=
        inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        (Real.sqrt_nonneg _)
      · have ha := hatG_mem_Icc (hT_ge m) (fun k ↦ sphericalRotMatrix 1 θ k 0) (Fhat m ω) x
        have hb := tildeG_mem_Icc (hT_ge m) (fun k ↦ sphericalRotMatrix 1 θ k 0) (Matrix.of
          fun (t : Fin (TSeq m)) (k : Fin 1) ↦ ∑ l, (rotMatrix0 1 ![1 / 9] 1) k l *
            M10.F ((t.1 : ℤ) + 1) ω l) x
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      · have hTnn : 0 ≤ (TSeq m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        rw [abs_mul, abs_of_nonneg hTnn]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hTnn
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
        have hg_ub : |g10 θ 0 x| ≤ 35 / 96 := by
          dsimp [g10]; rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (rhoBump_nonneg _)]
          linarith [rhoBump_le (x / 3 - 10)]
        rw [abs_mul]; refine mul_le_mul hg_ub ?_ (abs_nonneg _) (by norm_num)
        rw [Subsingleton.elim θ 0, hw.2.2.2.2.2.2.2.2.2.1, hrot]
        simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_fin_one]
        exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)])
    refine abs_sSup_ge_of_mem hbdd ⟨0, Set.mem_univ _, 2, rfl⟩ (by positivity) ?_
    rw [hH0, hrot, hg2, k1Affine_rot_tildeG_at_two_zero hω]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero, sub_zero, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((by linarith : (1 / 2 : ℝ) ≤ 3 / 4).trans (hGhat.trans (le_abs_self _))) (Real.sqrt_nonneg _)

private lemma tendsto_rate4_8 :
    Tendsto (fun m : ℕ ↦ Real.sqrt (Real.log (TSeq m : ℝ)) *
      (Real.sqrt (Real.log (NSeq m : ℝ) / (TSeq m : ℝ)) +
        (TSeq m : ℝ) ^ (2 / (4 : ℝ)) / Real.sqrt (NSeq m : ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := Real.sqrt 75 + Real.sqrt 5)).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    (fun _ ↦ by positivity) fun m ↦ ?_
  let u : ℝ := (m : ℝ) + 2
  have hu2 : 2 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hu_pos : 0 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hT_eq : (TSeq m : ℝ) = u ^ 5 := by rw [TSeq_def]; push_cast [u]; ring
  have hN_eq : (NSeq m : ℝ) = u ^ 15 := by rw [NSeq_def]; push_cast [u]; ring
  have hlogT : Real.log (TSeq m : ℝ) = 5 * Real.log u := by rw [hT_eq, Real.log_pow]; norm_num
  have hlogN : Real.log (NSeq m : ℝ) = 15 * Real.log u := by rw [hN_eq, Real.log_pow]; norm_num
  have hratio : (TSeq m : ℝ) ^ (2 / (4 : ℝ)) / Real.sqrt (NSeq m : ℝ) = 1 / u ^ 5 := by
    rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hT_eq, hN_eq,
      ← Real.sqrt_div (by positivity), show u ^ 5 / u ^ 15 = (1 / u ^ 5) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
  have hterm1 : Real.sqrt (Real.log (TSeq m : ℝ)) *
      Real.sqrt (Real.log (NSeq m : ℝ) / (TSeq m : ℝ)) ≤ Real.sqrt 75 / u := by
    rw [hlogT, hlogN, hT_eq, ← Real.sqrt_mul (by positivity)]
    have hsq : (Real.log u) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hlog_pos.le hlog_le 2
    have hu3 : u ^ 2 / u ^ 5 ≤ (1 / u) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h1 : 5 * Real.log u * (15 * Real.log u / u ^ 5) ≤ 75 * (1 / u) ^ 2 := by
      calc 5 * Real.log u * (15 * Real.log u / u ^ 5) = 75 * ((Real.log u) ^ 2 / u ^ 5) := by ring
        _ ≤ 75 * (u ^ 2 / u ^ 5) := by gcongr
        _ ≤ 75 * (1 / u) ^ 2 := by gcongr
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring)
  have hterm2 : Real.sqrt (Real.log (TSeq m : ℝ)) * (1 / u ^ 5) ≤ Real.sqrt 5 / u := by
    have hlog5 : Real.sqrt (Real.log (TSeq m : ℝ)) ≤ Real.sqrt 5 * u := by
      rw [hlogT]; exact (Real.sqrt_le_sqrt (by linarith)).trans
        ((Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) u).symm ▸ mul_le_mul_of_nonneg_left
          (Real.sqrt_le_iff.mpr ⟨hu_pos.le, by nlinarith⟩) (Real.sqrt_nonneg 5))
    have hfrac : u / u ^ 5 ≤ 1 / u := by
      have : u ^ 2 ≤ u ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [div_le_div_iff₀ (by positivity) hu_pos]; linarith
    refine (mul_le_mul_of_nonneg_right hlog5 (by positivity)).trans ?_
    simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hfrac (Real.sqrt_nonneg 5)
  rw [hratio, mul_add]; exact (add_le_add hterm1 hterm2).trans_eq (by dsimp [u]; ring)

/-- Refutes `Theorem 4.2` eq. `(4.8)` (`MainScript-July.tex` L639–648) under all standing and
local hypotheses (`IsMarkovianSVineModel`, `Assumption1`–`Assumption3`, `IsPCAFactors`, exact
marginal CDF `G`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$): even on the zero-mean
`k1AffineModel 0`, the claimed rate $r_{NT} = (\log T)^{1/2} [(\log N / T)^{1/2} +
T^{2/\delta_\varepsilon}/N^{1/2}] \to 0$, whereas `T⁻¹ ∑ F_t^2 →_P 1/9` while
`T⁻¹ ∑ (H F̂_t)^2 = 1` deterministically, forcing `max_t ‖H F̂_t - F_t‖ ≥ 1/2` w.p. → 1. -/
theorem thm4_2_eq4_8_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      let rate : ℕ → ℝ := fun m ↦
        Real.sqrt (Real.log (T m : ℝ)) *
          (Real.sqrt (Real.log (N m : ℝ) / (T m : ℝ)) +
            (T m : ℝ) ^ (2 / deltaEps) / Real.sqrt (N m : ℝ))
      Tendsto rate atTop (𝓝 0) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        ∀ (thetaHat : ℕ → Ω → Fin 1 → Fin (1 - 1) → ℝ),
        ¬ IsBigOProb μ atTop (fun m ω ↦
          sSup {d : ℝ | ∃ t : Fin (T m),
            d = vecNorm (fun k ↦ (∑ l : Fin 1,
              sphericalRotMatrix 1 (thetaHat m ω) k l * Fhat m ω t l) -
                M.F ((t.1 : ℤ) + 1) ω k)}) rate := by
  have hw := k1Affine_joint_witness 0
  have := isProbabilityMeasure_k1Mu; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  let M0 := k1AffineModel 0
  let G0 : (Fin 1 → Fin 0 → ℝ) → Fin 1 → ℝ → ℝ := fun _ _ x ↦ cdf nuBump (x / 3 - 0)
  have hT_ge : ∀ m : ℕ, 1 ≤ TSeq m := fun m ↦ le_trans (by norm_num) (k1_TSeq_ge_32 m)
  refine ⟨k1Omega, ℝ, inferInstance, k1Mu, isProbabilityMeasure_k1Mu, inferInstance, inferInstance,
    M0, 1, Matrix.diagonal ![1 / 9], gAffine 0, 4, k1SVine11,
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩,
    TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1, Set.univ, Set.Icc (-1) 1, (0, 0),
    G0, _, _, hT_ge, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    k1Affine_rot_cdf_witness 0, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.2, k1_exists_pca_seq 0, tendsto_rate4_8, ?_⟩
  intro Fhat hFhat thetaHat hbig
  obtain ⟨C, _, hC_ev⟩ := (isBigOProb_iff _ _ _ _).mp hbig (1 / 2) (by norm_num)
  have hrate_ev : ∀ᶠ m : ℕ in atTop, C * |Real.sqrt (Real.log (TSeq m : ℝ)) *
      (Real.sqrt (Real.log (NSeq m : ℝ) / (TSeq m : ℝ)) +
        (TSeq m : ℝ) ^ (2 / (4 : ℝ)) / Real.sqrt (NSeq m : ℝ))| < 1 / 2 :=
    (tendsto_rate4_8.abs.const_mul C).eventually
      (Iio_mem_nhds (by norm_num : C * |(0 : ℝ)| < 1 / 2))
  let S2 : ℕ → k1Omega → ℝ := fun m ω ↦
    (TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m), (M0.F ((t.1 : ℤ) + 1) ω 0) ^ 2
  have hS2_ev : ∀ᶠ m : ℕ in atTop, 1 / 2 ≤ k1Mu.real {ω | S2 m ω ≤ 1 / 4} := by
    have hT_lim : Tendsto (fun m : ℕ ↦ (36 / 5 : ℝ) ^ 2 / (TSeq m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_TSeq_real
    filter_upwards [hT_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm_var
    have hCheb0 := k1Affine_iid_avg_chebyshev (hT_ge m) (fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable (nuBump_ae_abs_le_one.mono fun x hx ↦ by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx) (by norm_num : (0 : ℝ) < 5 / 36)
    have h4_ae : ∀ᵐ x : ℝ ∂nuBump, (x ^ 2) ^ 2 ≤ (1 : ℝ) :=
      nuBump_ae_abs_le_one.mono fun x hx ↦ by
        have hsq : |x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        calc (x ^ 2) ^ 2 = |x| ^ 2 * |x| ^ 2 := by rw [sq_abs]; ring
          _ ≤ 1 := (mul_le_mul hsq hsq (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h4_le : ∫ x : ℝ, (x ^ 2) ^ 2 ∂nuBump ≤ 1 := (integral_mono_ae ((integrable_const 1).mono'
      ((continuous_pow 2).pow 2).measurable.aestronglyMeasurable
      (h4_ae.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]))
      (integrable_const 1) h4_ae).trans_eq (by simp)
    have hCheb : k1Mu.real {ω | (5 / 36 : ℝ) ≤ |S2 m ω - 1 / 9|} ≤
        (36 / 5 : ℝ) ^ 2 / (TSeq m : ℝ) := by
      rw [integral_sq_nuBump] at hCheb0
      exact hCheb0.trans (le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4_le (inv_nonneg.mpr (Nat.cast_nonneg _))) (by norm_num))
        (by ring_nf; rfl))
    have hsub_s : {ω | 1 / 4 < S2 m ω} ⊆ {ω | (5 / 36 : ℝ) ≤ |S2 m ω - 1 / 9|} := fun ω hω ↦
      (by linarith [Set.mem_ofPred_eq.mp hω] : (5 / 36 : ℝ) ≤ S2 m ω - 1 / 9).trans (le_abs_self _)
    have hm_gt : MeasurableSet {ω | 1 / 4 < S2 m ω} := measurableSet_lt measurable_const
      ((Finset.measurable_sum _ fun t _ ↦
        (k1Affine_F_meas 0 ((t.1 : ℤ) + 1) 0).pow_const 2).const_mul _)
    rw [show {ω | S2 m ω ≤ 1 / 4} = ({ω | 1 / 4 < S2 m ω})ᶜ from by ext; simp [not_lt],
      measureReal_compl hm_gt, probReal_univ]
    linarith [(measureReal_mono hsub_s).trans hCheb]
  obtain ⟨m, hm1, hm2, hm3⟩ := (hC_ev.and (hrate_ev.and hS2_ev)).exists
  let S : k1Omega → Set ℝ := fun ω ↦ {d : ℝ | ∃ t : Fin (TSeq m),
    d = vecNorm (fun k ↦ (∑ l : Fin 1, sphericalRotMatrix 1 (thetaHat m ω) k l * Fhat m ω t l) -
      M0.F ((t.1 : ℤ) + 1) ω k)}
  have hbdd : ∀ ω : k1Omega, BddAbove (S ω) := fun ω ↦
    (Finset.univ.image fun t : Fin (TSeq m) ↦ vecNorm (fun k ↦
      (∑ l : Fin 1, sphericalRotMatrix 1 (thetaHat m ω) k l * Fhat m ω t l) -
        M0.F ((t.1 : ℤ) + 1) ω k)).bddAbove.mono (by rintro d ⟨t, rfl⟩; simp)
  have hset_sub : {ω | S2 m ω ≤ 1 / 4} ⊆ {ω | C * |Real.sqrt (Real.log (TSeq m : ℝ)) *
      (Real.sqrt (Real.log (NSeq m : ℝ) / (TSeq m : ℝ)) +
        (TSeq m : ℝ) ^ (2 / (4 : ℝ)) / Real.sqrt (NSeq m : ℝ))| < |sSup (S ω)|} := fun ω hω ↦ by
    change S2 m ω ≤ 1 / 4 at hω
    have : Subsingleton (Fin 1 → Fin (1 - 1) → ℝ) :=
      inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
    have hH : sphericalRotMatrix 1 (thetaHat m ω) = 1 := by
      rw [Subsingleton.elim (thetaHat m ω) 0]; exact hw.2.2.2.2.2.2.2.2.2.1
    have hTpos : (0 : ℝ) < TSeq m := Nat.cast_pos.mpr (hT_ge m)
    have hD_nn : 0 ≤ sSup (S ω) := (vecNorm_nonneg _).trans (le_csSup (hbdd ω) ⟨⟨0, hT_ge m⟩, rfl⟩)
    have hD_ge_half : 1 / 2 ≤ sSup (S ω) := by
      have hhm : (TSeq m : ℝ) * S2 m ω = ∑ t : Fin (TSeq m), (M0.F ((t.1 : ℤ) + 1) ω 0) ^ 2 := by
        dsimp [S2]; have hne := hTpos.ne'; field_simp
      have hsum_le : (TSeq m : ℝ) ≤
          2 * (TSeq m : ℝ) * (sSup (S ω)) ^ 2 + 2 * (TSeq m : ℝ) * S2 m ω := by
        calc (TSeq m : ℝ) = ∑ t : Fin (TSeq m), (Fhat m ω t 0) ^ 2 :=
              (pca_col_sq_sum_eq (hFhat m ω)).symm
          _ ≤ ∑ t : Fin (TSeq m), (2 * (sSup (S ω)) ^ 2 + 2 * (M0.F ((t.1 : ℤ) + 1) ω 0) ^ 2) :=
              Finset.sum_le_sum fun t _ ↦ by
                have hleD : |Fhat m ω t 0 - M0.F ((t.1 : ℤ) + 1) ω 0| ≤ sSup (S ω) := by
                  refine le_trans ?_ (le_csSup (hbdd ω) ⟨t, rfl⟩)
                  rw [hH]; simp [vecNorm_apply, vecSqNorm_apply, Real.sqrt_sq_eq_abs]
                have hsqD := (sq_abs (Fhat m ω t 0 - M0.F ((t.1 : ℤ) + 1) ω 0)) ▸
                  pow_le_pow_left₀ (abs_nonneg _) hleD 2
                nlinarith [sq_nonneg (Fhat m ω t 0 - 2 * M0.F ((t.1 : ℤ) + 1) ω 0)]
          _ = 2 * (TSeq m : ℝ) * (sSup (S ω)) ^ 2 + 2 * (TSeq m : ℝ) * S2 m ω := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                ← Finset.mul_sum, ← hhm]; ring
      have havg_le : 1 ≤ 2 * (sSup (S ω)) ^ 2 + 2 * S2 m ω :=
        (mul_le_mul_iff_right₀ hTpos).mp (by linarith [hsum_le])
      by_contra hlt; have hlt' : sSup (S ω) < 1 / 2 := not_le.mp hlt; nlinarith
    change C * |_| < |sSup (S ω)|; rw [abs_of_nonneg hD_nn]; linarith
  exact (not_le.mpr hm1) (hm3.trans (measureReal_mono hset_sub))

end Papers.arxiv_2508_11619
