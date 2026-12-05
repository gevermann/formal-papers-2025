module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianHyvarinen
public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import Papers.arxiv_2511_03967.ConditionalSurvival
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ErrataOvershootBump
public import Papers.arxiv_2511_03967.ErrataOvershootModel
public import Papers.arxiv_2511_03967.ProblemFormulation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Counterexample to Finite Overshoot Supremum `ω_i < ∞` (`arXiv:2511.03967v1`, Erratum 6)

This module proves that on the normalized 1D bump change-point model `(bumpPreFamily,
bumpPostFamily)` constructed in `ErrataOvershootBump.lean` and `ErrataOvershootModel.lean`:

- Every standing assumption of Chen, Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`) holds
  (`IsChangePointFamily`, all four `HasHyvarinenRegularity` pairs, `0 < D_F(f ‖ g)`,
  `0 < D_F(g ‖ f)`, and existence of `lam () > 0` with `E_∞[exp(Y_0)] = 1`);
- Yet for every `lam` with `0 < lam ()`, the conditional overshoot set in `supOvershoot` (`ω_i`)
  is unbounded above (`overshoot_not_bddAbove_bump`), refuting the unstated finiteness claim
  `ω_i < ∞` at `main.tex:1520` (`literal_omega_finite_false_bump`) under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section OvershootDivergence

private lemma continuous_coord0' : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma norm_sub_zero_sq_euclid1' (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x - 0‖ ^ 2 = (x 0) ^ 2 := by
  rw [sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]

private lemma isotropicGaussianDensity_euclid1' (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.isotropicGaussianDensity 0 σ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * σ ^ 2)) := by
  rw [InformationTheory.isotropicGaussianDensity_def, norm_sub_zero_sq_euclid1', Nat.cast_one,
    zpow_neg_one]

private noncomputable def euclid1Equiv' : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclid1Equiv' :
    MeasurePreserving euclid1Equiv' (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma densityMeasure_pos_of_isOpen' {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) : 0 < densityMeasure q U := by
  rw [densityMeasure_def, withDensity_apply _ hU_open.measurableSet]
  by_contra h0
  have hae : (fun x ↦ ENNReal.ofReal (q x)) =ᵐ[volume.restrict U] 0 :=
    (lintegral_eq_zero_iff hq_meas.ennreal_ofReal).mp (nonpos_iff_eq_zero.mp (not_lt.mp h0))
  have hfalse : ∀ᵐ x ∂(volume.restrict U), False :=
    hae.mono fun x hx ↦ (ENNReal.ofReal_pos.mpr (hq_pos x)).ne' hx
  exact (hU_open.measure_pos volume hU_ne).ne'
    (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse)

private lemma sqrt_two_pi_inv_pos' : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))

private noncomputable def bumpI (k : ℕ) : Set ℝ :=
  Set.Icc (spikeCenter k - spikeRadius k) (spikeCenter k + spikeRadius k)

private noncomputable def bumpJ (k : ℕ) : Set ℝ :=
  Set.Icc (spikeCenter k - (11 / 25 : ℝ) * spikeRadius k)
    (spikeCenter k - (2 / 5 : ℝ) * spikeRadius k)

private lemma bumpJ_subset_bumpI (k : ℕ) : bumpJ k ⊆ bumpI k := fun _ ht ↦ by
  have hr := spikeRadius_pos k
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma bumpI_pairwise_disjoint : Pairwise (Disjoint on bumpI) := by
  intro j k hjk
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro t htj htk
  have hd : 150 ≤ |spikeCenter j - spikeCenter k| := dist_spikeCenter_ge hjk
  have hj : |t - spikeCenter j| ≤ spikeRadius j :=
    abs_le.mpr ⟨by linarith [htj.1], by linarith [htj.2]⟩
  have hk : |t - spikeCenter k| ≤ spikeRadius k :=
    abs_le.mpr ⟨by linarith [htk.1], by linarith [htk.2]⟩
  have htri : |spikeCenter j - spikeCenter k| ≤ |t - spikeCenter j| + |t - spikeCenter k| := by
    have heq : spikeCenter j - spikeCenter k = (t - spikeCenter k) - (t - spikeCenter j) := by ring
    rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
  linarith [spikeRadius_le j, spikeRadius_le k]

private lemma scoreDiff_bump_lt_of_not_mem_iUnion {x : EuclideanSpace ℝ (Fin 1)}
    (hx : ∀ k : ℕ, x 0 ∉ bumpI k) : scoreDiff bumpPreFamily bumpPostFamily () x ≤ 1 := by
  have hall : ∀ k : ℕ, spikeRadius k ≤ |x 0 - spikeCenter k| := by
    intro k
    have hk := hx k
    have hr := spikeRadius_pos k
    simp only [bumpI, Set.mem_Icc, not_and, not_le] at hk
    rcases lt_or_ge (x 0) (spikeCenter k - spikeRadius k) with h1 | h1
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith [hk h1])]; linarith [hk h1]
  rw [scoreDiff_bump, bumpSum_eq_zero_of_forall_not_mem hall,
    bumpSumDeriv_eq_zero_of_forall_not_mem hall]
  nlinarith [sq_nonneg (x 0)]

private lemma scoreDiff_bump_lt_of_mem_bumpI_lt {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ bumpI k) :
    scoreDiff bumpPreFamily bumpPostFamily () x < spikeCenter n ^ 2 / 100 := by
  have hr : spikeRadius k ≤ 1 / 10000 := spikeRadius_le k
  have hck : 10 ≤ spikeCenter k := spikeCenter_ge_ten k
  have hx0_pos : 0 < x 0 := by linarith [hx.1]
  have hx0_le : x 0 ≤ (100001 / 100000 : ℝ) * spikeCenter k := by linarith [hx.2]
  have hx0_sq : (x 0) ^ 2 ≤ (100001 / 100000 : ℝ) ^ 2 * spikeCenter k ^ 2 := by
    nlinarith [mul_le_mul hx0_le hx0_le hx0_pos.le (by positivity)]
  have hU_le : scoreDiff bumpPreFamily bumpPostFamily () x ≤
      (1007 / 4000 : ℝ) * (x 0) ^ 2 + 1 := by
    rw [scoreDiff_bump]
    have hd := bumpSumDeriv_le_mul_sq (x 0)
    have hprod : 0 ≤ (x 0) * bumpSum (x 0) := mul_nonneg hx0_pos.le (bumpSum_nonneg _)
    have hsq : 0 ≤ (bumpSum (x 0)) ^ 2 / 2 := by positivity
    linarith
  have h1 : (1007 / 4000 : ℝ) * (x 0) ^ 2 + 1 ≤ (1 / 3 : ℝ) * spikeCenter k ^ 2 + 1 := by
    have : (1007 / 4000 : ℝ) * ((100001 / 100000 : ℝ) ^ 2) ≤ 1 / 3 := by norm_num
    nlinarith [sq_nonneg (spikeCenter k)]
  have hckn : 16 * spikeCenter k ≤ spikeCenter n := spikeCenter_le_of_lt hkn
  have h2 : (1 / 3 : ℝ) * spikeCenter k ^ 2 + 1 ≤ spikeCenter n ^ 2 / 768 + 1 := by
    have : 256 * spikeCenter k ^ 2 ≤ spikeCenter n ^ 2 := by nlinarith [spikeCenter_pos k]
    linarith
  have hcn_ge : 160 ≤ spikeCenter n := by
    have : 16 * spikeCenter 0 ≤ spikeCenter n := spikeCenter_le_of_lt hn
    have h10 : spikeCenter 0 = 10 := by simp [spikeCenter_apply]
    linarith
  have h3 : spikeCenter n ^ 2 / 768 + 1 < spikeCenter n ^ 2 / 100 := by
    have : 25600 ≤ spikeCenter n ^ 2 := by nlinarith
    linarith
  linarith

private lemma scoreDiff_bump_ge_of_mem_bumpJ {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∈ bumpJ k) :
    (9 / 250 : ℝ) * spikeCenter k ^ 2 ≤ scoreDiff bumpPreFamily bumpPostFamily () x := by
  have hr_pos := spikeRadius_pos k
  have hc_pos := spikeCenter_pos k
  have hc_ge := spikeCenter_ge_ten k
  have hdist : |x 0 - spikeCenter k| < 2 := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, spikeRadius_le k]
  have hsum_eq : bumpSum (x 0) = bumpTerm k (x 0) := bumpSum_eq_bumpTerm_of_dist_lt hdist
  have hderiv_eq : bumpSumDeriv (x 0) = bumpTermDeriv k (x 0) :=
    bumpSumDeriv_eq_bumpTermDeriv_of_dist_lt hdist
  have hu1 : -(11 / 25 : ℝ) ≤ (x 0 - spikeCenter k) / spikeRadius k :=
    (le_div_iff₀ hr_pos).mpr (by linarith [hx.1])
  have hu2 : (x 0 - spikeCenter k) / spikeRadius k ≤ -(2 / 5 : ℝ) :=
    (div_le_iff₀ hr_pos).mpr (by linarith [hx.2])
  have hkd : (192 / 125 : ℝ) ≤ bumpKernelDeriv ((x 0 - spikeCenter k) / spikeRadius k) :=
    bumpKernelDeriv_ge_of_mem hu1 hu2
  have hd_ge : (192 / 125 : ℝ) * spikeCenter k ^ 2 ≤ bumpSumDeriv (x 0) := by
    rw [hderiv_eq, bumpTermDeriv_apply]
    exact (mul_comm (192 / 125 : ℝ) (spikeCenter k ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hkd (sq_nonneg (spikeCenter k)))
  have hx0_pos : 0 < x 0 := by linarith [hx.1, spikeRadius_le k]
  have hx0_lt : x 0 ≤ spikeCenter k := by linarith [hx.2]
  have hx0_sq : (x 0) ^ 2 ≤ spikeCenter k ^ 2 := by nlinarith
  have hsum_le : bumpSum (x 0) ≤ spikeAmp k := by
    rw [hsum_eq, bumpTerm_apply]
    exact mul_le_of_le_one_right (by rw [spikeAmp_apply]; exact inv_nonneg.mpr (sq_nonneg _))
      (bumpKernel_le_one _)
  have hprod : 2 * (x 0) * bumpSum (x 0) ≤ 1 / 5 := by
    have h1 : 2 * (x 0) * bumpSum (x 0) ≤ 2 * spikeCenter k * spikeAmp k :=
      mul_le_mul (by linarith) hsum_le (bumpSum_nonneg _) (by linarith)
    have h2 : 2 * spikeCenter k * spikeAmp k = 2 * (spikeCenter k)⁻¹ := by
      rw [spikeAmp_apply]; field_simp [hc_pos.ne']
    have h3 : (spikeCenter k)⁻¹ ≤ 1 / 10 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hc_ge
    linarith
  have hsq : (bumpSum (x 0)) ^ 2 / 2 ≤ 1 / 20000 := by
    have h0 : 0 ≤ bumpSum (x 0) := bumpSum_nonneg _
    have hb : bumpSum (x 0) ≤ 1 / 100 := bumpSum_le _
    nlinarith
  rw [scoreDiff_bump]
  linarith

private lemma density_ratio_on_bumpI {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ bumpI k) :
    Real.exp (-1 / 8) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(spikeCenter k) ^ 2 / 2)) ≤
      bumpPreFamily () x ∧
    bumpPreFamily () x ≤
      Real.exp (1 / 8) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(spikeCenter k) ^ 2 / 2)) := by
  have hc_ge := spikeCenter_ge_ten k
  have hc_pos := spikeCenter_pos k
  have hdiff : |-(x 0) ^ 2 / 2 - (-(spikeCenter k) ^ 2 / 2)| ≤ 1 / 8 := by
    have heq : -(x 0) ^ 2 / 2 - (-(spikeCenter k) ^ 2 / 2) =
        -((x 0 - spikeCenter k) * (x 0 + spikeCenter k)) / 2 := by ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |x 0 - spikeCenter k| ≤ spikeRadius k :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : |x 0 + spikeCenter k| ≤ 3 * spikeCenter k :=
      abs_le.mpr ⟨by linarith [hx.1, spikeRadius_le k], by linarith [hx.2, spikeRadius_le k]⟩
    have h3 : spikeRadius k * (3 * spikeCenter k) = 3 * (spikeCenter k ^ 3)⁻¹ := by
      rw [spikeRadius_apply]; field_simp [hc_pos.ne']
    have hcub : (1000 : ℝ) ≤ spikeCenter k ^ 3 := by
      calc (1000 : ℝ) = 10 ^ 3 := by norm_num
        _ ≤ spikeCenter k ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hc_ge 3
    have h4 : (spikeCenter k ^ 3)⁻¹ ≤ 1 / 1000 := by
      rw [one_div]; exact (inv_le_inv₀ (pow_pos hc_pos 3) (by norm_num)).mpr hcub
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (spikeRadius_pos k).le
    linarith
  have h1 : -(spikeCenter k) ^ 2 / 2 - 1 / 8 ≤ -(x 0) ^ 2 / 2 := by
    linarith [(abs_le.mp hdiff).1]
  have h2 : -(x 0) ^ 2 / 2 ≤ -(spikeCenter k) ^ 2 / 2 + 1 / 8 := by
    linarith [(abs_le.mp hdiff).2]
  rw [bumpPreFamily_apply, isotropicGaussianDensity_euclid1']
  simp only [mul_one, one_pow]
  constructor
  · have hexp : Real.exp (-1 / 8) * Real.exp (-(spikeCenter k) ^ 2 / 2) ≤
        Real.exp (-(x 0) ^ 2 / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    calc Real.exp (-1 / 8) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(spikeCenter k) ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-1 / 8) * Real.exp (-(spikeCenter k) ^ 2 / 2)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hexp sqrt_two_pi_inv_pos'.le
  · have hexp : Real.exp (-(x 0) ^ 2 / 2) ≤
        Real.exp (1 / 8) * Real.exp (-(spikeCenter k) ^ 2 / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (1 / 8) * Real.exp (-(spikeCenter k) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hexp sqrt_two_pi_inv_pos'.le
      _ = Real.exp (1 / 8) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(spikeCenter k) ^ 2 / 2)) := by
          ring

private lemma setIntegral_preimage_obs0 {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hS : MeasurableSet S) {h : EuclideanSpace ℝ (Fin 1) → ℝ} (hh_meas : Measurable h) :
    ∫ ω in canonicalObs () 0 ⁻¹' S, h (canonicalObs () 0 ω)
        ∂(canonicalPreChangeMeasure bumpPreFamily) =
      ∫ x in S, h x * bumpPreFamily () x := by
  let hM := isChangePointFamily_bump
  have hS_pre : MeasurableSet (canonicalObs (ι := Unit) (m := 1) () 0 ⁻¹' S) :=
    hS.preimage (hM.measurable_obs () 0)
  rw [← integral_indicator hS_pre]
  have hind : (canonicalObs (ι := Unit) (m := 1) () 0 ⁻¹' S).indicator
        (fun ω ↦ h (canonicalObs () 0 ω)) =
      fun ω ↦ S.indicator h (canonicalObs () 0 ω) := by
    ext ω; by_cases hω : ω 0 () ∈ S <;> simp [hω]
  rw [hind, ← integral_map (hM.measurable_obs () 0).aemeasurable
    (hh_meas.indicator hS).aestronglyMeasurable, hM.map_inf () 0,
    integral_densityMeasure measurable_bumpPre (fun x ↦ by
      rw [bumpPreFamily_apply]
      exact InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)]
  have hind2 : (fun x ↦ S.indicator h x * bumpPreFamily () x) =
      S.indicator (fun x ↦ h x * bumpPreFamily () x) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [hind2, integral_indicator hS]

private lemma volumeReal_coord0_preimage_Icc {a b : ℝ} (hab : a ≤ b) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).real {x | x 0 ∈ Set.Icc a b} = b - a := by
  rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} =
      euclid1Equiv' ⁻¹' Set.Icc a b from rfl, measureReal_def,
    measurePreserving_euclid1Equiv'.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- For every `lam` with `0 < lam ()`, the conditional overshoot set in `supOvershoot` is
unbounded above (`¬ BddAbove ...`). -/
theorem overshoot_not_bddAbove_bump (lam : Unit → ℝ) (hlam : 0 < lam ()) :
    ¬ BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement bumpPreFamily bumpPostFamily lam canonicalObs () 0 ω - t)
        ∂((canonicalPreChangeMeasure bumpPreFamily)[|{ω |
          t ≤ channelIncrement bumpPreFamily bumpPostFamily lam canonicalObs () 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < canonicalPreChangeMeasure bumpPreFamily
        {ω | t ≤ channelIncrement bumpPreFamily bumpPostFamily lam canonicalObs () 0 ω}}) := by
  let hM := isChangePointFamily_bump
  have := hM.prob_inf
  let P_inf := canonicalPreChangeMeasure bumpPreFamily
  let Y0 : (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    channelIncrement bumpPreFamily bumpPostFamily lam canonicalObs () 0
  let c0 : ℝ := (1 / 50 : ℝ) * Real.exp (-1 / 4) * (13 / 500)
  have hc0_pos : 0 < c0 := by positivity
  have hY0_int : Integrable Y0 P_inf :=
    integrable_channelIncrement_inf hM lam hasHyvarinenRegularity_bump_ff
      hasHyvarinenRegularity_bump_fg 0
  have hlower : ∀ n : ℕ, 1 ≤ n →
      ∃ t : ℝ, 0 < t ∧ 0 < P_inf {ω | t ≤ Y0 ω} ∧
        c0 * lam () * spikeCenter n ^ 2 ≤
          ∫ ω, (Y0 ω - t) ∂(P_inf[|{ω | t ≤ Y0 ω}]) := by
    intro n hn
    let tn : ℝ := lam () * (spikeCenter n ^ 2 / 100)
    have htn_pos : 0 < tn :=
      mul_pos hlam (div_pos (sq_pos_of_pos (spikeCenter_pos n)) (by norm_num))
    let B : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦
      {x | x 0 ∈ bumpI k ∧ spikeCenter n ^ 2 / 100 ≤ scoreDiff bumpPreFamily bumpPostFamily () x}
    let A : ℕ → Set (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) := fun m ↦
      canonicalObs () 0 ⁻¹' B (n + m)
    let En : Set (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) := {ω | tn ≤ Y0 ω}
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
      (measurableSet_Icc.preimage continuous_coord0'.measurable).inter
        ((measurable_scoreDiff bumpPreFamily bumpPostFamily ()) measurableSet_Ici)
    have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
      (hB_meas (n + m)).preimage (hM.measurable_obs () 0)
    have hA_disj : Pairwise (Disjoint on A) := fun m₁ m₂ hm ↦ by
      dsimp [Function.onFun]
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦
        Set.disjoint_left.mp (bumpI_pairwise_disjoint (by omega : n + m₁ ≠ n + m₂)) h1.1 h2.1
    have hEn_eq : En = ⋃ m : ℕ, A m := by
      ext ω
      simp only [En, A, B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
      have hY0_val : Y0 ω = lam () * scoreDiff bumpPreFamily bumpPostFamily ()
          (canonicalObs () 0 ω) := by
        dsimp [Y0]; rw [channelIncrement_apply, scusumIncrement_apply]
      rw [hY0_val, show tn = lam () * (spikeCenter n ^ 2 / 100) from rfl,
        mul_le_mul_iff_right₀ hlam]
      refine ⟨fun hU ↦ ?_, fun ⟨m, hm⟩ ↦ hm.2⟩
      have hex_k : ∃ k : ℕ, canonicalObs () 0 ω 0 ∈ bumpI k := by
        by_contra hnot; push Not at hnot
        have h1 := scoreDiff_bump_lt_of_not_mem_iUnion hnot
        have hcn : 160 ≤ spikeCenter n := by
          have : 16 * spikeCenter 0 ≤ spikeCenter n := spikeCenter_le_of_lt hn
          have h10 : spikeCenter 0 = 10 := by simp [spikeCenter_apply]
          linarith
        have h2 : (1 : ℝ) < spikeCenter n ^ 2 / 100 := by nlinarith
        linarith
      obtain ⟨k, hk⟩ := hex_k
      have hnk : n ≤ k := by
        by_contra hlt
        exact (scoreDiff_bump_lt_of_mem_bumpI_lt hn (lt_of_not_ge hlt) hk).not_ge hU
      exact ⟨k - n, (Nat.add_sub_cancel' hnk).symm ▸ hk, hU⟩
    have hJn_pos : 0 < P_inf En := by
      let Jn_set : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ bumpJ n}
      let U_open : Set (EuclideanSpace ℝ (Fin 1)) :=
        {x | spikeCenter n - (11 / 25 : ℝ) * spikeRadius n < x 0 ∧
          x 0 < spikeCenter n - (2 / 5 : ℝ) * spikeRadius n}
      have hU_open : IsOpen U_open :=
        (isOpen_lt continuous_const continuous_coord0').inter
          (isOpen_lt continuous_coord0' continuous_const)
      have hU_ne : U_open.Nonempty := by
        refine ⟨(MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
          (fun _ ↦ spikeCenter n - (21 / 50 : ℝ) * spikeRadius n), ?_⟩
        have hr := spikeRadius_pos n
        constructor <;> simp only [MeasurableEquiv.toLp_apply] <;> linarith
      have hU_sub : U_open ⊆ Jn_set := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
      have hJn_sub : canonicalObs () 0 ⁻¹' Jn_set ⊆ En := by
        intro ω hω
        have hU_ge := scoreDiff_bump_ge_of_mem_bumpJ hω
        have hU_ge2 : spikeCenter n ^ 2 / 100 ≤
            scoreDiff bumpPreFamily bumpPostFamily () (canonicalObs () 0 ω) := by
          linarith [sq_nonneg (spikeCenter n)]
        change tn ≤ Y0 ω
        dsimp [Y0, tn]
        rw [channelIncrement_apply, scusumIncrement_apply]
        exact mul_le_mul_of_nonneg_left hU_ge2 hlam.le
      have hmap_pos : 0 < P_inf (canonicalObs () 0 ⁻¹' U_open) := by
        rw [← Measure.map_apply (hM.measurable_obs () 0) hU_open.measurableSet, hM.map_inf () 0]
        exact densityMeasure_pos_of_isOpen' measurable_bumpPre
          (fun x ↦ by rw [bumpPreFamily_apply]
                      exact InformationTheory.isotropicGaussianDensity_pos zero_lt_one 0 x)
          hU_open hU_ne
      exact lt_of_lt_of_le hmap_pos (measure_mono ((Set.preimage_mono hU_sub).trans hJn_sub))
    have hstep : ∀ m : ℕ,
        c0 * lam () * spikeCenter n ^ 2 * P_inf.real (A m) ≤
          ∫ ω in A m, (Y0 ω - tn) ∂P_inf := by
      intro m
      let k := n + m
      let Jk_set : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ bumpJ k}
      let Ik_set : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ bumpI k}
      have hJk_meas : MeasurableSet Jk_set :=
        measurableSet_Icc.preimage continuous_coord0'.measurable
      have hIk_meas : MeasurableSet Ik_set :=
        measurableSet_Icc.preimage continuous_coord0'.measurable
      have hJk_sub_Bk : Jk_set ⊆ B k := fun x hx ↦ by
        refine ⟨bumpJ_subset_bumpI k hx, ?_⟩
        have h1 := scoreDiff_bump_ge_of_mem_bumpJ hx
        have hcnk : spikeCenter n ≤ spikeCenter k := spikeCenter_mono (Nat.le_add_right n m)
        have hsq : spikeCenter n ^ 2 ≤ spikeCenter k ^ 2 := by
          nlinarith [spikeCenter_pos n, spikeCenter_pos k]
        linarith [sq_nonneg (spikeCenter n)]
      have hBk_sub_Ik : B k ⊆ Ik_set := fun _ hx ↦ hx.1
      let fk0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(spikeCenter k) ^ 2 / 2)
      have hfk0_nn : 0 ≤ fk0 := mul_nonneg sqrt_two_pi_inv_pos'.le (Real.exp_pos _).le
      have hP_real_eq : P_inf.real (A m) = ∫ x in B k, bumpPreFamily () x := by
        have h1 : P_inf.real (A m) = ∫ ω in A m, (1 : ℝ) ∂P_inf := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        rw [h1]
        have hset := setIntegral_preimage_obs0 (hB_meas k) (h := fun _ ↦ (1 : ℝ)) measurable_const
        simpa [A, k] using hset
      have hP_upper : P_inf.real (A m) ≤ Real.exp (1 / 8) * fk0 * (2 * spikeRadius k) := by
        rw [hP_real_eq]
        have hf_int : Integrable (bumpPreFamily ()) := by
          rw [bumpPreFamily_def]
          exact InformationTheory.integrable_isotropicGaussianDensity zero_lt_one 0
        have h1 : ∫ x in B k, bumpPreFamily () x ≤ ∫ x in Ik_set, bumpPreFamily () x :=
          setIntegral_mono_set hf_int.integrableOn
            (Eventually.of_forall fun x ↦ by
              rw [bumpPreFamily_apply]
              exact InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)
            (Eventually.of_forall fun _ hx ↦ hBk_sub_Ik hx)
        have hvol_Ik : volume.real Ik_set = 2 * spikeRadius k := by
          dsimp only [Ik_set]
          rw [bumpI, volumeReal_coord0_preimage_Icc (by linarith [spikeRadius_pos k])]; ring
        have h2 : ∫ x in Ik_set, bumpPreFamily () x ≤
            ∫ _ in Ik_set, Real.exp (1 / 8) * fk0 := by
          refine setIntegral_mono_on hf_int.integrableOn (integrableOn_const (hs := by
            rw [show Ik_set = euclid1Equiv' ⁻¹' bumpI k from rfl, bumpI,
              measurePreserving_euclid1Equiv'.measure_preimage
                measurableSet_Icc.nullMeasurableSet,
              Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hIk_meas fun x hx ↦
            (density_ratio_on_bumpI hx).2
        have h3 : ∫ _ in Ik_set, Real.exp (1 / 8) * fk0 =
            Real.exp (1 / 8) * fk0 * (2 * spikeRadius k) := by
          rw [setIntegral_const, smul_eq_mul, hvol_Ik, mul_comm]
        exact h1.trans (h2.trans_eq h3)
      have hU_int_dens : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
          scoreDiff bumpPreFamily bumpPostFamily () x * bumpPreFamily () x) := by
        have h1 := hasHyvarinenRegularity_bump_ff.integrable_hyvarinenScore_mul
        have h2 := hasHyvarinenRegularity_bump_fg.integrable_hyvarinenScore_mul
        have hsub : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
            InformationTheory.hyvarinenScore (bumpPreFamily ()) x * bumpPreFamily () x -
            InformationTheory.hyvarinenScore (bumpPostFamily ()) x * bumpPreFamily () x) :=
          (h1.sub h2).congr (Eventually.of_forall fun x ↦ Pi.sub_apply _ _ x)
        simpa only [scoreDiff_apply, sub_mul] using hsub
      have hf_int_dens : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
          lam () * (scoreDiff bumpPreFamily bumpPostFamily () x - spikeCenter n ^ 2 / 100) *
            bumpPreFamily () x) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            lam () * (scoreDiff bumpPreFamily bumpPostFamily () x - spikeCenter n ^ 2 / 100) *
              bumpPreFamily () x) =
            fun x ↦ lam () * (scoreDiff bumpPreFamily bumpPostFamily () x * bumpPreFamily () x) -
              (lam () * (spikeCenter n ^ 2 / 100)) * bumpPreFamily () x := by
          ext x; ring
        rw [heq]
        exact (hU_int_dens.const_mul _).sub (by
          rw [bumpPreFamily_def]
          exact (InformationTheory.integrable_isotropicGaussianDensity zero_lt_one 0).const_mul _)
      have hint_push : ∫ ω in A m, (Y0 ω - tn) ∂P_inf =
          ∫ x in B k, lam () * (scoreDiff bumpPreFamily bumpPostFamily () x -
            spikeCenter n ^ 2 / 100) * bumpPreFamily () x := by
        have hsub_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
            lam () * (scoreDiff bumpPreFamily bumpPostFamily () x - spikeCenter n ^ 2 / 100)) :=
          measurable_const.mul ((measurable_scoreDiff bumpPreFamily bumpPostFamily ()).sub
            measurable_const)
        have hset := setIntegral_preimage_obs0 (hB_meas k) hsub_meas
        have hY_eq : (fun ω ↦ lam () * (scoreDiff bumpPreFamily bumpPostFamily ()
              (canonicalObs () 0 ω) - spikeCenter n ^ 2 / 100)) =
            fun ω ↦ Y0 ω - tn := by
          ext ω; dsimp [Y0, tn]; rw [channelIncrement_apply, scusumIncrement_apply]; ring
        rw [hY_eq] at hset
        simpa [A, k] using hset
      have hU_int_Bk : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
          lam () * (scoreDiff bumpPreFamily bumpPostFamily () x - spikeCenter n ^ 2 / 100) *
            bumpPreFamily () x) (B k) :=
        hf_int_dens.integrableOn
      have hlow1 : ∫ x in Jk_set, lam () * (scoreDiff bumpPreFamily bumpPostFamily () x -
            spikeCenter n ^ 2 / 100) * bumpPreFamily () x ≤
          ∫ x in B k, lam () * (scoreDiff bumpPreFamily bumpPostFamily () x -
            spikeCenter n ^ 2 / 100) * bumpPreFamily () x := by
        refine setIntegral_mono_set hU_int_Bk ?_ (Eventually.of_forall fun _ hx ↦ hJk_sub_Bk hx)
        filter_upwards [ae_restrict_mem (hB_meas k)] with x hx
        exact mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hx.2))
          (by
            rw [bumpPreFamily_apply]
            exact InformationTheory.isotropicGaussianDensity_nonneg zero_lt_one 0 x)
      have hvol_Jk : volume.real Jk_set = (1 / 25 : ℝ) * spikeRadius k := by
        dsimp only [Jk_set]
        rw [bumpJ, volumeReal_coord0_preimage_Icc (by linarith [spikeRadius_pos k])]; ring
      let lb : ℝ := lam () * ((13 / 500 : ℝ) * spikeCenter n ^ 2) * (Real.exp (-1 / 8) * fk0)
      have hlow2 : ∫ _ in Jk_set, lb ≤
          ∫ x in Jk_set, lam () * (scoreDiff bumpPreFamily bumpPostFamily () x -
            spikeCenter n ^ 2 / 100) * bumpPreFamily () x := by
        refine setIntegral_mono_on (integrableOn_const (hs := by
          rw [show Jk_set = euclid1Equiv' ⁻¹' bumpJ k from rfl, bumpJ,
            measurePreserving_euclid1Equiv'.measure_preimage measurableSet_Icc.nullMeasurableSet,
            Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) (hU_int_Bk.mono_set hJk_sub_Bk)
          hJk_meas fun x hx ↦ ?_
        have hU_ge := scoreDiff_bump_ge_of_mem_bumpJ hx
        have hcnk : spikeCenter n ≤ spikeCenter k := spikeCenter_mono (Nat.le_add_right n m)
        have hsq : spikeCenter n ^ 2 ≤ spikeCenter k ^ 2 := by
          nlinarith [spikeCenter_pos n, spikeCenter_pos k]
        have hdiff_ge : (13 / 500 : ℝ) * spikeCenter n ^ 2 ≤
            scoreDiff bumpPreFamily bumpPostFamily () x - spikeCenter n ^ 2 / 100 := by
          linarith
        have hf_ge := (density_ratio_on_bumpI (bumpJ_subset_bumpI k hx)).1
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_ge hlam.le) hf_ge
          (mul_nonneg (Real.exp_pos _).le hfk0_nn)
          (mul_nonneg hlam.le (by linarith [hdiff_ge, sq_nonneg (spikeCenter n)]))
      have hlow3 : lb * ((1 / 25 : ℝ) * spikeRadius k) ≤ ∫ _ in Jk_set, lb := by
        rw [setIntegral_const, smul_eq_mul, hvol_Jk, mul_comm]
      have hcomb : c0 * lam () * spikeCenter n ^ 2 * P_inf.real (A m) ≤
          lb * ((1 / 25 : ℝ) * spikeRadius k) := by
        have h1 := mul_le_mul_of_nonneg_left hP_upper
          (mul_nonneg (mul_nonneg hc0_pos.le hlam.le) (sq_nonneg (spikeCenter n)))
        have hexp : Real.exp (-1 / 4 : ℝ) * Real.exp (1 / 8) = Real.exp (-1 / 8 : ℝ) := by
          rw [← Real.exp_add]; congr 1; ring
        have heq : c0 * lam () * spikeCenter n ^ 2 *
            (Real.exp (1 / 8) * fk0 * (2 * spikeRadius k)) =
            lb * ((1 / 25 : ℝ) * spikeRadius k) := by
          dsimp [c0, lb]
          calc (1 / 50 : ℝ) * Real.exp (-1 / 4) * (13 / 500) * lam () * spikeCenter n ^ 2 *
                (Real.exp (1 / 8) * fk0 * (2 * spikeRadius k))
              = lam () * ((13 / 500) * spikeCenter n ^ 2) *
                  ((Real.exp (-1 / 4) * Real.exp (1 / 8)) * fk0) *
                  ((1 / 25) * spikeRadius k) := by
                ring
            _ = _ := by rw [hexp]
        linarith
      exact hcomb.trans ((hlow3.trans hlow2).trans (hlow1.trans_eq hint_push.symm))
    have hint_diff : Integrable (fun ω ↦ Y0 ω - tn) P_inf := hY0_int.sub (integrable_const tn)
    have hsum_int := hasSum_integral_iUnion hA_meas hA_disj hint_diff.integrableOn
    have hsum_prob : HasSum (fun m ↦ P_inf.real (A m)) (P_inf.real En) := by
      have h1 := hasSum_integral_iUnion hA_meas hA_disj
        ((integrable_const (1 : ℝ)).integrableOn :
          IntegrableOn (fun _ ↦ (1 : ℝ)) (⋃ m, A m) P_inf)
      simpa only [setIntegral_const, smul_eq_mul, mul_one, ← hEn_eq] using h1
    have hsum_lhs : HasSum (fun m ↦ c0 * lam () * spikeCenter n ^ 2 * P_inf.real (A m))
        (c0 * lam () * spikeCenter n ^ 2 * P_inf.real En) :=
      hsum_prob.mul_left _
    have hle_sum : c0 * lam () * spikeCenter n ^ 2 * P_inf.real En ≤
        ∫ ω in En, (Y0 ω - tn) ∂P_inf := by
      conv_rhs => rw [hEn_eq]
      rw [← hsum_lhs.tsum_eq, ← hsum_int.tsum_eq]
      exact hsum_lhs.summable.tsum_le_tsum hstep hsum_int.summable
    have hP_real_pos : 0 < P_inf.real En := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]; exact ⟨hJn_pos, measure_lt_top P_inf En⟩
    have hcond_eq : ∫ ω, (Y0 ω - tn) ∂(P_inf[|En]) =
        (P_inf.real En)⁻¹ * ∫ ω in En, (Y0 ω - tn) ∂P_inf := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def]
    refine ⟨tn, htn_pos, hJn_pos, ?_⟩
    rw [hcond_eq]
    calc c0 * lam () * spikeCenter n ^ 2
        = (P_inf.real En)⁻¹ * (c0 * lam () * spikeCenter n ^ 2 * P_inf.real En) := by
          field_simp [hP_real_pos.ne']
      _ ≤ (P_inf.real En)⁻¹ * ∫ ω in En, (Y0 ω - tn) ∂P_inf :=
          mul_le_mul_of_nonneg_left hle_sum (inv_pos.mpr hP_real_pos).le
  intro ⟨M, hM_ub⟩
  have hc_pos : 0 < c0 * lam () := mul_pos hc0_pos hlam
  let n : ℕ := Nat.ceil (|M| / (c0 * lam ())) + 1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨t, ht_pos, ht_Ppos, ht_lb⟩ := hlower n hn1
  have hmem_ub : ∫ ω, (Y0 ω - t) ∂(P_inf[|{ω | t ≤ Y0 ω}]) ≤ M :=
    hM_ub ⟨t, ⟨ht_pos, ht_Ppos⟩, rfl⟩
  have hn_lt : |M| / (c0 * lam ()) < (n : ℝ) := by
    have := Nat.le_ceil (|M| / (c0 * lam ()))
    have : (Nat.ceil (|M| / (c0 * lam ())) : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    linarith
  have hpow_gt : (n : ℝ) < spikeCenter n ^ 2 := by
    have hp : n < 16 ^ n := Nat.lt_pow_self (by decide : 1 < 16)
    have hpR : (n : ℝ) < (16 : ℝ) ^ n := by exact_mod_cast hp
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [spikeCenter_apply]
    nlinarith
  have hM_lt : M < c0 * lam () * spikeCenter n ^ 2 := by
    have h1 : |M| < c0 * lam () * (n : ℝ) :=
      (div_lt_iff₀ hc_pos).mp hn_lt |>.trans_eq (mul_comm _ _)
    have h2 : c0 * lam () * (n : ℝ) < c0 * lam () * spikeCenter n ^ 2 :=
      mul_lt_mul_of_pos_left hpow_gt hc_pos
    linarith [le_abs_self M]
  linarith

/-- **Erratum 6 (`main.tex:1520`) Counterexample**: On `EuclideanSpace ℝ (Fin 1)` with
`f = isotropicGaussianDensity 0 1` and `g(x) = C_g * exp(-(x 0)^2 - bumpAntideriv (x 0))`,
every standing assumption of `arXiv:2511.03967v1` holds (including `IsChangePointFamily`, all
four `HasHyvarinenRegularity` pairs, strict Fisher divergences `D_F(f ‖ g) > 0` and
`D_F(g ‖ f) > 0`, and existence of a valid SCUSUM multiplier `lam > 0`), yet for every `lam`
with `0 < lam ()` the overshoot supremum `ω_i` is infinite (`¬ BddAbove ...`). -/
theorem literal_omega_finite_false_bump :
    IsChangePointFamily bumpPreFamily bumpPostFamily canonicalObs
      (canonicalPreChangeMeasure bumpPreFamily)
      (canonicalChangePointMeasure bumpPreFamily bumpPostFamily) ∧
      InformationTheory.HasHyvarinenRegularity (bumpPreFamily ()) (bumpPreFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (bumpPreFamily ()) (bumpPostFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (bumpPostFamily ()) (bumpPreFamily ()) ∧
      InformationTheory.HasHyvarinenRegularity (bumpPostFamily ()) (bumpPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (bumpPreFamily ()) (bumpPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (bumpPostFamily ()) (bumpPreFamily ()) ∧
      (∃ lam : Unit → ℝ, 0 < lam () ∧
        Integrable (fun ω ↦ Real.exp (channelIncrement bumpPreFamily bumpPostFamily lam
          canonicalObs () 0 ω)) (canonicalPreChangeMeasure bumpPreFamily) ∧
        ∫ ω, Real.exp (channelIncrement bumpPreFamily bumpPostFamily lam
          canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure bumpPreFamily) = 1) ∧
      (∀ lam : Unit → ℝ, 0 < lam () →
        ¬ BddAbove ((fun t : ℝ ↦
          ∫ ω, (channelIncrement bumpPreFamily bumpPostFamily lam canonicalObs () 0 ω - t)
            ∂((canonicalPreChangeMeasure bumpPreFamily)[|{ω |
              t ≤ channelIncrement bumpPreFamily bumpPostFamily lam canonicalObs () 0 ω}])) ''
          {t : ℝ | 0 < t ∧ 0 < canonicalPreChangeMeasure bumpPreFamily
            {ω | t ≤ channelIncrement bumpPreFamily bumpPostFamily lam canonicalObs () 0 ω}})) :=
  ⟨isChangePointFamily_bump, hasHyvarinenRegularity_bump_ff, hasHyvarinenRegularity_bump_fg,
    hasHyvarinenRegularity_bump_gf, hasHyvarinenRegularity_bump_gg, fisherDivergence_bump_fg_pos,
    fisherDivergence_bump_gf_pos, exists_bump_scusumMultiplier, overshoot_not_bddAbove_bump⟩

end OvershootDivergence

end Papers.arxiv_2511_03967
