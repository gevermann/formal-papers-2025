module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "A Smooth Analytical
   Approximation of the Prime Characteristic Function", arXiv:2504.14414 (v1),
   https://arxiv.org/abs/2504.14414v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14414.Defs
public import Papers.arxiv_2504_14414.Kernels

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Refutations of the Main Approximation and Separation Claims

Formal disproofs of the constructive, asymptotic, and separation claims in Stanislav Semenov,
*A Smooth Analytical Approximation of the Prime Characteristic Function* (`arXiv:2504.14414v1`),
under `IsAdmissibleDensity` and `IsAdmissibleKernel`.

## Source correspondence
- `main.tex:149-154`: `examples_zZero_five_*` (`z₀(1/6) = 2` for `n = 5`),
  `examples_zRatio_five_hits_integer` (`z(0, 1, 0) = 1` for all `δ`).
- `main.tex:198-204`: `thm_constructive_false_{sine,const_concrete,gaussian}` and bounds.
- `main.tex:279-290`: `smoothPrimeIndicator_{tendsto_delta_zero,limit_two,limit_ge_three}`,
  `thm_asymptotic_false`.
- `main.tex:367-372`: `lemma_strict_separation_false_{general,concrete,three_four}`.
-/

namespace Papers.arxiv_2504_14414

open Filter MeasureTheory Set Topology

public section

/-! ### Section 1: Concrete example refutation (`z₀` and `z` for `n = 5`) -/

/-- In the `n = 5` example, `z₀(1) = 1` and `z₀(1 / 6) = 2`, both integers. -/
theorem examples_zZero_five_hits_integers : zZero 5 1 = 1 ∧ zZero 5 (1 / 6) = 2 := by
  rw [zZero_eq, zZero_eq]; norm_num

/-- On `(0, 1)`, `z₀(u) = 5 / (2 + 3 u)` hits the integer `2` at `u = 1 / 6`. -/
theorem examples_zZero_five_hits_integer_interior :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ k : ℤ, zZero 5 u = (k : ℝ) :=
  ⟨1 / 6, ⟨by norm_num, by norm_num⟩, 2, by rw [zZero_eq]; norm_num⟩

/-- Refutation of the claim that `z₀(u) = 5 / (2 + 3 u)` avoids all integers on `[0, 1]`. -/
theorem examples_zZero_five_avoids_integers_false :
    ¬ (∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, zZero 5 u ≠ (k : ℝ)) :=
  fun h ↦ h (1 / 6) ⟨by norm_num, by norm_num⟩ 2 (by rw [zZero_eq]; norm_num)

/-- For `n = 5` and any `δ`, `z(0, 1, 0) = 1`, refuting uniform integer avoidance on `[0, 1]^3`. -/
theorem examples_zRatio_five_hits_integer (δ : ℝ) :
    ∃ p ∈ unitCube, ∃ k : ℤ, zRatio 5 δ p.1 p.2.1 p.2.2 = (k : ℝ) :=
  ⟨(0, 1, 0), mem_unitCube_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
    ⟨le_rfl, zero_le_one⟩⟩, 1, by simpa using zRatio_at_zero_one_zero (δ := δ) (by norm_num)⟩

/-! ### Section 2: Uniform lower bound on `P(4)` and refutation of `thm:constructive` -/

private theorem sin_le_sin_Icc {a b : ℝ} (ha : -(Real.pi / 2) ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) : Real.sin a ≤ Real.sin b :=
  Real.strictMonoOn_sin.monotoneOn ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

private theorem sin_pi_ge_of_Icc {a w : ℝ} (ha0 : 0 ≤ a) (hw1 : a ≤ w) (hw2 : w ≤ 1 - a) :
    Real.sin (Real.pi * a) ≤ Real.sin (Real.pi * w) := by
  have hpi := Real.pi_pos
  have mono : ∀ s : ℝ, a ≤ s → s ≤ 1 / 2 → Real.sin (Real.pi * a) ≤ Real.sin (Real.pi * s) :=
    fun s hs1 hs2 ↦ sin_le_sin_Icc (by nlinarith) (by nlinarith) (by nlinarith)
  by_cases hhalf : w ≤ 1 / 2
  · exact mono w hw1 hhalf
  · rw [show Real.pi * w = Real.pi - Real.pi * (1 - w) by ring, Real.sin_pi_sub]
    exact mono (1 - w) (by linarith) (by linarith)

private theorem sin_pi_sq_ge_quarter_of_mem_Icc {w : ℝ} (hw : w ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    (1 / 4 : ℝ) ≤ (Real.sin (Real.pi * w)) ^ 2 := by
  have hle := sin_pi_ge_of_Icc (by norm_num) hw.1 (by linarith [hw.2])
  rw [show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at hle; nlinarith

private theorem zRatio_four_sin_sq_ge_small {δ t u v : ℝ} (hδ0 : 0 < δ) (hδ32 : δ ≤ 32)
    (ht : t ∈ Icc (0 : ℝ) (1 / 60)) (hu : u ∈ Icc (1 / 4 : ℝ) (1 / 2))
    (hv : v ∈ Icc (0 : ℝ) (1 / 60)) :
    (1 / 4 : ℝ) ≤ (Real.sin (Real.pi * zRatio 4 δ t u v)) ^ 2 := by
  have hpsi : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) (1 / 60) → δ * bumpPsi s < 1 / 10 := fun {s} hs ↦ by
    have hpis := mul_nonneg Real.pi_pos.le hs.1
    have hb := Real.sin_sq_le_sq (x := Real.pi * s)
    nlinarith [bumpPsi_eq s ▸ hb.trans (sq_le_sq' (by linarith)
      (mul_le_mul Real.pi_lt_d2.le hs.2 hs.1 (by norm_num)))]
  have hy : 0 < yPerturb 4 δ u v := by
    rw [yPerturb_eq]; linarith [hu.1, mul_nonneg hδ0.le (bumpPsi_nonneg v)]
  have hz1 : (7 / 6 : ℝ) ≤ zRatio 4 δ t u v := by
    rw [zRatio_eq, le_div_iff₀ hy, xPerturb_eq, yPerturb_eq]
    linarith [hu.2, hpsi ht, hpsi hv, mul_nonneg hδ0.le (bumpPsi_nonneg t)]
  have hz2 : zRatio 4 δ t u v ≤ 11 / 6 := by
    rw [zRatio_eq, div_le_iff₀ hy, xPerturb_eq, yPerturb_eq]
    linarith [hu.1, hpsi ht, hpsi hv, mul_nonneg hδ0.le (bumpPsi_nonneg v)]
  rw [show Real.pi * zRatio 4 δ t u v = Real.pi * (zRatio 4 δ t u v - 1) + Real.pi by ring,
    Real.sin_add_pi, neg_sq]
  exact sin_pi_sq_ge_quarter_of_mem_Icc ⟨by linarith, by linarith⟩

private theorem zRatio_four_sin_sq_ge_large {δ t u v : ℝ} (hδ32 : 32 ≤ δ)
    (ht : t ∈ Icc (1 / 6 : ℝ) (1 / 4)) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    (1 / 4 : ℝ) ≤ (Real.sin (Real.pi * zRatio 4 δ t u v)) ^ 2 := by
  have hpi := Real.pi_pos
  have htlb : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * t) := by
    rw [← Real.sin_pi_div_six, show Real.pi / 6 = Real.pi * (1 / 6) by ring]
    exact sin_pi_ge_of_Icc (by norm_num) ht.1 (by linarith [ht.2])
  have htub : Real.sin (Real.pi * t) ≤ Real.sqrt 2 / 2 := by
    rw [← Real.sin_pi_div_four]
    exact sin_le_sin_Icc (by nlinarith [ht.1]) (by nlinarith [ht.2]) (by linarith)
  have hvlb : Real.sqrt 3 / 2 ≤ Real.sin (Real.pi * v) := by
    rw [← Real.sin_pi_div_three, show Real.pi / 3 = Real.pi * (1 / 3) by ring]
    exact sin_pi_ge_of_Icc (by norm_num) hv.1 (by linarith [hv.2])
  have hpt1 : (1 / 4 : ℝ) ≤ bumpPsi t := by rw [bumpPsi_eq]; nlinarith
  have hpt2 : bumpPsi t ≤ 1 / 2 := by
    rw [bumpPsi_eq]; nlinarith [htlb, htub, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpv1 : (3 / 4 : ℝ) ≤ bumpPsi v := by
    rw [bumpPsi_eq]
    nlinarith [hvlb, Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hy : 0 < yPerturb 4 δ u v := by rw [yPerturb_eq]; nlinarith [hu.1, bumpPsi_nonneg v]
  refine sin_pi_sq_ge_quarter_of_mem_Icc ⟨?_, ?_⟩
  · rw [zRatio_eq, le_div_iff₀ hy, xPerturb_eq, yPerturb_eq]; nlinarith [hu.2, bumpPsi_le_one v]
  · rw [zRatio_eq, div_le_iff₀ hy, xPerturb_eq, yPerturb_eq]; nlinarith [hu.1]

private theorem smoothPrimeIndicator_four_ge_of_sin_sq {φ : ℝ × ℝ × ℝ → ℝ}
    {K : ℝ → ℕ → ℝ → ℝ} (hφ : IsAdmissibleDensity φ) {δ ε : ℝ} (hδ : 0 < δ) {p : ℕ}
    (hKc : Continuous (K ε p)) (hKn : ∀ z : ℝ, 0 ≤ K ε p z) {c m : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ q ∈ unitCube, c ≤ φ q) (hm0 : 0 ≤ m)
    (hm : ∀ z : ℝ, (1 / 4 : ℝ) ≤ (Real.sin (Real.pi * z)) ^ 2 → m ≤ K ε p z) :
    (c * m) / 14400 ≤ smoothPrimeIndicator φ K δ ε p 4 := by
  rw [smoothPrimeIndicator_eq_cubeMeasure hφ.continuousOn hKc (by norm_num) hδ.le]
  have hfc : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ φ q * K ε p (zRatio 4 δ q.1 q.2.1 q.2.2)) unitCube :=
    hφ.continuousOn.mul
      (hKc.comp_continuousOn (continuousOn_zRatio_cube (x := 4) (by norm_num) hδ.le))
  have hfn : ∀ q ∈ unitCube, 0 ≤ φ q * K ε p (zRatio 4 δ q.1 q.2.1 q.2.2) :=
    fun q hq ↦ mul_nonneg (hφ.nonneg hq) (hKn _)
  by_cases hδ32 : δ ≤ 32
  · linarith [@integral_cubeMeasure_ge_box _ hfc hfn 0 (1 / 60) (1 / 4) (1 / 2) 0 (1 / 60)
      (c * m) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num) fun q ⟨h1, h2, h3⟩ ↦
        have hq := mem_unitCube_iff.mpr ⟨⟨h1.1, by linarith [h1.2]⟩,
          ⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨h3.1, by linarith [h3.2]⟩⟩
        mul_le_mul (hc q hq) (hm _ (zRatio_four_sin_sq_ge_small hδ hδ32 h1 h2 h3)) hm0
          (hφ.nonneg hq)]
  · nlinarith [mul_nonneg hc0 hm0, @integral_cubeMeasure_ge_box _ hfc hfn
      (1 / 6) (1 / 4) 0 1 (1 / 3) (2 / 3) (c * m) (by norm_num) (by norm_num) (by norm_num) le_rfl
      zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num) fun q ⟨h1, h2, h3⟩ ↦
        have hq := mem_unitCube_iff.mpr
          ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
        mul_le_mul (hc q hq) (hm _ (zRatio_four_sin_sq_ge_large (le_of_not_ge hδ32) h1 h2 h3)) hm0
          (hφ.nonneg hq)]

private theorem smoothPrimeIndicator_three_le_of_le {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {δ ε M : ℝ} (hδ : 0 < δ) {p : ℕ}
    (hKc : Continuous (K ε p)) (hM : ∀ z : ℝ, K ε p z ≤ M) :
    smoothPrimeIndicator φ K δ ε p 3 ≤ M := by
  rw [smoothPrimeIndicator_eq_cubeMeasure hφ.continuousOn hKc (by norm_num) hδ.le]
  have hint := integrable_cubeMeasure_of_continuousOn (hφ.continuousOn.mul
    (hKc.comp_continuousOn (continuousOn_zRatio_cube (x := 3) (by norm_num) hδ.le)))
  have hle := integral_mono_ae hint (hφ.integrable_cubeMeasure.mul_const M)
    (ae_mem_cubeMeasure.mono fun q hq ↦ mul_le_mul_of_nonneg_left (hM _) (hφ.nonneg hq))
  rw [integral_mul_const, hφ.cubeMeasure_integral_eq_one, one_mul] at hle; exact hle

/-- Uniform lower bound on `P(4)` for the sine kernel (`δ > 0`, `ε > 0`, `p : ℕ`). -/
theorem smoothPrimeIndicator_four_sine_ge {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ q ∈ unitCube, c ≤ φ q) :
    (c / 14400) * ((1 / 4 : ℝ) / (1 / 4 + ε)) ^ p ≤
      smoothPrimeIndicator φ sineKernel δ ε p 4 := by
  linarith [smoothPrimeIndicator_four_ge_of_sin_sq hφ hδ (contDiff_sineKernel hε p).continuous
    (fun z ↦ sineKernel_nonneg hε p z) hc0 hc (m := ((1 / 4 : ℝ) / (1 / 4 + ε)) ^ p)
    (by positivity) fun z hz ↦ by
      rw [sineKernel_eq]; refine pow_le_pow_left₀ (by positivity) ?_ p
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith]

/-- Uniform upper bound on `P(3)` for the sine kernel (`δ > 0`, `ε > 0`, `p : ℕ`). -/
theorem smoothPrimeIndicator_three_sine_le {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ) :
    smoothPrimeIndicator φ sineKernel δ ε p 3 ≤ (1 / (1 + ε)) ^ p :=
  smoothPrimeIndicator_three_le_of_le hφ hδ (contDiff_sineKernel hε p).continuous fun z ↦ by
    rw [sineKernel_eq]; refine pow_le_pow_left₀ (by positivity) ?_ p
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sin_sq_le_one (Real.pi * z)]

/-- Power-four comparison between `P(3)` and `P(4)` for the sine kernel. -/
theorem smoothPrimeIndicator_sine_three_pow_four_le {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ q ∈ unitCube, c ≤ φ q) :
    (smoothPrimeIndicator φ sineKernel δ ε p 3) ^ 4 * c ≤
      14400 * smoothPrimeIndicator φ sineKernel δ ε p 4 := by
  have hP3_nn : 0 ≤ smoothPrimeIndicator φ sineKernel δ ε p 3 := by
    rw [smoothPrimeIndicator_eq_cubeMeasure hφ.continuousOn
      (contDiff_sineKernel hε p).continuous (by norm_num) hδ.le]
    exact integral_nonneg_of_ae (ae_mem_cubeMeasure.mono fun q hq ↦
      mul_nonneg (hφ.nonneg hq) (sineKernel_nonneg hε p _))
  have hbase : (1 / (1 + ε)) ^ 4 ≤ (1 / 4 : ℝ) / (1 / 4 + ε) := by
    have hpoly : 1 + 4 * ε ≤ (1 + ε) ^ 4 := by nlinarith [sq_nonneg ε, pow_nonneg hε.le 3]
    rw [one_div_pow, show (1 / 4 : ℝ) / (1 / 4 + ε) = 1 / (1 + 4 * ε) by field_simp]
    exact one_div_le_one_div_of_le (by positivity) hpoly
  have hpow : ((1 / (1 + ε)) ^ p) ^ 4 ≤ ((1 / 4 : ℝ) / (1 / 4 + ε)) ^ p := by
    rw [← pow_mul, mul_comm p 4, pow_mul]; exact pow_le_pow_left₀ (by positivity) hbase p
  have hP3 :=
    (pow_le_pow_left₀ hP3_nn (smoothPrimeIndicator_three_sine_le hφ hδ hε p) 4).trans hpow
  nlinarith [smoothPrimeIndicator_four_sine_ge hφ hδ hε p hc0 hc]

private theorem three_four_eval_bounds {P : ℝ → ℝ} {η : ℝ} (hη : η ≤ 1 / 2)
    (hm : ∀ m : ℕ, 2 ≤ m → m < 5 → |P (m : ℝ) - chiPrime m| < η) :
    1 / 2 < P 3 ∧ P 4 < η := by
  have h3 := hm 3 (by norm_num) (by norm_num); have h4 := hm 4 (by norm_num) (by norm_num)
  rw [chiPrime_of_prime (by decide : Nat.Prime 3)] at h3
  rw [chiPrime_of_not_prime (by decide : ¬ Nat.Prime 4)] at h4
  simp only [Nat.cast_ofNat, sub_zero] at h3 h4
  exact ⟨by linarith [(abs_lt.mp h3).1], (abs_lt.mp h4).2⟩

/-- Refutation of constructive finite approximation for `sineKernel` and any admissible `φ`. -/
theorem thm_constructive_false_sine {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ) :
    ¬ (∀ N : ℕ, 3 ≤ N → ∀ η : ℝ, 0 < η →
      ∃ δ > 0, ∃ ε > 0, ∃ p : ℕ, ∀ m : ℕ, 2 ≤ m → m < N →
        |smoothPrimeIndicator φ sineKernel δ ε p (m : ℝ) - chiPrime m| < η) := by
  intro h; obtain ⟨c, hc0, hc⟩ := hφ.exists_pos_le
  obtain ⟨δ, hδ, ε, hε, p, hm⟩ :=
    h 5 (by norm_num) (min (1 / 2) (c / (14400 * 16))) (lt_min (by norm_num) (by positivity))
  obtain ⟨hP3, hP4⟩ := three_four_eval_bounds (min_le_left _ _) hm
  have hP4c := hP4.trans_le (min_le_right _ _)
  have hP32 : 1 / 4 < (smoothPrimeIndicator φ sineKernel δ ε p 3) ^ 2 := by nlinarith
  nlinarith [show (1 / 16 : ℝ) < (smoothPrimeIndicator φ sineKernel δ ε p 3) ^ 4 by nlinarith,
    smoothPrimeIndicator_sine_three_pow_four_le hφ hδ hε p hc0.le hc]

/-- Concrete refutation of constructive finite approximation (`constDensity`, `sineKernel`). -/
theorem thm_constructive_false_const_concrete :
    ¬ (∃ δ > 0, ∃ ε > 0, ∃ p : ℕ, ∀ m : ℕ, 2 ≤ m → m < 5 →
      |smoothPrimeIndicator constDensity sineKernel δ ε p (m : ℝ) - chiPrime m| <
        1 / (10 ^ 8 : ℝ)) := by
  intro ⟨δ, hδ, ε, hε, p, hm⟩; obtain ⟨hP3, hP4⟩ := three_four_eval_bounds (by norm_num) hm
  have hP32 : 1 / 4 < (smoothPrimeIndicator constDensity sineKernel δ ε p 3) ^ 2 := by nlinarith
  linarith [show (1 / 16 : ℝ) < (smoothPrimeIndicator constDensity sineKernel δ ε p 3) ^ 4 by
    nlinarith, smoothPrimeIndicator_sine_three_pow_four_le isAdmissibleDensity_const
    hδ hε p zero_le_one (fun _ _ ↦ le_rfl)]

/-- Uniform lower bound on `P(4)` for the modified Gaussian kernel. -/
theorem smoothPrimeIndicator_four_gaussian_ge {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ q ∈ unitCube, c ≤ φ q) :
    (c / 14400) * (1 - Real.exp (-1 / (4 * ε))) ≤
      smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 4 := by
  have hexp_le : Real.exp (-1 / (4 * ε)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  linarith [smoothPrimeIndicator_four_ge_of_sin_sq hφ hδ
    (contDiff_modifiedGaussianKernel ε p).continuous
    (fun z ↦ (modifiedGaussianKernel_mem_Icc hε p z).1) hc0 hc (sub_nonneg.mpr hexp_le)
    fun z hz ↦ by
      rw [modifiedGaussianKernel_eq]
      have hdiv : 1 / (4 * ε) ≤ (Real.sin (Real.pi * z)) ^ 2 / ε := by
        rw [show 1 / (4 * ε) = (1 / 4 : ℝ) / ε by ring]
        exact div_le_div_of_nonneg_right hz hε.le
      have hexp := Real.exp_le_exp.mpr (neg_le_neg hdiv)
      rw [show -(1 / (4 * ε)) = -1 / (4 * ε) by ring] at hexp; linarith]

/-- Uniform upper bound on `P(3)` for the modified Gaussian kernel. -/
theorem smoothPrimeIndicator_three_gaussian_le {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ) :
    smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 3 ≤ 1 - Real.exp (-1 / ε) :=
  smoothPrimeIndicator_three_le_of_le hφ hδ
    (contDiff_modifiedGaussianKernel ε p).continuous fun z ↦ by
      rw [modifiedGaussianKernel_eq]
      have hexp := Real.exp_le_exp.mpr
        (neg_le_neg (div_le_div_of_nonneg_right (Real.sin_sq_le_one (Real.pi * z)) hε.le))
      rw [show -(1 / ε) = -1 / ε by ring] at hexp; linarith

/-- Linear comparison between `P(3)` and `P(4)` for the modified Gaussian kernel. -/
theorem smoothPrimeIndicator_gaussian_three_le {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ q ∈ unitCube, c ≤ φ q) :
    smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 3 * c ≤
      57600 * smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 4 := by
  let r : ℝ := Real.exp (-1 / (4 * ε)); have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hr4 : r ^ 4 = Real.exp (-1 / ε) := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have h1r4 : 1 - Real.exp (-1 / ε) ≤ 4 * (1 - r) := by
    rw [← hr4]; nlinarith [show 1 - r ^ 4 = (1 - r) * (1 + r + r ^ 2 + r ^ 3) by ring,
      show 1 + r + r ^ 2 + r ^ 3 ≤ 4 by nlinarith, sub_nonneg.mpr hr1]
  nlinarith [smoothPrimeIndicator_three_gaussian_le hφ hδ hε p,
    smoothPrimeIndicator_four_gaussian_ge hφ hδ hε p hc0 hc]

/-- Refutation of constructive finite approximation for `modifiedGaussianKernel`. -/
theorem thm_constructive_false_gaussian {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ) :
    ¬ (∀ N : ℕ, 3 ≤ N → ∀ η : ℝ, 0 < η →
      ∃ δ > 0, ∃ ε > 0, ∃ p : ℕ, ∀ m : ℕ, 2 ≤ m → m < N →
        |smoothPrimeIndicator φ modifiedGaussianKernel δ ε p (m : ℝ) - chiPrime m| < η) := by
  intro h; obtain ⟨c, hc0, hc⟩ := hφ.exists_pos_le
  obtain ⟨δ, hδ, ε, hε, p, hm⟩ :=
    h 5 (by norm_num) (min (1 / 2) (c / (57600 * 4))) (lt_min (by norm_num) (by positivity))
  obtain ⟨hP3, hP4⟩ := three_four_eval_bounds (min_le_left _ _) hm
  have hP4c := hP4.trans_le (min_le_right _ _)
  nlinarith [smoothPrimeIndicator_gaussian_three_le hφ hδ hε p hc0.le hc]

/-! ### Section 3: Sequential asymptotic limit theorems and refutation -/

private theorem continuousOn_zZero {n : ℝ} (hn : 0 < n) :
    ContinuousOn (fun u : ℝ ↦ zZero n u) (Icc 0 1) :=
  continuousOn_const.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    fun _ hu ↦ (two_add_sub_two_mul_pos hn hu).ne'

private theorem continuousOn_zZero_cube {n : ℝ} (hn : 0 < n) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ zZero n q.2.1) unitCube :=
  (continuousOn_zZero hn).comp (continuous_fst.comp continuous_snd).continuousOn
    fun _ hq ↦ (mem_unitCube_iff.mp hq).2.1

private theorem tendsto_add_mul_nhdsGT (a b : ℝ) :
    Tendsto (fun δ : ℝ ↦ a + δ * b) (𝓝[>] 0) (𝓝 a) :=
  have h0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  by simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)

private theorem tendsto_cubeMeasure_mul_kernel {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {F : ℝ → ℝ × ℝ × ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ}
    (hcont : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (F t) unitCube)
    (hbdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q ∈ unitCube, |F t q| ≤ 1)
    (hae : ∀ᵐ q ∂cubeMeasure, Tendsto (fun t ↦ F t q) (𝓝[>] 0) (𝓝 (L q))) :
    Tendsto (fun t ↦ ∫ q, φ q * F t q ∂cubeMeasure) (𝓝[>] 0)
      (𝓝 (∫ q, φ q * L q ∂cubeMeasure)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ × ℝ × ℝ ↦ ‖φ q‖) ?_ ?_ hφ.integrable_cubeMeasure.norm ?_
  · exact hcont.mono fun _ hc ↦
      (integrable_cubeMeasure_of_continuousOn (hφ.continuousOn.mul hc)).aestronglyMeasurable
  · refine hbdd.mono fun _ ht ↦ ae_mem_cubeMeasure.mono fun q hq ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ht q hq)
  · exact hae.mono fun _ hq ↦ tendsto_const_nhds.mul hq

/-- Exact `δ → 0⁺` limit of `P(x)` for any `x > 0`, admissible `φ`, and admissible `K`. -/
theorem smoothPrimeIndicator_tendsto_delta_zero {φ : ℝ × ℝ × ℝ → ℝ}
    {K : ℝ → ℕ → ℝ → ℝ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun δ ↦ smoothPrimeIndicator φ K δ ε p x) (𝓝[>] 0)
      (𝓝 (∫ q, φ q * K ε p (zZero x q.2.1) ∂cubeMeasure)) := by
  have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  refine Tendsto.congr' (hmem.mono fun _ hδ ↦ (smoothPrimeIndicator_eq_cubeMeasure
    hφ.continuousOn (hK.continuous hε hp) hx hδ.le).symm)
    (tendsto_cubeMeasure_mul_kernel hφ (hmem.mono fun _ hδ ↦
        (hK.continuous hε hp).comp_continuousOn (continuousOn_zRatio_cube hx hδ.le))
      (hmem.mono fun δ _ q _ ↦ abs_le.mpr
        ⟨by linarith [hK.nonneg hε hp (zRatio x δ q.1 q.2.1 q.2.2)], hK.le_one hε hp _⟩)
      (ae_mem_cubeMeasure.mono fun q hq ↦ (hK.continuous hε hp).continuousAt.tendsto.comp ?_))
  simp_rw [zRatio_eq, xPerturb_eq, yPerturb_eq, zZero_eq]
  exact (tendsto_add_mul_nhdsGT x _).div (tendsto_add_mul_nhdsGT _ _)
    (two_add_sub_two_mul_pos hx (mem_unitCube_iff.mp hq).2.1).ne'

/-- At `n = 2`, the `δ → 0⁺` limiting integrand is constant with integral `K ε p 1`. -/
theorem integral_zZero_two_eq {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (ε : ℝ) (p : ℕ) :
    (∫ q, φ q * K ε p (zZero 2 q.2.1) ∂cubeMeasure) = K ε p 1 := by
  have hz : ∀ u : ℝ, zZero 2 u = 1 := fun u ↦ by rw [zZero_eq]; norm_num
  simp_rw [hz, integral_mul_const, hφ.cubeMeasure_integral_eq_one, one_mul]

/-- For `n = 2`, `lim_{p→∞} lim_{ε→0⁺} lim_{δ→0⁺} P(2) = 0` for every admissible `φ`, `K`. -/
theorem smoothPrimeIndicator_limit_two {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) :
    (∀ {ε : ℝ}, 0 < ε → ∀ {p : ℕ}, 1 ≤ p →
      Tendsto (fun δ ↦ smoothPrimeIndicator φ K δ ε p 2) (𝓝[>] 0) (𝓝 (K ε p 1))) ∧
    (∀ {p : ℕ}, 1 ≤ p →
      Tendsto (fun ε ↦ ∫ q, φ q * K ε p (zZero 2 q.2.1) ∂cubeMeasure) (𝓝[>] 0) (𝓝 0)) :=
  ⟨fun {ε} hε {p} hp ↦ by simpa [integral_zZero_two_eq hφ] using
      smoothPrimeIndicator_tendsto_delta_zero hφ hK hε hp (x := 2) (by norm_num),
    fun {p} hp ↦ by simp_rw [integral_zZero_two_eq hφ]; simpa using hK.tendsto_int 1 hp⟩

private theorem cubeMeasure_snd_fst_eq_zero (a : ℝ) :
    cubeMeasure {q : ℝ × ℝ × ℝ | q.2.1 = a} = 0 := by
  let S : Set (ℝ × ℝ × ℝ) := {q | q.2.1 = a}
  have hS : MeasurableSet S :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).measurableSet
  let tent : ℕ → ℝ → ℝ := fun n u ↦ max 0 (1 - ((n : ℝ) + 1) * |u - a|)
  have htc : ∀ n : ℕ, Continuous (tent n) := fun n ↦ continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))))
  have hle : ∀ n : ℕ, cubeMeasure.real S ≤ ∫ u in (0 : ℝ)..1, tent n u := fun n ↦ by
    have hqc : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ tent n q.2.1) unitCube :=
      ((htc n).comp (continuous_fst.comp continuous_snd)).continuousOn
    have hmono : ∫ q, S.indicator (1 : ℝ × ℝ × ℝ → ℝ) q ∂cubeMeasure ≤
        ∫ q, tent n q.2.1 ∂cubeMeasure := integral_mono ((integrableOn_const (C := (1 : ℝ))
      (hs := measure_ne_top cubeMeasure S)).integrable_indicator hS)
      (integrable_cubeMeasure_of_continuousOn hqc) fun q ↦ by
        by_cases hq : q.2.1 = a <;> simp [S, tent, hq]
    rw [integral_cubeMeasure_eq_triple hqc] at hmono
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
    linarith [integral_indicator_one (μ := cubeMeasure) hS]
  have htend : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..1, tent n u) atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) by simp]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦ (htc n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (sub_le_self _ (by positivity))) intervalIntegrable_const ?_
    filter_upwards [ae_iff.mpr (by simp : volume ({a} : Set ℝ)ᶜᶜ = 0)] with u hu _
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hu))
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ (max_eq_left
      (sub_nonpos.mpr ?_)).symm)
    nlinarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn,
      (div_lt_iff₀ (Nat.cast_add_one_pos N)).mp hN, abs_nonneg (u - a)]
  exact (measureReal_eq_zero_iff (measure_ne_top cubeMeasure S)).mp
    (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) measureReal_nonneg)

/-- On `[0, 1]`, `z₀(u) = x / (2 + (x - 2) * u)` is strictly decreasing whenever `2 < x`. -/
theorem zZero_strictAntiOn_of_two_lt {x : ℝ} (hx : 2 < x) :
    StrictAntiOn (zZero x) (Icc (0 : ℝ) 1) := fun _ hu _ _ huv ↦
  div_lt_div_of_pos_left (by linarith) (two_add_sub_two_mul_pos (by linarith) hu) (by nlinarith)

/-- For every real `x > 2`, the `δ → 0⁺` limit of `P(x)` converges to `1` as `ε → 0⁺`. -/
theorem integral_zZero_tendsto_one {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {x : ℝ} (hx : 2 < x) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun ε ↦ ∫ q, φ q * K ε p (zZero x q.2.1) ∂cubeMeasure) (𝓝[>] 0) (𝓝 1) := by
  have hx0 : 0 < x := by linarith
  have hae_bad : ∀ᵐ q ∂cubeMeasure, ∀ k ∈ (Finset.Icc (1 : ℤ) ⌊x⌋ : Set ℤ),
      q.2.1 ≠ (x / (k : ℝ) - 2) / (x - 2) :=
    (ae_ball_iff (Finset.Icc (1 : ℤ) ⌊x⌋).countable_toSet).mpr fun _ _ ↦
      ae_iff.mpr (by simp only [not_not]; exact cubeMeasure_snd_fst_eq_zero _)
  have hae_int : ∀ᵐ q ∂cubeMeasure, ∀ k : ℤ, zZero x q.2.1 ≠ (k : ℝ) := by
    filter_upwards [ae_mem_cubeMeasure, hae_bad] with q hq hq_bad k hzk
    have hu := (mem_unitCube_iff.mp hq).2.1; have hden := two_add_sub_two_mul_pos hx0 hu
    have hlb : (1 : ℝ) ≤ (k : ℝ) := by rw [← hzk, zZero_eq, le_div_iff₀ hden]; nlinarith [hu.2]
    have hub : (k : ℝ) ≤ x := by
      rw [← hzk, zZero_eq]; exact div_le_self hx0.le (by nlinarith [hu.1])
    refine hq_bad k (Finset.mem_Icc.mpr ⟨by exact_mod_cast hlb, Int.le_floor.mpr hub⟩) ?_
    rw [zZero_eq] at hzk
    field_simp [hden.ne', (zero_lt_one.trans_le hlb).ne', (sub_pos.mpr hx).ne'] at hzk ⊢; linarith
  rw [show (1 : ℝ) = ∫ q, φ q * 1 ∂cubeMeasure by simp [hφ.cubeMeasure_integral_eq_one]]
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact tendsto_cubeMeasure_mul_kernel hφ
    (hmem.mono fun _ hε ↦ (hK.continuous hε hp).comp_continuousOn (continuousOn_zZero_cube hx0))
    (hmem.mono fun _ hε q _ ↦
      abs_le.mpr ⟨by linarith [hK.nonneg hε hp (zZero x q.2.1)], hK.le_one hε hp _⟩)
    (hae_int.mono fun _ hq ↦ hK.tendsto_not_int hq hp)

/-- For every `n ≥ 3` (prime or composite), `lim_{p→∞} lim_{ε→0⁺} lim_{δ→0⁺} P(n) = 1`. -/
theorem smoothPrimeIndicator_limit_ge_three {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) {n : ℕ} (hn : 3 ≤ n) :
    (∀ {ε : ℝ}, 0 < ε → ∀ {p : ℕ}, 1 ≤ p →
      Tendsto (fun δ ↦ smoothPrimeIndicator φ K δ ε p (n : ℝ)) (𝓝[>] 0)
        (𝓝 (∫ q, φ q * K ε p (zZero (n : ℝ) q.2.1) ∂cubeMeasure))) ∧
    (∀ {p : ℕ}, 1 ≤ p →
      Tendsto (fun ε ↦ ∫ q, φ q * K ε p (zZero (n : ℝ) q.2.1) ∂cubeMeasure) (𝓝[>] 0) (𝓝 1)) :=
  have hn_real : (2 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 2 < 3) hn
  ⟨fun {ε} hε {p} hp ↦ smoothPrimeIndicator_tendsto_delta_zero hφ hK hε hp (by linarith),
    fun {p} hp ↦ integral_zZero_tendsto_one hφ hK hn_real hp⟩

private theorem seq_limit_eq {f : ℝ → ℝ → ℕ → ℝ} {g : ℝ → ℕ → ℝ} {c₀ c : ℝ}
    (hf : ∀ ε > 0, ∀ p ≥ 1, Tendsto (fun δ ↦ f δ ε p) (𝓝[>] 0) (𝓝 (g ε p)))
    (hg : ∀ p ≥ 1, Tendsto (fun ε ↦ g ε p) (𝓝[>] 0) (𝓝 c₀))
    {Lδ : ℝ → ℕ → ℝ} {Lε : ℕ → ℝ}
    (hLδ : ∀ ε > 0, ∀ p ≥ 1, Tendsto (fun δ ↦ f δ ε p) (𝓝[>] 0) (𝓝 (Lδ ε p)))
    (hLε : ∀ p ≥ 1, Tendsto (fun ε ↦ Lδ ε p) (𝓝[>] 0) (𝓝 (Lε p)))
    (hLp : Tendsto Lε atTop (𝓝 c)) : c = c₀ := by
  have hne : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hLε_eq : ∀ p ≥ 1, Lε p = c₀ := fun p hp ↦ tendsto_nhds_unique (hLε p hp) (Tendsto.congr'
    ((hmem.mono fun ε hε ↦ tendsto_nhds_unique (hLδ ε hε p hp) (hf ε hε p hp)).mono
      fun _ h ↦ h.symm) (hg p hp))
  exact tendsto_nhds_unique hLp (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 1).mono fun p hp ↦ (hLε_eq p hp).symm))

/-- Refutation of the asymptotic limit claim under any admissible `φ` and `K`. -/
theorem thm_asymptotic_false {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) :
    (¬ ∃ (Lδ : ℝ → ℕ → ℝ) (Lε : ℕ → ℝ),
      (∀ ε > 0, ∀ p ≥ 1,
        Tendsto (fun δ ↦ smoothPrimeIndicator φ K δ ε p 2) (𝓝[>] 0) (𝓝 (Lδ ε p))) ∧
      (∀ p ≥ 1, Tendsto (fun ε ↦ Lδ ε p) (𝓝[>] 0) (𝓝 (Lε p))) ∧
      Tendsto Lε atTop (𝓝 1)) ∧
    (∀ n : ℕ, 3 ≤ n → ¬ ∃ c : ℝ, c < 1 ∧ ∃ (Lδ : ℝ → ℕ → ℝ) (Lε : ℕ → ℝ),
      (∀ ε > 0, ∀ p ≥ 1,
        Tendsto (fun δ ↦ smoothPrimeIndicator φ K δ ε p n) (𝓝[>] 0) (𝓝 (Lδ ε p))) ∧
      (∀ p ≥ 1, Tendsto (fun ε ↦ Lδ ε p) (𝓝[>] 0) (𝓝 (Lε p))) ∧
      Tendsto Lε atTop (𝓝 c)) := by
  obtain ⟨h2δ, h2ε⟩ := smoothPrimeIndicator_limit_two hφ hK; refine ⟨?_, ?_⟩
  · rintro ⟨Lδ, Lε, hLδ, hLε, hLp⟩
    have h01 := seq_limit_eq (fun ε hε p hp ↦ by simpa [integral_zZero_two_eq hφ] using h2δ hε hp)
      (fun p hp ↦ h2ε hp) hLδ hLε hLp; norm_num at h01
  · intro n hn ⟨c, hc, Lδ, Lε, hLδ, hLε, hLp⟩
    obtain ⟨hnδ, hnε⟩ := smoothPrimeIndicator_limit_ge_three hφ hK hn
    linarith [seq_limit_eq (fun _ hε _ hp ↦ hnδ hε hp) (fun _ hp ↦ hnε hp) hLδ hLε hLp]

/-! ### Section 4: Refutations of strict separation -/

/-- For ANY admissible `φ` and `K`, there exist `δ > 0`, `ε > 0`, `p ≥ 1` with `P(2) < P(4)`. -/
theorem strict_separation_false_of_admissible {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) :
    ∃ δ > 0, ∃ ε > 0, ∃ p ≥ 1,
      smoothPrimeIndicator φ K δ ε p 2 < smoothPrimeIndicator φ K δ ε p 4 := by
  obtain ⟨h2δ, h2ε⟩ := smoothPrimeIndicator_limit_two hφ hK
  obtain ⟨h4δ, h4ε⟩ := smoothPrimeIndicator_limit_ge_three hφ hK (n := 4) (by norm_num)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ε, hε, h2, h4⟩ := (hmem.and (((h2ε le_rfl).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((h4ε le_rfl).eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))))).exists
  rw [integral_zZero_two_eq hφ] at h2
  obtain ⟨δ, hδ, hP2, hP4⟩ := (hmem.and (((h2δ hε le_rfl).eventually (Iio_mem_nhds h2)).and
    ((h4δ hε le_rfl).eventually (Ioi_mem_nhds h4)))).exists
  exact ⟨δ, hδ, ε, hε, 1, le_rfl, by linarith⟩

/-- Refutation of Strict Separation for `sineKernel` and `modifiedGaussianKernel` (any `φ`). -/
theorem lemma_strict_separation_false_general {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) :
    (∃ δ > 0, ∃ ε > 0, ∃ p ≥ 1,
      smoothPrimeIndicator φ sineKernel δ ε p 2 <
        smoothPrimeIndicator φ sineKernel δ ε p 4) ∧
    (∃ δ > 0, ∃ ε > 0, ∃ p ≥ 1,
      smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 2 <
        smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 4) :=
  ⟨strict_separation_false_of_admissible hφ isAdmissibleKernel_sine,
   strict_separation_false_of_admissible hφ isAdmissibleKernel_gaussian⟩

/-- Concrete refutation of Strict Separation (`constDensity`, `sineKernel`, `δ = ε = 1/100`). -/
theorem lemma_strict_separation_false_concrete :
    smoothPrimeIndicator constDensity sineKernel (1 / 100) (1 / 100) 1 2 <
      smoothPrimeIndicator constDensity sineKernel (1 / 100) (1 / 100) 1 4 := by
  have hKc := (contDiff_sineKernel (by norm_num : (0 : ℝ) < 1 / 100) 1).continuous
  have hP2 :
      smoothPrimeIndicator constDensity sineKernel (1 / 100) (1 / 100) 1 2 ≤ 1 / 40 := by
    rw [smoothPrimeIndicator_eq_cubeMeasure isAdmissibleDensity_const.continuousOn
      hKc (by norm_num) (by norm_num), show (1 / 40 : ℝ) =
      ∫ _ : ℝ × ℝ × ℝ, (1 / 40 : ℝ) ∂cubeMeasure by simp [cubeMeasure_real_univ]]
    refine integral_mono_ae (integrable_cubeMeasure_of_continuousOn
      (isAdmissibleDensity_const.continuousOn.mul (hKc.comp_continuousOn
        (continuousOn_zRatio_cube (x := 2) (δ := 1 / 100) (by norm_num) (by norm_num)))))
      (integrable_const _) ?_
    filter_upwards [ae_mem_cubeMeasure] with q _
    let z := zRatio 2 (1 / 100) q.1 q.2.1 q.2.2
    rw [constDensity_apply, one_mul, sineKernel_eq, pow_one]
    have hy : 0 < yPerturb 2 (1 / 100) q.2.1 q.2.2 := by
      rw [yPerturb_eq]; linarith [(bumpPsi_mem_Icc q.2.2).1]
    have hx1 := bumpPsi_mem_Icc q.1; have hv1 := bumpPsi_mem_Icc q.2.2
    have hz1 : (199 / 200 : ℝ) ≤ z := by
      dsimp [z]; rw [zRatio_eq, le_div_iff₀ hy, xPerturb_eq, yPerturb_eq]
      simp only [sub_self, zero_mul, add_zero]; linarith [hx1.1, hv1.2]
    have hz2 : z ≤ 201 / 200 := by
      dsimp [z]; rw [zRatio_eq, div_le_iff₀ hy, xPerturb_eq, yPerturb_eq]
      simp only [sub_self, zero_mul, add_zero]; linarith [hx1.2, hv1.1]
    have hsin_sq : (Real.sin (Real.pi * z)) ^ 2 ≤ 1 / 4000 := by
      rw [show Real.pi * z = Real.pi * (z - 1) + Real.pi by ring, Real.sin_add_pi, neg_sq]
      have hsq : (Real.pi * (z - 1)) ^ 2 ≤ (3.15 / 200 : ℝ) ^ 2 := sq_le_sq'
        (by nlinarith [Real.pi_pos, Real.pi_lt_d2])
        (by nlinarith [Real.pi_pos, Real.pi_lt_d2])
      linarith [Real.sin_sq_le_sq (x := Real.pi * (z - 1)),
        show (3.15 / 200 : ℝ) ^ 2 ≤ 1 / 4000 by norm_num]
    rw [div_le_iff₀ (by linarith [sq_nonneg (Real.sin (Real.pi * z))])]; nlinarith
  have hP4 :
      (1 / 5 : ℝ) ≤ smoothPrimeIndicator constDensity sineKernel (1 / 100) (1 / 100) 1 4 := by
    rw [smoothPrimeIndicator_eq_cubeMeasure isAdmissibleDensity_const.continuousOn
      hKc (by norm_num) (by norm_num)]
    have hfc : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        constDensity q * sineKernel (1 / 100) 1 (zRatio 4 (1 / 100) q.1 q.2.1 q.2.2)) unitCube :=
      isAdmissibleDensity_const.continuousOn.mul (hKc.comp_continuousOn
        (continuousOn_zRatio_cube (x := 4) (δ := 1 / 100) (by norm_num) (by norm_num)))
    have hbox := @integral_cubeMeasure_ge_box _ hfc
      (fun _ _ ↦ mul_nonneg zero_le_one (sineKernel_nonneg (by norm_num) 1 _))
      0 1 (1 / 4) (1 / 2) 0 1 (25 / 26) le_rfl zero_le_one le_rfl (by norm_num) (by norm_num)
      (by norm_num) le_rfl zero_le_one le_rfl fun q ⟨_, hq2, _⟩ ↦ by
        let z := zRatio 4 (1 / 100) q.1 q.2.1 q.2.2; rw [constDensity_apply, one_mul]
        have hx := bumpPsi_mem_Icc q.1; have hv := bumpPsi_mem_Icc q.2.2
        have hy : 0 < yPerturb 4 (1 / 100) q.2.1 q.2.2 := by
          rw [yPerturb_eq]; linarith [hq2.1, hv.1]
        have hz1 : (7 / 6 : ℝ) ≤ z := by
          dsimp [z]; rw [zRatio_eq, le_div_iff₀ hy, xPerturb_eq, yPerturb_eq]
          linarith [hq2.2, hx.1, hv.2]
        have hz2 : z ≤ 11 / 6 := by
          dsimp [z]; rw [zRatio_eq, div_le_iff₀ hy, xPerturb_eq, yPerturb_eq]
          linarith [hq2.1, hx.2, hv.1]
        have hsq : (1 / 4 : ℝ) ≤ (Real.sin (Real.pi * z)) ^ 2 := by
          rw [show Real.pi * z = Real.pi * (z - 1) + Real.pi by ring, Real.sin_add_pi, neg_sq]
          exact sin_pi_sq_ge_quarter_of_mem_Icc ⟨by linarith, by linarith⟩
        rw [sineKernel_eq, pow_one, le_div_iff₀ (by linarith)]; nlinarith
    linarith
  linarith

private theorem integral_zZero_change_var {n : ℝ} (hn : 2 < n) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u in (0 : ℝ)..1, g (zZero n u)) =
      ∫ z in (1 : ℝ)..(n / 2), g z * ((n / (n - 2)) / z ^ 2) := by
  let f : ℝ → ℝ := fun z ↦ (n / z - 2) / (n - 2)
  let f' : ℝ → ℝ := fun z ↦ -(n / (n - 2)) / z ^ 2
  have hn0 : n ≠ 0 := (zero_lt_two.trans hn).ne'; have hn2 : n - 2 ≠ 0 := (sub_pos.mpr hn).ne'
  have hderiv : ∀ z ∈ uIcc (1 : ℝ) (n / 2), HasDerivAt f (f' z) z := fun z hz ↦ by
    have hz0 : z ≠ 0 := by rw [uIcc_of_le (by linarith)] at hz; linarith [hz.1]
    have hd : HasDerivAt (fun t : ℝ ↦ n / t) (-n / z ^ 2) z := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hz0).const_mul n
    refine ((hd.sub_const 2).div_const (n - 2)).congr_deriv (by dsimp [f']; field_simp [hz0, hn2])
  have hf'_cont : ContinuousOn f' (uIcc (1 : ℝ) (n / 2)) := by
    rw [uIcc_of_le (by linarith)]; exact continuousOn_const.div
      (continuous_id.pow 2).continuousOn fun z hz ↦ pow_ne_zero 2 (by linarith [hz.1])
  have hh_cont : ContinuousOn (fun u ↦ g (zZero n u)) (f '' uIcc (1 : ℝ) (n / 2)) := by
    refine (hg.comp_continuousOn (continuousOn_zZero (by linarith))).mono ?_
    rintro u ⟨z, hz, rfl⟩; rw [uIcc_of_le (by linarith)] at hz
    have : 2 ≤ n / z := (le_div_iff₀ (by linarith [hz.1])).mpr (by linarith [hz.2])
    exact ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [div_le_self (by linarith : 0 ≤ n) hz.1])⟩
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hf'_cont hh_cont
  rw [show f 1 = 1 by dsimp [f]; field_simp [hn2],
    show f (n / 2) = 0 by dsimp [f]; field_simp [hn0, hn2]; ring,
    intervalIntegral.integral_symm 0 1] at hcomp
  have hcongr : (∫ z in (1 : ℝ)..(n / 2), ((fun u ↦ g (zZero n u)) ∘ f) z * f' z) =
      -(∫ z in (1 : ℝ)..(n / 2), g z * ((n / (n - 2)) / z ^ 2)) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by rw [uIcc_of_le (by linarith)] at hz; linarith [hz.1]
    dsimp [f']; rw [show zZero n (f z) = z by
      dsimp [f]; rw [zZero_eq]; field_simp [hz0, hn2, hn0]; ring]; ring
  linarith

private theorem sineKernel_three_sub (ε : ℝ) (p : ℕ) (z : ℝ) :
    sineKernel ε p (3 - z) = sineKernel ε p z := by
  rw [sineKernel_eq, sineKernel_eq, show Real.pi * (3 - z) = (Real.pi - Real.pi * z) +
    Real.pi + Real.pi by ring, Real.sin_add_pi, Real.sin_add_pi, neg_neg, Real.sin_pi_sub]

private theorem sineKernel_strictMonoOn_one_three_half {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    StrictMonoOn (sineKernel ε p) (Icc (1 : ℝ) (3 / 2)) := by
  intro a ha b hb hab; have hpi := Real.pi_pos
  have hsq : (Real.sin (Real.pi * a)) ^ 2 < (Real.sin (Real.pi * b)) ^ 2 := by
    rw [show Real.pi * a = Real.pi * (a - 1) + Real.pi by ring, Real.sin_add_pi, neg_sq,
      show Real.pi * b = Real.pi * (b - 1) + Real.pi by ring, Real.sin_add_pi, neg_sq]
    exact pow_lt_pow_left₀ (Real.strictMonoOn_sin ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
        ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩ (by nlinarith))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ha.1]) (by nlinarith [ha.2]))
      (by norm_num)
  have hfrac : (Real.sin (Real.pi * a)) ^ 2 / ((Real.sin (Real.pi * a)) ^ 2 + ε) <
      (Real.sin (Real.pi * b)) ^ 2 / ((Real.sin (Real.pi * b)) ^ 2 + ε) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [sineKernel_eq, sineKernel_eq]
  exact pow_lt_pow_left₀ hfrac (by positivity) (Nat.ne_zero_of_lt hp)

private theorem ii_inv_sq {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (c : ℝ) : IntervalIntegrable (fun z : ℝ ↦ g z * (c / z ^ 2)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
  exact hg.continuousOn.mul (continuousOn_const.div (continuous_id.pow 2).continuousOn
    fun z hz ↦ pow_ne_zero 2 (by linarith [hz.1]))

private theorem integral_diff_symm_eq {g : ℝ → ℝ} (hg : Continuous g)
    (hsymm : ∀ z : ℝ, g (3 - z) = g z) :
    (∫ u in (0 : ℝ)..1, g (zZero 4 u)) - (∫ u in (0 : ℝ)..1, g (zZero 3 u)) =
      ∫ z in (1 : ℝ)..(3 / 2), g z * (2 / (3 - z) ^ 2 - 1 / z ^ 2) := by
  rw [integral_zZero_change_var (by norm_num : (2 : ℝ) < 4) hg,
    integral_zZero_change_var (by norm_num : (2 : ℝ) < 3) hg]
  simp_rw [show (4 : ℝ) / (4 - 2) = 2 by norm_num, show (3 : ℝ) / (3 - 2) = 3 by norm_num,
    show (4 : ℝ) / 2 = 2 by norm_num]
  have hint1 := ii_inv_sq hg (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3 / 2) 2
  have hint2 := ii_inv_sq hg (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2) 2
  have hint3 : IntervalIntegrable (fun z : ℝ ↦ g z * (2 / (3 - z) ^ 2)) volume 1 (3 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by norm_num)]
    exact hg.continuousOn.mul (continuousOn_const.div ((continuous_const.sub
      continuous_id).pow 2).continuousOn fun z hz ↦ by
      dsimp; exact pow_ne_zero 2 (by linarith [hz.2]))
  have hint3' := ii_inv_sq hg (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3 / 2) 3
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hsub : (∫ z in (3 / 2 : ℝ)..2, g z * (2 / z ^ 2)) =
      ∫ z in (1 : ℝ)..(3 / 2), g z * (2 / (3 - z) ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun z : ℝ ↦ g z * (2 / z ^ 2)) (a := (1 : ℝ)) (b := 3 / 2) 3
    norm_num at hcomp
    exact hcomp.symm.trans (intervalIntegral.integral_congr fun z _ ↦ by rw [hsymm z])
  rw [hsub, ← intervalIntegral.integral_add (μ := volume) hint1 hint3,
    ← intervalIntegral.integral_sub (μ := volume) (hint1.add hint3) hint3']
  exact intervalIntegral.integral_congr fun z _ ↦ by ring

/-- Exact change-of-variables identity for `P₀(4) - P₀(3)` (`z_c = 3 * (√2 - 1)`). -/
theorem three_four_delta_zero_diff_eq {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    (∫ q, constDensity q * sineKernel ε p (zZero 4 q.2.1) ∂cubeMeasure) -
      (∫ q, constDensity q * sineKernel ε p (zZero 3 q.2.1) ∂cubeMeasure) =
        ∫ z in (1 : ℝ)..(3 / 2),
          (sineKernel ε p z - sineKernel ε p (3 * (Real.sqrt 2 - 1))) *
            (2 / (3 - z) ^ 2 - 1 / z ^ 2) := by
  have hK := (contDiff_sineKernel hε p).continuous
  let zc : ℝ := 3 * (Real.sqrt 2 - 1)
  let g : ℝ → ℝ := fun z ↦ sineKernel ε p z - sineKernel ε p zc
  have hcg : ∀ {n : ℝ}, 2 < n →
      (∫ q, constDensity q * sineKernel ε p (zZero n q.2.1) ∂cubeMeasure) - sineKernel ε p zc =
        ∫ u in (0 : ℝ)..1, g (zZero n u) := fun {n} hn ↦ by
    have hc0 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        constDensity q * sineKernel ε p (zZero n q.2.1)) unitCube :=
      isAdmissibleDensity_const.continuousOn.mul
        (hK.comp_continuousOn (continuousOn_zZero_cube (by linarith)))
    have hcu : ContinuousOn (fun u : ℝ ↦ sineKernel ε p (zZero n u)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; exact hK.comp_continuousOn (continuousOn_zZero (by linarith))
    rw [integral_cubeMeasure_eq_triple hc0]
    simp only [constDensity_apply, one_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    simpa [g] using (intervalIntegral.integral_sub (μ := volume)
      hcu.intervalIntegrable intervalIntegrable_const).symm
  have h4 := hcg (by norm_num : (2 : ℝ) < 4); have h3 := hcg (by norm_num : (2 : ℝ) < 3)
  have hid := integral_diff_symm_eq (g := g) (hK.sub continuous_const) fun z ↦ by
    simp [g, sineKernel_three_sub]
  linarith

/-- Strict positivity `P₀(3) < P₀(4)` for `constDensity` and `sineKernel` (`ε > 0`, `p ≥ 1`). -/
theorem three_four_delta_zero_diff_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    (∫ q, constDensity q * sineKernel ε p (zZero 3 q.2.1) ∂cubeMeasure) <
      (∫ q, constDensity q * sineKernel ε p (zZero 4 q.2.1) ∂cubeMeasure) := by
  rw [← sub_pos, three_four_delta_zero_diff_eq hε p]
  let zc : ℝ := 3 * (Real.sqrt 2 - 1)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2l : 4 / 3 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2u : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hzcm : zc ∈ Icc (1 : ℝ) (3 / 2) := ⟨by dsimp [zc]; linarith, by dsimp [zc]; linarith⟩
  have hmono := sineKernel_strictMonoOn_one_three_half hε hp
  have hcont : ContinuousOn (fun z : ℝ ↦
      (sineKernel ε p z - sineKernel ε p zc) * (2 / (3 - z) ^ 2 - 1 / z ^ 2)) (Icc 1 (3 / 2)) :=
    ((contDiff_sineKernel hε p).continuous.continuousOn.sub continuousOn_const).mul
      ((continuousOn_const.div ((continuous_const.sub continuous_id).pow 2).continuousOn fun z hz
        ↦ by dsimp; exact pow_ne_zero 2 (by linarith [hz.2])).sub (continuousOn_const.div
        (continuous_id.pow 2).continuousOn fun z hz ↦ pow_ne_zero 2 (by linarith [hz.1])))
  refine intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 3 / 2) hcont ?_
    ⟨3 / 2, ⟨by norm_num, le_rfl⟩, mul_pos (sub_pos.mpr
      (hmono hzcm ⟨by norm_num, le_rfl⟩ (by dsimp [zc]; linarith))) (by norm_num)⟩
  intro z hz; have hzm : z ∈ Icc (1 : ℝ) (3 / 2) := ⟨hz.1.le, hz.2⟩
  have hfac : 2 * z ^ 2 - (3 - z) ^ 2 =
      (1 + Real.sqrt 2) * (z - zc) * (3 + (Real.sqrt 2 - 1) * z) := by
    dsimp [zc]; ring_nf
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsq2]; ring
  have hw : 2 / (3 - z) ^ 2 - 1 / z ^ 2 = (2 * z ^ 2 - (3 - z) ^ 2) / ((3 - z) ^ 2 * z ^ 2) :=
    by field_simp [show 3 - z ≠ 0 by linarith [hz.2], show z ≠ 0 by linarith [hz.1]]
  have hden : 0 < (3 - z) ^ 2 * z ^ 2 :=
    mul_pos (sq_pos_of_pos (by linarith [hz.2])) (sq_pos_of_pos (by linarith [hz.1]))
  have hc1 : 0 < 1 + Real.sqrt 2 := by positivity
  have hc2 : 0 < 3 + (Real.sqrt 2 - 1) * z := by nlinarith [hz.1, Real.sqrt_nonneg 2]
  rw [hw]; rcases le_total z zc with hle | hlt
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono.monotoneOn hzm hzcm hle))
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hfac, hle]) hden.le)
  · exact mul_nonneg (sub_nonneg.mpr (hmono.monotoneOn hzcm hzm hlt))
      (div_nonneg (by nlinarith [hfac, hlt]) hden.le)

/-- Refutation of strict separation even for odd prime `3` vs composite `4`. -/
theorem lemma_strict_separation_false_three_four {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    (∫ q, constDensity q * sineKernel ε p (zZero 3 q.2.1) ∂cubeMeasure) <
      (∫ q, constDensity q * sineKernel ε p (zZero 4 q.2.1) ∂cubeMeasure) ∧
    ∃ δ > 0, smoothPrimeIndicator constDensity sineKernel δ ε p 3 <
      smoothPrimeIndicator constDensity sineKernel δ ε p 4 := by
  have hlt := three_four_delta_zero_diff_pos hε hp
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hlim := fun (x : ℝ) (hx : 0 < x) ↦ smoothPrimeIndicator_tendsto_delta_zero
    isAdmissibleDensity_const isAdmissibleKernel_sine hε hp hx
  obtain ⟨δ, hδ, hP⟩ := (hmem.and (((hlim 4 (by norm_num)).sub
    (hlim 3 (by norm_num))).eventually (Ioi_mem_nhds (sub_pos.mpr hlt)))).exists
  exact ⟨hlt, δ, hδ, sub_pos.mp hP⟩

end

end Papers.arxiv_2504_14414
