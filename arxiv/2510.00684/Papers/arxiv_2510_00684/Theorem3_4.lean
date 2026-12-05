module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, Rajib Mandal, "A unified
   framework for Bohr-type inequalities using multiple Schwarz functions", arXiv:2510.00684,
   https://arxiv.org/abs/2510.00684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00684.Defs

/-!
# Theorem 3.4 and Remark 3.5 of `arXiv:2510.00684`

This module formalizes Theorem 3.4 (`\label{T1}`, `Biswas.tex:412-470`) and Remark 3.5
(`Biswas.tex:471-473`) of Raju Biswas and Rajib Mandal, *A unified framework for Bohr-type
inequalities using multiple Schwarz functions* (`arXiv:2510.00684v1`).

## Main declarations

* `Papers.arxiv_2510_00684.thm3_4Radius`: the Bohr radius
  $r_{p,k} = \frac{1}{\sqrt[p]{2k + 3}} \in (0, 1)$, unique positive root of
  $(2k + 3) r^p - 1 = 0$ where $k = (K - 1)/(K + 1)$ (`Biswas.tex:414-415`).
* `Papers.arxiv_2510_00684.existsUnique_thm3_4Radius`: existence and uniqueness of the root
  $r_{p,k} \in (0, 1)$ of $(2k + 3) r^p - 1 = 0$.
* `Papers.arxiv_2510_00684.thm3_4AreaCoeff`: the planar area coefficient
  $\frac{(1 - r_{p,k}^{2m})^2}{8 r_{p,k}^{2m}}$ (`Biswas.tex:414`).
* `Papers.arxiv_2510_00684.theorem3_4_bohr_inequality`: Theorem 3.4 under the paper's proof
  normalization $\Vert h \Vert_\infty \le 1$ (`IsDiskSchur h`, `Biswas.tex:418, 449`).
* `Papers.arxiv_2510_00684.theorem3_4_bohr_inequality_unit_supNorm`: Theorem 3.4 for
  $\Vert h \Vert_\infty = 1$ with right-hand side $\Vert h \Vert_\infty$.
* `Papers.arxiv_2510_00684.theorem3_4_bohr_inequality_homogeneous`: Theorem 3.4 in
  scale-invariant homogeneous form for arbitrary $h \in H_\infty(\mathbb{D})$.
* `Papers.arxiv_2510_00684.theorem3_4_unscaled_counterexample`: genuine-carrier counterexample
  showing that the unscaled display in Theorem 3.4 (`Biswas.tex:413-414`) fails when
  $\Vert h \Vert_\infty > 1$ without the normalization $\Vert h \Vert_\infty \le 1$.
* `Papers.arxiv_2510_00684.theorem3_4_radius_sharp`: sharpness of the radius $r_{p,k}$ in
  Theorem 3.4 for all $K \ge 1$ (`Biswas.tex:416, 451-470`).
* `Papers.arxiv_2510_00684.theorem3_4_areaCoeff_sharp_of_K_eq_one` and
  `Papers.arxiv_2510_00684.theorem3_4_upper_bound_aux_sharp`: sharpness of the area coefficient
  $(1 - r_{p,k}^{2m})^2 / (8 r_{p,k}^{2m})$ at $K = 1$ and for the auxiliary upper bound $F_6(a)$
  (`Biswas.tex:440`).
* `Papers.arxiv_2510_00684.theorem3_4_areaCoeff_not_sharp_of_one_lt_K`: proof that for $K > 1$
  ($k > 0$), Parseval/Cauchy–Schwarz $L^2$ decay allows a strictly larger universal area
  coefficient $\mu > \mathrm{thm3\_4AreaCoeff}(p, m, K)$ over all $K$-quasiconformal harmonic
  mappings.
* `Papers.arxiv_2510_00684.remark3_5_areaCoeff_diag`: Remark 3.5 (`Biswas.tex:471-473`)
  simplifying the area coefficient when $m = p$ to
  $\frac{8 K^2 (3K + 1)^2}{(K + 1)^2 (5K + 1)^2}$.
-/

public section

namespace Papers.arxiv_2510_00684

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

/-! ### 1. Bohr radius $r_{p,k}$ and area coefficient for Theorem 3.4 -/

/-- The Bohr radius $r_{p,k} = (2k + 3)^{-1/p}$ of Theorem 3.4, where
$k = \mathrm{beltramiEccentricity}(K) = (K - 1)/(K + 1)$ (`Biswas.tex:414-415`). -/
noncomputable def thm3_4Radius (p : ℕ) (K : ℝ) : ℝ :=
  (2 * beltramiEccentricity K + 3)⁻¹ ^ ((p : ℝ)⁻¹)

/-- Untagged unfolding lemma for `thm3_4Radius`. -/
theorem thm3_4Radius_def (p : ℕ) (K : ℝ) :
    thm3_4Radius p K = (2 * beltramiEccentricity K + 3)⁻¹ ^ ((p : ℝ)⁻¹) := by rfl

/-- The planar area coefficient $\frac{(1 - r_{p,k}^{2m})^2}{8 r_{p,k}^{2m}}$ in Theorem 3.4
(`Biswas.tex:414`). -/
noncomputable def thm3_4AreaCoeff (p m : ℕ) (K : ℝ) : ℝ :=
  (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2 / (8 * (thm3_4Radius p K) ^ (2 * m))

/-- Untagged unfolding lemma for `thm3_4AreaCoeff`. -/
theorem thm3_4AreaCoeff_def (p m : ℕ) (K : ℝ) :
    thm3_4AreaCoeff p m K =
      (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2 / (8 * (thm3_4Radius p K) ^ (2 * m)) := by rfl

private lemma beltramiEccentricity_nonneg_of_one_le {K : ℝ} (hK : 1 ≤ K) :
    0 ≤ beltramiEccentricity K :=
  (isBeltramiCoeff_beltramiEccentricity hK).1

private lemma beltramiEccentricity_lt_one_of_one_le {K : ℝ} (hK : 1 ≤ K) :
    beltramiEccentricity K < 1 :=
  (isBeltramiCoeff_beltramiEccentricity hK).2

private lemma two_mul_beltramiEccentricity_add_three_gt_one {K : ℝ} (hK : 1 ≤ K) :
    1 < 2 * beltramiEccentricity K + 3 := by
  have hk := beltramiEccentricity_nonneg_of_one_le hK
  linarith

private lemma two_mul_beltramiEccentricity_add_three_pos {K : ℝ} (hK : 1 ≤ K) :
    0 < 2 * beltramiEccentricity K + 3 := by
  linarith [two_mul_beltramiEccentricity_add_three_gt_one hK]

/-- For $p \ge 1$ and $K \ge 1$, $(r_{p,k})^p = (2k + 3)^{-1}$. -/
theorem thm3_4Radius_pow {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    (thm3_4Radius p K) ^ p = (2 * beltramiEccentricity K + 3)⁻¹ := by
  rw [thm3_4Radius_def, ← Real.rpow_natCast]
  have hpos : 0 ≤ (2 * beltramiEccentricity K + 3)⁻¹ :=
    inv_nonneg.mpr (two_mul_beltramiEccentricity_add_three_pos hK).le
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hp)
  rw [← Real.rpow_mul hpos, inv_mul_cancel₀ hp0, Real.rpow_one]

/-- For $p \ge 1$ and $K \ge 1$, $(r_{p,k})^p = \frac{K + 1}{5K + 1}$. -/
theorem thm3_4Radius_pow_eq_div {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    (thm3_4Radius p K) ^ p = (K + 1) / (5 * K + 1) := by
  rw [thm3_4Radius_pow hp hK, beltramiEccentricity_def]
  have hK1 : K + 1 ≠ 0 := by linarith
  have hK5 : 5 * K + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The radius $r_{p,k}$ satisfies the root equation $(2k + 3) r_{p,k}^p - 1 = 0$
(`Biswas.tex:415`). -/
theorem thm3_4Radius_root_eq {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    (2 * beltramiEccentricity K + 3) * (thm3_4Radius p K) ^ p - 1 = 0 := by
  rw [thm3_4Radius_pow hp hK,
    mul_inv_cancel₀ (two_mul_beltramiEccentricity_add_three_pos hK).ne', sub_self]

/-- For $p \ge 1$ and $K \ge 1$, $r_{p,k} \in (0, 1)$. -/
theorem thm3_4Radius_mem_Ioo {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    thm3_4Radius p K ∈ Ioo (0 : ℝ) 1 := by
  rw [thm3_4Radius_def]
  have hgt1 := two_mul_beltramiEccentricity_add_three_gt_one hK
  have hinv_pos : 0 < (2 * beltramiEccentricity K + 3)⁻¹ :=
    inv_pos.mpr (by linarith)
  have hinv_lt1 : (2 * beltramiEccentricity K + 3)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hgt1
  have hpinv_pos : 0 < (p : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)))
  exact ⟨Real.rpow_pos_of_pos hinv_pos _, Real.rpow_lt_one hinv_pos.le hinv_lt1 hpinv_pos⟩

/-- Existence and uniqueness of the root $r_{p,k} \in (0, 1)$ of $(2k + 3) r^p - 1 = 0$
(`Biswas.tex:414-415`). -/
theorem existsUnique_thm3_4Radius {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ (2 * beltramiEccentricity K + 3) * r ^ p - 1 = 0 := by
  refine ⟨thm3_4Radius p K, ⟨thm3_4Radius_mem_Ioo hp hK, thm3_4Radius_root_eq hp hK⟩, ?_⟩
  rintro r ⟨hr, hreq⟩
  have hrp : r ^ p = (thm3_4Radius p K) ^ p := by
    rw [thm3_4Radius_pow hp hK]
    exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hreq)
  exact (pow_left_inj₀ hr.1.le (thm3_4Radius_mem_Ioo hp hK).1.le
    (Nat.one_le_iff_ne_zero.mp hp)).mp hrp

/-- Positivity of `thm3_4AreaCoeff p m K` for $p, m \ge 1$ and $K \ge 1$. -/
theorem thm3_4AreaCoeff_pos {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) {K : ℝ} (hK : 1 ≤ K) :
    0 < thm3_4AreaCoeff p m K := by
  rw [thm3_4AreaCoeff_def]
  have hr := thm3_4Radius_mem_Ioo hp hK
  have h2m : 2 * m ≠ 0 := by omega
  have hr2m_pos : 0 < (thm3_4Radius p K) ^ (2 * m) := pow_pos hr.1 _
  have hr2m_lt : (thm3_4Radius p K) ^ (2 * m) < 1 := pow_lt_one₀ hr.1.le hr.2 h2m
  have hsub : 0 < 1 - (thm3_4Radius p K) ^ (2 * m) := sub_pos.mpr hr2m_lt
  positivity

/-! ### 2. Proof of Theorem 3.4 and Homogeneity Variants -/

private lemma div_one_sub_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    x / (1 - x) ≤ y / (1 - y) := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith

private lemma div_one_sub_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    x / (1 - x) ^ 2 ≤ y / (1 - y) ^ 2 := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hx1) (sq_pos_of_pos hy1)]
  have hdiff : y * (1 - x) ^ 2 - x * (1 - y) ^ 2 = (y - x) * (1 - x * y) := by ring
  have hxy_prod : x * y < 1 := by nlinarith
  nlinarith

private lemma norm_deriv_le_of_isKQuasiconformalHarmonicOn_ball {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    1 ≤ K ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖ := by
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hh
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hg
  have hiff := (isKQuasiconformalHarmonicOn_add_conj_iff hha hga).mp hqc
  exact ⟨hiff.1, hiff.2.2⟩

private lemma lin_coeff_at_thm3_4Radius {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    (1 + beltramiEccentricity K) *
      ((thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p)) = 1 / 2 := by
  rw [thm3_4Radius_pow hp hK]
  set k := beltramiEccentricity K
  have hk0 : 0 ≤ k := beltramiEccentricity_nonneg_of_one_le hK
  have hu : 2 * k + 3 ≠ 0 := by linarith
  have h1 : 1 - (2 * k + 3)⁻¹ = 2 * (1 + k) / (2 * k + 3) := by
    rw [sub_eq_iff_eq_add]
    field_simp
    ring
  rw [h1]
  have hk1 : 1 + k ≠ 0 := by linarith
  field_simp

private lemma quad_coeff_at_thm3_4Radius {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {K : ℝ} (hK : 1 ≤ K) :
    thm3_4AreaCoeff p m K *
      ((thm3_4Radius p K) ^ (2 * m) / (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2) = 1 / 8 := by
  rw [thm3_4AreaCoeff_def]
  have hr_mem := thm3_4Radius_mem_Ioo hp hK
  have hr2m_pos : (thm3_4Radius p K) ^ (2 * m) ≠ 0 := (pow_pos hr_mem.1 _).ne'
  have hr2m_lt : (thm3_4Radius p K) ^ (2 * m) < 1 :=
    pow_lt_one₀ hr_mem.1.le hr_mem.2 (by omega)
  have hsub : 1 - (thm3_4Radius p K) ^ (2 * m) ≠ 0 := by linarith
  field_simp

/-- Core inequality for Theorem 3.4 with a general area weight $\mu \le \mathrm{thm3\_4AreaCoeff}$
under the normalization $h \in \mathcal{B}$ ($\Vert h \Vert_\infty \le 1$, `Biswas.tex:418-450`). -/
theorem theorem3_4_bohr_inequality_of_le {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) {K μ : ℝ}
    {h g ωp ωm : ℂ → ℂ} (hh : IsDiskSchur h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hωp : IsHigherOrderSchwarz p ωp) (hωm : IsHigherOrderSchwarz m ωm)
    (hμ : μ ≤ thm3_4AreaCoeff p m K) {z : ℂ} (hz : ‖z‖ ≤ thm3_4Radius p K) :
    schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωp 1 z +
      (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
        schwarzQuadraticTailSum h ωp z +
      μ * schwarzAreaSeriesSum h ωm z ≤ 1 := by
  obtain ⟨hK, hdom⟩ := norm_deriv_le_of_isKQuasiconformalHarmonicOn_ball hh.differentiableOn hg hqc
  have hr_mem := thm3_4Radius_mem_Ioo hp hK
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact hz.trans_lt hr_mem.2
  have hωp_le : ‖ωp z‖ ≤ (thm3_4Radius p K) ^ p :=
    (hωp.norm_le_pow hz_ball).trans (pow_le_pow_left₀ (norm_nonneg z) hz p)
  have hωm_le : ‖ωm z‖ ≤ (thm3_4Radius p K) ^ m :=
    (hωm.norm_le_pow hz_ball).trans (pow_le_pow_left₀ (norm_nonneg z) hz m)
  have hrp_lt : (thm3_4Radius p K) ^ p < 1 :=
    pow_lt_one₀ hr_mem.1.le hr_mem.2 (Nat.one_le_iff_ne_zero.mp hp)
  have hrm_lt : (thm3_4Radius p K) ^ m < 1 :=
    pow_lt_one₀ hr_mem.1.le hr_mem.2 (Nat.one_le_iff_ne_zero.mp hm)
  have hωp_lt : ‖ωp z‖ < 1 := hωp_le.trans_lt hrp_lt
  have hωm_lt : ‖ωm z‖ < 1 := hωm_le.trans_lt hrm_lt
  have ha0 : ‖h 0‖ ≤ 1 := hh.norm_le_one (mem_ball_self zero_lt_one)
  have ha_sq : 0 ≤ 1 - ‖h 0‖ ^ 2 := by nlinarith [norm_nonneg (h 0)]
  -- Step 1: Bound the refined Bohr combination for h at ρ = ‖ωp z‖ using Lemma 2.5 (N = 1).
  have h_refined :
      schwarzMajorantSum h ωp z +
        (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
          schwarzQuadraticTailSum h ωp z ≤
        ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * ((thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p)) := by
    rw [schwarzMajorantSum_eq_norm_zero_add_tail hh.differentiableOn hωp_lt,
      schwarzTailMajorantSum_def, schwarzQuadraticTailSum_def, taylorCoeffZero_zero]
    have h25 := lemma2_5_refined_bohr_tail_one hh (norm_nonneg (ωp z)) hωp_lt
    have hmono := div_one_sub_mono hωp_le hrp_lt
    have hmul := mul_le_mul_of_nonneg_left hmono ha_sq
    linarith [show (1 - ‖h 0‖ ^ 2) * ‖ωp z‖ / (1 - ‖ωp z‖) =
      (1 - ‖h 0‖ ^ 2) * (‖ωp z‖ / (1 - ‖ωp z‖)) by ring]
  -- Step 2: Bound the tail series for g at ρ = ‖ωp z‖ using Lemma 2.3.
  have hg_tail :
      schwarzTailMajorantSum g ωp 1 z ≤
        beltramiEccentricity K * (1 - ‖h 0‖ ^ 2) *
          ((thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p)) := by
    rw [schwarzTailMajorantSum_def]
    have hk0 := beltramiEccentricity_nonneg_of_one_le hK
    have h23 := lemma2_3_l1_coeff_bound hh hg hk0 hdom (norm_nonneg (ωp z)) hωp_lt
    have hmono := div_one_sub_mono hωp_le hrp_lt
    exact h23.trans (mul_le_mul_of_nonneg_left hmono (mul_nonneg hk0 ha_sq))
  -- Step 3: Bound the area series for h at ρ = ‖ωm z‖.
  have h_area :
      μ * schwarzAreaSeriesSum h ωm z ≤
        thm3_4AreaCoeff p m K *
          ((1 - ‖h 0‖ ^ 2) ^ 2 *
            ((thm3_4Radius p K) ^ (2 * m) / (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2)) := by
    have harea_nonneg := schwarzAreaSeriesSum_nonneg h ωm z
    have hcoeff_pos := thm3_4AreaCoeff_pos hp hm hK
    have h1 : μ * schwarzAreaSeriesSum h ωm z ≤
        thm3_4AreaCoeff p m K * schwarzAreaSeriesSum h ωm z :=
      mul_le_mul_of_nonneg_right hμ harea_nonneg
    have hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
      fun w hw ↦ mem_closedBall_zero_iff.mpr (hh.norm_le_one hw)
    have h2 := subdiskAreaIntegral_div_pi_le hh.differentiableOn hmaps (norm_nonneg (ωm z)) hωm_lt
    have hωm_sq_le : ‖ωm z‖ ^ 2 ≤ (thm3_4Radius p K) ^ (2 * m) := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (norm_nonneg (ωm z)) hωm_le 2
    have hr2m_lt : (thm3_4Radius p K) ^ (2 * m) < 1 := by
      rw [pow_mul']
      exact pow_lt_one₀ (pow_nonneg hr_mem.1.le m) hrm_lt (by decide)
    have hmono := div_one_sub_sq_mono (sq_nonneg ‖ωm z‖) hωm_sq_le hr2m_lt
    have h3 : schwarzAreaSeriesSum h ωm z ≤
        (1 - ‖h 0‖ ^ 2) ^ 2 *
          ((thm3_4Radius p K) ^ (2 * m) / (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2) := by
      rw [schwarzAreaSeriesSum_eq_subdiskAreaIntegral_div_pi hh.differentiableOn hωm_lt]
      have h2' : subdiskAreaIntegral h ‖ωm z‖ / Real.pi ≤
          (1 - ‖h 0‖ ^ 2) ^ 2 * (‖ωm z‖ ^ 2 / (1 - ‖ωm z‖ ^ 2) ^ 2) := by
        linarith [show (1 - ‖h 0‖ ^ 2) ^ 2 * ‖ωm z‖ ^ 2 / (1 - ‖ωm z‖ ^ 2) ^ 2 =
          (1 - ‖h 0‖ ^ 2) ^ 2 * (‖ωm z‖ ^ 2 / (1 - ‖ωm z‖ ^ 2) ^ 2) by ring]
      exact h2'.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hcoeff_pos.le)
  -- Step 4: Evaluate the coefficients at r = thm3_4Radius p K and conclude ≤ 1.
  have h_lin_coeff := lin_coeff_at_thm3_4Radius hp hK
  have h_quad_coeff := quad_coeff_at_thm3_4Radius hp hm hK
  have h_poly :
      ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * (1 / 2) + (1 - ‖h 0‖ ^ 2) ^ 2 * (1 / 8) ≤ 1 := by
    have hid :
        1 - (‖h 0‖ + (1 - ‖h 0‖ ^ 2) * (1 / 2) + (1 - ‖h 0‖ ^ 2) ^ 2 * (1 / 8)) =
          (1 - ‖h 0‖) ^ 3 * (3 + ‖h 0‖) / 8 := by ring
    have hnonneg : 0 ≤ (1 - ‖h 0‖) ^ 3 * (3 + ‖h 0‖) / 8 := by
      have : 0 ≤ 1 - ‖h 0‖ := sub_nonneg.mpr ha0
      have : 0 ≤ 3 + ‖h 0‖ := by linarith [norm_nonneg (h 0)]
      positivity
    linarith
  calc
    schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωp 1 z +
        (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
          schwarzQuadraticTailSum h ωp z +
        μ * schwarzAreaSeriesSum h ωm z
      = (schwarzMajorantSum h ωp z +
          (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
            schwarzQuadraticTailSum h ωp z) +
        schwarzTailMajorantSum g ωp 1 z +
        μ * schwarzAreaSeriesSum h ωm z := by ring
    _ ≤ (‖h 0‖ + (1 - ‖h 0‖ ^ 2) * ((thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p))) +
        beltramiEccentricity K * (1 - ‖h 0‖ ^ 2) *
          ((thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p)) +
        thm3_4AreaCoeff p m K *
          ((1 - ‖h 0‖ ^ 2) ^ 2 *
            ((thm3_4Radius p K) ^ (2 * m) / (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2)) := by
      linarith [h_refined, hg_tail, h_area]
    _ = ‖h 0‖ +
        (1 - ‖h 0‖ ^ 2) *
          ((1 + beltramiEccentricity K) *
            ((thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p))) +
        (1 - ‖h 0‖ ^ 2) ^ 2 *
          (thm3_4AreaCoeff p m K *
            ((thm3_4Radius p K) ^ (2 * m) / (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2)) := by ring
    _ = ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * (1 / 2) + (1 - ‖h 0‖ ^ 2) ^ 2 * (1 / 8) := by
      rw [h_lin_coeff, h_quad_coeff]
    _ ≤ 1 := h_poly

/-- **Theorem 3.4** (`\label{T1}`, `Biswas.tex:412-450`): for any sense-preserving
$K$-quasiconformal harmonic mapping $f = h + \overline{g}$ in $\mathbb{D}$ with
$h \in \mathcal{B}$ ($\Vert h \Vert_\infty \le 1$, per the proof normalization on
`Biswas.tex:418, 449`), $\omega_p \in \mathcal{B}_p$, $\omega_m \in \mathcal{B}_m$ ($p, m \ge 1$),
and $|z| \le r_{p,k}$,
$$\sum_{n=0}^\infty |a_n| |\omega_p(z)|^n + \sum_{n=1}^\infty |b_n| |\omega_p(z)|^n +
\left(\frac{1}{1 + |a_0|} + \frac{|\omega_p(z)|}{1 - |\omega_p(z)|}\right)
\sum_{n=1}^\infty |a_n|^2 |\omega_p(z)|^{2n} +
\frac{(1 - r_{p,k}^{2m})^2}{8 r_{p,k}^{2m}}
\sum_{n=1}^\infty n |a_n|^2 |\omega_m(z)|^{2n} \le 1.$$ -/
theorem theorem3_4_bohr_inequality {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) {K : ℝ}
    {h g ωp ωm : ℂ → ℂ} (hh : IsDiskSchur h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hωp : IsHigherOrderSchwarz p ωp) (hωm : IsHigherOrderSchwarz m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ thm3_4Radius p K) :
    schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωp 1 z +
      (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
        schwarzQuadraticTailSum h ωp z +
      thm3_4AreaCoeff p m K * schwarzAreaSeriesSum h ωm z ≤ 1 :=
  theorem3_4_bohr_inequality_of_le hp hm hh hg hqc hωp hωm le_rfl hz

/-- **Theorem 3.4 for unit supremum norm ($\Vert h \Vert_\infty = 1$)** (`Biswas.tex:412-415`):
when $h \in H_\infty(\mathbb{D})$ has $\Vert h \Vert_\infty = 1$, the left-hand side of
Theorem 3.4 is bounded by $\Vert h \Vert_\infty$. -/
theorem theorem3_4_bohr_inequality_unit_supNorm {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) {K : ℝ}
    {h g ωp ωm : ℂ → ℂ} (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hnorm : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hωp : IsHigherOrderSchwarz p ωp) (hωm : IsHigherOrderSchwarz m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ thm3_4Radius p K) :
    schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωp 1 z +
      (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
        schwarzQuadraticTailSum h ωp z +
      thm3_4AreaCoeff p m K * schwarzAreaSeriesSum h ωm z ≤
        BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  have hschur : IsDiskSchur h :=
    isDiskSchur_iff_isBoundedHolomorphicOn_and_supNorm_le_one.mpr ⟨hh, hnorm.le⟩
  rw [hnorm]
  exact theorem3_4_bohr_inequality hp hm hschur hg hqc hωp hωm hz

private lemma taylorCoeffZero_const_mul (c : ℂ) {f : ℂ → ℂ} {n : ℕ}
    (hf : ContDiffAt ℂ n f 0) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul c hf, mul_div_assoc]

private lemma taylorCoeffZero_div_const {f : ℂ → ℂ} (c : ℂ) {n : ℕ}
    (hf : ContDiffAt ℂ n f 0) :
    taylorCoeffZero (fun z ↦ f z / c) n = taylorCoeffZero f n / c := by
  simp_rw [div_eq_inv_mul]
  exact taylorCoeffZero_const_mul c⁻¹ hf

/-- **Homogeneous scale-invariant form of Theorem 3.4** for general bounded analytic
$h \in H_\infty(\mathbb{D})$ (`Biswas.tex:412-450`): rescaling $h$ and $g$ by
$M = \Vert h \Vert_\infty > 0$ yields the homogeneous Bohr-type inequality with right-hand side
$\Vert h \Vert_\infty$. -/
theorem theorem3_4_bohr_inequality_homogeneous {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) {K : ℝ}
    {h g ωp ωm : ℂ → ℂ} (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hωp : IsHigherOrderSchwarz p ωp) (hωm : IsHigherOrderSchwarz m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ thm3_4Radius p K) :
    schwarzMajorantSum (fun w ↦ h w / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h : ℂ))
        ωp z +
      schwarzTailMajorantSum
        (fun w ↦ g w / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h : ℂ)) ωp 1 z +
      (1 / (1 + ‖taylorCoeffZero
          (fun w ↦ h w / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h : ℂ)) 0‖) +
        ‖ωp z‖ / (1 - ‖ωp z‖)) *
        schwarzQuadraticTailSum
          (fun w ↦ h w / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h : ℂ)) ωp z +
      thm3_4AreaCoeff p m K *
        schwarzAreaSeriesSum
          (fun w ↦ h w / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h : ℂ)) ωm z ≤ 1 := by
  set M := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hh.differentiableOn
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hg
  obtain ⟨hK, hlt, hle⟩ := (isKQuasiconformalHarmonicOn_add_conj_iff hha hga).mp hqc
  have hM : 0 < M := by
    rcases (BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) h).eq_or_lt with hzero | hpos
    · exfalso
      have h0 : 0 < ‖deriv h 0‖ :=
        lt_of_le_of_lt (norm_nonneg _) (hlt 0 (mem_ball_self zero_lt_one))
      have heq : EqOn h 0 (ball (0 : ℂ) 1) := fun w hw ↦ by
        have hbw := BoundedHolomorphicAlg.norm_apply_le_supNorm hh hw
        rw [← hzero] at hbw
        exact norm_le_zero_iff.mp hbw
      have hderiv0 : deriv h 0 = 0 := by
        have hev : h =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball 0 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), heq⟩
        rw [hev.deriv_eq]
        exact deriv_const 0 (0 : ℂ)
      rw [hderiv0, norm_zero] at h0
      exact lt_irrefl 0 h0
    · exact hpos
  have hschur : IsDiskSchur (fun w ↦ h w / (M : ℂ)) := by
    rw [isDiskSchur_iff]
    refine ⟨hh.differentiableOn_div_supNorm, fun w hw ↦ ?_⟩
    exact mem_closedBall_zero_iff.mp (hh.mapsTo_closedBall_div_supNorm hw)
  have hgM : DifferentiableOn ℂ (fun w ↦ g w / (M : ℂ)) (ball (0 : ℂ) 1) :=
    hg.div_const (M : ℂ)
  have hhaM : AnalyticOnNhd ℂ (fun w ↦ h w / (M : ℂ)) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hschur.differentiableOn
  have hgaM : AnalyticOnNhd ℂ (fun w ↦ g w / (M : ℂ)) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hgM
  have hqcM : IsKQuasiconformalHarmonicOn K
      (fun w ↦ h w / (M : ℂ) + conj (g w / (M : ℂ))) (ball (0 : ℂ) 1) := by
    rw [isKQuasiconformalHarmonicOn_add_conj_iff hhaM hgaM]
    refine ⟨hK, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [deriv_div_const, deriv_div_const, norm_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hM.le]
      exact div_lt_div_of_pos_right (hlt w hw) hM
    · rw [deriv_div_const, deriv_div_const, norm_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hM.le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hle w hw) hM.le
  exact theorem3_4_bohr_inequality hp hm hschur hgM hqcM hωp hωm hz

/-- **Counterexample to the unscaled display in Theorem 3.4** (`Biswas.tex:413-414`): without the
proof's normalization $\Vert h \Vert_\infty \le 1$ (`Biswas.tex:418`), the unscaled display with
quadratic terms on the left and linear $\Vert h \Vert_\infty$ on the right fails when
$\Vert h \Vert_\infty > 1$ (illustrated here by $h(z) = 6z$, $g(z) = 0$, $K = 1$, $p = m = 1$,
$\omega_1(z) = z$, $z = r_{1,0} = 1/3$). -/
theorem theorem3_4_unscaled_counterexample :
    ∃ (h g ωp ωm : ℂ → ℂ) (z : ℂ),
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn 1 (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz 1 ωp ∧ IsHigherOrderSchwarz 1 ωm ∧
      ‖z‖ ≤ thm3_4Radius 1 1 ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h <
        schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωp 1 z +
          (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
            schwarzQuadraticTailSum h ωp z +
          thm3_4AreaCoeff 1 1 1 * schwarzAreaSeriesSum h ωm z := by
  let h : ℂ → ℂ := fun w ↦ (6 : ℂ) * w
  let g : ℂ → ℂ := fun _ ↦ 0
  let ω : ℂ → ℂ := fun w ↦ w ^ 1
  let z : ℂ := ((1 / 3 : ℝ) : ℂ)
  refine ⟨h, g, ω, ω, z, ?_, differentiableOn_const 0, rfl, ?_, isHigherOrderSchwarz_pow 1,
    isHigherOrderSchwarz_pow 1, ?_, ?_⟩
  · exact (isBoundedHolomorphicOn_const (ball 0 1) 6).mul isBoundedHolomorphicOn_id_ball
  · have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
      analyticOnNhd_const.mul analyticOnNhd_id
    have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const
    refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hha hga le_rfl (fun w _ ↦ ?_)
      (fun w _ ↦ ?_)
    · have hd : deriv h w = 6 := by
        simp [h]
      rw [hd]
      norm_num
    · have hdg : deriv g w = 0 := deriv_const w (0 : ℂ)
      rw [hdg, norm_zero, beltramiEccentricity_one, zero_mul]
  · have hr11 : thm3_4Radius 1 1 = 1 / 3 := by
      have hpow := thm3_4Radius_pow (le_refl 1) (le_refl 1)
      rw [pow_one, beltramiEccentricity_one] at hpow
      linarith
    rw [hr11, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · have hsup : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h ≤ 6 := by
      refine BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le (by positivity) (fun w hw ↦ ?_)
      rw [norm_mul, Complex.norm_ofNat]
      have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
      linarith
    have hc1 : taylorCoeffZero h 1 = 6 := by
      have := taylorCoeffZero_const_mul 6 (f := fun w : ℂ ↦ w ^ 1) (n := 1)
        (contDiffAt_id.pow 1)
      simp only [pow_one] at this
      have hp1 := taylorCoeffZero_pow 1 1
      simp only [pow_one, ↓reduceIte] at hp1
      rw [this, hp1, mul_one]
    have hωz : ‖ω z‖ = 1 / 3 := by
      simp [ω, z]
    have hmaj : 2 ≤ schwarzMajorantSum h ω z := by
      rw [schwarzMajorantSum_def]
      have hhh : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
        (differentiableOn_const 6).mul differentiableOn_id
      have hs := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hhh (norm_nonneg (ω z))
        (by rw [hωz]; norm_num)
      have hle := hs.le_tsum 1 (fun k _ ↦ by positivity)
      have hle' : (2 : ℝ) ≤ ‖taylorCoeffZero h 1‖ * ‖ω z‖ ^ 1 := by
        rw [hc1, hωz]
        norm_num
      exact hle'.trans hle
    have hquad : 4 ≤ schwarzQuadraticTailSum h ω z := by
      rw [schwarzQuadraticTailSum_def]
      have hhh : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
        (differentiableOn_const 6).mul differentiableOn_id
      have hs := (summable_norm_taylorCoeffZero_sq_mul_pow hhh (norm_nonneg (ω z))
        (by rw [hωz]; norm_num)).comp_injective (add_left_injective 1)
      have hle := hs.le_tsum 0 (fun k _ ↦
        mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))
      have hle' : (4 : ℝ) ≤ ‖taylorCoeffZero h (0 + 1)‖ ^ 2 * ‖ω z‖ ^ (2 * (0 + 1)) := by
        rw [zero_add, hc1, hωz]
        norm_num
      exact hle'.trans hle
    have hc0 : taylorCoeffZero h 0 = 0 := by
      rw [taylorCoeffZero_zero]
      simp [h]
    have hfac : 1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ω z‖ / (1 - ‖ω z‖) = 3 / 2 := by
      rw [hc0, norm_zero, hωz]
      norm_num
    have htail_nonneg := schwarzTailMajorantSum_nonneg g ω 1 z
    have harea_nonneg : 0 ≤ thm3_4AreaCoeff 1 1 1 * schwarzAreaSeriesSum h ω z :=
      mul_nonneg (thm3_4AreaCoeff_pos le_rfl le_rfl le_rfl).le (schwarzAreaSeriesSum_nonneg h ω z)
    rw [hfac]
    linarith

/-! ### 3. Sharpness of Radius and Area Coefficient Analysis -/

private lemma isDiskSchur_blaschkeInvol {a : ℝ} (ha : |a| < 1) :
    IsDiskSchur (blaschkeInvol a) := by
  rw [isDiskSchur_iff]
  exact ⟨differentiableOn_blaschkeInvol ha,
    fun z hz ↦ (mem_ball_zero_iff.mp (mapsTo_ball_blaschkeInvol ha hz)).le⟩

private lemma deriv_blaschkeInvol_ne_zero {a : ℝ} (ha : |a| < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (blaschkeInvol a) z ≠ 0 := by
  have hnorm := norm_deriv_blaschkeInvol_eq_schwarzPick ha hz
  have hlt1 : ‖blaschkeInvol a z‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_ball_blaschkeInvol ha hz)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < ‖deriv (blaschkeInvol a) z‖ := by
    rw [hnorm]
    have : 0 < 1 - ‖blaschkeInvol a z‖ ^ 2 := by nlinarith [norm_nonneg (blaschkeInvol a z)]
    have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  exact norm_pos_iff.mp hpos

private lemma isKQuasiconformalHarmonicOn_blaschkeInvol_pair {K a : ℝ} (hK : 1 ≤ K)
    (ha : |a| < 1) :
    IsKQuasiconformalHarmonicOn K
      (fun z ↦ blaschkeInvol a z +
        conj ((beltramiEccentricity K : ℂ) * (blaschkeInvol a z - (a : ℂ))))
      (ball (0 : ℂ) 1) := by
  have hha : AnalyticOnNhd ℂ (blaschkeInvol a) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr (differentiableOn_blaschkeInvol ha)
  have hga : AnalyticOnNhd ℂ
      (fun z ↦ (beltramiEccentricity K : ℂ) * (blaschkeInvol a z - (a : ℂ))) (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hha.sub analyticOnNhd_const)
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hha hga hK
    (fun z hz ↦ deriv_blaschkeInvol_ne_zero ha hz) (fun z hz ↦ ?_)
  have hdiff : DifferentiableAt ℂ (blaschkeInvol a) z :=
    (hha z hz).differentiableAt
  have hdg : deriv (fun w ↦ (beltramiEccentricity K : ℂ) * (blaschkeInvol a w - (a : ℂ))) z =
      (beltramiEccentricity K : ℂ) * deriv (blaschkeInvol a) z := by
    simpa using ((hdiff.hasDerivAt.sub_const (a : ℂ)).const_mul (beltramiEccentricity K : ℂ)).deriv
  rw [hdg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (beltramiEccentricity_nonneg_of_one_le hK)]

private lemma schwarzMajorant_add_quadratic_blaschkeInvol_pow_eq {a r : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) {p : ℕ} (hp : 1 ≤ p) :
    schwarzMajorantSum (blaschkeInvol a) (fun z : ℂ ↦ z ^ p) (r : ℂ) +
      (1 / (1 + ‖taylorCoeffZero (blaschkeInvol a) 0‖) +
        ‖((r : ℂ) ^ p)‖ / (1 - ‖((r : ℂ) ^ p)‖)) *
        schwarzQuadraticTailSum (blaschkeInvol a) (fun z : ℂ ↦ z ^ p) (r : ℂ) =
      a + (1 - a ^ 2) * r ^ p / (1 - r ^ p) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩
  have hnorm_rp : ‖((r : ℂ) ^ p)‖ = r ^ p := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hrp_lt : r ^ p < 1 := pow_lt_one₀ hr.1.le hr.2 (Nat.one_le_iff_ne_zero.mp hp)
  have hrp_nonneg : 0 ≤ r ^ p := pow_nonneg hr.1.le p
  rw [schwarzMajorantSum_eq_norm_zero_add_tail (differentiableOn_blaschkeInvol ha_abs)
    (by rw [hnorm_rp]; exact hrp_lt)]
  rw [schwarzTailMajorantSum_def, schwarzQuadraticTailSum_def, taylorCoeffZero_zero, hnorm_rp]
  have h0 : ‖blaschkeInvol a 0‖ = a := by
    rw [blaschkeInvol_zero_right, Complex.norm_real, Real.norm_of_nonneg ha.1]
  have href := refined_bohr_tail_one_blaschkeInvol_eq ha_abs hrp_nonneg hrp_lt
  rw [h0] at href ⊢
  linarith

private lemma schwarzAreaSeriesSum_blaschkeInvol_pow_eq {a r : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    schwarzAreaSeriesSum (blaschkeInvol a) (fun z : ℂ ↦ z ^ m) (r : ℂ) =
      (1 - a ^ 2) ^ 2 * r ^ (2 * m) / (1 - a ^ 2 * r ^ (2 * m)) ^ 2 := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩
  have hnorm_rm : ‖((r : ℂ) ^ m)‖ = r ^ m := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hrm_lt : r ^ m < 1 := pow_lt_one₀ hr.1.le hr.2 (Nat.one_le_iff_ne_zero.mp hm)
  have hrm_nonneg : 0 ≤ r ^ m := pow_nonneg hr.1.le m
  rw [schwarzAreaSeriesSum_eq_subdiskAreaIntegral_div_pi (differentiableOn_blaschkeInvol ha_abs)
    (by rw [hnorm_rm]; exact hrm_lt), hnorm_rm,
    subdiskAreaIntegral_blaschkeInvol_div_pi ha_abs hrm_nonneg hrm_lt, ← pow_mul']

private lemma schwarzTailMajorantSum_blaschkeInvol_eq {a ρ : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1)) =
      (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩
  have haρ0 : 0 ≤ a * ρ := mul_nonneg ha.1 hρ0
  have haρ1 : a * ρ < 1 := by nlinarith [ha.2]
  have hterm : (fun n : ℕ ↦ ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1)) =
      (fun n : ℕ ↦ ((1 - a ^ 2) * ρ) * (a * ρ) ^ n) := by
    ext n
    rw [taylorCoeffZero_blaschkeInvol a (Nat.succ_le_succ (Nat.zero_le n)), norm_neg, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.1]
    have h1a : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
      have : (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ha.1, ha.2])]
    rw [h1a, Nat.succ_sub_one]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one haρ0 haρ1, ← div_eq_mul_inv]

private lemma schwarzTailMajorantSum_scaled_blaschkeInvol_pow_eq {K a r : ℝ}
    (hK : 1 ≤ K) (ha : a ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) {p : ℕ} (hp : 1 ≤ p) :
    schwarzTailMajorantSum
      (fun z ↦ (beltramiEccentricity K : ℂ) * (blaschkeInvol a z - (a : ℂ)))
      (fun z : ℂ ↦ z ^ p) 1 (r : ℂ) =
      beltramiEccentricity K * (1 - a ^ 2) * r ^ p / (1 - a * r ^ p) := by
  rw [schwarzTailMajorantSum_def]
  have hnorm_rp : ‖((r : ℂ) ^ p)‖ = r ^ p := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hrp_lt : r ^ p < 1 := pow_lt_one₀ hr.1.le hr.2 (Nat.one_le_iff_ne_zero.mp hp)
  have hrp_nonneg : 0 ≤ r ^ p := pow_nonneg hr.1.le p
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩
  have hsub_cd : ∀ n : ℕ, ContDiffAt ℂ n (fun z ↦ blaschkeInvol a z - (a : ℂ)) 0 := fun n ↦
    (((analyticOnNhd_iff_differentiableOn isOpen_ball).mpr
      (differentiableOn_blaschkeInvol ha_abs) 0
      (mem_ball_self zero_lt_one)).sub analyticAt_const).contDiffAt.of_le le_top
  have hterm :
      (fun n : ℕ ↦ ‖taylorCoeffZero
        (fun z ↦ (beltramiEccentricity K : ℂ) * (blaschkeInvol a z - (a : ℂ))) (n + 1)‖ *
          ‖((r : ℂ) ^ p)‖ ^ (n + 1)) =
      (fun n : ℕ ↦ beltramiEccentricity K *
        (‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * (r ^ p) ^ (n + 1))) := by
    ext n
    rw [hnorm_rp, taylorCoeffZero_const_mul _ (hsub_cd (n + 1))]
    have hsub : taylorCoeffZero (fun z ↦ blaschkeInvol a z - (a : ℂ)) (n + 1) =
        taylorCoeffZero (blaschkeInvol a) (n + 1) -
          taylorCoeffZero (fun _ : ℂ ↦ (a : ℂ)) (n + 1) :=
      taylorCoeffZero_sub (differentiableOn_blaschkeInvol ha_abs) (differentiableOn_const _) (n + 1)
    have hconst : taylorCoeffZero (fun _ : ℂ ↦ (a : ℂ)) (n + 1) = 0 := by
      simp [taylorCoeffZero_def, iteratedDeriv_const]
    rw [hsub, hconst, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (beltramiEccentricity_nonneg_of_one_le hK), mul_assoc]
  rw [hterm, tsum_mul_left, schwarzTailMajorantSum_blaschkeInvol_eq ha hrp_nonneg hrp_lt]
  ring

/-- **Sharpness of the Bohr radius $r_{p,k}$ in Theorem 3.4** (`Biswas.tex:416, 451-470`): for
every $p, m \ge 1$, $K \ge 1$, and $r \in (r_{p,k}, 1)$, there exists a sense-preserving
$K$-quasiconformal harmonic mapping $f_3 = h_3 + \overline{g_3}$ on $\mathbb{D}$ with
$h_3 \in \mathcal{B}$, $\Vert h_3 \Vert_\infty = 1$, $g_3(0) = 0$, $\omega_p \in \mathcal{B}_p$,
and $\omega_m \in \mathcal{B}_m$ such that at $z = r$, the left-hand side of Theorem 3.4 strictly
exceeds $1 = \Vert h_3 \Vert_\infty$. -/
theorem theorem3_4_radius_sharp {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) {K r : ℝ}
    (hK : 1 ≤ K) (hr : r ∈ Ioo (thm3_4Radius p K) 1) :
    ∃ h g ωp ωm : ℂ → ℂ,
      IsDiskSchur h ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz m ωm ∧
      1 < schwarzMajorantSum h ωp (r : ℂ) + schwarzTailMajorantSum g ωp 1 (r : ℂ) +
        (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp (r : ℂ)‖ / (1 - ‖ωp (r : ℂ)‖)) *
          schwarzQuadraticTailSum h ωp (r : ℂ) +
        thm3_4AreaCoeff p m K * schwarzAreaSeriesSum h ωm (r : ℂ) := by
  have hr0_mem := thm3_4Radius_mem_Ioo hp hK
  have hr_Ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0_mem.1.trans hr.1, hr.2⟩
  have hrp_gt : (thm3_4Radius p K) ^ p < r ^ p :=
    pow_lt_pow_left₀ hr.1 hr0_mem.1.le (Nat.one_le_iff_ne_zero.mp hp)
  have hrp_lt1 : r ^ p < 1 := pow_lt_one₀ hr_Ioo.1.le hr_Ioo.2 (Nat.one_le_iff_ne_zero.mp hp)
  -- As a → 1⁻, (1 - a)⁻¹ * (LHS(a) - 1) → 2 * (1 + k) * r^p / (1 - r^p) - 1 > 0.
  set k := beltramiEccentricity K
  have hk0 : 0 ≤ k := beltramiEccentricity_nonneg_of_one_le hK
  have hlim_pos : 0 < 2 * (1 + k) * (r ^ p / (1 - r ^ p)) - 1 := by
    have h0 := lin_coeff_at_thm3_4Radius hp hK
    have hlt : (thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p) < r ^ p / (1 - r ^ p) := by
      have h1 : 0 < 1 - (thm3_4Radius p K) ^ p :=
        sub_pos.mpr (pow_lt_one₀ hr0_mem.1.le hr0_mem.2 (Nat.one_le_iff_ne_zero.mp hp))
      have h2 : 0 < 1 - r ^ p := sub_pos.mpr hrp_lt1
      rw [div_lt_div_iff₀ h1 h2]
      nlinarith
    have hmul : (1 + k) * ((thm3_4Radius p K) ^ p / (1 - (thm3_4Radius p K) ^ p)) <
        (1 + k) * (r ^ p / (1 - r ^ p)) :=
      mul_lt_mul_of_pos_left hlt (by linarith)
    linarith
  have hcont : ContinuousAt
      (fun a : ℝ ↦ (1 + a) * (r ^ p / (1 - r ^ p) + k * r ^ p / (1 - a * r ^ p)) - 1) 1 := by
    have h1 : 1 - (1 : ℝ) * r ^ p ≠ 0 := by linarith
    fun_prop (disch := assumption)
  have hval1 :
      (fun a : ℝ ↦ (1 + a) * (r ^ p / (1 - r ^ p) + k * r ^ p / (1 - a * r ^ p)) - 1) 1 =
        2 * (1 + k) * (r ^ p / (1 - r ^ p)) - 1 := by
    ring
  have hev : ∀ᶠ a in 𝓝 (1 : ℝ),
      0 < (1 + a) * (r ^ p / (1 - r ^ p) + k * r ^ p / (1 - a * r ^ p)) - 1 :=
    hcont.eventually (isOpen_Ioi.mem_nhds (by rw [hval1]; exact hlim_pos))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set a := max (1 / 2 : ℝ) (1 - ε / 2)
  have ha_mem : a ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have ha_dist : dist a 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_mem.2)]
    have : 1 - ε / 2 ≤ a := le_max_right _ _
    linarith
  have ha_pos := hball ha_dist
  have ha_Ico : a ∈ Ico (0 : ℝ) 1 := ⟨ha_mem.1.le, ha_mem.2⟩
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩
  let h := blaschkeInvol a
  let g := fun z : ℂ ↦ (k : ℂ) * (blaschkeInvol a z - (a : ℂ))
  refine ⟨h, g, (fun z : ℂ ↦ z ^ p), (fun z : ℂ ↦ z ^ m),
    isDiskSchur_blaschkeInvol ha_abs, isBoundedHolomorphicOn_blaschkeInvol ha_abs,
    supNorm_blaschkeInvol_eq_one ha_abs,
    (differentiableOn_const _).mul ((differentiableOn_blaschkeInvol ha_abs).sub
      (differentiableOn_const _)),
    by simp [g],
    isKQuasiconformalHarmonicOn_blaschkeInvol_pair hK ha_abs,
    isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow m, ?_⟩
  have h1 := schwarzMajorant_add_quadratic_blaschkeInvol_pow_eq ha_Ico hr_Ioo hp
  have h2 := schwarzTailMajorantSum_scaled_blaschkeInvol_pow_eq hK ha_Ico hr_Ioo hp
  have harea_nonneg :
      0 ≤ thm3_4AreaCoeff p m K * schwarzAreaSeriesSum h (fun z : ℂ ↦ z ^ m) (r : ℂ) :=
    mul_nonneg (thm3_4AreaCoeff_pos hp hm hK).le (schwarzAreaSeriesSum_nonneg _ _ _)
  have hdiff :
      (a + (1 - a ^ 2) * r ^ p / (1 - r ^ p)) + k * (1 - a ^ 2) * r ^ p / (1 - a * r ^ p) - 1 =
        (1 - a) * ((1 + a) * (r ^ p / (1 - r ^ p) + k * r ^ p / (1 - a * r ^ p)) - 1) := by
    ring
  have hgt : 0 < (1 - a) *
      ((1 + a) * (r ^ p / (1 - r ^ p) + k * r ^ p / (1 - a * r ^ p)) - 1) :=
    mul_pos (sub_pos.mpr ha_mem.2) ha_pos
  linarith

/-- **Sharpness of the area coefficient $(1 - r_{p,0}^{2m})^2 / (8 r_{p,0}^{2m})$ when $K = 1$**
(`Biswas.tex:416, 451-469`): in the analytic/conformal case $K = 1$ ($k = 0$), for every
$\mu > \mathrm{thm3\_4AreaCoeff}(p, m, 1)$, there exist $h \in \mathcal{B}$ with
$\Vert h \Vert_\infty = 1$, $g = 0$, $\omega_p \in \mathcal{B}_p$, and $\omega_m \in \mathcal{B}_m$
such that at $z = r_{p,0}$, the left-hand side of Theorem 3.4 with area weight $\mu$ strictly
exceeds $1 = \Vert h \Vert_\infty$. -/
theorem theorem3_4_areaCoeff_sharp_of_K_eq_one {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) {μ : ℝ}
    (hμ : thm3_4AreaCoeff p m 1 < μ) :
    ∃ h g ωp ωm : ℂ → ℂ,
      IsDiskSchur h ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn 1 (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz m ωm ∧
      1 < schwarzMajorantSum h ωp (thm3_4Radius p 1 : ℂ) +
        schwarzTailMajorantSum g ωp 1 (thm3_4Radius p 1 : ℂ) +
        (1 / (1 + ‖taylorCoeffZero h 0‖) +
          ‖ωp (thm3_4Radius p 1 : ℂ)‖ / (1 - ‖ωp (thm3_4Radius p 1 : ℂ)‖)) *
          schwarzQuadraticTailSum h ωp (thm3_4Radius p 1 : ℂ) +
        μ * schwarzAreaSeriesSum h ωm (thm3_4Radius p 1 : ℂ) := by
  set r₀ := thm3_4Radius p 1
  have hr₀_mem := thm3_4Radius_mem_Ioo hp (le_refl 1)
  have hr₀_p : r₀ ^ p / (1 - r₀ ^ p) = 1 / 2 := by
    have hlin := lin_coeff_at_thm3_4Radius hp (le_refl 1)
    rw [beltramiEccentricity_one, add_zero, one_mul] at hlin
    exact hlin
  set σ := r₀ ^ (2 * m)
  have hσ_pos : 0 < σ := pow_pos hr₀_mem.1 _
  have hσ_lt1 : σ < 1 := pow_lt_one₀ hr₀_mem.1.le hr₀_mem.2 (by omega)
  have hμ_gt : 1 < 8 * μ * (σ / (1 - σ) ^ 2) := by
    have hq := quad_coeff_at_thm3_4Radius hp hm (le_refl 1)
    have hpos : 0 < σ / (1 - σ) ^ 2 := div_pos hσ_pos (sq_pos_of_pos (sub_pos.mpr hσ_lt1))
    have hlt := mul_lt_mul_of_pos_right hμ hpos
    linarith
  have hcont : ContinuousAt
      (fun a : ℝ ↦ μ * (1 + a) ^ 2 * (σ / (1 - a ^ 2 * σ) ^ 2) - 1 / 2) 1 := by
    have h1 : (1 - (1 : ℝ) ^ 2 * σ) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    fun_prop (disch := assumption)
  have hval1_pos :
      0 < (fun a : ℝ ↦ μ * (1 + a) ^ 2 * (σ / (1 - a ^ 2 * σ) ^ 2) - 1 / 2) 1 := by
    dsimp only
    rw [one_pow, one_mul]
    linarith [show μ * (1 + 1 : ℝ) ^ 2 * (σ / (1 - σ) ^ 2) =
      4 * μ * (σ / (1 - σ) ^ 2) by ring]
  have hev : ∀ᶠ a in 𝓝 (1 : ℝ),
      0 < μ * (1 + a) ^ 2 * (σ / (1 - a ^ 2 * σ) ^ 2) - 1 / 2 :=
    hcont.eventually (isOpen_Ioi.mem_nhds hval1_pos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set a := max (1 / 2 : ℝ) (1 - ε / 2)
  have ha_mem : a ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have ha_dist : dist a 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_mem.2)]
    have : 1 - ε / 2 ≤ a := le_max_right _ _
    linarith
  have ha_pos := hball ha_dist
  have ha_Ico : a ∈ Ico (0 : ℝ) 1 := ⟨ha_mem.1.le, ha_mem.2⟩
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩
  let h := blaschkeInvol a
  let g := fun z : ℂ ↦ (beltramiEccentricity 1 : ℂ) * (blaschkeInvol a z - (a : ℂ))
  refine ⟨h, g, (fun z : ℂ ↦ z ^ p), (fun z : ℂ ↦ z ^ m),
    isDiskSchur_blaschkeInvol ha_abs, isBoundedHolomorphicOn_blaschkeInvol ha_abs,
    supNorm_blaschkeInvol_eq_one ha_abs,
    (differentiableOn_const _).mul ((differentiableOn_blaschkeInvol ha_abs).sub
      (differentiableOn_const _)),
    by simp [g],
    isKQuasiconformalHarmonicOn_blaschkeInvol_pair le_rfl ha_abs,
    isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow m, ?_⟩
  have h1 := schwarzMajorant_add_quadratic_blaschkeInvol_pow_eq ha_Ico hr₀_mem hp
  have h2 := schwarzTailMajorantSum_scaled_blaschkeInvol_pow_eq le_rfl ha_Ico hr₀_mem hp
  have h3 := schwarzAreaSeriesSum_blaschkeInvol_pow_eq ha_Ico hr₀_mem hm
  have h2' : schwarzTailMajorantSum g (fun z : ℂ ↦ z ^ p) 1 (r₀ : ℂ) = 0 := by
    dsimp only [g, r₀]
    rw [h2, beltramiEccentricity_one]
    ring
  have h1' : schwarzMajorantSum h (fun z : ℂ ↦ z ^ p) (r₀ : ℂ) +
      (1 / (1 + ‖taylorCoeffZero h 0‖) +
        ‖((r₀ : ℂ) ^ p)‖ / (1 - ‖((r₀ : ℂ) ^ p)‖)) *
        schwarzQuadraticTailSum h (fun z : ℂ ↦ z ^ p) (r₀ : ℂ) =
      a + (1 - a ^ 2) * (1 / 2) := by
    dsimp only [h, r₀]
    rw [h1]
    calc
      a + (1 - a ^ 2) * r₀ ^ p / (1 - r₀ ^ p) = a + (1 - a ^ 2) * (r₀ ^ p / (1 - r₀ ^ p)) := by
        ring
      _ = a + (1 - a ^ 2) * (1 / 2) := by rw [hr₀_p]
  have h3' : schwarzAreaSeriesSum h (fun z : ℂ ↦ z ^ m) (r₀ : ℂ) =
      (1 - a ^ 2) ^ 2 * σ / (1 - a ^ 2 * σ) ^ 2 := by
    dsimp only [h, r₀, σ]
    exact h3
  have hid2 :
      (a + (1 - a ^ 2) * (1 / 2)) + 0 + μ * ((1 - a ^ 2) ^ 2 * σ / (1 - a ^ 2 * σ) ^ 2) - 1 =
        (1 - a) ^ 2 * (μ * (1 + a) ^ 2 * (σ / (1 - a ^ 2 * σ) ^ 2) - 1 / 2) := by
    ring
  have hpos_fac : 0 < (1 - a) ^ 2 *
      (μ * (1 + a) ^ 2 * (σ / (1 - a ^ 2 * σ) ^ 2) - 1 / 2) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr ha_mem.2)) ha_pos
  dsimp only
  rw [h2', h3']
  linarith

/-- **Sharpness of the area coefficient for the paper's auxiliary upper-bound function $F_6(a)$**
(`Biswas.tex:440-446`): the auxiliary inequality
$a + \frac{1}{2}(1 - a^2) + \mu (1 - a^2)^2 \frac{r_{p,k}^{2m}}{(1 - r_{p,k}^{2m})^2} \le 1$
holds for all $a \in [0, 1)$ if and only if $\mu \le \mathrm{thm3\_4AreaCoeff}(p, m, K)$. -/
theorem theorem3_4_upper_bound_aux_sharp {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {K μ : ℝ} (hK : 1 ≤ K) :
    (∀ a ∈ Ico (0 : ℝ) 1,
      a + (1 - a ^ 2) * (1 / 2) +
        μ * (1 - a ^ 2) ^ 2 *
          ((thm3_4Radius p K) ^ (2 * m) / (1 - (thm3_4Radius p K) ^ (2 * m)) ^ 2) ≤ 1) ↔
      μ ≤ thm3_4AreaCoeff p m K := by
  set σ := (thm3_4Radius p K) ^ (2 * m)
  have hr_mem := thm3_4Radius_mem_Ioo hp hK
  have hσ_pos : 0 < σ := pow_pos hr_mem.1 _
  have hσ_lt1 : σ < 1 := pow_lt_one₀ hr_mem.1.le hr_mem.2 (by omega)
  have hsub_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
  have hQ_pos : 0 < σ / (1 - σ) ^ 2 := div_pos hσ_pos (sq_pos_of_pos hsub_pos)
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hμQ : 1 / 8 < μ * (σ / (1 - σ) ^ 2) := by
      have hq := quad_coeff_at_thm3_4Radius hp hm hK
      have := mul_lt_mul_of_pos_right hlt hQ_pos
      linarith
    have hcont : ContinuousAt
        (fun a : ℝ ↦ μ * (1 + a) ^ 2 * (σ / (1 - σ) ^ 2) - 1 / 2) 1 := by
      fun_prop
    have hval1_pos :
        0 < (fun a : ℝ ↦ μ * (1 + a) ^ 2 * (σ / (1 - σ) ^ 2) - 1 / 2) 1 := by
      dsimp only
      linarith
    have hev : ∀ᶠ a in 𝓝 (1 : ℝ),
        0 < μ * (1 + a) ^ 2 * (σ / (1 - σ) ^ 2) - 1 / 2 :=
      hcont.eventually (isOpen_Ioi.mem_nhds hval1_pos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    set a := max (1 / 2 : ℝ) (1 - ε / 2)
    have ha_mem : a ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    have ha_dist : dist a 1 < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_mem.2)]
      have : 1 - ε / 2 ≤ a := le_max_right _ _
      linarith
    have ha_pos := hball ha_dist
    have hle := h a ⟨ha_mem.1.le, ha_mem.2⟩
    have hid :
        a + (1 - a ^ 2) * (1 / 2) + μ * (1 - a ^ 2) ^ 2 * (σ / (1 - σ) ^ 2) - 1 =
          (1 - a) ^ 2 * (μ * (1 + a) ^ 2 * (σ / (1 - σ) ^ 2) - 1 / 2) := by
      ring
    have hgt : 0 < (1 - a) ^ 2 * (μ * (1 + a) ^ 2 * (σ / (1 - σ) ^ 2) - 1 / 2) :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr ha_mem.2)) ha_pos
    linarith
  · intro hμ a ha
    have h1 : μ * (1 - a ^ 2) ^ 2 * (σ / (1 - σ) ^ 2) ≤
        thm3_4AreaCoeff p m K * (1 - a ^ 2) ^ 2 * (σ / (1 - σ) ^ 2) := by
      have : 0 ≤ (1 - a ^ 2) ^ 2 * (σ / (1 - σ) ^ 2) := mul_nonneg (sq_nonneg _) hQ_pos.le
      nlinarith
    have hq := quad_coeff_at_thm3_4Radius hp hm hK
    have hid :
        1 - (a + (1 - a ^ 2) * (1 / 2) + (1 - a ^ 2) ^ 2 * (1 / 8)) =
          (1 - a) ^ 3 * (3 + a) / 8 := by
      ring
    have hnonneg : 0 ≤ (1 - a) ^ 3 * (3 + a) / 8 := by
      have : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
      have : 0 ≤ 3 + a := by linarith [ha.1]
      positivity
    nlinarith

private lemma sqrt_one_sub_div_le {a ρ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.sqrt ((1 - ρ) / (1 - a ^ 2 * ρ)) ≤ 1 - (1 - a ^ 2) * ρ / 2 := by
  have ha_sq : a ^ 2 < 1 := by nlinarith
  have h1a : 0 < 1 - a ^ 2 := sub_pos.mpr ha_sq
  have hdenom : 0 < 1 - a ^ 2 * ρ := by nlinarith
  have hdenom_le : 1 - a ^ 2 * ρ ≤ 1 := by nlinarith
  have hfrac_le : (1 - ρ) / (1 - a ^ 2 * ρ) ≤ 1 - (1 - a ^ 2) * ρ := by
    rw [div_le_iff₀ hdenom]
    have hid : (1 - (1 - a ^ 2) * ρ) * (1 - a ^ 2 * ρ) - (1 - ρ) =
        a ^ 2 * (1 - a ^ 2) * ρ ^ 2 := by ring
    have hnonneg : 0 ≤ a ^ 2 * (1 - a ^ 2) * ρ ^ 2 := by positivity
    linarith
  have hrhs_nonneg : 0 ≤ 1 - (1 - a ^ 2) * ρ / 2 := by nlinarith
  rw [Real.sqrt_le_left hrhs_nonneg]
  have hsq : 1 - (1 - a ^ 2) * ρ ≤ (1 - (1 - a ^ 2) * ρ / 2) ^ 2 := by
    have : (1 - (1 - a ^ 2) * ρ / 2) ^ 2 - (1 - (1 - a ^ 2) * ρ) =
        ((1 - a ^ 2) * ρ) ^ 2 / 4 := by ring
    linarith [sq_nonneg ((1 - a ^ 2) * ρ)]
  exact hfrac_le.trans hsq

/-- **Strict non-sharpness of the area coefficient $\mathrm{thm3\_4AreaCoeff}(p, m, K)$ when
$K > 1$** (`Biswas.tex:416`): when $K > 1$ (so $k = (K - 1)/(K + 1) > 0$), Parseval's identity and
the Kayumov–Ponnusamy $L^2$ tail bound (`tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le`) provide
$O((1 - |a_0|^2)^2)$ slack in the Cauchy–Schwarz bound for
$\sum_{n=1}^\infty |b_n| |\omega_p(z)|^n$, so there exists a strictly larger universal constant
$\mu > \mathrm{thm3\_4AreaCoeff}(p, m, K)$ for which the inequality of Theorem 3.4 holds for all
$K$-quasiconformal harmonic mappings $f = h + \overline{g}$ with $h \in \mathcal{B}$ and all
$|z| \le r_{p,k}$. -/
theorem theorem3_4_areaCoeff_not_sharp_of_one_lt_K {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {K : ℝ} (hK : 1 < K) :
    ∃ μ : ℝ, thm3_4AreaCoeff p m K < μ ∧
      ∀ {h g ωp ωm : ℂ → ℂ} {z : ℂ},
        IsDiskSchur h →
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) →
        IsHigherOrderSchwarz p ωp → IsHigherOrderSchwarz m ωm →
        ‖z‖ ≤ thm3_4Radius p K →
        schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωp 1 z +
          (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
            schwarzQuadraticTailSum h ωp z +
          μ * schwarzAreaSeriesSum h ωm z ≤ 1 := by
  have hK1 : 1 ≤ K := hK.le
  set k := beltramiEccentricity K
  have hk_pos : 0 < k := by
    dsimp only [k]
    rw [beltramiEccentricity_def]
    exact div_pos (sub_pos.mpr hK) (by linarith)
  set r₀ := thm3_4Radius p K
  have hr_mem := thm3_4Radius_mem_Ioo hp hK1
  set ρ := r₀ ^ p
  have hρ_pos : 0 < ρ := pow_pos hr_mem.1 p
  have hρ_lt1 : ρ < 1 := pow_lt_one₀ hr_mem.1.le hr_mem.2 (Nat.one_le_iff_ne_zero.mp hp)
  set σ := r₀ ^ (2 * m)
  have hσ_pos : 0 < σ := pow_pos hr_mem.1 (2 * m)
  have hσ_lt1 : σ < 1 := pow_lt_one₀ hr_mem.1.le hr_mem.2 (by omega)
  set δ := (k * ρ ^ 2 / (2 * (1 - ρ))) * ((1 - σ) ^ 2 / σ)
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
    have : 0 < 1 - σ := sub_pos.mpr hσ_lt1
    positivity
  refine ⟨thm3_4AreaCoeff p m K + δ, lt_add_of_pos_right _ hδ_pos, ?_⟩
  intro h g ωp ωm z hh hg hqc hωp hωm hz
  obtain ⟨_, hdom⟩ := norm_deriv_le_of_isKQuasiconformalHarmonicOn_ball hh.differentiableOn hg hqc
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr_mem.2)
  have hωp_le : ‖ωp z‖ ≤ ρ :=
    (hωp.norm_le_pow hz_ball).trans (pow_le_pow_left₀ (norm_nonneg z) hz p)
  have hωm_le : ‖ωm z‖ ≤ r₀ ^ m :=
    (hωm.norm_le_pow hz_ball).trans (pow_le_pow_left₀ (norm_nonneg z) hz m)
  have hrm_lt : r₀ ^ m < 1 := pow_lt_one₀ hr_mem.1.le hr_mem.2 (Nat.one_le_iff_ne_zero.mp hm)
  have hωp_lt : ‖ωp z‖ < 1 := hωp_le.trans_lt hρ_lt1
  have hωm_lt : ‖ωm z‖ < 1 := hωm_le.trans_lt hrm_lt
  have ha0 : ‖h 0‖ ≤ 1 := hh.norm_le_one (mem_ball_self zero_lt_one)
  have ha_sq : 0 ≤ 1 - ‖h 0‖ ^ 2 := by nlinarith [norm_nonneg (h 0)]
  -- Step 1: Bound the refined Bohr combination for h at ρ = r₀^p.
  have h_refined :
      schwarzMajorantSum h ωp z +
        (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
          schwarzQuadraticTailSum h ωp z ≤
        ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) := by
    rw [schwarzMajorantSum_eq_norm_zero_add_tail hh.differentiableOn hωp_lt,
      schwarzTailMajorantSum_def, schwarzQuadraticTailSum_def, taylorCoeffZero_zero]
    have h25 := lemma2_5_refined_bohr_tail_one hh (norm_nonneg (ωp z)) hωp_lt
    have hmono := div_one_sub_mono hωp_le hρ_lt1
    have hmul := mul_le_mul_of_nonneg_left hmono ha_sq
    linarith [show (1 - ‖h 0‖ ^ 2) * ‖ωp z‖ / (1 - ‖ωp z‖) =
      (1 - ‖h 0‖ ^ 2) * (‖ωp z‖ / (1 - ‖ωp z‖)) by ring]
  -- Step 2: Area series bound at σ = r₀^(2m).
  have h_area_raw :
      schwarzAreaSeriesSum h ωm z ≤ (1 - ‖h 0‖ ^ 2) ^ 2 * (σ / (1 - σ) ^ 2) := by
    rw [schwarzAreaSeriesSum_eq_subdiskAreaIntegral_div_pi hh.differentiableOn hωm_lt]
    have hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
      fun w hw ↦ mem_closedBall_zero_iff.mpr (hh.norm_le_one hw)
    have h2 := subdiskAreaIntegral_div_pi_le hh.differentiableOn hmaps (norm_nonneg (ωm z)) hωm_lt
    have hωm_sq_le : ‖ωm z‖ ^ 2 ≤ σ := by
      dsimp [σ]
      rw [pow_mul']
      exact pow_le_pow_left₀ (norm_nonneg (ωm z)) hωm_le 2
    have hmono := div_one_sub_sq_mono (sq_nonneg ‖ωm z‖) hωm_sq_le hσ_lt1
    have h2' : subdiskAreaIntegral h ‖ωm z‖ / Real.pi ≤
        (1 - ‖h 0‖ ^ 2) ^ 2 * (‖ωm z‖ ^ 2 / (1 - ‖ωm z‖ ^ 2) ^ 2) := by
      linarith [show (1 - ‖h 0‖ ^ 2) ^ 2 * ‖ωm z‖ ^ 2 / (1 - ‖ωm z‖ ^ 2) ^ 2 =
        (1 - ‖h 0‖ ^ 2) ^ 2 * (‖ωm z‖ ^ 2 / (1 - ‖ωm z‖ ^ 2) ^ 2) by ring]
    exact h2'.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
  -- Step 3: Sharpened Cauchy–Schwarz bound for g with Parseval L² decay.
  have hg_sharpened :
      schwarzTailMajorantSum g ωp 1 z ≤
        k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) -
          (k * ρ ^ 2 / (2 * (1 - ρ))) * (1 - ‖h 0‖ ^ 2) ^ 2 := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_lt
    · -- If ‖h 0‖ = 1, both sides are ≤ 0 so Lemma 2.3 suffices directly.
      have h10 : 1 - ‖h 0‖ ^ 2 = 0 := by rw [ha_eq]; ring
      rw [schwarzTailMajorantSum_def]
      have h23 := lemma2_3_l1_coeff_bound hh hg hk_pos.le hdom (norm_nonneg (ωp z)) hωp_lt
      rw [h10] at h23 ⊢
      linarith
    · -- If ‖h 0‖ < 1, apply `tsum_norm_taylorCoeffZero_mul_pow_le_sqrt_of_norm_deriv_le`
      -- together with `IsBoundedByOneOnDisc.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le`.
      have hmono_g :
          schwarzTailMajorantSum g ωp 1 z ≤
            ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) := by
        rw [schwarzTailMajorantSum_def]
        exact tsum_norm_taylorCoeffZero_add_mul_pow_mono hg 1 (norm_nonneg (ωp z)) hωp_le hρ_lt1
      have hcs := tsum_norm_taylorCoeffZero_mul_pow_le_sqrt_of_norm_deriv_le
        hh.differentiableOn hg hk_pos.le hdom hρ_pos.le hρ_lt1
      have hhb : IsBoundedByOneOnDisc h := by
        rw [isBoundedByOneOnDisc_iff]
        exact ⟨hh.differentiableOn, fun w hw ↦ mem_closedBall_zero_iff.mpr (hh.norm_le_one hw)⟩
      have hl2 := hhb.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha_lt hρ_pos.le hρ_lt1.le
      have hl2' :
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) ≤
            ρ * (1 - ‖h 0‖ ^ 2) ^ 2 / (1 - ‖h 0‖ ^ 2 * ρ) := by
        have heq : (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) =
            (fun n : ℕ ↦ ‖taylorCoeffAtZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) := by
          ext n
          rw [taylorCoeffAtZero_def, taylorCoeffZero_def, div_eq_inv_mul]
        rw [heq]
        exact hl2
      have hsqrt_le :
          Real.sqrt (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) *
            Real.sqrt (ρ / (1 - ρ)) ≤
            (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) *
              Real.sqrt ((1 - ρ) / (1 - ‖h 0‖ ^ 2 * ρ)) := by
        have h1 : Real.sqrt (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) ≤
            Real.sqrt (ρ * (1 - ‖h 0‖ ^ 2) ^ 2 / (1 - ‖h 0‖ ^ 2 * ρ)) :=
          Real.sqrt_le_sqrt hl2'
        have h2 :
            Real.sqrt (ρ * (1 - ‖h 0‖ ^ 2) ^ 2 / (1 - ‖h 0‖ ^ 2 * ρ)) *
              Real.sqrt (ρ / (1 - ρ)) =
              (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) *
                Real.sqrt ((1 - ρ) / (1 - ‖h 0‖ ^ 2 * ρ)) := by
          have hdenom : 0 < 1 - ‖h 0‖ ^ 2 * ρ := by nlinarith
          have hsub : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
          rw [← Real.sqrt_mul (by positivity)]
          have h_rhs_nonneg : 0 ≤ (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) := by positivity
          rw [← Real.sqrt_sq h_rhs_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
          congr 1
          field_simp
        exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq h2
      have hsqrt_bound := sqrt_one_sub_div_le (norm_nonneg (h 0)) ha_lt hρ_pos hρ_lt1
      have hstep1 :
          (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) ≤
            k * ((1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) *
              Real.sqrt ((1 - ρ) / (1 - ‖h 0‖ ^ 2 * ρ))) :=
        hcs.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hsqrt_le hk_pos.le)
      have hstep2 :
          k * ((1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) *
            Real.sqrt ((1 - ρ) / (1 - ‖h 0‖ ^ 2 * ρ))) ≤
            k * ((1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) * (1 - (1 - ‖h 0‖ ^ 2) * ρ / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
        refine mul_le_mul_of_nonneg_left hsqrt_bound ?_
        have : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
        positivity
      have hid :
          k * ((1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) * (1 - (1 - ‖h 0‖ ^ 2) * ρ / 2)) =
            k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) -
              (k * ρ ^ 2 / (2 * (1 - ρ))) * (1 - ‖h 0‖ ^ 2) ^ 2 := by
        have : 1 - ρ ≠ 0 := (sub_pos.mpr hρ_lt1).ne'
        field_simp
      exact hmono_g.trans (hstep1.trans (hstep2.trans_eq hid))
  -- Step 4: Combine all terms; the extra δ * area term is cancelled by the Parseval slack!
  have h_area_combined :
      (thm3_4AreaCoeff p m K + δ) * schwarzAreaSeriesSum h ωm z ≤
        (1 / 8 + k * ρ ^ 2 / (2 * (1 - ρ))) * (1 - ‖h 0‖ ^ 2) ^ 2 := by
    have hcoeff_nonneg : 0 ≤ thm3_4AreaCoeff p m K + δ :=
      add_nonneg (thm3_4AreaCoeff_pos hp hm hK1).le hδ_pos.le
    have hmul := mul_le_mul_of_nonneg_left h_area_raw hcoeff_nonneg
    have hq := quad_coeff_at_thm3_4Radius hp hm hK1
    have hδ_cancel : δ * (σ / (1 - σ) ^ 2) = k * ρ ^ 2 / (2 * (1 - ρ)) := by
      dsimp [δ]
      have h1 : 1 - σ ≠ 0 := (sub_pos.mpr hσ_lt1).ne'
      have h2 : σ ≠ 0 := hσ_pos.ne'
      field_simp
    have hid :
        (thm3_4AreaCoeff p m K + δ) * ((1 - ‖h 0‖ ^ 2) ^ 2 * (σ / (1 - σ) ^ 2)) =
          (thm3_4AreaCoeff p m K * (σ / (1 - σ) ^ 2) + δ * (σ / (1 - σ) ^ 2)) *
            (1 - ‖h 0‖ ^ 2) ^ 2 := by ring
    rw [hid, hq, hδ_cancel] at hmul
    exact hmul
  have h_lin_coeff := lin_coeff_at_thm3_4Radius hp hK1
  have h_poly :
      ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * (1 / 2) + (1 - ‖h 0‖ ^ 2) ^ 2 * (1 / 8) ≤ 1 := by
    have hid :
        1 - (‖h 0‖ + (1 - ‖h 0‖ ^ 2) * (1 / 2) + (1 - ‖h 0‖ ^ 2) ^ 2 * (1 / 8)) =
          (1 - ‖h 0‖) ^ 3 * (3 + ‖h 0‖) / 8 := by ring
    have hnonneg : 0 ≤ (1 - ‖h 0‖) ^ 3 * (3 + ‖h 0‖) / 8 := by
      have : 0 ≤ 1 - ‖h 0‖ := sub_nonneg.mpr ha0
      have : 0 ≤ 3 + ‖h 0‖ := by linarith [norm_nonneg (h 0)]
      positivity
    linarith
  have hsum_le :
      schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωp 1 z +
        (1 / (1 + ‖taylorCoeffZero h 0‖) + ‖ωp z‖ / (1 - ‖ωp z‖)) *
          schwarzQuadraticTailSum h ωp z +
        (thm3_4AreaCoeff p m K + δ) * schwarzAreaSeriesSum h ωm z ≤
        ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * ((1 + k) * (ρ / (1 - ρ))) +
          (1 - ‖h 0‖ ^ 2) ^ 2 * (1 / 8) := by
    linarith [h_refined, hg_sharpened, h_area_combined]
  rw [h_lin_coeff] at hsum_le
  exact hsum_le.trans h_poly

/-! ### 4. Remark 3.5: Closed Form of Area Coefficient for $m = p$ -/

/-- **Remark 3.5** (`Biswas.tex:471-473`): when $m = p$ ($p \ge 1, K \ge 1$), the area
coefficient $\frac{(1 - r_{p,k}^{2m})^2}{8 r_{p,k}^{2m}}$ in Theorem 3.4 simplifies to
$$\frac{(1 - r_{p,k}^{2p})^2}{8 r_{p,k}^{2p}} =
\frac{8 K^2 (3K + 1)^2}{(K + 1)^2 (5K + 1)^2},$$
which at $K = 1$ equals $8/9$. -/
theorem remark3_5_areaCoeff_diag {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    thm3_4AreaCoeff p p K =
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((K + 1) ^ 2 * (5 * K + 1) ^ 2) := by
  rw [thm3_4AreaCoeff_def, pow_mul', thm3_4Radius_pow_eq_div hp hK]
  have hK1 : K + 1 ≠ 0 := by linarith
  have hK5 : 5 * K + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Joint-hypothesis non-vacuity for Theorem 3.4**: for every $p, m \ge 1$ and $K \ge 1$,
there exists a non-degenerate sense-preserving $K$-quasiconformal harmonic mapping
$f = h + \overline{g}$ on $\mathbb{D}$ with $h \in \mathcal{B}$, $\Vert h \Vert_\infty = 1$,
$h(0) \ne 0$, $g(0) = 0$, $\omega_p \in \mathcal{B}_p$, $\omega_m \in \mathcal{B}_m$, and
$z \ne 0$, $|z| \le r_{p,k}$ satisfying all hypotheses of `theorem3_4_bohr_inequality`. -/
theorem theorem3_4_nonvacuity {p m : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    ∃ h g ωp ωm : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur h ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      h 0 ≠ 0 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz m ωm ∧
      z ≠ 0 ∧ ‖z‖ ≤ thm3_4Radius p K := by
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hr_pos : 0 < thm3_4Radius p K := (thm3_4Radius_mem_Ioo hp hK).1
  refine ⟨blaschkeInvol (1 / 2),
    fun w ↦ (beltramiEccentricity K : ℂ) * (blaschkeInvol (1 / 2) w - ((1 / 2 : ℝ) : ℂ)),
    fun w ↦ w ^ p, fun w ↦ w ^ m, (thm3_4Radius p K : ℂ),
    isDiskSchur_blaschkeInvol ha, supNorm_blaschkeInvol_eq_one ha,
    by simp,
    (differentiableOn_const _).mul ((differentiableOn_blaschkeInvol ha).sub
      (differentiableOn_const _)),
    by simp, isKQuasiconformalHarmonicOn_blaschkeInvol_pair hK ha,
    isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow m,
    Complex.ofReal_ne_zero.mpr hr_pos.ne', ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]

end Papers.arxiv_2510_00684

