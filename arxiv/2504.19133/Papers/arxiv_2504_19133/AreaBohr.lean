module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "The Bohr's Phenomenon involving multiple Schwarz functions", arXiv:2504.19133,
   https://arxiv.org/abs/2504.19133, DOI: https://doi.org/10.1016/j.jmaa.2025.129965. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import Papers.arxiv_2504_19133.Defs
public import Papers.arxiv_2504_19133.Roots

import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient

/-!
# Sharp Area-Weighted Bohr Inequalities for Multiple Schwarz Functions

Complete formalization (under standard Lean axioms) of the area-weighted refined Bohr inequalities
involving multiple
Schwarz functions from `arXiv:2504.19133` (*The Bohr's Phenomenon involving multiple Schwarz
functions*, V. Allu, R. Biswas, R. Mandal), together with full radius and weight sharpness,
equal-order and planar Dirichlet-area specializations, concrete Table 3 instances, and a joint
non-degenerate intended-domain witness across all six critical radii of the paper.

## Main declarations

- **Summability and sharp area-weighted Bohr inequality (`\label{Th6}`)**:
  `summable_area_bohr_series`, `summable_area_bohr_series_of_le_radius`,
  `area_bohr_inequality`, `area_bohr_radius_sharp`, `area_bohr_weight_sharp`.
- **Equal-order specialization, planar Dirichlet-area form, and Table 3 (`\label{tab3}`)**:
  `area_bohr_equal_order`, `summable_theoC_area_bohr`, `theoC_area_bohr`,
  `theoC_area_bohr_radius_sharp`, `theoC_area_bohr_weight_sharp`,
  `area_bohr_table3_two_one`, `area_bohr_table3_one_two`, `area_bohr_table3_two_two`,
  `area_bohr_table3_one_three`, `area_bohr_table3_two_three`.
- **Intended-domain joint non-vacuity witness**:
  `joint_nondegenerate_witness_spec`, `exists_joint_nondegenerate_witness`.

## Source correspondence

Corresponds to `P10_Allu-Biswas-Mandal.tex`:
- Theorem C (Section 1, lines 120–122) and Remark 3.3 (Section 3, lines 367–369):
  `area_bohr_equal_order`, `summable_theoC_area_bohr`, `theoC_area_bohr`,
  `theoC_area_bohr_radius_sharp`, `theoC_area_bohr_weight_sharp`.
- `\label{Th6}` (Theorem 3.3, Section 3, lines 317–366):
  `summable_area_bohr_series`, `summable_area_bohr_series_of_le_radius`,
  `area_bohr_inequality`, `area_bohr_radius_sharp`, `area_bohr_weight_sharp`.
- `\label{tab3}` (Table 3, Section 3, lines 370–389):
  `area_bohr_table3_two_one`, `area_bohr_table3_one_two`, `area_bohr_table3_two_two`,
  `area_bohr_table3_one_three`, `area_bohr_table3_two_three`.
- Joint intended-domain non-vacuity across `\label{Th1}`–`\label{Th6}`:
  `joint_nondegenerate_witness_spec`, `exists_joint_nondegenerate_witness`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2504_19133

/-! ### 1. Arithmetico-geometric series and Möbius sharpness helpers -/

private lemma hasSum_succ_mul_pow_pred {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ n) (1 / (1 - q) ^ 2) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.1]; exact hq.2
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_lt_one hq.1 hq.2
  have h1mq : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  have hsum : q / (1 - q) ^ 2 + (1 - q)⁻¹ = 1 / (1 - q) ^ 2 := by
    field_simp [h1mq]; ring
  rw [← hsum]
  refine (h1.add h2).congr_fun fun n ↦ ?_
  push_cast; ring

private lemma hasSum_succ_mul_pow {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) (x / (1 - x) ^ 2) := by
  have h := (hasSum_succ_mul_pow_pred hx).mul_left x
  rw [show x * (1 / (1 - x) ^ 2) = x / (1 - x) ^ 2 by ring] at h
  exact h.congr_fun fun n ↦ by rw [pow_succ']; ring

private lemma tsum_area_diskMoebiusAdd {a s : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 *
          s ^ (2 * (n + 1))) =
      (1 - a ^ 2) ^ 2 * s ^ 2 / (1 - a ^ 2 * s ^ 2) ^ 2 := by
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have has_lt : a * s < 1 := by nlinarith [ha.1, ha.2, hs.1, hs.2]
  have hq_lt : a ^ 2 * s ^ 2 < 1 := by
    rw [← mul_pow]; exact (sq_lt_one_iff₀ (mul_nonneg ha.1 hs.1)).mpr has_lt
  have h := (hasSum_succ_mul_pow_pred ⟨by positivity, hq_lt⟩).mul_left ((1 - a ^ 2) ^ 2 * s ^ 2)
  rw [mul_one_div] at h
  refine (h.congr_fun fun n ↦ ?_).tsum_eq
  rw [norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (Nat.le_add_left 1 n),
    Nat.add_sub_cancel, abs_of_nonneg ha.1]
  ring

private lemma exists_mem_Ioo_zero_one_pos_of_continuousAt_one {g : ℝ → ℝ}
    (hcont : ContinuousAt g 1) (hpos : 0 < g 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 0 < g a := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (g 1 / 2) (half_pos hpos)
  set a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hdist : dist a 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [ha_mem.2])]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hclose := hball hdist
  rw [Real.dist_eq, abs_lt] at hclose
  exact ⟨a, ha_mem, by linarith⟩

private lemma exists_diskMoebiusAdd_weight_sharp {s lam : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : (1 - s ^ 2) ^ 2 / (8 * s ^ 2) < lam) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 < (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) n‖ * (1 / 3 : ℝ) ^ n) +
        (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) + (1 / 3 : ℝ) / (1 - 1 / 3)) *
          (∑' n : ℕ,
            ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1))) +
        lam *
          (∑' n : ℕ,
            ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 *
              s ^ (2 * (n + 1))) := by
  set x : ℝ := s ^ 2
  have hx_pos : 0 < x := sq_pos_of_pos hs.1
  have hx_lt1 : x < 1 := (sq_lt_one_iff₀ hs.1.le).mpr hs.2
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  let g : ℝ → ℝ := fun a ↦ lam * (1 + a) ^ 2 * x / (1 - a ^ 2 * x) ^ 2 - 1 / 2
  have hcont : ContinuousAt g 1 := by
    refine (ContinuousAt.div (by fun_prop) (by fun_prop) ?_).sub continuousAt_const
    rw [one_pow, one_mul]
    exact pow_ne_zero 2 h1mx_pos.ne'
  have hg1_pos : 0 < g 1 := by
    have hg1_eq : g 1 = (4 * x / (1 - x) ^ 2) * (lam - (1 - x) ^ 2 / (8 * x)) := by
      dsimp [g]; field_simp [hx_pos.ne', h1mx_pos.ne']; ring
    rw [hg1_eq]
    exact mul_pos (div_pos (by positivity) (pow_pos h1mx_pos 2)) (by linarith)
  obtain ⟨a, ha, hga_pos⟩ := exists_mem_Ioo_zero_one_pos_of_continuousAt_one hcont hg1_pos
  refine ⟨a, ha, ?_⟩
  let f : ℂ → ℂ := diskMoebiusAdd a
  have hf : IsDiskSchur f := isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  have hr_ico : (1 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  have hsum1 := hf.summable_norm_taylorCoeffZero_mul_pow hr_ico
  have hfirst : (∑' n : ℕ, ‖taylorCoeffZero f n‖ * (1 / 3 : ℝ) ^ n) =
      a + ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1) := by
    rw [hsum1.tsum_eq_zero_add, pow_zero, mul_one]
    dsimp [f]
    rw [taylorCoeffZero_diskMoebiusAdd_zero, Complex.norm_real, Real.norm_of_nonneg ha.1.le]
  have htail := refined_bohr_tail_one_diskMoebiusAdd_eq ⟨ha.1.le, ha.2⟩ hr_ico
  have ha0 : ‖taylorCoeffZero f 0‖ = a := by
    dsimp [f]
    rw [taylorCoeffZero_diskMoebiusAdd_zero, Complex.norm_real, Real.norm_of_nonneg ha.1.le]
  have harea := tsum_area_diskMoebiusAdd ⟨ha.1.le, ha.2⟩ ⟨hs.1.le, hs.2⟩
  change 1 < (∑' n : ℕ, ‖taylorCoeffZero f n‖ * (1 / 3 : ℝ) ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + (1 / 3 : ℝ) / (1 - 1 / 3)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1))) +
      lam *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * s ^ (2 * (n + 1)))
  have h12 : (∑' n : ℕ, ‖taylorCoeffZero f n‖ * (1 / 3 : ℝ) ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + (1 / 3 : ℝ) / (1 - 1 / 3)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1))) =
      a + (1 - a ^ 2) / 2 := by
    rw [hfirst, add_assoc]
    change a + ((∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1)) +
        (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) + (1 / 3 : ℝ) / (1 - 1 / 3)) *
          (∑' n : ℕ,
            ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1)))) =
      a + (1 - a ^ 2) / 2
    rw [htail]
    change a + (1 - ‖taylorCoeffZero f 0‖ ^ 2) * (1 / 3 : ℝ) / (1 - 1 / 3) = a + (1 - a ^ 2) / 2
    rw [ha0]; ring
  rw [h12]
  change 1 < a + (1 - a ^ 2) / 2 +
    lam *
      (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 *
          s ^ (2 * (n + 1)))
  rw [harea]
  have h1ax_ne : (1 - a ^ 2 * x) ≠ 0 := by
    have : a ^ 2 * x < 1 := by nlinarith [ha.1, ha.2, hx_pos, hx_lt1]
    linarith
  have hid : a + (1 - a ^ 2) / 2 + lam * ((1 - a ^ 2) ^ 2 * x / (1 - a ^ 2 * x) ^ 2) - 1 =
      (1 - a) ^ 2 * g a := by
    dsimp [g, x]; field_simp [h1ax_ne]; ring
  have hpos_prod : 0 < (1 - a) ^ 2 * g a := mul_pos (sq_pos_of_pos (by linarith [ha.2])) hga_pos
  linarith

/-! ### 2. Summability and sharp area-weighted Bohr inequality -/

/-- For every `f ∈ IsDiskSchur`, `1 ≤ k`, `1 ≤ m`, `ωk ∈ IsSchwarzOrder k`,
`ωm ∈ IsSchwarzOrder m`, and `z ∈ Metric.ball (0 : ℂ) 1`, all three infinite series appearing in
the area-weighted multiple-Schwarz Bohr inequality are summable. -/
theorem summable_area_bohr_series {f ωk ωm : ℂ → ℂ} {k m : ℕ}
    (hf : IsDiskSchur f) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hωk : IsSchwarzOrder k ωk) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖ωk z‖ ^ n) ∧
      Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ∧
      Summable (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) := by
  have hωk_ico : ‖ωk z‖ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_ball_zero_iff.mp (hωk.mapsTo_ball hk hz)⟩
  have hωm_ico : ‖ωm z‖ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_ball_zero_iff.mp (hωm.mapsTo_ball hm hz)⟩
  exact ⟨hf.summable_norm_taylorCoeffZero_mul_pow hωk_ico,
    hf.summable_norm_taylorCoeffZero_add_sq_mul_pow hωk_ico 1,
    summable_succ_mul_norm_taylorCoeffZero_sq_pow hf.differentiableOn hωm_ico⟩

/-- On the closed disk `‖z‖ ≤ areaBohrRadius k` (`1 ≤ k`, `1 ≤ m`), all three infinite series in
the area-weighted multiple-Schwarz Bohr inequality are summable. -/
theorem summable_area_bohr_series_of_le_radius {f ωk ωm : ℂ → ℂ} {k m : ℕ}
    (hf : IsDiskSchur f) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hωk : IsSchwarzOrder k ωk) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ areaBohrRadius k) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖ωk z‖ ^ n) ∧
      Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ∧
      Summable (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) :=
  summable_area_bohr_series hf hk hm hωk hωm
    (mem_ball_zero_iff.mpr (hz.trans_lt (areaBohrRadius_mem_Ioo hk).2))

/-- **Sharp area-weighted refined Bohr inequality with two Schwarz functions**: for every
`f ∈ IsDiskSchur`, `1 ≤ k`, `1 ≤ m`, `ωk ∈ IsSchwarzOrder k`, `ωm ∈ IsSchwarzOrder m`, and
`z : ℂ` with `‖z‖ ≤ areaBohrRadius k`,
`(∑' n, ‖a_n‖ * ‖ωk z‖ ^ n) + (1 / (1 + ‖a_0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
  (∑' n, ‖a_{n+1}‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) +
  areaBohrWeight m (areaBohrRadius k) *
  (∑' n, (n + 1) * ‖a_{n+1}‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) ≤ 1`. -/
theorem area_bohr_inequality {f ωk ωm : ℂ → ℂ} {k m : ℕ}
    (hf : IsDiskSchur f) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hωk : IsSchwarzOrder k ωk) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ areaBohrRadius k) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ωk z‖ ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) +
      areaBohrWeight m (areaBohrRadius k) *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have hR := areaBohrRadius_mem_Ioo hk
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hR.2)
  obtain ⟨hsum1, -, hsum3⟩ := summable_area_bohr_series hf hk hm hωk hωm hz_ball
  set a : ℝ := ‖taylorCoeffZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := hf.norm_taylorCoeffZero_le_one 0
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  set u : ℝ := ‖ωk z‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have hu_le : u ≤ 1 / 3 := calc
    u ≤ ‖z‖ ^ k := hωk.norm_le_pow hz_ball
    _ ≤ (areaBohrRadius k) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
    _ = 1 / 3 := areaBohrRadius_pow hk
  have hfirst_split : (∑' n : ℕ, ‖taylorCoeffZero f n‖ * u ^ n) =
      a + ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * u ^ (n + 1) := by
    rw [hsum1.tsum_eq_zero_add, pow_zero, mul_one]
  have htail_le : (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * u ^ (n + 1)) +
      (1 / (1 + a) + u / (1 - u)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * u ^ (2 * (n + 1))) ≤
      (1 - a ^ 2) / 2 := by
    have hllp := hf.refined_bohr_tail_one_le (r := u) ⟨hu0, by linarith⟩
    have hu_half : u / (1 - u) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * u ^ (n + 1)) +
          (1 / (1 + a) + u / (1 - u)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * u ^ (2 * (n + 1)))
        ≤ (1 - a ^ 2) * u / (1 - u) := hllp
      _ = (1 - a ^ 2) * (u / (1 - u)) := by ring
      _ ≤ (1 - a ^ 2) * (1 / 2) := mul_le_mul_of_nonneg_left hu_half ha2
      _ = (1 - a ^ 2) / 2 := by ring
  set x : ℝ := (areaBohrRadius k) ^ (2 * m)
  have hx_pos : 0 < x := pow_pos hR.1 (2 * m)
  have hx_lt1 : x < 1 := pow_lt_one₀ hR.1.le hR.2 (by omega)
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have hmaj_area := (hasSum_succ_mul_pow ⟨hx_pos.le, hx_lt1⟩).mul_left ((1 - a ^ 2) ^ 2)
  have hωm_le : ‖ωm z‖ ≤ (areaBohrRadius k) ^ m :=
    (hωm.norm_le_pow hz_ball).trans (pow_le_pow_left₀ (norm_nonneg z) hz m)
  have hsum3_le : (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) ≤
      (1 - a ^ 2) ^ 2 * (x / (1 - x) ^ 2) := by
    rw [← hmaj_area.tsum_eq]
    refine hsum3.tsum_le_tsum (fun n ↦ ?_) hmaj_area.summable
    have hc : ‖taylorCoeffZero f (n + 1)‖ ^ 2 ≤ (1 - a ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hf.norm_taylorCoeffZero_le (Nat.le_add_left 1 n)) 2
    have hpow : ‖ωm z‖ ^ (2 * (n + 1)) ≤ x ^ (n + 1) := calc
      ‖ωm z‖ ^ (2 * (n + 1)) ≤ ((areaBohrRadius k) ^ m) ^ (2 * (n + 1)) :=
        pow_le_pow_left₀ (norm_nonneg _) hωm_le (2 * (n + 1))
      _ = (areaBohrRadius k) ^ ((2 * m) * (n + 1)) := by
        rw [← pow_mul]; congr 1; ring
      _ = x ^ (n + 1) := pow_mul (areaBohrRadius k) (2 * m) (n + 1)
    calc ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))
        ≤ ((n + 1 : ℕ) : ℝ) * (1 - a ^ 2) ^ 2 * x ^ (n + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) hpow
            (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (1 - a ^ 2) ^ 2 * (((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) := by ring
  have hw_nonneg : 0 ≤ areaBohrWeight m (areaBohrRadius k) := by
    rw [areaBohrWeight_def]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hthird_le : areaBohrWeight m (areaBohrRadius k) *
      (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) ≤
      (1 - a ^ 2) ^ 2 / 8 := by
    calc areaBohrWeight m (areaBohrRadius k) *
          (∑' n : ℕ,
            ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1)))
        ≤ areaBohrWeight m (areaBohrRadius k) * ((1 - a ^ 2) ^ 2 * (x / (1 - x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum3_le hw_nonneg
      _ = ((1 - x) ^ 2 / (8 * x)) * ((1 - a ^ 2) ^ 2 * (x / (1 - x) ^ 2)) := by
          rw [areaBohrWeight_def]
      _ = (1 - a ^ 2) ^ 2 / 8 := by field_simp [hx_pos.ne', h1mx_pos.ne']
  have hpoly : 1 - (a + (1 - a ^ 2) / 2 + (1 - a ^ 2) ^ 2 / 8) =
      (1 - a) ^ 3 * (3 + a) / 8 := by ring
  have hrem_nonneg : 0 ≤ (1 - a) ^ 3 * (3 + a) / 8 :=
    div_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)) (by norm_num)
  linarith [hfirst_split, htail_le, hthird_le, hpoly, hrem_nonneg]

/-- **Sharpness of the critical radius `areaBohrRadius k`**: for `1 ≤ k`, `1 ≤ m`, and every radius
`r ∈ (areaBohrRadius k, 1)`, there exist `f ∈ IsDiskSchur`, `ωk ∈ IsSchwarzOrder k`,
`ωm ∈ IsSchwarzOrder m`, and `z : ℂ` with `‖z‖ = r` for which all three series are summable and the
area-weighted Bohr functional strictly exceeds `1`. -/
theorem area_bohr_radius_sharp {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {r : ℝ}
    (hr : r ∈ Set.Ioo (areaBohrRadius k) 1) :
    ∃ f ωk ωm : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur f ∧ IsSchwarzOrder k ωk ∧ IsSchwarzOrder m ωm ∧ ‖z‖ = r ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖ωk z‖ ^ n) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ∧
        Summable (fun n : ℕ ↦
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) ∧
        1 < (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ωk z‖ ^ n) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) +
          areaBohrWeight m (areaBohrRadius k) *
            (∑' n : ℕ,
              ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) := by
  have hR := areaBohrRadius_mem_Ioo hk
  have hr_pos : 0 < r := hR.1.trans hr.1
  have hrk_gt : 1 / 3 < r ^ k := by linarith [one_lt_three_mul_pow_of_gt hk hr.1]
  have hrk_lt1 : r ^ k < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
  obtain ⟨a, -, hf, -, hgt⟩ := exists_diskMoebiusAdd_one_lt_bohrMajorantSum ⟨hrk_gt, hrk_lt1⟩
  have hnorm_z : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hz_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm_z]; exact hr.2
  have hωk := isSchwarzOrder_monomial k
  have hωm := isSchwarzOrder_monomial m
  obtain ⟨hs1, hs2, hs3⟩ := summable_area_bohr_series hf hk hm hωk hωm hz_ball
  refine ⟨diskMoebiusAdd a, fun w ↦ w ^ k, fun w ↦ w ^ m, (r : ℂ),
    hf, hωk, hωm, hnorm_z, hs1, hs2, hs3, ?_⟩
  have hnorm_ωk : ‖(r : ℂ) ^ k‖ = r ^ k := by rw [norm_pow, hnorm_z]
  rw [hnorm_ωk, ← bohrMajorantSum_def]
  have hcoef2_nn : 0 ≤ 1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) +
      r ^ k / (1 - r ^ k) :=
    add_nonneg (by positivity) (div_nonneg (pow_nonneg hr_pos.le k) (by linarith))
  have hsum2_nn : 0 ≤ ∑' n : ℕ,
      ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * (r ^ k) ^ (2 * (n + 1)) :=
    tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (pow_nonneg hr_pos.le k) _)
  have hw_nn : 0 ≤ areaBohrWeight m (areaBohrRadius k) := by
    rw [areaBohrWeight_def]
    exact div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (pow_pos hR.1 (2 * m))).le
  have hsum3_nn : 0 ≤ ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 *
        ‖(r : ℂ) ^ m‖ ^ (2 * (n + 1)) :=
    tsum_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (pow_nonneg (norm_nonneg _) _)
  linarith [mul_nonneg hcoef2_nn hsum2_nn, mul_nonneg hw_nn hsum3_nn]

/-- **Sharpness of the area weight `areaBohrWeight m (areaBohrRadius k)`**: for `1 ≤ k`, `1 ≤ m`,
and every weight `lam > areaBohrWeight m (areaBohrRadius k)`, there exist `f ∈ IsDiskSchur`,
`ωk ∈ IsSchwarzOrder k`, `ωm ∈ IsSchwarzOrder m`, and `z : ℂ` on the critical circle
`‖z‖ = areaBohrRadius k` for which all three series are summable and the `lam`-weighted Bohr
functional strictly exceeds `1`. -/
theorem area_bohr_weight_sharp {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {lam : ℝ}
    (hlam : areaBohrWeight m (areaBohrRadius k) < lam) :
    ∃ f ωk ωm : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur f ∧ IsSchwarzOrder k ωk ∧ IsSchwarzOrder m ωm ∧ ‖z‖ = areaBohrRadius k ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖ωk z‖ ^ n) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ∧
        Summable (fun n : ℕ ↦
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) ∧
        1 < (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ωk z‖ ^ n) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) +
          lam *
            (∑' n : ℕ,
              ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωm z‖ ^ (2 * (n + 1))) := by
  have hR := areaBohrRadius_mem_Ioo hk
  set s : ℝ := (areaBohrRadius k) ^ m
  have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hR.1 m, pow_lt_one₀ hR.1.le hR.2 (by omega)⟩
  have hs_sq : s ^ 2 = (areaBohrRadius k) ^ (2 * m) := by
    dsimp [s]; rw [← pow_mul, mul_comm]
  have hlam' : (1 - s ^ 2) ^ 2 / (8 * s ^ 2) < lam := by
    rwa [hs_sq, ← areaBohrWeight_def]
  obtain ⟨a, ha, hgt⟩ := exists_diskMoebiusAdd_weight_sharp hs_ioo hlam'
  have hf : IsDiskSchur (diskMoebiusAdd a) :=
    isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  have hωk := isSchwarzOrder_monomial k
  have hωm := isSchwarzOrder_monomial m
  have hnorm_z : ‖(areaBohrRadius k : ℂ)‖ = areaBohrRadius k := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR.1.le]
  have hz_ball : (areaBohrRadius k : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm_z]; exact hR.2
  obtain ⟨hs1, hs2, hs3⟩ := summable_area_bohr_series hf hk hm hωk hωm hz_ball
  refine ⟨diskMoebiusAdd a, fun w ↦ w ^ k, fun w ↦ w ^ m, (areaBohrRadius k : ℂ),
    hf, hωk, hωm, hnorm_z, hs1, hs2, hs3, ?_⟩
  have hnorm_ωk : ‖(areaBohrRadius k : ℂ) ^ k‖ = 1 / 3 := by
    rw [norm_pow, hnorm_z, areaBohrRadius_pow hk]
  have hnorm_ωm : ‖(areaBohrRadius k : ℂ) ^ m‖ = s := by
    rw [norm_pow, hnorm_z]
  simpa only [hnorm_ωk, hnorm_ωm] using hgt

/-! ### 3. Equal-order specialization, planar Dirichlet-area inequality, and Table 3 -/

/-- **Equal-order (`m = k`) area-weighted Bohr inequality**: for `1 ≤ k`, any two Schwarz functions
`ω₁, ω₂ ∈ IsSchwarzOrder k`, any `f ∈ IsDiskSchur`, and any `z : ℂ` with `‖z‖ ≤ areaBohrRadius k`,
the sharp area weight simplifies to `8 / 9`. -/
theorem area_bohr_equal_order {f ω₁ ω₂ : ℂ → ℂ} {k : ℕ}
    (hf : IsDiskSchur f) (hk : 1 ≤ k)
    (hω₁ : IsSchwarzOrder k ω₁) (hω₂ : IsSchwarzOrder k ω₂)
    {z : ℂ} (hz : ‖z‖ ≤ areaBohrRadius k) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ω₁ z‖ ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ω₁ z‖ / (1 - ‖ω₁ z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₁ z‖ ^ (2 * (n + 1))) +
      (8 / 9 : ℝ) *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₂ z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have h := area_bohr_inequality hf hk hk hω₁ hω₂ hz
  rwa [areaBohrWeight_self hk] at h

/-- For every `f ∈ IsDiskSchur` and `r ∈ [0, 1)`, both infinite series in the classical
Dirichlet-area refined Bohr inequality are summable. -/
theorem summable_theoC_area_bohr {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) ∧
      Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) :=
  ⟨hf.summable_norm_taylorCoeffZero_mul_pow hr,
    hf.summable_norm_taylorCoeffZero_add_sq_mul_pow hr 1⟩

/-- **Liu–Liu–Ponnusamy planar Dirichlet-area Bohr inequality**: for every `f ∈ IsDiskSchur` and
`r ∈ [0, 1 / 3]`,
`(∑' n, ‖a_n‖ * r ^ n) + (1 / (1 + ‖a_0‖) + r / (1 - r)) * (∑' n, ‖a_{n+1}‖ ^ 2 * r ^ (2 * (n + 1)))
  + (8 / 9) * (diskDirichletArea f r / Real.pi) ≤ 1`,
recovered from `area_bohr_equal_order` at `k = 1`, `ω₁ = ω₂ = id`, and `z = (r : ℂ)`. -/
theorem theoC_area_bohr {f : ℂ → ℂ} {r : ℝ}
    (hf : IsDiskSchur f) (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) +
      (8 / 9 : ℝ) * (diskDirichletArea f r / Real.pi) ≤ 1 := by
  have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
  have hz : ‖(r : ℂ)‖ ≤ areaBohrRadius 1 := by rw [hnorm, areaBohrRadius_one]; exact hr.2
  have h := area_bohr_equal_order hf le_rfl isSchwarzOrder_id isSchwarzOrder_id hz
  simp only [id_eq, hnorm] at h
  rwa [diskDirichletArea_div_pi_eq_tsum_succ hf.differentiableOn ⟨hr.1, by linarith [hr.2]⟩]

/-- **Sharpness of the radius `1 / 3` in the planar Dirichlet-area Bohr inequality**: for every
`r ∈ (1 / 3, 1)`, there exists `f ∈ IsDiskSchur` for which both series are summable and the
planar Dirichlet-area Bohr functional strictly exceeds `1`. -/
theorem theoC_area_bohr_radius_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ,
      IsDiskSchur f ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ∧
        1 < (∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) +
          (8 / 9 : ℝ) * (diskDirichletArea f r / Real.pi) := by
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨a, -, hf, -, hgt⟩ := exists_diskMoebiusAdd_one_lt_bohrMajorantSum hr
  obtain ⟨hs1, hs2⟩ := summable_theoC_area_bohr hf hr_ico
  refine ⟨diskMoebiusAdd a, hf, hs1, hs2, ?_⟩
  rw [← bohrMajorantSum_def]
  have hcoef2_nn : 0 ≤ 1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) + r / (1 - r) :=
    add_nonneg (by positivity) (div_nonneg hr_ico.1 (by linarith [hr.2]))
  have hsum2_nn : 0 ≤ ∑' n : ℕ,
      ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) :=
    tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr_ico.1 _)
  have harea_nn : 0 ≤ (8 / 9 : ℝ) * (diskDirichletArea (diskMoebiusAdd a) r / Real.pi) :=
    mul_nonneg (by norm_num) (div_nonneg (diskDirichletArea_nonneg _ _) Real.pi_pos.le)
  linarith [mul_nonneg hcoef2_nn hsum2_nn]

/-- **Sharpness of the constant `8 / 9` in the planar Dirichlet-area Bohr inequality**: for every
`lam > 8 / 9`, there exists `f ∈ IsDiskSchur` for which both series at `r = 1 / 3` are summable and
`(∑' n, ‖a_n‖ * (1 / 3) ^ n) + (1 / (1 + ‖a_0‖) + (1 / 3) / (1 - 1 / 3)) *
  (∑' n, ‖a_{n+1}‖ ^ 2 * (1 / 3) ^ (2 * (n + 1))) +
  lam * (diskDirichletArea f (1 / 3) / Real.pi) > 1`. -/
theorem theoC_area_bohr_weight_sharp {lam : ℝ} (hlam : 8 / 9 < lam) :
    ∃ f : ℂ → ℂ,
      IsDiskSchur f ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * (1 / 3 : ℝ) ^ n) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1))) ∧
        1 < (∑' n : ℕ, ‖taylorCoeffZero f n‖ * (1 / 3 : ℝ) ^ n) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + (1 / 3 : ℝ) / (1 - 1 / 3)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1))) +
          lam * (diskDirichletArea f (1 / 3) / Real.pi) := by
  have hs_ioo : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hs_ico : (1 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨hs_ioo.1.le, hs_ioo.2⟩
  have hlam' : (1 - (1 / 3 : ℝ) ^ 2) ^ 2 / (8 * (1 / 3 : ℝ) ^ 2) < lam := by linarith
  obtain ⟨a, ha, hgt⟩ := exists_diskMoebiusAdd_weight_sharp hs_ioo hlam'
  have hf : IsDiskSchur (diskMoebiusAdd a) :=
    isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  obtain ⟨hs1, hs2⟩ := summable_theoC_area_bohr hf hs_ico
  refine ⟨diskMoebiusAdd a, hf, hs1, hs2, ?_⟩
  rwa [diskDirichletArea_div_pi_eq_tsum_succ hf.differentiableOn hs_ico]

/-- Explicit `(m, k) = (2, 1)` area-weighted Bohr inequality on `‖z‖ ≤ 1 / 3` with sharp weight
`800 / 81`. -/
theorem area_bohr_table3_two_one {f ω₁ ω₂ : ℂ → ℂ}
    (hf : IsDiskSchur f) (hω₁ : IsSchwarzOrder 1 ω₁) (hω₂ : IsSchwarzOrder 2 ω₂)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ω₁ z‖ ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ω₁ z‖ / (1 - ‖ω₁ z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₁ z‖ ^ (2 * (n + 1))) +
      (800 / 81 : ℝ) *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₂ z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have hz' : ‖z‖ ≤ areaBohrRadius 1 := by rwa [areaBohrRadius_one]
  have h := area_bohr_inequality hf le_rfl (by omega : 1 ≤ 2) hω₁ hω₂ hz'
  rwa [areaBohrWeight_two_areaBohrRadius_one] at h

/-- Explicit `(m, k) = (1, 2)` area-weighted Bohr inequality on `‖z‖ ≤ 1 / Real.sqrt 3` with sharp
weight `1 / 6`. -/
theorem area_bohr_table3_one_two {f ω₂ ω₁ : ℂ → ℂ}
    (hf : IsDiskSchur f) (hω₂ : IsSchwarzOrder 2 ω₂) (hω₁ : IsSchwarzOrder 1 ω₁)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / Real.sqrt 3) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ω₂ z‖ ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ω₂ z‖ / (1 - ‖ω₂ z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₂ z‖ ^ (2 * (n + 1))) +
      (1 / 6 : ℝ) *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₁ z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have hz' : ‖z‖ ≤ areaBohrRadius 2 := by rwa [areaBohrRadius_two]
  have h := area_bohr_inequality hf (by omega : 1 ≤ 2) le_rfl hω₂ hω₁ hz'
  rwa [areaBohrWeight_one_areaBohrRadius_two] at h

/-- Explicit `(m, k) = (2, 2)` area-weighted Bohr inequality on `‖z‖ ≤ 1 / Real.sqrt 3` with sharp
weight `8 / 9`. -/
theorem area_bohr_table3_two_two {f ω₁ ω₂ : ℂ → ℂ}
    (hf : IsDiskSchur f) (hω₁ : IsSchwarzOrder 2 ω₁) (hω₂ : IsSchwarzOrder 2 ω₂)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / Real.sqrt 3) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ω₁ z‖ ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ω₁ z‖ / (1 - ‖ω₁ z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₁ z‖ ^ (2 * (n + 1))) +
      (8 / 9 : ℝ) *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₂ z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have hz' : ‖z‖ ≤ areaBohrRadius 2 := by rwa [areaBohrRadius_two]
  exact area_bohr_equal_order hf (by omega : 1 ≤ 2) hω₁ hω₂ hz'

/-- Explicit `(m, k) = (1, 3)` area-weighted Bohr inequality on `‖z‖ ≤ 1 / 3 ^ (1 / 3)` with sharp
weight `(3 - 3 ^ (1 / 3)) ^ 2 / (24 * 3 ^ (1 / 3))`. -/
theorem area_bohr_table3_one_three {f ω₃ ω₁ : ℂ → ℂ}
    (hf : IsDiskSchur f) (hω₃ : IsSchwarzOrder 3 ω₃) (hω₁ : IsSchwarzOrder 1 ω₁)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / 3)) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ω₃ z‖ ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ω₃ z‖ / (1 - ‖ω₃ z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₃ z‖ ^ (2 * (n + 1))) +
      ((3 - (3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 / (24 * (3 : ℝ) ^ ((1 : ℝ) / 3))) *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₁ z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have hz' : ‖z‖ ≤ areaBohrRadius 3 := by rwa [areaBohrRadius_three]
  have h := area_bohr_inequality hf (by omega : 1 ≤ 3) le_rfl hω₃ hω₁ hz'
  rwa [areaBohrWeight_one_areaBohrRadius_three] at h

/-- Explicit `(m, k) = (2, 3)` area-weighted Bohr inequality on `‖z‖ ≤ 1 / 3 ^ (1 / 3)` with sharp
weight `(9 - 3 ^ (2 / 3)) ^ 2 / (72 * 3 ^ (2 / 3))`. -/
theorem area_bohr_table3_two_three {f ω₃ ω₂ : ℂ → ℂ}
    (hf : IsDiskSchur f) (hω₃ : IsSchwarzOrder 3 ω₃) (hω₂ : IsSchwarzOrder 2 ω₂)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / 3)) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ‖ω₃ z‖ ^ n) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ω₃ z‖ / (1 - ‖ω₃ z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₃ z‖ ^ (2 * (n + 1))) +
      ((9 - (3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (72 * (3 : ℝ) ^ ((2 : ℝ) / 3))) *
        (∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ω₂ z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have hz' : ‖z‖ ≤ areaBohrRadius 3 := by rwa [areaBohrRadius_three]
  have h := area_bohr_inequality hf (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) hω₃ hω₂ hz'
  rwa [areaBohrWeight_two_areaBohrRadius_three] at h

/-! ### 4. Intended-domain joint non-degenerate non-vacuity witness -/

/-- Concrete intended-domain joint non-vacuity witness: the non-constant, non-polynomial Möbius
automorphism `diskMoebiusAdd (1 / 3)` and the genuinely non-monomial Blaschke products
`schwarzBlaschke 1 (1 / 2)` and `schwarzBlaschke 2 (1 / 2)` at the nonzero interior point
`z₀ = (1 / 4 : ℂ)` simultaneously satisfy every hypothesis and critical-radius bound across all six
main theorems of the paper. -/
theorem joint_nondegenerate_witness_spec :
    let f : ℂ → ℂ := diskMoebiusAdd (1 / 3)
    let ω₁ : ℂ → ℂ := schwarzBlaschke 1 (1 / 2)
    let ω₂ : ℂ → ℂ := schwarzBlaschke 2 (1 / 2)
    let z₀ : ℂ := (1 / 4 : ℂ)
    IsDiskSchur f ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
      deriv f 0 ≠ 0 ∧
      (∀ n : ℕ, taylorCoeffZero f n ≠ 0) ∧
      IsSchwarzOrder 1 ω₁ ∧
      IsSchwarzOrder 2 ω₂ ∧
      (¬ ∃ c : ℂ, Set.EqOn ω₁ (fun z ↦ c * z) (Metric.ball 0 1)) ∧
      (¬ ∃ c : ℂ, Set.EqOn ω₂ (fun z ↦ c * z ^ 2) (Metric.ball 0 1)) ∧
      0 < ‖z₀‖ ∧
      ‖z₀‖ ≤ areaBohrRadius 1 ∧
      ‖z₀‖ ≤ improvedBohrRadius 1 1 ∧
      ‖z₀‖ ≤ improvedRogosinskiRadius 2 1 1 ∧
      ‖z₀‖ ≤ improvedBohrSqRadius 1 1 ∧
      ‖z₀‖ ≤ refinedBohrRadius 1 1 1 ∧
      ‖z₀‖ ≤ refinedBohrSqRadius 1 1 1 := by
  dsimp only
  have hnorm_z : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have himp : (1 / 4 : ℝ) ≤ improvedBohrRadius 1 1 := by
    by_contra hlt
    push Not at hlt
    have hpos := improvedBohrEq_pos_of_gt le_rfl le_rfl ⟨hlt, by norm_num⟩
    rw [improvedBohrEq_def] at hpos
    norm_num at hpos
  refine ⟨isDiskSchur_diskMoebiusAdd (by norm_num),
    fun w hw ↦ mem_ball_zero_iff.mp (mapsTo_ball_diskMoebiusAdd (by norm_num) hw),
    ?_, ?_,
    isSchwarzOrder_schwarzBlaschke (by norm_num),
    isSchwarzOrder_schwarzBlaschke (by norm_num),
    ?_,
    not_exists_const_mul_pow_eqOn_schwarzBlaschke (m := 2) (a := 1 / 2) (by norm_num),
    by rw [hnorm_z]; norm_num,
    by rw [hnorm_z, areaBohrRadius_one]; norm_num,
    by rw [hnorm_z]; exact himp,
    ?_,
    by rw [hnorm_z]; exact himp.trans (improvedBohrRadius_lt_improvedBohrSqRadius le_rfl le_rfl).le,
    ?_, ?_⟩
  · rw [deriv_diskMoebiusAdd (by simp)]
    norm_num
  · intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [taylorCoeffZero_diskMoebiusAdd_zero]
      norm_num
    · apply norm_ne_zero_iff.mp
      rw [norm_taylorCoeffZero_diskMoebiusAdd_succ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hn0)]
      positivity
  · rintro ⟨c, hc⟩
    exact not_eqOn_schwarzBlaschke_const_mul_pow (m := 1) (a := 1 / 2) (by norm_num) c
      (hc.trans fun z _ ↦ by rw [pow_one])
  · rw [hnorm_z]
    by_contra hlt
    push Not at hlt
    have hgt := one_half_lt_improvedRogosinskiSum_of_gt (by omega : 1 ≤ 2) le_rfl le_rfl
      ⟨hlt, by norm_num⟩
    rw [improvedRogosinskiSum_def] at hgt
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)] at hgt
    norm_num at hgt
  · rw [hnorm_z]
    by_contra hlt
    push Not at hlt
    have hpos := refinedBohrEq_pos_of_gt le_rfl le_rfl le_rfl ⟨hlt, by norm_num⟩
    rw [refinedBohrEq_def] at hpos
    norm_num at hpos
  · rw [hnorm_z]
    by_contra hlt
    push Not at hlt
    have hpos := refinedBohrSqEq_pos_of_gt le_rfl le_rfl le_rfl ⟨hlt, by norm_num⟩
    rw [refinedBohrSqEq_def] at hpos
    norm_num at hpos

/-- Existence of a genuine non-constant, non-polynomial Schur function `f`, genuinely non-monomial
Schwarz functions `ω₁ ∈ IsSchwarzOrder 1` and `ω₂ ∈ IsSchwarzOrder 2`, and a nonzero interior point
`z₀` lying inside the closed critical disk of every main theorem in the paper. -/
theorem exists_joint_nondegenerate_witness :
    ∃ (f ω₁ ω₂ : ℂ → ℂ) (z₀ : ℂ),
      IsDiskSchur f ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
        deriv f 0 ≠ 0 ∧
        (∀ n : ℕ, taylorCoeffZero f n ≠ 0) ∧
        IsSchwarzOrder 1 ω₁ ∧
        IsSchwarzOrder 2 ω₂ ∧
        (¬ ∃ c : ℂ, Set.EqOn ω₁ (fun z ↦ c * z) (Metric.ball 0 1)) ∧
        (¬ ∃ c : ℂ, Set.EqOn ω₂ (fun z ↦ c * z ^ 2) (Metric.ball 0 1)) ∧
        0 < ‖z₀‖ ∧
        ‖z₀‖ ≤ areaBohrRadius 1 ∧
        ‖z₀‖ ≤ improvedBohrRadius 1 1 ∧
        ‖z₀‖ ≤ improvedRogosinskiRadius 2 1 1 ∧
        ‖z₀‖ ≤ improvedBohrSqRadius 1 1 ∧
        ‖z₀‖ ≤ refinedBohrRadius 1 1 1 ∧
        ‖z₀‖ ≤ refinedBohrSqRadius 1 1 1 :=
  ⟨diskMoebiusAdd (1 / 3), schwarzBlaschke 1 (1 / 2), schwarzBlaschke 2 (1 / 2), (1 / 4 : ℂ),
    joint_nondegenerate_witness_spec⟩

end Papers.arxiv_2504_19133
