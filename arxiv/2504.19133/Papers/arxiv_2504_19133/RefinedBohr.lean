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

public import Papers.arxiv_2504_19133.Defs
public import Papers.arxiv_2504_19133.Lemmas
public import Papers.arxiv_2504_19133.Roots

/-!
# Sharp Refined Bohr Inequalities for Multiple Schwarz Functions

Complete formalization (under standard Lean axioms) of the refined Bohr inequalities involving
multiple higher-order
Schwarz functions from `arXiv:2504.19133` (*The Bohr's Phenomenon involving multiple Schwarz
functions*, V. Allu, R. Biswas, R. Mandal): Theorem 3.1 (`\label{Th1}`), Remark 3.1, and
Liu–Liu–Ponnusamy's Theorem A, together with Theorem 3.2 (`\label{Th2}`), Remark 3.2, and
Liu–Liu–Ponnusamy's Theorem B.

## Main declarations

- **Series summability**:
  - `Papers.arxiv_2504_19133.summable_refined_bohr_series`,
    `Papers.arxiv_2504_19133.summable_theoA_refined_bohr`.
- **Sharp refined Bohr inequality (`\label{Th1}`, Remark 3.1, and Theorem A)**:
  - `Papers.arxiv_2504_19133.refined_bohr_inequality`,
    `Papers.arxiv_2504_19133.refined_bohr_sharp`.
  - `Papers.arxiv_2504_19133.refined_bohr_inequality_pm_id`,
    `Papers.arxiv_2504_19133.refined_bohr_inequality_one_id`.
  - `Papers.arxiv_2504_19133.theoA_refined_bohr_schur`,
    `Papers.arxiv_2504_19133.theoA_refined_bohr`,
    `Papers.arxiv_2504_19133.theoA_refined_bohr_sharp`.
- **Sharp squared refined Bohr inequality (`\label{Th2}`, Remark 3.2, and Theorem B)**:
  - `Papers.arxiv_2504_19133.refined_bohr_sq_inequality`,
    `Papers.arxiv_2504_19133.refined_bohr_sq_sharp`.
  - `Papers.arxiv_2504_19133.refined_bohr_sq_inequality_pm_id`,
    `Papers.arxiv_2504_19133.refined_bohr_sq_inequality_one_id`.
  - `Papers.arxiv_2504_19133.theoB_refined_bohr_sq`,
    `Papers.arxiv_2504_19133.theoB_refined_bohr_sq_sharp`.

## Source correspondence

Corresponds to `P10_Allu-Biswas-Mandal.tex`:
- Section 1, Theorem A (lines 113–116) and Remark 3.1(iii) (line 200):
  `Papers.arxiv_2504_19133.summable_theoA_refined_bohr`,
  `Papers.arxiv_2504_19133.theoA_refined_bohr`,
  `Papers.arxiv_2504_19133.theoA_refined_bohr_schur`,
  `Papers.arxiv_2504_19133.theoA_refined_bohr_sharp`.
- Section 1, Theorem B (lines 117–119) and Remark 3.2(iii) (line 280):
  `Papers.arxiv_2504_19133.theoB_refined_bohr_sq`,
  `Papers.arxiv_2504_19133.theoB_refined_bohr_sq_sharp` (with critical radius
  `refinedBohrSqRadius 1 1 1` characterized as the unique positive root of
  `1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0` by
  `Papers.arxiv_2504_19133.existsUnique_pos_refinedBohrSqRadius_one_one_one_poly` in
  `Roots.lean`).
- Section 3, Theorem 3.1 (`\label{Th1}`, `\label{f3}`, `\label{f1}`, `\label{f4}`, `\label{f2}`,
  lines 143–194):
  `Papers.arxiv_2504_19133.summable_refined_bohr_series`,
  `Papers.arxiv_2504_19133.refined_bohr_inequality`,
  `Papers.arxiv_2504_19133.refined_bohr_sharp` (together with
  `Papers.arxiv_2504_19133.refinedBohrRadius_le_bohrAuxRootOne` in `Roots.lean`).
- Section 3, Remark 3.1(i)–(ii) (lines 195–199):
  `Papers.arxiv_2504_19133.refined_bohr_inequality_pm_id`,
  `Papers.arxiv_2504_19133.refined_bohr_inequality_one_id`.
- Section 3, Theorem 3.2 (`\label{Th2}`, `\label{f5}`, lines 239–274):
  `Papers.arxiv_2504_19133.refined_bohr_sq_inequality`,
  `Papers.arxiv_2504_19133.refined_bohr_sq_sharp`.
- Section 3, Remark 3.2(i)–(ii) (lines 275–279):
  `Papers.arxiv_2504_19133.refined_bohr_sq_inequality_pm_id`,
  `Papers.arxiv_2504_19133.refined_bohr_sq_inequality_one_id`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2504_19133

/-! ### 1. Series summability, Schwarz–Pick–tail estimates, and Möbius evaluation helpers -/

/-- For every `f ∈ IsDiskSchur`, `1 ≤ k`, `ωk ∈ IsSchwarzOrder k`, and `z ∈ Metric.ball (0 : ℂ) 1`,
both infinite Taylor series `∑' n, ‖a_{n+2}‖ * ‖ωk z‖ ^ (n + 2)` and
`∑' n, ‖a_{n+1}‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))` are summable. -/
theorem summable_refined_bohr_series {f ωk : ℂ → ℂ} {k : ℕ}
    (hf : IsDiskSchur f) (hk : 1 ≤ k) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) ∧
      Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) := by
  have hωkz : ‖ωk z‖ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_ball_zero_iff.mp (hωk.mapsTo_ball hk hz)⟩
  exact ⟨hf.summable_norm_taylorCoeffZero_add_mul_pow hωkz 2,
    hf.summable_norm_taylorCoeffZero_add_sq_mul_pow hωkz 1⟩

/-- For every holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` and every
`z ∈ Metric.ball (0 : ℂ) 1`, both infinite Taylor series `∑' n, ‖a_{n+2}‖ * ‖z‖ ^ (n + 2)` and
`∑' n, ‖a_{n+1}‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))` are summable. -/
theorem summable_theoA_refined_bohr {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) ∧
      Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) := by
  have hschur : IsDiskSchur f := isDiskSchur_iff.mpr ⟨hf, fun w hw ↦ (hlt w hw).le⟩
  simpa using summable_refined_bohr_series hschur le_rfl isSchwarzOrder_id hz

private lemma norm_comp_le_moebius_pow {f ωm : ℂ → ℂ} {m : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f (ωm z)‖ ≤ (‖taylorCoeffZero f 0‖ + ‖z‖ ^ m) / (1 + ‖taylorCoeffZero f 0‖ * ‖z‖ ^ m) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [taylorCoeffZero_zero]
  exact (pick_schwarz_lemma hf (hωm.mapsTo_ball hm hz)).trans
    (moebius_real_mono (norm_nonneg _) (hf.norm_le_one h0) (norm_nonneg _) (hωm.norm_le_pow hz))

private lemma norm_mul_deriv_comp_le {f ωm ωp : ℂ → ℂ} {m p : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m)
    (hωm : IsSchwarzOrder m ωm) (hωp : IsSchwarzOrder p ωp)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ωp z‖ * ‖deriv f (ωm z)‖ ≤
      (‖z‖ ^ p / (1 - ‖z‖ ^ (2 * m))) * (1 - ‖f (ωm z)‖ ^ 2) := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hωmz : ωm z ∈ Metric.ball (0 : ℂ) 1 := hωm.mapsTo_ball hm hz
  have hωm_sq : ‖ωm z‖ ^ 2 ≤ r ^ (2 * m) :=
    (pow_le_pow_left₀ (norm_nonneg _) (hωm.norm_le_pow hz) 2).trans_eq
      (by rw [← pow_mul, mul_comm])
  have h1r2m : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hc_nn : 0 ≤ 1 - ‖f (ωm z)‖ ^ 2 := by
    have hfn := hf.norm_le_one hωmz
    nlinarith [norm_nonneg (f (ωm z))]
  have hderiv : ‖deriv f (ωm z)‖ ≤ (1 - ‖f (ωm z)‖ ^ 2) / (1 - r ^ (2 * m)) :=
    (hf.norm_deriv_le hωmz).trans (div_le_div_of_nonneg_left hc_nn h1r2m (by linarith))
  calc ‖ωp z‖ * ‖deriv f (ωm z)‖
      ≤ r ^ p * ((1 - ‖f (ωm z)‖ ^ 2) / (1 - r ^ (2 * m))) :=
        mul_le_mul (hωp.norm_le_pow hz) hderiv (norm_nonneg _) (pow_nonneg hr0 p)
    _ = (r ^ p / (1 - r ^ (2 * m))) * (1 - ‖f (ωm z)‖ ^ 2) := by ring

private lemma refined_bohr_tail_comp_le {f ωk : ℂ → ℂ} {k : ℕ}
    (hf : IsDiskSchur f) (hk : 1 ≤ k) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * ‖z‖ ^ (2 * k) / (1 - ‖z‖ ^ k) := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  set s : ℝ := ‖ωk z‖
  have hs_Ico : s ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_ball_zero_iff.mp (hωk.mapsTo_ball hk hz)⟩
  have hs_le : s ≤ r ^ k := hωk.norm_le_pow hz
  have hs2_le : s ^ 2 ≤ r ^ (2 * k) :=
    (pow_le_pow_left₀ hs_Ico.1 hs_le 2).trans_eq (by rw [← pow_mul, mul_comm])
  have h1rk : 0 < 1 - r ^ k := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have ha0_le : ‖taylorCoeffZero f 0‖ ≤ 1 := hf.norm_taylorCoeffZero_le_one 0
  have h1a2 : 0 ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2 := by
    nlinarith [norm_nonneg (taylorCoeffZero f 0)]
  refine (hf.refined_bohr_tail_two_le hs_Ico).trans ?_
  rw [div_le_div_iff₀ (sub_pos.mpr hs_Ico.2) h1rk]
  have hnum : (1 - ‖taylorCoeffZero f 0‖ ^ 2) * s ^ 2 ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r ^ (2 * k) :=
    mul_le_mul_of_nonneg_left hs2_le h1a2
  have hnn : 0 ≤ (1 - ‖taylorCoeffZero f 0‖ ^ 2) * s ^ 2 :=
    mul_nonneg h1a2 (sq_nonneg s)
  nlinarith

private lemma exists_mem_Ioo_zero_one_pos_of_continuousAt_one {g : ℝ → ℝ}
    (hcont : ContinuousAt g 1) (hpos : 0 < g 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 0 < g a := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (g 1 / 2) (half_pos hpos)
  set a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hdist : dist a 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [ha_mem.2])]
    have hge : 1 - δ / 2 ≤ a := le_max_right _ _
    linarith
  have hclose := hball hdist
  rw [Real.dist_eq, abs_lt] at hclose
  exact ⟨a, ha_mem, by linarith⟩

private lemma diskMoebiusAdd_monomial_eval {m p k : ℕ} {a r : ℝ}
    (hk : 1 ≤ k) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖diskMoebiusAdd a ((r : ℂ) ^ m)‖ = (a + r ^ m) / (1 + a * r ^ m) ∧
      ‖(r : ℂ) ^ p‖ * ‖deriv (diskMoebiusAdd a) ((r : ℂ) ^ m)‖ =
        (1 - a ^ 2) * r ^ p / (1 + a * r ^ m) ^ 2 ∧
      (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ‖(r : ℂ) ^ k‖ ^ (n + 2)) +
        (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) +
            ‖(r : ℂ) ^ k‖ / (1 - ‖(r : ℂ) ^ k‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 *
            ‖(r : ℂ) ^ k‖ ^ (2 * (n + 1))) =
        (1 - a ^ 2) * r ^ (2 * k) / (1 - r ^ k) := by
  have hnorm_pow : ∀ j : ℕ, ‖(r : ℂ) ^ j‖ = r ^ j := fun j ↦ by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hden_pos : 0 < 1 + a * r ^ m := by
    have := pow_nonneg hr.1.le m
    nlinarith [ha.1]
  have ha2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  refine ⟨?_, ?_, ?_⟩
  · have hcast : diskMoebiusAdd a ((r : ℂ) ^ m) =
        (((a + r ^ m) / (1 + a * r ^ m) : ℝ) : ℂ) := by
      rw [diskMoebiusAdd_apply]; push_cast; rfl
    have hval_nn : 0 ≤ (a + r ^ m) / (1 + a * r ^ m) :=
      div_nonneg (add_nonneg ha.1.le (pow_nonneg hr.1.le m)) hden_pos.le
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hval_nn]
  · have hden_c : 1 + (a : ℂ) * (r : ℂ) ^ m ≠ 0 := by
      have hc : 1 + (a : ℂ) * (r : ℂ) ^ m = ((1 + a * r ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hc]
      exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hd_cast : deriv (diskMoebiusAdd a) ((r : ℂ) ^ m) =
        (((1 - a ^ 2) / (1 + a * r ^ m) ^ 2 : ℝ) : ℂ) := by
      rw [deriv_diskMoebiusAdd hden_c]; push_cast; rfl
    rw [hnorm_pow p, hd_cast, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ha2_nn (sq_nonneg _))]
    ring
  · simp_rw [hnorm_pow k]
    have hrk_Ico : r ^ k ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨pow_nonneg hr.1.le k, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
    rw [refined_bohr_tail_two_diskMoebiusAdd_eq ⟨ha.1.le, ha.2⟩ hrk_Ico,
      taylorCoeffZero_diskMoebiusAdd_zero, Complex.norm_real, Real.norm_of_nonneg ha.1.le,
      ← pow_mul, mul_comm k 2]

private lemma diskMoebiusAdd_sharpness_witness {k : ℕ} {a r : ℝ}
    (hk : 1 ≤ k) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsDiskSchur (diskMoebiusAdd a) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖diskMoebiusAdd a w‖ < 1) ∧
      ‖(r : ℂ)‖ = r ∧
      Summable (fun n : ℕ ↦
        ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ‖(r : ℂ) ^ k‖ ^ (n + 2)) ∧
      Summable (fun n : ℕ ↦
        ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * ‖(r : ℂ) ^ k‖ ^ (2 * (n + 1))) := by
  have hz_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hz_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr.2
  have hf : IsDiskSchur (diskMoebiusAdd a) :=
    isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  have hmaps := mapsTo_ball_diskMoebiusAdd (a := a) ⟨by linarith [ha.1], ha.2⟩
  have hsum := summable_refined_bohr_series hf hk (isSchwarzOrder_monomial k) hz_ball
  exact ⟨hf, fun w hw ↦ mem_ball_zero_iff.mp (hmaps hw), hz_norm, hsum.1, hsum.2⟩

/-! ### 2. Theorem 3.1 (`\label{Th1}`), Remark 3.1, and Theorem A -/

/-- **Sharp refined Bohr inequality for multiple Schwarz functions**: for every
`f ∈ IsDiskSchur`, `1 ≤ m`, `1 ≤ p`, `1 ≤ k`, `ωm ∈ IsSchwarzOrder m`, `ωp ∈ IsSchwarzOrder p`,
`ωk ∈ IsSchwarzOrder k`, and `z : ℂ` with `‖z‖ ≤ refinedBohrRadius m p k`,
`‖f (ωm z)‖ + ‖ωp z‖ * ‖deriv f (ωm z)‖ + (∑' n, ‖a_{n+2}‖ * ‖ωk z‖ ^ (n + 2)) +
  (1 / (1 + ‖a_0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) * (∑' n, ‖a_{n+1}‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1)))
  ≤ 1`. -/
theorem refined_bohr_inequality {f ωm ωp ωk : ℂ → ℂ} {m p k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωp : IsSchwarzOrder p ωp) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ ≤ refinedBohrRadius m p k) :
    ‖f (ωm z)‖ + ‖ωp z‖ * ‖deriv f (ωm z)‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ≤ 1 := by
  set r : ℝ := ‖z‖
  set a : ℝ := ‖taylorCoeffZero f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_aux : r ≤ bohrAuxRootOne m p := hz.trans (refinedBohrRadius_le_bohrAuxRootOne hm hp hk)
  have hr1 : r < 1 := hz.trans_lt (refinedBohrRadius_mem_Ioo hm hp hk).2
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := hf.norm_taylorCoeffZero_le_one 0
  have h1r2m : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have h1rk : 0 < 1 - r ^ k := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have h1rm_nn : 0 ≤ 1 - r ^ m := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
  set α : ℝ := r ^ p / (1 - r ^ (2 * m))
  have hα0 : 0 ≤ α := div_nonneg (pow_nonneg hr0 p) h1r2m.le
  have hα_half : α ≤ 1 / 2 := pow_div_one_sub_pow_le_one_half hm hp ⟨hr0, hr_aux⟩
  set t₂ : ℝ := (a + r ^ m) / (1 + a * r ^ m)
  have ht12 : ‖f (ωm z)‖ ≤ t₂ := norm_comp_le_moebius_pow hf hm hωm hz_ball
  have ht2_le1 : t₂ ≤ 1 := moebius_real_le_one ha0 ha1 (pow_nonneg hr0 m) (pow_le_one₀ hr0 hr1.le)
  have hquad := quad_majorant_mono hα0 hα_half ht12 ht2_le1
  have hderiv := norm_mul_deriv_comp_le hf hm hωm hωp hz_ball
  have htail := refined_bohr_tail_comp_le hf hk hωk hz_ball
  have h1arm_pos : 0 < 1 + a * r ^ m := by have := pow_nonneg hr0 m; nlinarith
  have h1rm_pos : 0 < 1 + r ^ m := by have := pow_nonneg hr0 m; linarith
  set G₁ : ℝ := (1 + a) * r ^ p / (1 + a * r ^ m) +
    (1 + a) * (1 + a * r ^ m) * r ^ (2 * k) / (1 - r ^ k) - (1 - r ^ m)
  have halg : t₂ + α * (1 - t₂ ^ 2) + (1 - a ^ 2) * r ^ (2 * k) / (1 - r ^ k) =
      1 + (1 - a) / (1 + a * r ^ m) * G₁ := by
    dsimp [t₂, α, G₁]
    have hr2m_eq : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hr2m_eq]
    have h1r2m_ne : 1 - (r ^ m) ^ 2 ≠ 0 := by rw [← hr2m_eq]; exact h1r2m.ne'
    field_simp [h1arm_pos.ne', h1r2m_ne, h1rk.ne']
    ring
  have hterm1 : (1 + a) * r ^ p / (1 + a * r ^ m) ≤ 2 * r ^ p / (1 + r ^ m) := by
    rw [div_le_div_iff₀ h1arm_pos h1rm_pos]
    have hfac : 0 ≤ (1 - a) * (1 - r ^ m) * r ^ p :=
      mul_nonneg (mul_nonneg (by linarith) h1rm_nn) (pow_nonneg hr0 p)
    nlinarith
  have hterm2 : (1 + a) * (1 + a * r ^ m) * r ^ (2 * k) / (1 - r ^ k) ≤
      2 * r ^ (2 * k) * (1 + r ^ m) / (1 - r ^ k) := by
    refine div_le_div_of_nonneg_right ?_ h1rk.le
    have hprod : (1 + a) * (1 + a * r ^ m) ≤ 2 * (1 + r ^ m) :=
      mul_le_mul (by linarith) (by nlinarith [pow_nonneg hr0 m]) h1arm_pos.le two_pos.le
    exact (mul_le_mul_of_nonneg_right hprod (pow_nonneg hr0 (2 * k))).trans_eq (by ring)
  have hG1_le : G₁ ≤ refinedBohrEq m p k r := by
    rw [refinedBohrEq_def]; dsimp [G₁]; linarith
  have hG1_nonpos : G₁ ≤ 0 := hG1_le.trans (refinedBohrEq_nonpos_of_le hm hp hk ⟨hr0, hz⟩)
  have hrem_nonpos : (1 - a) / (1 + a * r ^ m) * G₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) h1arm_pos.le) hG1_nonpos
  linarith

private lemma exists_diskMoebiusAdd_refined_bohr_gt_one {m p k : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k)
    {r : ℝ} (hr : r ∈ Set.Ioo (refinedBohrRadius m p k) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 < ‖diskMoebiusAdd a ((r : ℂ) ^ m)‖ +
        ‖(r : ℂ) ^ p‖ * ‖deriv (diskMoebiusAdd a) ((r : ℂ) ^ m)‖ +
        (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ‖(r : ℂ) ^ k‖ ^ (n + 2)) +
        (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) +
            ‖(r : ℂ) ^ k‖ / (1 - ‖(r : ℂ) ^ k‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 *
            ‖(r : ℂ) ^ k‖ ^ (2 * (n + 1))) := by
  have hr_pos : 0 < r := (refinedBohrRadius_mem_Ioo hm hp hk).1.trans hr.1
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr.2⟩
  have h1rm_pos : 0 < 1 + r ^ m := by have := pow_nonneg hr_pos.le m; linarith
  have h1rk_pos : 0 < 1 - r ^ k := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr.2 (by omega))
  let g : ℝ → ℝ := fun a ↦
    (1 + a) * r ^ p / (1 + a * r ^ m) ^ 2 +
      (1 + a) * r ^ (2 * k) / (1 - r ^ k) - (1 - r ^ m) / (1 + a * r ^ m)
  have hcont : ContinuousAt g 1 := by
    refine ContinuousAt.sub
      (ContinuousAt.add
        (ContinuousAt.div (by fun_prop) (by fun_prop)
          (by rw [one_mul]; exact pow_ne_zero 2 h1rm_pos.ne'))
        (ContinuousAt.div (by fun_prop) (by fun_prop) h1rk_pos.ne'))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [one_mul]; exact h1rm_pos.ne'))
  have hg1_pos : 0 < g 1 := by
    have hg1_eq : g 1 = refinedBohrEq m p k r / (1 + r ^ m) := by
      dsimp [g]; rw [refinedBohrEq_def, one_mul]
      field_simp [h1rm_pos.ne', h1rk_pos.ne']; ring
    rw [hg1_eq]
    exact div_pos (refinedBohrEq_pos_of_gt hm hp hk hr) h1rm_pos
  obtain ⟨a, ha, hga_pos⟩ := exists_mem_Ioo_zero_one_pos_of_continuousAt_one hcont hg1_pos
  obtain ⟨heval1, heval2, heval3⟩ := diskMoebiusAdd_monomial_eval (m := m) (p := p) hk ha hr_Ioo
  have h1arm_pos : 0 < 1 + a * r ^ m := by
    have := pow_nonneg hr_pos.le m
    nlinarith [ha.1]
  refine ⟨a, ha, ?_⟩
  rw [add_assoc (‖diskMoebiusAdd a ((r : ℂ) ^ m)‖ + _), heval1, heval2, heval3]
  have hid : (a + r ^ m) / (1 + a * r ^ m) + (1 - a ^ 2) * r ^ p / (1 + a * r ^ m) ^ 2 +
      (1 - a ^ 2) * r ^ (2 * k) / (1 - r ^ k) = 1 + (1 - a) * g a := by
    dsimp [g]
    field_simp [h1arm_pos.ne', h1rk_pos.ne']
    ring
  rw [hid]
  nlinarith [mul_pos (show 0 < 1 - a by linarith [ha.2]) hga_pos]

/-- **Sharpness of `refinedBohrRadius m p k`**: for `1 ≤ m`, `1 ≤ p`, `1 ≤ k`, and every radius
`r ∈ (refinedBohrRadius m p k, 1)`, there exist `f ∈ IsDiskSchur` mapping `Metric.ball (0 : ℂ) 1`
strictly into itself, `ωm ∈ IsSchwarzOrder m`, `ωp ∈ IsSchwarzOrder p`, `ωk ∈ IsSchwarzOrder k`,
and `z : ℂ` with `‖z‖ = r` for which both infinite series are summable and the refined Bohr
functional strictly exceeds `1`. -/
theorem refined_bohr_sharp {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k)
    {r : ℝ} (hr : r ∈ Set.Ioo (refinedBohrRadius m p k) 1) :
    ∃ f ωm ωp ωk : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur f ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
        IsSchwarzOrder m ωm ∧
        IsSchwarzOrder p ωp ∧
        IsSchwarzOrder k ωk ∧
        ‖z‖ = r ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ∧
        1 < ‖f (ωm z)‖ + ‖ωp z‖ * ‖deriv f (ωm z)‖ +
          (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) := by
  obtain ⟨a, ha, hgt⟩ := exists_diskMoebiusAdd_refined_bohr_gt_one hm hp hk hr
  have hr_pos : 0 < r := (refinedBohrRadius_mem_Ioo hm hp hk).1.trans hr.1
  obtain ⟨hf, hlt, hz_norm, hs1, hs2⟩ := diskMoebiusAdd_sharpness_witness hk ha ⟨hr_pos, hr.2⟩
  exact ⟨diskMoebiusAdd a, fun w ↦ w ^ m, fun w ↦ w ^ p, fun w ↦ w ^ k, (r : ℂ),
    hf, hlt, isSchwarzOrder_monomial m, isSchwarzOrder_monomial p, isSchwarzOrder_monomial k,
    hz_norm, hs1, hs2, hgt⟩

/-- Specialization of `refined_bohr_inequality` at `p = m`, `k = 1`, and `ω₁ = id`
(Huang–Liu–Ponnusamy refined Bohr inequality with a single order-`m` Schwarz map). -/
theorem refined_bohr_inequality_pm_id {f ωm : ℂ → ℂ} {m : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ refinedBohrRadius m m 1) :
    ‖f (ωm z)‖ + ‖ωm z‖ * ‖deriv f (ωm z)‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1 := by
  simpa using refined_bohr_inequality hf hm hm le_rfl hωm hωm isSchwarzOrder_id hz

/-- Specialization of `refined_bohr_inequality` at `p = 1`, `k = 1`, and `ω₁ = id`
(radial-derivative refined Bohr inequality with an order-`m` Schwarz map). -/
theorem refined_bohr_inequality_one_id {f ωm : ℂ → ℂ} {m : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ refinedBohrRadius m 1 1) :
    ‖f (ωm z)‖ + ‖z‖ * ‖deriv f (ωm z)‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1 := by
  simpa using
    refined_bohr_inequality hf hm le_rfl le_rfl hωm isSchwarzOrder_id isSchwarzOrder_id hz

/-- **Liu–Liu–Ponnusamy refined Bohr inequality on `Complex.IsDiskSchur`**: setting `m = p = k = 1`
and `ω₁ = id` in `refined_bohr_inequality` yields the refined Bohr bound up to the sharp radius
`refinedBohrRadius 1 1 1 = (Real.sqrt 17 - 3) / 4`. -/
theorem theoA_refined_bohr_schur {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {z : ℂ} (hz : ‖z‖ ≤ (Real.sqrt 17 - 3) / 4) :
    ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1 := by
  rw [← refinedBohrRadius_one_one_one] at hz
  have h := refined_bohr_inequality hf le_rfl le_rfl le_rfl
    isSchwarzOrder_id isSchwarzOrder_id isSchwarzOrder_id hz
  simpa [mul_comm ‖z‖ ‖deriv f z‖] using h

/-- **Liu–Liu–Ponnusamy refined Bohr inequality** (2021): for every `f` holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` throughout `Metric.ball (0 : ℂ) 1` and every `z : ℂ` with
`‖z‖ ≤ (Real.sqrt 17 - 3) / 4`,
`‖f z‖ + ‖deriv f z‖ * ‖z‖ + (∑' n, ‖a_{n+2}‖ * ‖z‖ ^ (n + 2)) +
  (1 / (1 + ‖a_0‖) + ‖z‖ / (1 - ‖z‖)) * (∑' n, ‖a_{n+1}‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1`. -/
theorem theoA_refined_bohr {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ (Real.sqrt 17 - 3) / 4) :
    ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1 :=
  theoA_refined_bohr_schur (isDiskSchur_iff.mpr ⟨hf, fun w hw ↦ (hlt w hw).le⟩) hz

/-- **Sharpness of `(Real.sqrt 17 - 3) / 4` in the Liu–Liu–Ponnusamy refined Bohr inequality**:
for every `r ∈ ((Real.sqrt 17 - 3) / 4, 1)`, there exist `f` holomorphic on `Metric.ball (0 : ℂ) 1`
with `‖f w‖ < 1` on `Metric.ball (0 : ℂ) 1` and `z : ℂ` with `‖z‖ = r` for which both infinite
series are summable and the refined Bohr functional strictly exceeds `1`. -/
theorem theoA_refined_bohr_sharp {r : ℝ}
    (hr : r ∈ Set.Ioo ((Real.sqrt 17 - 3) / 4) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
        ‖z‖ = r ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ∧
        1 < ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
          (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) := by
  have hr' : r ∈ Set.Ioo (refinedBohrRadius 1 1 1) 1 := by
    rwa [refinedBohrRadius_one_one_one]
  obtain ⟨a, ha, hgt⟩ := exists_diskMoebiusAdd_refined_bohr_gt_one le_rfl le_rfl le_rfl hr'
  have hr_pos : 0 < r := (refinedBohrRadius_mem_Ioo le_rfl le_rfl le_rfl).1.trans hr'.1
  obtain ⟨hf, hlt, hz_norm, hs1, hs2⟩ :=
    diskMoebiusAdd_sharpness_witness le_rfl ha ⟨hr_pos, hr'.2⟩
  simp only [pow_one] at hs1 hs2 hgt
  exact ⟨diskMoebiusAdd a, (r : ℂ), hf.differentiableOn, hlt, hz_norm, hs1, hs2, by linarith⟩

/-! ### 3. Theorem 3.2 (`\label{Th2}`), Remark 3.2, and Theorem B -/

/-- **Sharp squared refined Bohr inequality for multiple Schwarz functions**: for every
`f ∈ IsDiskSchur`, `1 ≤ m`, `1 ≤ p`, `1 ≤ k`, `ωm ∈ IsSchwarzOrder m`, `ωp ∈ IsSchwarzOrder p`,
`ωk ∈ IsSchwarzOrder k`, and `z : ℂ` with `‖z‖ ≤ refinedBohrSqRadius m p k`,
`‖f (ωm z)‖ ^ 2 + ‖ωp z‖ * ‖deriv f (ωm z)‖ + (∑' n, ‖a_{n+2}‖ * ‖ωk z‖ ^ (n + 2)) +
  (1 / (1 + ‖a_0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) * (∑' n, ‖a_{n+1}‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1)))
  ≤ 1`. -/
theorem refined_bohr_sq_inequality {f ωm ωp ωk : ℂ → ℂ} {m p k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωp : IsSchwarzOrder p ωp) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ ≤ refinedBohrSqRadius m p k) :
    ‖f (ωm z)‖ ^ 2 + ‖ωp z‖ * ‖deriv f (ωm z)‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ≤ 1 := by
  set r : ℝ := ‖z‖
  set a : ℝ := ‖taylorCoeffZero f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_lt_aux : r < bohrAuxRootTwo m p :=
    hz.trans_lt (refinedBohrSqRadius_lt_bohrAuxRootTwo hm hp hk)
  have hr1 : r < 1 := hz.trans_lt (refinedBohrSqRadius_mem_Ioo hm hp hk).2
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := hf.norm_taylorCoeffZero_le_one 0
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h1r2m : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have h1rk : 0 < 1 - r ^ k := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  set α : ℝ := r ^ p / (1 - r ^ (2 * m))
  have hα_le1 : α ≤ 1 := pow_div_one_sub_pow_le_one hm hp ⟨hr0, hr_lt_aux.le⟩
  set t₂ : ℝ := (a + r ^ m) / (1 + a * r ^ m)
  have ht12 : ‖f (ωm z)‖ ≤ t₂ := norm_comp_le_moebius_pow hf hm hωm hz_ball
  have hquad := sq_quad_majorant_mono hα_le1 (norm_nonneg _) ht12
  have hderiv := norm_mul_deriv_comp_le hf hm hωm hωp hz_ball
  have htail := refined_bohr_tail_comp_le hf hk hωk hz_ball
  have h1arm_pos : 0 < 1 + a * r ^ m := by have := pow_nonneg hr0 m; nlinarith
  have h1rm_pos : 0 < 1 + r ^ m := by have := pow_nonneg hr0 m; linarith
  set G₄ : ℝ := r ^ (2 * k) / (1 - r ^ k) - (1 - r ^ (2 * m) - r ^ p) / (1 + a * r ^ m) ^ 2
  have halg : t₂ ^ 2 + α * (1 - t₂ ^ 2) + (1 - a ^ 2) * r ^ (2 * k) / (1 - r ^ k) =
      1 + (1 - a ^ 2) * G₄ := by
    dsimp [t₂, α, G₄]
    have hr2m_eq : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hr2m_eq]
    have h1r2m_ne : 1 - (r ^ m) ^ 2 ≠ 0 := by rw [← hr2m_eq]; exact h1r2m.ne'
    field_simp [h1arm_pos.ne', h1r2m_ne, h1rk.ne']
    ring
  have hnum_pos : 0 ≤ 1 - r ^ (2 * m) - r ^ p := by
    linarith [bohrAuxRootTwo_lt_zero_of_lt hm hp hr0 hr_lt_aux]
  have hden_sq_le : (1 + a * r ^ m) ^ 2 ≤ (1 + r ^ m) ^ 2 :=
    pow_le_pow_left₀ h1arm_pos.le (by nlinarith [pow_nonneg hr0 m]) 2
  have hdiv_ge : (1 - r ^ (2 * m) - r ^ p) / (1 + r ^ m) ^ 2 ≤
      (1 - r ^ (2 * m) - r ^ p) / (1 + a * r ^ m) ^ 2 :=
    div_le_div_of_nonneg_left hnum_pos (pow_pos h1arm_pos 2) hden_sq_le
  have hG4_le : G₄ ≤ refinedBohrSqEq m p k r := by
    rw [refinedBohrSqEq_def]; dsimp [G₄]; linarith
  have hG4_nonpos : G₄ ≤ 0 := hG4_le.trans (refinedBohrSqEq_nonpos_of_le hm hp hk ⟨hr0, hz⟩)
  have hrem_nonpos : (1 - a ^ 2) * G₄ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1a2 hG4_nonpos
  linarith

private lemma exists_diskMoebiusAdd_refined_bohr_sq_gt_one {m p k : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k)
    {r : ℝ} (hr : r ∈ Set.Ioo (refinedBohrSqRadius m p k) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 < ‖diskMoebiusAdd a ((r : ℂ) ^ m)‖ ^ 2 +
        ‖(r : ℂ) ^ p‖ * ‖deriv (diskMoebiusAdd a) ((r : ℂ) ^ m)‖ +
        (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ‖(r : ℂ) ^ k‖ ^ (n + 2)) +
        (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) +
            ‖(r : ℂ) ^ k‖ / (1 - ‖(r : ℂ) ^ k‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 *
            ‖(r : ℂ) ^ k‖ ^ (2 * (n + 1))) := by
  have hr_pos : 0 < r := (refinedBohrSqRadius_mem_Ioo hm hp hk).1.trans hr.1
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr.2⟩
  have h1rm_pos : 0 < 1 + r ^ m := by have := pow_nonneg hr_pos.le m; linarith
  have h1rk_pos : 0 < 1 - r ^ k := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr.2 (by omega))
  let g : ℝ → ℝ := fun a ↦
    r ^ (2 * k) / (1 - r ^ k) - (1 - r ^ (2 * m) - r ^ p) / (1 + a * r ^ m) ^ 2
  have hcont : ContinuousAt g 1 :=
    continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by rw [one_mul]; exact pow_ne_zero 2 h1rm_pos.ne'))
  have hg1_pos : 0 < g 1 := by
    have hg1_eq : g 1 = refinedBohrSqEq m p k r := by
      dsimp [g]; rw [refinedBohrSqEq_def, one_mul]
    rw [hg1_eq]
    exact refinedBohrSqEq_pos_of_gt hm hp hk hr
  obtain ⟨a, ha, hga_pos⟩ := exists_mem_Ioo_zero_one_pos_of_continuousAt_one hcont hg1_pos
  obtain ⟨heval1, heval2, heval3⟩ := diskMoebiusAdd_monomial_eval (m := m) (p := p) hk ha hr_Ioo
  have h1arm_pos : 0 < 1 + a * r ^ m := by
    have := pow_nonneg hr_pos.le m
    nlinarith [ha.1]
  refine ⟨a, ha, ?_⟩
  rw [add_assoc (‖diskMoebiusAdd a ((r : ℂ) ^ m)‖ ^ 2 + _), heval1, heval2, heval3]
  have hid : ((a + r ^ m) / (1 + a * r ^ m)) ^ 2 +
      (1 - a ^ 2) * r ^ p / (1 + a * r ^ m) ^ 2 +
      (1 - a ^ 2) * r ^ (2 * k) / (1 - r ^ k) = 1 + (1 - a ^ 2) * g a := by
    dsimp [g]
    have hr2m_eq : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hr2m_eq]
    field_simp [h1arm_pos.ne', h1rk_pos.ne']
    ring
  rw [hid]
  have ha2_pos : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  nlinarith [mul_pos ha2_pos hga_pos]

/-- **Sharpness of `refinedBohrSqRadius m p k`**: for `1 ≤ m`, `1 ≤ p`, `1 ≤ k`, and every radius
`r ∈ (refinedBohrSqRadius m p k, 1)`, there exist `f ∈ IsDiskSchur` mapping `Metric.ball (0 : ℂ) 1`
strictly into itself, `ωm ∈ IsSchwarzOrder m`, `ωp ∈ IsSchwarzOrder p`, `ωk ∈ IsSchwarzOrder k`,
and `z : ℂ` with `‖z‖ = r` for which both infinite series are summable and the squared refined
Bohr functional strictly exceeds `1`. -/
theorem refined_bohr_sq_sharp {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k)
    {r : ℝ} (hr : r ∈ Set.Ioo (refinedBohrSqRadius m p k) 1) :
    ∃ f ωm ωp ωk : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur f ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
        IsSchwarzOrder m ωm ∧
        IsSchwarzOrder p ωp ∧
        IsSchwarzOrder k ωk ∧
        ‖z‖ = r ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) ∧
        1 < ‖f (ωm z)‖ ^ 2 + ‖ωp z‖ * ‖deriv f (ωm z)‖ +
          (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖ωk z‖ ^ (n + 2)) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖ωk z‖ / (1 - ‖ωk z‖)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖ωk z‖ ^ (2 * (n + 1))) := by
  obtain ⟨a, ha, hgt⟩ := exists_diskMoebiusAdd_refined_bohr_sq_gt_one hm hp hk hr
  have hr_pos : 0 < r := (refinedBohrSqRadius_mem_Ioo hm hp hk).1.trans hr.1
  obtain ⟨hf, hlt, hz_norm, hs1, hs2⟩ := diskMoebiusAdd_sharpness_witness hk ha ⟨hr_pos, hr.2⟩
  exact ⟨diskMoebiusAdd a, fun w ↦ w ^ m, fun w ↦ w ^ p, fun w ↦ w ^ k, (r : ℂ),
    hf, hlt, isSchwarzOrder_monomial m, isSchwarzOrder_monomial p, isSchwarzOrder_monomial k,
    hz_norm, hs1, hs2, hgt⟩

/-- Specialization of `refined_bohr_sq_inequality` at `p = m`, `k = 1`, and `ω₁ = id`
(Huang–Liu–Ponnusamy squared refined Bohr inequality with a single order-`m` Schwarz map). -/
theorem refined_bohr_sq_inequality_pm_id {f ωm : ℂ → ℂ} {m : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ refinedBohrSqRadius m m 1) :
    ‖f (ωm z)‖ ^ 2 + ‖ωm z‖ * ‖deriv f (ωm z)‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1 := by
  simpa using refined_bohr_sq_inequality hf hm hm le_rfl hωm hωm isSchwarzOrder_id hz

/-- Specialization of `refined_bohr_sq_inequality` at `p = 1`, `k = 1`, and `ω₁ = id`
(radial-derivative squared refined Bohr inequality with an order-`m` Schwarz map). -/
theorem refined_bohr_sq_inequality_one_id {f ωm : ℂ → ℂ} {m : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hωm : IsSchwarzOrder m ωm)
    {z : ℂ} (hz : ‖z‖ ≤ refinedBohrSqRadius m 1 1) :
    ‖f (ωm z)‖ ^ 2 + ‖z‖ * ‖deriv f (ωm z)‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1 := by
  simpa using
    refined_bohr_sq_inequality hf hm le_rfl le_rfl hωm isSchwarzOrder_id isSchwarzOrder_id hz

/-- **Liu–Liu–Ponnusamy squared refined Bohr inequality** (2021): setting `m = p = k = 1` and
`ω₁ = id` in `refined_bohr_sq_inequality` gives, for every `f ∈ IsDiskSchur` and every `z : ℂ`
with `‖z‖ ≤ refinedBohrSqRadius 1 1 1` (the unique positive root of
`1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0`, certified by
`existsUnique_pos_refinedBohrSqRadius_one_one_one_poly`),
`‖f z‖ ^ 2 + ‖deriv f z‖ * ‖z‖ + (∑' n, ‖a_{n+2}‖ * ‖z‖ ^ (n + 2)) +
  (1 / (1 + ‖a_0‖) + ‖z‖ / (1 - ‖z‖)) * (∑' n, ‖a_{n+1}‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1`. -/
theorem theoB_refined_bohr_sq {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {z : ℂ} (hz : ‖z‖ ≤ refinedBohrSqRadius 1 1 1) :
    ‖f z‖ ^ 2 + ‖deriv f z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ≤ 1 := by
  have h := refined_bohr_sq_inequality hf le_rfl le_rfl le_rfl
    isSchwarzOrder_id isSchwarzOrder_id isSchwarzOrder_id hz
  simpa [mul_comm ‖z‖ ‖deriv f z‖] using h

/-- **Sharpness of `refinedBohrSqRadius 1 1 1` in the Liu–Liu–Ponnusamy squared refined Bohr
inequality**: for every `r ∈ (refinedBohrSqRadius 1 1 1, 1)`, there exist `f ∈ IsDiskSchur` mapping
`Metric.ball (0 : ℂ) 1` strictly into itself and `z : ℂ` with `‖z‖ = r` for which both infinite
series are summable and the squared refined Bohr functional strictly exceeds `1`. -/
theorem theoB_refined_bohr_sq_sharp {r : ℝ}
    (hr : r ∈ Set.Ioo (refinedBohrSqRadius 1 1 1) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ),
      IsDiskSchur f ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧
        ‖z‖ = r ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) ∧
        Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) ∧
        1 < ‖f z‖ ^ 2 + ‖deriv f z‖ * ‖z‖ +
          (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 2)) +
          (1 / (1 + ‖taylorCoeffZero f 0‖) + ‖z‖ / (1 - ‖z‖)) *
            (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1))) := by
  obtain ⟨a, ha, hgt⟩ := exists_diskMoebiusAdd_refined_bohr_sq_gt_one le_rfl le_rfl le_rfl hr
  have hr_pos : 0 < r := (refinedBohrSqRadius_mem_Ioo le_rfl le_rfl le_rfl).1.trans hr.1
  obtain ⟨hf, hlt, hz_norm, hs1, hs2⟩ :=
    diskMoebiusAdd_sharpness_witness le_rfl ha ⟨hr_pos, hr.2⟩
  simp only [pow_one] at hs1 hs2 hgt
  exact ⟨diskMoebiusAdd a, (r : ℂ), hf, hlt, hz_norm, hs1, hs2, by linarith⟩

end Papers.arxiv_2504_19133
