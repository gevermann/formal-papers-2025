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
public import Papers.arxiv_2504_19133.Roots

/-!
# Sharp Improved Bohr and Improved Rogosinski Inequalities for Multiple Schwarz Functions

Complete formalization (under standard Lean axioms) of the higher-derivative multiple-Schwarz Bohr
and Rogosinski
results of `arXiv:2504.19133` (*The Bohr's Phenomenon involving multiple Schwarz functions*,
V. Allu, R. Biswas, R. Mandal): the sharp improved Bohr inequality (`\label{Th3}` and Remark 3.4),
the sharp improved Rogosinski inequality (`\label{Th5}` and Remark 3.5, together with the 4-point
errata disproof and sharp repair for Remark 3.5(i)), and the sharp squared improved Bohr inequality
(`\label{Th4}` and Remark 3.6).

## Main declarations

- **Shared summability and Dai–Pan derivative tail bound**:
  `summable_norm_iteratedDeriv_div_factorial_mul_pow`,
  `tsum_norm_iteratedDeriv_div_factorial_mul_pow_le`.
- **Sharp improved Bohr inequality (`\label{Th3}` & Remark 3.4)**:
  `summable_improved_bohr`, `improved_bohr_inequality`, `improved_bohr_sharp`,
  `improved_bohr_inequality_id`.
- **Sharp improved Rogosinski inequality (`\label{Th5}` & Remark 3.5)**:
  `improved_rogosinski_inequality`, `improved_rogosinski_sharp`,
  `not_forall_isDiskSchur_sum_norm_taylorCoeffZero_le_one_at_one_half`,
  `sum_norm_taylorCoeffZero_le_one_of_le_bohrRogosinskiCoeffRadius`,
  `sum_norm_taylorCoeffZero_one_le_one`,
  `exists_isDiskSchur_one_lt_sum_norm_taylorCoeffZero`,
  `summable_norm_taylorCoeffZero_mul_pow`,
  `tsum_norm_taylorCoeffZero_le_one_of_le_one_third`.
- **Sharp squared improved Bohr inequality (`\label{Th4}` & Remark 3.6)**:
  `summable_improved_bohr_sq`, `improved_bohr_sq_inequality`, `improved_bohr_sq_sharp`,
  `improved_bohr_sq_inequality_id`.

## Source correspondence

Corresponds to `P10_Allu-Biswas-Mandal.tex`:
- `\label{Th3}`, `\label{f6}`, `\label{f7}` (lines 390–434):
  `summable_norm_iteratedDeriv_div_factorial_mul_pow`,
  `tsum_norm_iteratedDeriv_div_factorial_mul_pow_le`,
  `summable_improved_bohr`, `improved_bohr_inequality`, `improved_bohr_sharp`,
  `improved_bohr_inequality_id`.
- `\label{Th5}`, `\label{f8}` and Remark 3.5 (lines 455–500):
  `improved_rogosinski_inequality`, `improved_rogosinski_sharp`,
  `not_forall_isDiskSchur_sum_norm_taylorCoeffZero_le_one_at_one_half`,
  `sum_norm_taylorCoeffZero_le_one_of_le_bohrRogosinskiCoeffRadius`,
  `sum_norm_taylorCoeffZero_one_le_one`,
  `exists_isDiskSchur_one_lt_sum_norm_taylorCoeffZero`,
  `summable_norm_taylorCoeffZero_mul_pow`,
  `tsum_norm_taylorCoeffZero_le_one_of_le_one_third`.
- `\label{Th4}` and Remark 3.6 (lines 501–533):
  `summable_improved_bohr_sq`, `improved_bohr_sq_inequality`, `improved_bohr_sq_sharp`,
  `improved_bohr_sq_inequality_id`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2504_19133

/-! ### 1. Shared summability, Dai–Pan derivative bounds, and Möbius sharpness helpers -/

private lemma single_term_deriv_bound {f ωm ωk : ℂ → ℂ} {m k n : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f (ωm z) / (n.factorial : ℂ)‖ * ‖ωk z‖ ^ n ≤
      (1 - ‖f (ωm z)‖ ^ 2) *
        (‖z‖ ^ (k * n) / ((1 - ‖z‖ ^ m) ^ (n - 1) * (1 - ‖z‖ ^ (2 * m)))) := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hωmz_ball : ωm z ∈ Metric.ball (0 : ℂ) 1 := hωm.mapsTo_ball hm hz
  have hωm_le : ‖ωm z‖ ≤ r ^ m := hωm.norm_le_pow hz
  have hωk_le : ‖ωk z‖ ≤ r ^ k := hωk.norm_le_pow hz
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hr2m_lt1 : r ^ (2 * m) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have h1rm_pos : 0 < 1 - r ^ m := sub_pos.mpr hrm_lt1
  have h1r2m_pos : 0 < 1 - r ^ (2 * m) := sub_pos.mpr hr2m_lt1
  have hc_nonneg : 0 ≤ 1 - ‖f (ωm z)‖ ^ 2 := by
    have hfn := hf.norm_le_one hωmz_ball
    nlinarith [norm_nonneg (f (ωm z))]
  have hωm_sq_le : ‖ωm z‖ ^ 2 ≤ r ^ (2 * m) := by
    calc ‖ωm z‖ ^ 2 ≤ (r ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hωm_le 2
      _ = r ^ (2 * m) := by rw [← pow_mul, mul_comm]
  have hden_pos : 0 < (1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)) :=
    mul_pos (pow_pos h1rm_pos _) h1r2m_pos
  have hden_le : (1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)) ≤
      (1 - ‖ωm z‖) ^ (n - 1) * (1 - ‖ωm z‖ ^ 2) :=
    mul_le_mul (pow_le_pow_left₀ h1rm_pos.le (by linarith) _) (by linarith) h1r2m_pos.le
      (pow_nonneg (by linarith) _)
  have hdp := hf.norm_iteratedDeriv_div_factorial_le hn hωmz_ball
  have hstep1 : ‖iteratedDeriv n f (ωm z) / (n.factorial : ℂ)‖ ≤
      (1 - ‖f (ωm z)‖ ^ 2) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m))) := by
    rw [norm_div, Complex.norm_natCast]
    exact hdp.trans (div_le_div_of_nonneg_left hc_nonneg hden_pos hden_le)
  have hpow_le : ‖ωk z‖ ^ n ≤ r ^ (k * n) := by
    calc ‖ωk z‖ ^ n ≤ (r ^ k) ^ n := pow_le_pow_left₀ (norm_nonneg _) hωk_le n
      _ = r ^ (k * n) := (pow_mul r k n).symm
  calc ‖iteratedDeriv n f (ωm z) / (n.factorial : ℂ)‖ * ‖ωk z‖ ^ n
      ≤ ((1 - ‖f (ωm z)‖ ^ 2) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)))) * r ^ (k * n) :=
        mul_le_mul hstep1 hpow_le (pow_nonneg (norm_nonneg _) _)
          (div_nonneg hc_nonneg hden_pos.le)
    _ = (1 - ‖f (ωm z)‖ ^ 2) * (r ^ (k * n) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)))) := by
        ring

private lemma hasSum_deriv_majorant {m k : ℕ} {r c : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr0 : 0 ≤ r) (hr : r < sumPowRoot m k) :
    HasSum (fun n : ℕ ↦ c * (r ^ (k * (n + 2)) / ((1 - r ^ m) ^ (n + 1) * (1 - r ^ (2 * m)))))
      (r ^ (2 * k) / ((1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m)) * c) := by
  have hr1 : r < 1 := hr.trans (sumPowRoot_mem_Ioo hm hk).2
  have h1rm_pos : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have h1r2m_pos : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hsep_pos : 0 < 1 - r ^ k - r ^ m :=
    (one_sub_pow_sub_pow_pos_iff hm hk ⟨hr0, hr1⟩).mpr hr
  set q : ℝ := r ^ k / (1 - r ^ m)
  have hq_nonneg : 0 ≤ q := div_nonneg (pow_nonneg hr0 k) h1rm_pos.le
  have hq_lt1 : q < 1 := by
    rw [div_lt_one h1rm_pos]
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hq_nonneg hq_lt1).mul_left
    (c * r ^ (2 * k) / ((1 - r ^ m) * (1 - r ^ (2 * m))))
  have hsum_eq : (c * r ^ (2 * k) / ((1 - r ^ m) * (1 - r ^ (2 * m)))) * (1 - q)⁻¹ =
      r ^ (2 * k) / ((1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m)) * c := by
    have h1mq : 1 - q = (1 - r ^ k - r ^ m) / (1 - r ^ m) := by
      dsimp [q]; field_simp [h1rm_pos.ne']; ring
    rw [h1mq, inv_div]
    field_simp [h1rm_pos.ne', h1r2m_pos.ne', hsep_pos.ne']
  rw [← hsum_eq]
  refine hgeom.congr_fun fun n ↦ ?_
  dsimp [q]
  have hpowk : r ^ (k * (n + 2)) = r ^ (2 * k) * (r ^ k) ^ n := by
    calc r ^ (k * (n + 2)) = r ^ (k * n + 2 * k) := by ring_nf
      _ = r ^ (k * n) * r ^ (2 * k) := pow_add r (k * n) (2 * k)
      _ = r ^ (2 * k) * (r ^ k) ^ n := by rw [pow_mul, mul_comm]
  have hpowm : (1 - r ^ m) ^ (n + 1) = (1 - r ^ m) ^ n * (1 - r ^ m) := pow_succ _ n
  have hpowm_ne : (1 - r ^ m) ^ n ≠ 0 := pow_ne_zero n h1rm_pos.ne'
  rw [div_pow, hpowk, hpowm]
  field_simp [h1rm_pos.ne', h1r2m_pos.ne', hpowm_ne]

/-- For every `f ∈ IsDiskSchur`, `ωm ∈ IsSchwarzOrder m`, `ωk ∈ IsSchwarzOrder k` with `1 ≤ m` and
`1 ≤ k`, and every `z : ℂ` with `‖z‖ < sumPowRoot m k`, the higher-derivative Bohr series
`∑' n, ‖f^{(n+2)}(ωm z) / (n + 2)!‖ * ‖ωk z‖ ^ (n + 2)` is summable. -/
theorem summable_norm_iteratedDeriv_div_factorial_mul_pow {f ωm ωk : ℂ → ℂ} {m k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ < sumPowRoot m k) :
    Summable (fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ * ‖ωk z‖ ^ (n + 2)) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hz.trans (sumPowRoot_mem_Ioo hm hk).2)
  have hmaj := (hasSum_deriv_majorant (c := 1 - ‖f (ωm z)‖ ^ 2) hm hk (norm_nonneg z) hz).summable
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ by
      simpa using single_term_deriv_bound hf hm (by omega : 1 ≤ n + 2) hωm hωk hz_ball)
    hmaj

/-- Sharp Dai–Pan geometric majorant for the higher-derivative Bohr tail on
`‖z‖ < sumPowRoot m k`:
`(∑' n, ‖f^{(n+2)}(ωm z) / (n + 2)!‖ * ‖ωk z‖ ^ (n + 2)) ≤
  ‖z‖ ^ (2 * k) / ((1 - ‖z‖ ^ (2 * m)) * (1 - ‖z‖ ^ k - ‖z‖ ^ m)) * (1 - ‖f (ωm z)‖ ^ 2)`. -/
theorem tsum_norm_iteratedDeriv_div_factorial_mul_pow_le {f ωm ωk : ℂ → ℂ} {m k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ < sumPowRoot m k) :
    (∑' n : ℕ, ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ *
        ‖ωk z‖ ^ (n + 2)) ≤
      ‖z‖ ^ (2 * k) / ((1 - ‖z‖ ^ (2 * m)) * (1 - ‖z‖ ^ k - ‖z‖ ^ m)) *
        (1 - ‖f (ωm z)‖ ^ 2) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hz.trans (sumPowRoot_mem_Ioo hm hk).2)
  have hsum := summable_norm_iteratedDeriv_div_factorial_mul_pow hf hm hk hωm hωk hz
  have hmaj := hasSum_deriv_majorant (c := 1 - ‖f (ωm z)‖ ^ 2) hm hk (norm_nonneg z) hz
  rw [← hmaj.tsum_eq]
  exact hsum.tsum_le_tsum
    (fun n ↦ by simpa using single_term_deriv_bound hf hm (by omega : 1 ≤ n + 2) hωm hωk hz_ball)
    hmaj.summable

private lemma exists_mem_Ioo_pos_of_continuousAt_one {g : ℝ → ℝ} {b : ℝ} (hb : b < 1)
    (hcont : ContinuousAt g 1) (hpos : 0 < g 1) :
    ∃ a ∈ Set.Ioo b 1, 0 < g a := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (g 1 / 2) (half_pos hpos)
  set a : ℝ := max ((b + 1) / 2) (1 - δ / 2)
  have ha_mem : a ∈ Set.Ioo b 1 := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith)⟩
  have hdist : dist a 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [ha_mem.2])]
    have hge : 1 - δ / 2 ≤ a := le_max_right _ _
    linarith
  have hclose := hball hdist
  rw [Real.dist_eq, abs_lt] at hclose
  exact ⟨a, ha_mem, by linarith⟩

private lemma norm_diskMoebiusSub_pow_of_le {a r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hrma : r ^ m ≤ a) :
    ‖diskMoebiusSub a ((r : ℂ) ^ m)‖ = (a - r ^ m) / (1 - a * r ^ m) := by
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr.1.le hr.2 (by omega)
  have hden : 0 < 1 - a * r ^ m := by nlinarith [ha.1, ha.2, pow_nonneg hr.1.le m]
  have hcast : diskMoebiusSub a ((r : ℂ) ^ m) =
      (((a - r ^ m) / (1 - a * r ^ m) : ℝ) : ℂ) := by
    rw [diskMoebiusSub_apply]; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hden.le)]

private lemma norm_iteratedDeriv_diskMoebiusSub_monomial {a r : ℝ} {m k n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ‖iteratedDeriv n (diskMoebiusSub a) ((r : ℂ) ^ m) / (n.factorial : ℂ)‖ *
        ‖(r : ℂ) ^ k‖ ^ n =
      (1 - a ^ 2) * a ^ (n - 1) * r ^ (k * n) / (1 - a * r ^ m) ^ (n + 1) := by
  have hrm_Ico : r ^ m ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨pow_nonneg hr.1.le m, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
  have hpow_m : (r : ℂ) ^ m = ((r ^ m : ℝ) : ℂ) := by push_cast; rfl
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  rw [norm_div, Complex.norm_natCast, hpow_m,
    norm_iteratedDeriv_diskMoebiusSub_div_factorial ⟨ha.1.le, ha.2⟩ hrm_Ico hn,
    norm_pow, hnorm_r, ← pow_mul]
  ring

private lemma hasSum_diskMoebiusSub_tail {a r : ℝ} {m k : ℕ} (hm : 1 ≤ m)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (har : a * (r ^ k + r ^ m) < 1) :
    HasSum (fun n : ℕ ↦
        ‖iteratedDeriv (n + 2) (diskMoebiusSub a) ((r : ℂ) ^ m) / ((n + 2).factorial : ℂ)‖ *
          ‖(r : ℂ) ^ k‖ ^ (n + 2))
      ((1 - a ^ 2) * a * r ^ (2 * k) / ((1 - a * r ^ m) ^ 2 * (1 - a * (r ^ k + r ^ m)))) := by
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr.1.le hr.2 (by omega)
  have hden : 0 < 1 - a * r ^ m := by nlinarith [ha.1, ha.2, pow_nonneg hr.1.le m]
  have hsep : 0 < 1 - a * (r ^ k + r ^ m) := sub_pos.mpr har
  set q : ℝ := a * r ^ k / (1 - a * r ^ m)
  have hq_nonneg : 0 ≤ q := div_nonneg (mul_nonneg ha.1.le (pow_nonneg hr.1.le k)) hden.le
  have hq_lt1 : q < 1 := by rw [div_lt_one hden]; linarith
  have hgeom := (hasSum_geometric_of_lt_one hq_nonneg hq_lt1).mul_left
    ((1 - a ^ 2) * a * r ^ (2 * k) / (1 - a * r ^ m) ^ 3)
  have hsum_eq : ((1 - a ^ 2) * a * r ^ (2 * k) / (1 - a * r ^ m) ^ 3) * (1 - q)⁻¹ =
      (1 - a ^ 2) * a * r ^ (2 * k) / ((1 - a * r ^ m) ^ 2 * (1 - a * (r ^ k + r ^ m))) := by
    have h1mq : 1 - q = (1 - a * (r ^ k + r ^ m)) / (1 - a * r ^ m) := by
      dsimp [q]; field_simp [hden.ne']; ring
    rw [h1mq, inv_div]
    have h3 : (1 - a * r ^ m) ^ 3 = (1 - a * r ^ m) ^ 2 * (1 - a * r ^ m) := pow_succ _ 2
    rw [h3]
    field_simp [hden.ne', hsep.ne']
  rw [← hsum_eq]
  refine hgeom.congr_fun fun n ↦ ?_
  rw [norm_iteratedDeriv_diskMoebiusSub_monomial hm (by omega : 1 ≤ n + 2) hr ha]
  dsimp [q]
  have h2 : n + 2 + 1 = n + 3 := rfl
  have ha_pow : a ^ (n + 1) = a * a ^ n := pow_succ' a n
  have hr_pow : r ^ (k * (n + 2)) = r ^ (2 * k) * (r ^ k) ^ n := by
    calc r ^ (k * (n + 2)) = r ^ (k * n + 2 * k) := by ring_nf
      _ = r ^ (k * n) * r ^ (2 * k) := pow_add r (k * n) (2 * k)
      _ = r ^ (2 * k) * (r ^ k) ^ n := by rw [pow_mul, mul_comm]
  have hd_pow : (1 - a * r ^ m) ^ (n + 3) = (1 - a * r ^ m) ^ 3 * (1 - a * r ^ m) ^ n := by
    rw [add_comm n 3, pow_add]
  have hd_ne : (1 - a * r ^ m) ^ n ≠ 0 := pow_ne_zero n hden.ne'
  rw [h2, ha_pow, hr_pow, hd_pow, div_pow, mul_pow]
  field_simp [hden.ne', hd_ne]

private lemma exists_diskMoebiusSub_tail_gt_one_of_sumPowRoot_lt {m k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : r ∈ Set.Ioo (sumPowRoot m k) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, a * (r ^ k + r ^ m) < 1 ∧
      1 < (1 - a ^ 2) * a * r ^ (2 * k) / ((1 - a * r ^ m) ^ 2 * (1 - a * (r ^ k + r ^ m))) := by
  have hr0 : 0 < r := (sumPowRoot_mem_Ioo hm hk).1.trans hr.1
  set S : ℝ := r ^ k + r ^ m
  have hS_gt1 : 1 < S := by
    have := sumPowRoot_pos_of_gt hm hk hr.1
    dsimp [S]; linarith
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  have hS2_gt1 : 1 < S ^ 2 := by nlinarith
  set C : ℝ := (1 - 1 / S ^ 2) * (1 / (2 * S)) * r ^ (2 * k)
  have h1S2_pos : 0 < 1 - 1 / S ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hS2_gt1
  have hC_pos : 0 < C := mul_pos (mul_pos h1S2_pos (by positivity)) (pow_pos hr0 (2 * k))
  set δ : ℝ := min (1 / 2) (C / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hC_pos)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_C : δ ≤ C / 2 := min_le_right _ _
  set a : ℝ := (1 - δ) / S
  have ha_pos : 0 < a := div_pos (by linarith) hS_pos
  have ha_lt_inv : a < 1 / S := by
    dsimp [a]; exact div_lt_div_of_pos_right (by linarith) hS_pos
  have ha_lt1 : a < 1 := ha_lt_inv.trans (by rw [div_lt_one hS_pos]; exact hS_gt1)
  have haS : a * S = 1 - δ := div_mul_cancel₀ (1 - δ) hS_pos.ne'
  have ha_ge : 1 / (2 * S) ≤ a := by
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) hS_pos]
    nlinarith
  have h1a2_ge : 1 - 1 / S ^ 2 ≤ 1 - a ^ 2 := by
    have ha2 : a ^ 2 ≤ (1 / S) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_lt_inv.le 2
    rw [one_div_pow] at ha2; linarith
  have hnum_ge : C ≤ (1 - a ^ 2) * a * r ^ (2 * k) := by
    dsimp [C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1a2_ge ha_ge (by positivity) (by linarith))
      (pow_nonneg hr0.le (2 * k))
  have hrm_pos : 0 < r ^ m := pow_pos hr0 m
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr.2 (by omega)
  have h1arm_pos : 0 < 1 - a * r ^ m := by nlinarith
  have h1arm_lt1 : 1 - a * r ^ m < 1 := by nlinarith [mul_pos ha_pos hrm_pos]
  have hden_pos : 0 < (1 - a * r ^ m) ^ 2 * (1 - a * S) := by
    rw [haS]; exact mul_pos (pow_pos h1arm_pos 2) (by linarith)
  have hden_lt : (1 - a * r ^ m) ^ 2 * (1 - a * S) < δ := by
    rw [haS]
    have hsq_lt1 : (1 - a * r ^ m) ^ 2 < 1 := pow_lt_one₀ h1arm_pos.le h1arm_lt1 two_ne_zero
    nlinarith
  refine ⟨a, ⟨ha_pos, ha_lt1⟩, by linarith, ?_⟩
  rw [one_lt_div hden_pos]
  linarith

private lemma exists_diskMoebiusSub_tail_gt_one_of_sumPowRoot_le {m k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : r ∈ Set.Ico (sumPowRoot m k) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, a * (r ^ k + r ^ m) < 1 ∧
      1 < (1 - a ^ 2) * a * r ^ (2 * k) / ((1 - a * r ^ m) ^ 2 * (1 - a * (r ^ k + r ^ m))) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · have hb := sumPowRoot_mem_Ioo hm hk
    have hS1 : (sumPowRoot m k) ^ k + (sumPowRoot m k) ^ m = 1 := by
      linarith [sumPowRoot_eq_zero hm hk]
    have hrk : (sumPowRoot m k) ^ k = 1 - (sumPowRoot m k) ^ m := by linarith
    have hr2k : (sumPowRoot m k) ^ (2 * k) = (1 - (sumPowRoot m k) ^ m) ^ 2 := by
      rw [mul_comm, pow_mul, hrk]
    have h1rm_pos : 0 < 1 - (sumPowRoot m k) ^ m :=
      sub_pos.mpr (pow_lt_one₀ hb.1.le hb.2 (by omega))
    let g : ℝ → ℝ := fun a ↦
      (1 + a) * a * (sumPowRoot m k) ^ (2 * k) / (1 - a * (sumPowRoot m k) ^ m) ^ 2 - 1
    have hcont : ContinuousAt g 1 := by
      refine (ContinuousAt.div (by fun_prop) (by fun_prop) ?_).sub continuousAt_const
      rw [one_mul]; exact pow_ne_zero 2 h1rm_pos.ne'
    have hg1_pos : 0 < g 1 := by
      have hg1_eq : g 1 = 1 := by
        dsimp [g]; rw [one_mul, hr2k]; field_simp [h1rm_pos.ne']; norm_num
      linarith
    obtain ⟨a, ha01, hga_pos⟩ := exists_mem_Ioo_pos_of_continuousAt_one zero_lt_one hcont hg1_pos
    have h1arm : (1 - a * (sumPowRoot m k) ^ m) ≠ 0 := by
      have : 0 < 1 - a * (sumPowRoot m k) ^ m := by
        nlinarith [ha01.1, ha01.2, pow_nonneg hb.1.le m, h1rm_pos]
      exact this.ne'
    have h1ma : 1 - a ≠ 0 := by linarith [ha01.2]
    refine ⟨a, ha01, by rw [hS1, mul_one]; exact ha01.2, ?_⟩
    rw [hS1, mul_one]
    have hcancel : (1 - a ^ 2) * a * (sumPowRoot m k) ^ (2 * k) /
        ((1 - a * (sumPowRoot m k) ^ m) ^ 2 * (1 - a)) = g a + 1 := by
      dsimp [g]; field_simp [h1arm, h1ma]; ring
    linarith
  · exact exists_diskMoebiusSub_tail_gt_one_of_sumPowRoot_lt hm hk ⟨hgt, hr.2⟩

/-! ### 2. Sharp improved Bohr inequality (`\label{Th3}` & Remark 3.4) -/

/-- On the closed disk `‖z‖ ≤ improvedBohrRadius m k`, the higher-derivative Bohr series is
summable. -/
theorem summable_improved_bohr {f ωm ωk : ℂ → ℂ} {m k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ ≤ improvedBohrRadius m k) :
    Summable (fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ * ‖ωk z‖ ^ (n + 2)) :=
  summable_norm_iteratedDeriv_div_factorial_mul_pow hf hm hk hωm hωk
    (hz.trans_lt (improvedBohrRadius_lt_sumPowRoot hm hk))

/-- **Sharp improved Bohr inequality with two Schwarz functions**: for every `f ∈ IsDiskSchur`,
`1 ≤ m`, `1 ≤ k`, `ωm ∈ IsSchwarzOrder m`, `ωk ∈ IsSchwarzOrder k`, and `z : ℂ` with
`‖z‖ ≤ improvedBohrRadius m k`,
`‖f (ωm z)‖ + ∑' n, ‖f^{(n+2)}(ωm z) / (n + 2)!‖ * ‖ωk z‖ ^ (n + 2) ≤ 1`. -/
theorem improved_bohr_inequality {f ωm ωk : ℂ → ℂ} {m k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ ≤ improvedBohrRadius m k) :
    ‖f (ωm z)‖ +
      ∑' n : ℕ, ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ *
        ‖ωk z‖ ^ (n + 2) ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_sum : r < sumPowRoot m k := hz.trans_lt (improvedBohrRadius_lt_sumPowRoot hm hk)
  have hr1 : r < 1 := hr_sum.trans (sumPowRoot_mem_Ioo hm hk).2
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have h1r2m_pos : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hsep_pos : 0 < 1 - r ^ k - r ^ m :=
    (one_sub_pow_sub_pow_pos_iff hm hk ⟨hr0, hr1⟩).mpr hr_sum
  have hden_pos : 0 < (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m) := mul_pos h1r2m_pos hsep_pos
  set α : ℝ := r ^ (2 * k) / ((1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m))
  have hα0 : 0 ≤ α := div_nonneg (pow_nonneg hr0 (2 * k)) hden_pos.le
  have hα_half : α ≤ 1 / 2 := by
    have heq := improvedBohrEq_nonpos_of_le hm hk ⟨hr0, hz⟩
    rw [improvedBohrEq_def] at heq
    dsimp [α]; rw [div_le_iff₀ hden_pos]; linarith
  have htail := tsum_norm_iteratedDeriv_div_factorial_mul_pow_le hf hm hk hωm hωk hr_sum
  have hf_le1 : ‖f (ωm z)‖ ≤ 1 := hf.norm_le_one (hωm.mapsTo_ball hm hz_ball)
  have hquad := quad_majorant_mono hα0 hα_half hf_le1 le_rfl
  linarith

/-- **Sharpness of `improvedBohrRadius m k`**: for `1 ≤ m`, `1 ≤ k`, and every radius
`r ∈ (improvedBohrRadius m k, 1)`, there exist `f ∈ IsDiskSchur`, `ωm ∈ IsSchwarzOrder m`,
`ωk ∈ IsSchwarzOrder k`, and `z : ℂ` with `‖z‖ = r` for which the higher-derivative Bohr series
is summable and strictly exceeds `1`. -/
theorem improved_bohr_sharp {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (improvedBohrRadius m k) 1) :
    ∃ f ωm ωk : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur f ∧ IsSchwarzOrder m ωm ∧ IsSchwarzOrder k ωk ∧ ‖z‖ = r ∧
        Summable (fun n : ℕ ↦
          ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ * ‖ωk z‖ ^ (n + 2)) ∧
        1 < ‖f (ωm z)‖ +
          ∑' n : ℕ, ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ *
            ‖ωk z‖ ^ (n + 2) := by
  have hr_pos : 0 < r := (improvedBohrRadius_mem_Ioo hm hk).1.trans hr.1
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr.2⟩
  have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
  have h1rm_pos : 0 < 1 - r ^ m := sub_pos.mpr hrm_lt1
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  rcases lt_or_ge r (sumPowRoot m k) with hlt | hge
  · have hsep_pos : 0 < 1 - r ^ k - r ^ m :=
      (one_sub_pow_sub_pow_pos_iff hm hk ⟨hr_pos.le, hr.2⟩).mpr hlt
    let g : ℝ → ℝ := fun a ↦
      (1 + a) * a * r ^ (2 * k) / ((1 - a * r ^ m) ^ 2 * (1 - a * (r ^ k + r ^ m))) -
        (1 + r ^ m) / (1 - a * r ^ m)
    have hden1_ne : ((1 - 1 * r ^ m) ^ 2 * (1 - 1 * (r ^ k + r ^ m)) : ℝ) ≠ 0 := by
      have h1 : 1 - 1 * (r ^ k + r ^ m) = 1 - r ^ k - r ^ m := by ring
      rw [one_mul, h1]; exact mul_ne_zero (pow_ne_zero 2 h1rm_pos.ne') hsep_pos.ne'
    have hcont : ContinuousAt g 1 := by
      refine ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) hden1_ne)
        (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      rw [one_mul]; exact h1rm_pos.ne'
    have hg1_pos : 0 < g 1 := by
      have hg1_eq : g 1 = improvedBohrEq m k r / ((1 - r ^ m) ^ 2 * (1 - r ^ k - r ^ m)) := by
        dsimp [g]; rw [improvedBohrEq_def]
        have h2m : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
        have h1 : 1 - 1 * (r ^ k + r ^ m) = 1 - r ^ k - r ^ m := by ring
        rw [one_mul, h1, h2m]; field_simp [h1rm_pos.ne', hsep_pos.ne']; ring
      rw [hg1_eq]
      exact div_pos (improvedBohrEq_pos_of_gt hm hk hr) (mul_pos (pow_pos h1rm_pos 2) hsep_pos)
    obtain ⟨a, ha_Ioo, hga_pos⟩ := exists_mem_Ioo_pos_of_continuousAt_one hrm_lt1 hcont hg1_pos
    have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hrm_pos.trans ha_Ioo.1, ha_Ioo.2⟩
    have har : a * (r ^ k + r ^ m) < 1 := by nlinarith [ha01.1, ha01.2, hsep_pos]
    have hhas := hasSum_diskMoebiusSub_tail (k := k) hm hr_Ioo ha01 har
    refine ⟨diskMoebiusSub a, fun w ↦ w ^ m, fun w ↦ w ^ k, (r : ℂ),
      isDiskSchur_diskMoebiusSub ⟨by linarith [ha01.1], ha01.2.le⟩,
      isSchwarzOrder_monomial m, isSchwarzOrder_monomial k, hnorm_r, hhas.summable, ?_⟩
    rw [norm_diskMoebiusSub_pow_of_le hm hr_Ioo ha01 ha_Ioo.1.le, hhas.tsum_eq]
    have h1arm : 0 < 1 - a * r ^ m := by nlinarith [ha01.1, ha01.2]
    have h1aS : 0 < 1 - a * (r ^ k + r ^ m) := sub_pos.mpr har
    have hid : (a - r ^ m) / (1 - a * r ^ m) +
        (1 - a ^ 2) * a * r ^ (2 * k) / ((1 - a * r ^ m) ^ 2 * (1 - a * (r ^ k + r ^ m))) - 1 =
        (1 - a) * g a := by
      dsimp [g]; field_simp [h1arm.ne', h1aS.ne']; ring
    have hprod_pos : 0 < (1 - a) * g a := mul_pos (by linarith [ha01.2]) hga_pos
    linarith
  · obtain ⟨a, ha01, har, htail_gt1⟩ :=
      exists_diskMoebiusSub_tail_gt_one_of_sumPowRoot_le hm hk ⟨hge, hr.2⟩
    have hhas := hasSum_diskMoebiusSub_tail (k := k) hm hr_Ioo ha01 har
    refine ⟨diskMoebiusSub a, fun w ↦ w ^ m, fun w ↦ w ^ k, (r : ℂ),
      isDiskSchur_diskMoebiusSub ⟨by linarith [ha01.1], ha01.2.le⟩,
      isSchwarzOrder_monomial m, isSchwarzOrder_monomial k, hnorm_r, hhas.summable, ?_⟩
    rw [hhas.tsum_eq]
    linarith [norm_nonneg (diskMoebiusSub a ((r : ℂ) ^ m))]

/-- Specialization of the sharp improved Bohr inequality to `m = 1`, `k = 1`, and `ω₁ = id`: for
every `f ∈ IsDiskSchur` and every `z : ℂ` with `‖z‖ ≤ improvedBohrRadius 1 1`,
`‖f z‖ + ∑' n, ‖f^{(n+2)}(z) / (n + 2)!‖ * ‖z‖ ^ (n + 2) ≤ 1`. -/
theorem improved_bohr_inequality_id {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : ‖z‖ ≤ improvedBohrRadius 1 1) :
    ‖f z‖ +
      ∑' n : ℕ, ‖iteratedDeriv (n + 2) f z / ((n + 2).factorial : ℂ)‖ * ‖z‖ ^ (n + 2) ≤ 1 := by
  simpa using improved_bohr_inequality hf le_rfl le_rfl isSchwarzOrder_id isSchwarzOrder_id hz

/-! ### 3. Sharp improved Rogosinski inequality (`\label{Th5}`), Remark 3.5, and errata repairs -/

/-- **Sharp improved Rogosinski inequality with two Schwarz functions**: for every
`f ∈ IsDiskSchur`, `1 ≤ N`, `1 ≤ m`, `1 ≤ k`, `ωm ∈ IsSchwarzOrder m`, `ωk ∈ IsSchwarzOrder k`,
and `z : ℂ` with `‖z‖ ≤ improvedRogosinskiRadius N m k`,
`‖f (ωm z)‖ + ∑ n ∈ Finset.Icc 1 N, ‖f^{(n)}(ωm z) / n!‖ * ‖ωk z‖ ^ n ≤ 1`. -/
theorem improved_rogosinski_inequality {f ωm ωk : ℂ → ℂ} {N m k : ℕ}
    (hf : IsDiskSchur f) (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ ≤ improvedRogosinskiRadius N m k) :
    ‖f (ωm z)‖ +
      ∑ n ∈ Finset.Icc 1 N,
        ‖iteratedDeriv n f (ωm z) / (n.factorial : ℂ)‖ * ‖ωk z‖ ^ n ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz.trans_lt (improvedRogosinskiRadius_mem_Ioo hN hm hk).2
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have hsum_le : ∑ n ∈ Finset.Icc 1 N,
        ‖iteratedDeriv n f (ωm z) / (n.factorial : ℂ)‖ * ‖ωk z‖ ^ n ≤
      improvedRogosinskiSum N m k r * (1 - ‖f (ωm z)‖ ^ 2) := by
    rw [improvedRogosinskiSum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact (single_term_deriv_bound hf hm hn1 hωm hωk hz_ball).trans_eq (mul_comm _ _)
  have hα0 : 0 ≤ improvedRogosinskiSum N m k r := by
    rw [improvedRogosinskiSum_def]
    refine Finset.sum_nonneg fun n _ ↦ ?_
    have h1rm : 0 ≤ 1 - r ^ m := sub_nonneg.mpr (pow_lt_one₀ hr0 hr1 (by omega)).le
    have h1r2m : 0 ≤ 1 - r ^ (2 * m) := sub_nonneg.mpr (pow_lt_one₀ hr0 hr1 (by omega)).le
    exact div_nonneg (pow_nonneg hr0 _) (mul_nonneg (pow_nonneg h1rm _) h1r2m)
  have hα_half : improvedRogosinskiSum N m k r ≤ 1 / 2 :=
    improvedRogosinskiSum_le_one_half_of_le hN hm hk ⟨hr0, hz⟩
  have hf_le1 : ‖f (ωm z)‖ ≤ 1 := hf.norm_le_one (hωm.mapsTo_ball hm hz_ball)
  have hquad := quad_majorant_mono hα0 hα_half hf_le1 le_rfl
  linarith

/-- **Sharpness of `improvedRogosinskiRadius N m k`**: for `1 ≤ N`, `1 ≤ m`, `1 ≤ k`, and every
`r ∈ (improvedRogosinskiRadius N m k, 1)`, there exist `f ∈ IsDiskSchur`, `ωm ∈ IsSchwarzOrder m`,
`ωk ∈ IsSchwarzOrder k`, and `z : ℂ` with `‖z‖ = r` for which the improved Rogosinski sum strictly
exceeds `1`. -/
theorem improved_rogosinski_sharp {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (improvedRogosinskiRadius N m k) 1) :
    ∃ f ωm ωk : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur f ∧ IsSchwarzOrder m ωm ∧ IsSchwarzOrder k ωk ∧ ‖z‖ = r ∧
        1 < ‖f (ωm z)‖ +
          ∑ n ∈ Finset.Icc 1 N,
            ‖iteratedDeriv n f (ωm z) / (n.factorial : ℂ)‖ * ‖ωk z‖ ^ n := by
  have hr_pos : 0 < r := (improvedRogosinskiRadius_mem_Ioo hN hm hk).1.trans hr.1
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr.2⟩
  have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
  have h1rm_pos : 0 < 1 - r ^ m := sub_pos.mpr hrm_lt1
  have h1pm_pos : 0 < 1 + r ^ m := by linarith
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  let g : ℝ → ℝ := fun a ↦
    (∑ n ∈ Finset.Icc 1 N, (1 + a) * a ^ (n - 1) * r ^ (k * n) / (1 - a * r ^ m) ^ (n + 1)) -
      (1 + r ^ m) / (1 - a * r ^ m)
  have hcont : ContinuousAt g 1 := by
    refine ContinuousAt.sub (tendsto_finsetSum _ fun n _ ↦ ?_)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [one_mul]; exact h1rm_pos.ne'))
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [one_mul]; exact pow_ne_zero (n + 1) h1rm_pos.ne'
  have hg1_pos : 0 < g 1 := by
    have hg1_eq : g 1 = ((1 + r ^ m) / (1 - r ^ m)) *
        (2 * improvedRogosinskiSum N m k r - 1) := by
      dsimp [g]; rw [improvedRogosinskiSum_def, one_mul]
      have hterm : ∑ n ∈ Finset.Icc 1 N,
          (1 + 1) * (1 : ℝ) ^ (n - 1) * r ^ (k * n) / (1 - r ^ m) ^ (n + 1) =
          ((1 + r ^ m) / (1 - r ^ m)) * 2 *
            ∑ n ∈ Finset.Icc 1 N, r ^ (k * n) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have h2m : 1 - r ^ (2 * m) = (1 - r ^ m) * (1 + r ^ m) := by
          have : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
          rw [this]; ring
        have hpow : (1 - r ^ m) ^ (n + 1) = (1 - r ^ m) ^ (n - 1) * (1 - r ^ m) ^ 2 := by
          have hexp : n + 1 = (n - 1) + 2 := by omega
          rw [hexp, pow_add]
        have hne_nm1 : (1 - r ^ m) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) h1rm_pos.ne'
        rw [one_pow, mul_one, h2m, hpow]
        field_simp [h1rm_pos.ne', h1pm_pos.ne', hne_nm1]; ring
      rw [hterm]; ring
    rw [hg1_eq]
    have hgt := one_half_lt_improvedRogosinskiSum_of_gt hN hm hk hr
    exact mul_pos (div_pos h1pm_pos h1rm_pos) (by linarith)
  obtain ⟨a, ha_Ioo, hga_pos⟩ := exists_mem_Ioo_pos_of_continuousAt_one hrm_lt1 hcont hg1_pos
  have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hrm_pos.trans ha_Ioo.1, ha_Ioo.2⟩
  refine ⟨diskMoebiusSub a, fun w ↦ w ^ m, fun w ↦ w ^ k, (r : ℂ),
    isDiskSchur_diskMoebiusSub ⟨by linarith [ha01.1], ha01.2.le⟩,
    isSchwarzOrder_monomial m, isSchwarzOrder_monomial k, hnorm_r, ?_⟩
  rw [norm_diskMoebiusSub_pow_of_le hm hr_Ioo ha01 ha_Ioo.1.le]
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N,
      ‖iteratedDeriv n (diskMoebiusSub a) ((r : ℂ) ^ m) / (n.factorial : ℂ)‖ *
        ‖(r : ℂ) ^ k‖ ^ n =
      (1 - a) * ∑ n ∈ Finset.Icc 1 N,
        (1 + a) * a ^ (n - 1) * r ^ (k * n) / (1 - a * r ^ m) ^ (n + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [norm_iteratedDeriv_diskMoebiusSub_monomial hm (Finset.mem_Icc.mp hn).1 hr_Ioo ha01]
    ring
  rw [hsum_eq]
  have h1arm : 0 < 1 - a * r ^ m := by nlinarith [ha01.1, ha01.2]
  have hid : (a - r ^ m) / (1 - a * r ^ m) +
      (1 - a) * (∑ n ∈ Finset.Icc 1 N,
        (1 + a) * a ^ (n - 1) * r ^ (k * n) / (1 - a * r ^ m) ^ (n + 1)) - 1 =
      (1 - a) * g a := by
    dsimp [g]; field_simp [h1arm.ne']; ring
  have hprod_pos : 0 < (1 - a) * g a := mul_pos (by linarith [ha01.2]) hga_pos
  linarith

/-- **Errata disproof**: for every `2 ≤ N`, the partial Taylor-modulus sum
`∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * (1 / 2) ^ n ≤ 1` fails on `IsDiskSchur`,
refuted by `diskMoebiusSub (2 / 3)` (whose initial three terms sum to `28 / 27 > 1`). -/
theorem not_forall_isDiskSchur_sum_norm_taylorCoeffZero_le_one_at_one_half {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∀ f : ℂ → ℂ, IsDiskSchur f →
      ∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * (1 / 2 : ℝ) ^ n ≤ 1 := by
  intro hall
  let f : ℂ → ℂ := diskMoebiusSub (2 / 3)
  have hf : IsDiskSchur f := isDiskSchur_diskMoebiusSub (by norm_num)
  have ha_Ioo : (2 / 3 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hle1 := hall f hf
  have hsub : Finset.range 3 ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
  have h3_le : ∑ n ∈ Finset.range 3, ‖taylorCoeffZero f n‖ * (1 / 2 : ℝ) ^ n ≤
      ∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * (1 / 2 : ℝ) ^ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have h0 : ‖taylorCoeffZero f 0‖ = 2 / 3 := by
    dsimp [f]
    rw [taylorCoeffZero_diskMoebiusSub_zero, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h1 : ‖taylorCoeffZero f 1‖ = 5 / 9 := by
    dsimp [f]
    rw [norm_taylorCoeffZero_diskMoebiusSub_succ ha_Ioo le_rfl]
    norm_num
  have h2 : ‖taylorCoeffZero f 2‖ = 10 / 27 := by
    dsimp [f]
    rw [norm_taylorCoeffZero_diskMoebiusSub_succ ha_Ioo (by omega : 1 ≤ 2)]
    norm_num
  have hsum3 : ∑ n ∈ Finset.range 3, ‖taylorCoeffZero f n‖ * (1 / 2 : ℝ) ^ n = 28 / 27 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    norm_num
  linarith

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball 0 1) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

private lemma range_succ_sum_eq_zero_add_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), g n = g 0 + ∑ n ∈ Finset.Icc 1 N, g n := by
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- **Sharp repaired partial Bohr–Rogosinski coefficient inequality**: for every `f ∈ IsDiskSchur`,
`1 ≤ N`, and `r ∈ [0, bohrRogosinskiCoeffRadius N]`,
`∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * r ^ n ≤ 1`, obtained by passing to the
`m → ∞` limit in `improved_rogosinski_inequality` with `ωm(z) = z ^ m` and `ω₁ = id`. -/
theorem sum_norm_taylorCoeffZero_le_one_of_le_bohrRogosinskiCoeffRadius {f : ℂ → ℂ} {N : ℕ}
    {r : ℝ} (hf : IsDiskSchur f) (hN : 1 ≤ N)
    (hr : r ∈ Set.Icc 0 (bohrRogosinskiCoeffRadius N)) :
    ∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * r ^ n ≤ 1 := by
  have hR_Ioo := bohrRogosinskiCoeffRadius_mem_Ioo hN
  have hlt_case : ∀ s : ℝ, 0 ≤ s → s < bohrRogosinskiCoeffRadius N →
      ∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * s ^ n ≤ 1 := by
    intro s hs0 hsR
    have hs1 : s < 1 := hsR.trans hR_Ioo.2
    have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
    have hpow_real : Tendsto (fun m : ℕ ↦ s ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
    have hpow_c : Tendsto (fun m : ℕ ↦ (s : ℂ) ^ m) atTop (𝓝 0) := by
      have hc0 : Tendsto (fun m : ℕ ↦ ((s ^ m : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hpow_real
      rw [Complex.ofReal_zero] at hc0
      exact hc0.congr fun m ↦ by push_cast; rfl
    have hf_cont : ContinuousAt f 0 := hf.differentiableOn.continuousOn.continuousAt h0_nhds
    have hlim_0 : Tendsto (fun m : ℕ ↦ ‖f ((s : ℂ) ^ m)‖) atTop
        (𝓝 (‖taylorCoeffZero f 0‖ * s ^ 0)) := by
      rw [taylorCoeffZero_zero, pow_zero, mul_one]
      exact hf_cont.norm.tendsto.comp hpow_c
    have hlim_sum : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
          ‖iteratedDeriv n f ((s : ℂ) ^ m) / (n.factorial : ℂ)‖ * s ^ n) atTop
        (𝓝 (∑ n ∈ Finset.Icc 1 N, ‖taylorCoeffZero f n‖ * s ^ n)) := by
      refine tendsto_finsetSum _ fun n _ ↦ ?_
      have hn_cont : ContinuousAt (iteratedDeriv n f) 0 :=
        (differentiableOn_iteratedDeriv_ball hf.differentiableOn n).continuousOn.continuousAt
          h0_nhds
      have hdiv_cont : ContinuousAt (fun w : ℂ ↦ iteratedDeriv n f w / (n.factorial : ℂ)) 0 :=
        hn_cont.div_const _
      rw [taylorCoeffZero_def]
      exact (hdiv_cont.norm.tendsto.comp hpow_c).mul_const (s ^ n)
    have hlim := hlim_0.add hlim_sum
    have hrad_lim := tendsto_improvedRogosinskiRadius_atTop_m hN
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hrad_lim.eventually (lt_mem_nhds hsR))
    have hev_le : ∀ᶠ m : ℕ in atTop,
        ‖f ((s : ℂ) ^ m)‖ + ∑ n ∈ Finset.Icc 1 N,
          ‖iteratedDeriv n f ((s : ℂ) ^ m) / (n.factorial : ℂ)‖ * s ^ n ≤ 1 := by
      rw [Filter.eventually_atTop]
      refine ⟨max M 1, fun m hm ↦ ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
      have hnorm_s : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
      have hs_le : ‖(s : ℂ)‖ ≤ improvedRogosinskiRadius N m 1 := by
        rw [hnorm_s]
        exact (hM m (le_trans (le_max_left M 1) hm)).le
      have hrog := improved_rogosinski_inequality hf hN hm1 le_rfl
        (isSchwarzOrder_monomial m) isSchwarzOrder_id hs_le
      simp only [id_eq, hnorm_s] at hrog
      exact hrog
    rw [range_succ_sum_eq_zero_add_Icc]
    exact le_of_tendsto hlim hev_le
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · set R : ℝ := bohrRogosinskiCoeffRadius N
    have hseq_lim : Tendsto (fun j : ℕ ↦ (1 - (1 / 2 : ℝ) ^ (j + 1)) * R) atTop (𝓝 R) := by
      have hhalf : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).sub hhalf).mul_const R
      rwa [sub_zero, one_mul] at hmul
    have hpoly_cont : Continuous (fun s : ℝ ↦
        ∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * s ^ n) := by fun_prop
    refine le_of_tendsto ((hpoly_cont.tendsto R).comp hseq_lim) ?_
    filter_upwards with j
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    exact hlt_case _ (mul_nonneg (by linarith) hR_Ioo.1.le)
      (mul_lt_of_lt_one_left hR_Ioo.1 (by linarith))
  · exact hlt_case r hr.1 hlt

/-- Valid `N = 1` specialization on `[0, 1 / 2]`: for every `f ∈ IsDiskSchur` and
`r ∈ [0, 1 / 2]`, `∑ n ∈ Finset.range 2, ‖taylorCoeffZero f n‖ * r ^ n ≤ 1`. -/
theorem sum_norm_taylorCoeffZero_one_le_one {f : ℂ → ℂ} {r : ℝ} (hf : IsDiskSchur f)
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∑ n ∈ Finset.range 2, ‖taylorCoeffZero f n‖ * r ^ n ≤ 1 := by
  apply sum_norm_taylorCoeffZero_le_one_of_le_bohrRogosinskiCoeffRadius hf le_rfl
  rwa [bohrRogosinskiCoeffRadius_one]

/-- **Sharpness of `bohrRogosinskiCoeffRadius N`**: for `1 ≤ N` and every
`r ∈ (bohrRogosinskiCoeffRadius N, 1)`, there exists `f ∈ IsDiskSchur` with
`1 < ∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * r ^ n`. -/
theorem exists_isDiskSchur_one_lt_sum_norm_taylorCoeffZero {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Ioo (bohrRogosinskiCoeffRadius N) 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧
      1 < ∑ n ∈ Finset.range (N + 1), ‖taylorCoeffZero f n‖ * r ^ n := by
  have hR_Ioo := bohrRogosinskiCoeffRadius_mem_Ioo hN
  have hr_pos : 0 < r := hR_Ioo.1.trans hr.1
  have hsum_gt : 1 / 2 < ∑ n ∈ Finset.Icc 1 N, r ^ n := by
    rw [← coeffSum_bohrRogosinskiCoeffRadius hN]
    have h1_mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    exact Finset.sum_lt_sum
      (fun n _ ↦ pow_le_pow_left₀ hR_Ioo.1.le hr.1.le n)
      ⟨1, h1_mem, by simpa using hr.1⟩
  let g : ℝ → ℝ := fun a ↦ (1 + a) * (∑ n ∈ Finset.Icc 1 N, a ^ (n - 1) * r ^ n) - 1
  have hcont : ContinuousAt g 1 := by fun_prop
  have hg1_pos : 0 < g 1 := by
    have hg1_eq : g 1 = 2 * (∑ n ∈ Finset.Icc 1 N, r ^ n) - 1 := by
      dsimp [g]; simp [one_add_one_eq_two]
    linarith
  obtain ⟨a, ha01, hga_pos⟩ := exists_mem_Ioo_pos_of_continuousAt_one zero_lt_one hcont hg1_pos
  have ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha01.1], ha01.2⟩
  refine ⟨diskMoebiusSub a, isDiskSchur_diskMoebiusSub ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩, ?_⟩
  rw [range_succ_sum_eq_zero_add_Icc]
  have h0 : ‖taylorCoeffZero (diskMoebiusSub a) 0‖ * r ^ 0 = a := by
    rw [taylorCoeffZero_diskMoebiusSub_zero, pow_zero, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ha01.1.le]
  have hIcc : ∑ n ∈ Finset.Icc 1 N, ‖taylorCoeffZero (diskMoebiusSub a) n‖ * r ^ n =
      (1 - a ^ 2) * ∑ n ∈ Finset.Icc 1 N, a ^ (n - 1) * r ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [norm_taylorCoeffZero_diskMoebiusSub_succ ha_Ioo (Finset.mem_Icc.mp hn).1,
      abs_of_pos ha01.1]
    ring
  rw [h0, hIcc]
  have hid : a + (1 - a ^ 2) * (∑ n ∈ Finset.Icc 1 N, a ^ (n - 1) * r ^ n) - 1 =
      (1 - a) * g a := by dsimp [g]; ring
  have hprod_pos : 0 < (1 - a) * g a := mul_pos (by linarith [ha01.2]) hga_pos
  linarith

/-- For every `f ∈ IsDiskSchur` and `r ∈ [0, 1)`, the Taylor-modulus series
`∑' n, ‖taylorCoeffZero f n‖ * r ^ n` is summable. -/
theorem summable_norm_taylorCoeffZero_mul_pow {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 n))
    (fun n ↦ ?_) (summable_geometric_of_lt_one hr.1 hr.2)
  have hcoeff_le1 : ‖taylorCoeffZero f n‖ ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [taylorCoeffZero_zero]; exact hf.norm_le_one (mem_ball_self one_pos)
    · exact (hf.norm_taylorCoeffZero_le (Nat.one_le_iff_ne_zero.mpr hn0)).trans
        (by nlinarith [sq_nonneg ‖taylorCoeffZero f 0‖])
  exact mul_le_of_le_one_left (pow_nonneg hr.1 n) hcoeff_le1

/-- **Classical Bohr inequality deduced from the improved Rogosinski limit**: for every
`f ∈ IsDiskSchur` and `r ∈ [0, 1 / 3]`, `∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n ≤ 1`. -/
theorem tsum_norm_taylorCoeffZero_le_one_of_le_one_third {f : ℂ → ℂ} {r : ℝ}
    (hf : IsDiskSchur f) (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 n)) fun k ↦ ?_
  rcases k with _ | n
  · rw [Finset.range_zero, Finset.sum_empty]; norm_num
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [zero_add, Finset.sum_range_one, pow_zero, mul_one, taylorCoeffZero_zero]
      exact hf.norm_le_one (mem_ball_self one_pos)
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hR := (one_third_lt_bohrRogosinskiCoeffRadius_le_one_half hn1).1
      exact sum_norm_taylorCoeffZero_le_one_of_le_bohrRogosinskiCoeffRadius hf hn1
        ⟨hr.1, hr.2.trans hR.le⟩

/-! ### 4. Sharp squared improved Bohr inequality (`\label{Th4}` & Remark 3.6) -/

/-- On the closed disk `‖z‖ ≤ improvedBohrSqRadius m k`, the higher-derivative Bohr series is
summable. -/
theorem summable_improved_bohr_sq {f ωm ωk : ℂ → ℂ} {m k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ ≤ improvedBohrSqRadius m k) :
    Summable (fun n : ℕ ↦
      ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ * ‖ωk z‖ ^ (n + 2)) :=
  summable_norm_iteratedDeriv_div_factorial_mul_pow hf hm hk hωm hωk
    (hz.trans_lt (improvedBohrSqRadius_lt_sumPowRoot hm hk))

/-- **Sharp squared improved Bohr inequality with two Schwarz functions**: for every
`f ∈ IsDiskSchur`, `1 ≤ m`, `1 ≤ k`, `ωm ∈ IsSchwarzOrder m`, `ωk ∈ IsSchwarzOrder k`, and
`z : ℂ` with `‖z‖ ≤ improvedBohrSqRadius m k`,
`‖f (ωm z)‖ ^ 2 + ∑' n, ‖f^{(n+2)}(ωm z) / (n + 2)!‖ * ‖ωk z‖ ^ (n + 2) ≤ 1`. -/
theorem improved_bohr_sq_inequality {f ωm ωk : ℂ → ℂ} {m k : ℕ}
    (hf : IsDiskSchur f) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hωm : IsSchwarzOrder m ωm) (hωk : IsSchwarzOrder k ωk)
    {z : ℂ} (hz : ‖z‖ ≤ improvedBohrSqRadius m k) :
    ‖f (ωm z)‖ ^ 2 +
      ∑' n : ℕ, ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ *
        ‖ωk z‖ ^ (n + 2) ≤ 1 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_sum : r < sumPowRoot m k := hz.trans_lt (improvedBohrSqRadius_lt_sumPowRoot hm hk)
  have hr1 : r < 1 := hr_sum.trans (sumPowRoot_mem_Ioo hm hk).2
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have h1r2m_pos : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hsep_pos : 0 < 1 - r ^ k - r ^ m :=
    (one_sub_pow_sub_pow_pos_iff hm hk ⟨hr0, hr1⟩).mpr hr_sum
  have hden_pos : 0 < (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m) := mul_pos h1r2m_pos hsep_pos
  set α : ℝ := r ^ (2 * k) / ((1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m))
  have hα_le1 : α ≤ 1 := by
    have heq := improvedBohrSqEq_nonpos_of_le hm hk ⟨hr0, hz⟩
    rw [improvedBohrSqEq_def] at heq
    dsimp [α]; rw [div_le_one hden_pos]; linarith
  have htail := tsum_norm_iteratedDeriv_div_factorial_mul_pow_le hf hm hk hωm hωk hr_sum
  have hf_le1 : ‖f (ωm z)‖ ≤ 1 := hf.norm_le_one (hωm.mapsTo_ball hm hz_ball)
  have hquad := sq_quad_majorant_mono hα_le1 (norm_nonneg (f (ωm z))) hf_le1
  linarith

/-- **Sharpness of `improvedBohrSqRadius m k`**: for `1 ≤ m`, `1 ≤ k`, and every radius
`r ∈ (improvedBohrSqRadius m k, 1)`, there exist `f ∈ IsDiskSchur`, `ωm ∈ IsSchwarzOrder m`,
`ωk ∈ IsSchwarzOrder k`, and `z : ℂ` with `‖z‖ = r` for which the higher-derivative Bohr series
is summable and `1 < ‖f (ωm z)‖ ^ 2 + ∑' n, ‖f^{(n+2)}(ωm z) / (n + 2)!‖ * ‖ωk z‖ ^ (n + 2)`. -/
theorem improved_bohr_sq_sharp {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioo (improvedBohrSqRadius m k) 1) :
    ∃ f ωm ωk : ℂ → ℂ, ∃ z : ℂ,
      IsDiskSchur f ∧ IsSchwarzOrder m ωm ∧ IsSchwarzOrder k ωk ∧ ‖z‖ = r ∧
        Summable (fun n : ℕ ↦
          ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ * ‖ωk z‖ ^ (n + 2)) ∧
        1 < ‖f (ωm z)‖ ^ 2 +
          ∑' n : ℕ, ‖iteratedDeriv (n + 2) f (ωm z) / ((n + 2).factorial : ℂ)‖ *
            ‖ωk z‖ ^ (n + 2) := by
  have hr_pos : 0 < r := (improvedBohrSqRadius_mem_Ioo hm hk).1.trans hr.1
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr.2⟩
  have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
  have h1rm_pos : 0 < 1 - r ^ m := sub_pos.mpr hrm_lt1
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  rcases lt_or_ge r (sumPowRoot m k) with hlt | hge
  · have hsep_pos : 0 < 1 - r ^ k - r ^ m :=
      (one_sub_pow_sub_pow_pos_iff hm hk ⟨hr_pos.le, hr.2⟩).mpr hlt
    let g : ℝ → ℝ := fun a ↦
      (a * r ^ (2 * k) / (1 - a * (r ^ k + r ^ m)) - (1 - r ^ (2 * m))) / (1 - a * r ^ m) ^ 2
    have hsep1_ne : (1 - 1 * (r ^ k + r ^ m) : ℝ) ≠ 0 := by
      have h1 : 1 - 1 * (r ^ k + r ^ m) = 1 - r ^ k - r ^ m := by ring
      rw [h1]; exact hsep_pos.ne'
    have hcont : ContinuousAt g 1 := by
      refine ContinuousAt.div
        (ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) hsep1_ne)
          continuousAt_const)
        (by fun_prop) ?_
      rw [one_mul]; exact pow_ne_zero 2 h1rm_pos.ne'
    have hg1_pos : 0 < g 1 := by
      have hg1_eq : g 1 = improvedBohrSqEq m k r / ((1 - r ^ k - r ^ m) * (1 - r ^ m) ^ 2) := by
        dsimp [g]; rw [improvedBohrSqEq_def]
        have h1 : 1 - 1 * (r ^ k + r ^ m) = 1 - r ^ k - r ^ m := by ring
        rw [one_mul, h1]; field_simp [h1rm_pos.ne', hsep_pos.ne']
      rw [hg1_eq]
      exact div_pos (improvedBohrSqEq_pos_of_gt hm hk hr) (mul_pos hsep_pos (pow_pos h1rm_pos 2))
    obtain ⟨a, ha_Ioo, hga_pos⟩ := exists_mem_Ioo_pos_of_continuousAt_one hrm_lt1 hcont hg1_pos
    have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hrm_pos.trans ha_Ioo.1, ha_Ioo.2⟩
    have har : a * (r ^ k + r ^ m) < 1 := by nlinarith [ha01.1, ha01.2, hsep_pos]
    have hhas := hasSum_diskMoebiusSub_tail (k := k) hm hr_Ioo ha01 har
    refine ⟨diskMoebiusSub a, fun w ↦ w ^ m, fun w ↦ w ^ k, (r : ℂ),
      isDiskSchur_diskMoebiusSub ⟨by linarith [ha01.1], ha01.2.le⟩,
      isSchwarzOrder_monomial m, isSchwarzOrder_monomial k, hnorm_r, hhas.summable, ?_⟩
    rw [norm_diskMoebiusSub_pow_of_le hm hr_Ioo ha01 ha_Ioo.1.le, hhas.tsum_eq]
    have h1arm : 0 < 1 - a * r ^ m := by nlinarith [ha01.1, ha01.2]
    have h1aS : 0 < 1 - a * (r ^ k + r ^ m) := sub_pos.mpr har
    have h2m : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have hid : ((a - r ^ m) / (1 - a * r ^ m)) ^ 2 +
        (1 - a ^ 2) * a * r ^ (2 * k) / ((1 - a * r ^ m) ^ 2 * (1 - a * (r ^ k + r ^ m))) - 1 =
        (1 - a ^ 2) * g a := by
      dsimp [g]; rw [h2m]; field_simp [h1arm.ne', h1aS.ne']; ring
    have ha2_pos : 0 < 1 - a ^ 2 := by nlinarith [ha01.1, ha01.2]
    have hprod_pos : 0 < (1 - a ^ 2) * g a := mul_pos ha2_pos hga_pos
    linarith
  · obtain ⟨a, ha01, har, htail_gt1⟩ :=
      exists_diskMoebiusSub_tail_gt_one_of_sumPowRoot_le hm hk ⟨hge, hr.2⟩
    have hhas := hasSum_diskMoebiusSub_tail (k := k) hm hr_Ioo ha01 har
    refine ⟨diskMoebiusSub a, fun w ↦ w ^ m, fun w ↦ w ^ k, (r : ℂ),
      isDiskSchur_diskMoebiusSub ⟨by linarith [ha01.1], ha01.2.le⟩,
      isSchwarzOrder_monomial m, isSchwarzOrder_monomial k, hnorm_r, hhas.summable, ?_⟩
    rw [hhas.tsum_eq]
    linarith [sq_nonneg ‖diskMoebiusSub a ((r : ℂ) ^ m)‖]

/-- Specialization of the sharp squared improved Bohr inequality to `m = 1`, `k = 1`, and
`ω₁ = id`: for every `f ∈ IsDiskSchur` and every `z : ℂ` with `‖z‖ ≤ improvedBohrSqRadius 1 1`,
`‖f z‖ ^ 2 + ∑' n, ‖f^{(n+2)}(z) / (n + 2)!‖ * ‖z‖ ^ (n + 2) ≤ 1`. -/
theorem improved_bohr_sq_inequality_id {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : ‖z‖ ≤ improvedBohrSqRadius 1 1) :
    ‖f z‖ ^ 2 +
      ∑' n : ℕ, ‖iteratedDeriv (n + 2) f z / ((n + 2).factorial : ℂ)‖ * ‖z‖ ^ (n + 2) ≤ 1 := by
  simpa using
    improved_bohr_sq_inequality hf le_rfl le_rfl isSchwarzOrder_id isSchwarzOrder_id hz

end Papers.arxiv_2504_19133
