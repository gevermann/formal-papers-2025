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
# Theorem 3.3, Remark 3.4, Table 3, and Theorem B Part 2 of `arXiv:2510.00684`

This module formalizes Theorem 3.3 (`\label{T7}`, `Biswas.tex:344-382`), Remark 3.4
(`Biswas.tex:383-389`), Table 3 (`Biswas.tex:391-404`), and Theorem B Part 2
(`Biswas.tex:116-118`) of Raju Biswas and Rajib Mandal, *A unified framework for Bohr-type
inequalities using multiple Schwarz functions* (`arXiv:2510.00684v1`).

## Main declarations

* `Papers.arxiv_2510_00684.thm3_3UpperEqFun`, `Papers.arxiv_2510_00684.thm3_3UpperRadius`,
  and `Papers.arxiv_2510_00684.existsUnique_thm3_3UpperRadius`: the auxiliary equation
  $1 - r^{2m} - r^q = 0$ and its unique root $R_{2,m,q} \in (0, 1)$ (`Biswas.tex:346, 360`).
* `Papers.arxiv_2510_00684.thm3_3EqFun`, `Papers.arxiv_2510_00684.thm3_3Radius`, and
  `Papers.arxiv_2510_00684.existsUnique_thm3_3Radius`: the Bohr-radius equation
  $F_{m,p,q,k}(r) = 0$ and its unique root $r_{m,p,q,k} \in (0, R_{2,m,q})$ (`Biswas.tex:347, 366`).
* `Papers.arxiv_2510_00684.theorem3_3_bohr_inequality` and
  `Papers.arxiv_2510_00684.theorem3_3_radius_sharp`: Theorem 3.3 and sharpness of $r_{m,p,q,k}$.
* `Papers.arxiv_2510_00684.remark3_4_tendsto_theoremB_part2_radius` and
  `Papers.arxiv_2510_00684.remark3_4_unit_case`: Remark 3.4 (`Biswas.tex:383-389`).
* `Papers.arxiv_2510_00684.theoremB_part2_bohr_inequality`,
  `Papers.arxiv_2510_00684.theoremB_part2_bohr_inequality_unit_supNorm`,
  `Papers.arxiv_2510_00684.theoremB_part2_bohr_inequality_homogeneous`,
  `Papers.arxiv_2510_00684.theoremB_part2_radius_sharp`, and
  `Papers.arxiv_2510_00684.theoremB_part2_unscaled_counterexample`: Theorem B Part 2
  (`Biswas.tex:116-118`), its sharpness, homogeneous rescaling, and unscaled counterexample.
* `Papers.arxiv_2510_00684.table3_m1_q1`, `table3_m3_q3`, `table3_m3_q2`, `table3_m5_q30`,
  `table3_m10_q30`: Table 3 values and enclosures for $R_{2,m,q}$ (`Biswas.tex:391-404`).
* `Papers.arxiv_2510_00684.theorem3_3_nonvacuity`: simultaneous non-degenerate witness of all
  hypotheses of Theorem 3.3.
-/

public section

namespace Papers.arxiv_2510_00684

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

/-! ### 1. Upper radius $R_{2,m,q}$ for Theorem 3.3 -/

/-- Auxiliary function $1 - r^{2m} - r^q$ whose unique root in $(0, 1)$ is $R_{2,m,q}$
(`Biswas.tex:346, 360`). -/
def thm3_3UpperEqFun (m q : ℕ) (r : ℝ) : ℝ :=
  1 - r ^ (2 * m) - r ^ q

/-- Untagged unfolding lemma for `thm3_3UpperEqFun`. -/
theorem thm3_3UpperEqFun_def (m q : ℕ) (r : ℝ) :
    thm3_3UpperEqFun m q r = 1 - r ^ (2 * m) - r ^ q := by rfl

private lemma thm3_3UpperEqFun_strictAntiOn {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    StrictAntiOn (thm3_3UpperEqFun m q) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [thm3_3UpperEqFun_def, thm3_3UpperEqFun_def]
  have h1 : x ^ (2 * m) < y ^ (2 * m) := pow_lt_pow_left₀ hxy hx (by omega)
  have h2 : x ^ q < y ^ q := pow_lt_pow_left₀ hxy hx (by omega)
  linarith

/-- Existence and uniqueness of the root $R_{2,m,q} \in (0, 1)$ of $1 - r^{2m} - r^q = 0$
for all $m, q \ge 1$ (`Biswas.tex:346, 360`). -/
theorem existsUnique_thm3_3UpperRadius {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ thm3_3UpperEqFun m q R = 0 := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (2 * m) + r ^ q) (Icc (0 : ℝ) 1) := by
    fun_prop
  have h0 : (0 : ℝ) ^ (2 * m) + (0 : ℝ) ^ q = 0 := by
    rw [zero_pow (by omega), zero_pow (by omega), add_zero]
  have h1 : (1 : ℝ) ^ (2 * m) + (1 : ℝ) ^ q = 2 := by norm_num
  have hmem : (1 : ℝ) ∈ Icc ((0 : ℝ) ^ (2 * m) + (0 : ℝ) ^ q) ((1 : ℝ) ^ (2 * m) + (1 : ℝ) ^ q) :=
    by rw [h0, h1]; norm_num
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have hR_root : thm3_3UpperEqFun m q R = 0 := by
    rw [thm3_3UpperEqFun_def]
    linarith
  have hR_pos : 0 < R := by
    rcases eq_or_lt_of_le hR_Icc.1 with rfl | hpos
    · linarith
    · exact hpos
  have hR_lt1 : R < 1 := by
    rcases eq_or_lt_of_le hR_Icc.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨R, ⟨⟨hR_pos, hR_lt1⟩, hR_root⟩, ?_⟩
  intro y ⟨hy_Ioo, hy_root⟩
  have hanti := thm3_3UpperEqFun_strictAntiOn hm hq
  rcases lt_trichotomy y R with hlt | rfl | hgt
  · exact absurd (hanti hy_Ioo.1.le hR_pos.le hlt) (by rw [hy_root, hR_root]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hanti hR_pos.le hy_Ioo.1.le hgt) (by rw [hy_root, hR_root]; exact lt_irrefl 0)

/-- The upper radius $R_{2,m,q} \in (0, 1)$, unique root of $1 - r^{2m} - r^q = 0$
(`Biswas.tex:346, 360`). -/
noncomputable def thm3_3UpperRadius (m q : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ 1 ≤ q then (existsUnique_thm3_3UpperRadius h.1 h.2).exists.choose else 0

/-- Untagged unfolding lemma for `thm3_3UpperRadius`. -/
theorem thm3_3UpperRadius_def (m q : ℕ) :
    thm3_3UpperRadius m q =
      if h : 1 ≤ m ∧ 1 ≤ q then (existsUnique_thm3_3UpperRadius h.1 h.2).exists.choose else 0 := by
  rfl

/-- For $m, q \ge 1$, $R_{2,m,q} \in (0, 1)$. -/
theorem thm3_3UpperRadius_mem_Ioo {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    thm3_3UpperRadius m q ∈ Ioo (0 : ℝ) 1 := by
  rw [thm3_3UpperRadius_def]
  split_ifs with h
  · exact (existsUnique_thm3_3UpperRadius hm hq).exists.choose_spec.1
  · exact absurd ⟨hm, hq⟩ h

/-- For $m, q \ge 1$, $1 - R_{2,m,q}^{2m} - R_{2,m,q}^q = 0$. -/
theorem thm3_3UpperRadius_root_eq {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    thm3_3UpperEqFun m q (thm3_3UpperRadius m q) = 0 := by
  rw [thm3_3UpperRadius_def]
  split_ifs with h
  · exact (existsUnique_thm3_3UpperRadius hm hq).exists.choose_spec.2
  · exact absurd ⟨hm, hq⟩ h

/-- Characterization of $R_{2,m,q}$ as the unique root in $(0, 1)$. -/
private lemma thm3_3UpperRadius_eq_of_root {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hroot : thm3_3UpperEqFun m q r = 0) :
    thm3_3UpperRadius m q = r := by
  have hu := existsUnique_thm3_3UpperRadius hm hq
  exact (hu.unique ⟨thm3_3UpperRadius_mem_Ioo hm hq, thm3_3UpperRadius_root_eq hm hq⟩
    ⟨hr, hroot⟩)

/-- For $0 \le r \le R_{2,m,q}$, $1 - r^{2m} - r^q \ge 0$ (`Biswas.tex:360`). -/
theorem thm3_3UpperEqFun_nonneg_of_le {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ thm3_3UpperRadius m q) :
    0 ≤ thm3_3UpperEqFun m q r := by
  rw [← thm3_3UpperRadius_root_eq hm hq]
  exact (thm3_3UpperEqFun_strictAntiOn hm hq).antitoneOn hr0
    (thm3_3UpperRadius_mem_Ioo hm hq).1.le hr

/-- For $r > R_{2,m,q}$, $1 - r^{2m} - r^q < 0$ (`Biswas.tex:367`). -/
theorem thm3_3UpperEqFun_neg_of_gt {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr : thm3_3UpperRadius m q < r) :
    thm3_3UpperEqFun m q r < 0 := by
  have hR0 : 0 ≤ thm3_3UpperRadius m q := (thm3_3UpperRadius_mem_Ioo hm hq).1.le
  rw [← thm3_3UpperRadius_root_eq hm hq]
  exact thm3_3UpperEqFun_strictAntiOn hm hq hR0 (hR0.trans hr.le) hr

private lemma lt_thm3_3UpperRadius_of_pos {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr0 : 0 ≤ r) (hpos : 0 < thm3_3UpperEqFun m q r) :
    r < thm3_3UpperRadius m q := by
  by_contra hle
  push Not at hle
  have := (thm3_3UpperEqFun_strictAntiOn hm hq).antitoneOn
    (thm3_3UpperRadius_mem_Ioo hm hq).1.le hr0 hle
  rw [thm3_3UpperRadius_root_eq hm hq] at this
  linarith

private lemma thm3_3UpperRadius_lt_of_neg {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr0 : 0 ≤ r) (hneg : thm3_3UpperEqFun m q r < 0) :
    thm3_3UpperRadius m q < r := by
  by_contra hle
  push Not at hle
  have := thm3_3UpperEqFun_nonneg_of_le hm hq hr0 hle
  linarith

/-! ### 2. Bohr radius $r_{m,p,q,k}$ for Theorem 3.3 -/

/-- The Bohr-radius equation function
$F_{m,p,q,k}(r) = -\frac{1 - r^{2m} - r^q}{(1 + r^m)^2} + \frac{(r^p + k) r^p}{1 - r^p}$,
where $k = \mathrm{beltramiEccentricity}(K) = (K - 1)/(K + 1)$ (`Biswas.tex:347, 366`). -/
noncomputable def thm3_3EqFun (m p q : ℕ) (K r : ℝ) : ℝ :=
  -(1 - r ^ (2 * m) - r ^ q) / (1 + r ^ m) ^ 2 +
    (r ^ p + beltramiEccentricity K) * r ^ p / (1 - r ^ p)

/-- Untagged unfolding lemma for `thm3_3EqFun`. -/
theorem thm3_3EqFun_def (m p q : ℕ) (K r : ℝ) :
    thm3_3EqFun m p q K r =
      -(1 - r ^ (2 * m) - r ^ q) / (1 + r ^ m) ^ 2 +
        (r ^ p + beltramiEccentricity K) * r ^ p / (1 - r ^ p) := by rfl

private lemma beltramiEccentricity_nonneg_of_one_le {K : ℝ} (hK : 1 ≤ K) :
    0 ≤ beltramiEccentricity K :=
  (isBeltramiCoeff_beltramiEccentricity hK).1

private lemma thm3_3EqFun_first_strictMonoOn {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    StrictMonoOn (fun r : ℝ ↦ -(1 - r ^ (2 * m) - r ^ q) / (1 + r ^ m) ^ 2) (Ico (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ -(1 - r ^ (2 * m) - r ^ q) / (1 + r ^ m) ^ 2)
      (Ico (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
    have hrm : 0 ≤ r ^ m := pow_nonneg hr.1 m
    positivity
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun r hr ↦ ?_
  rw [interior_Ico] at hr
  have hd_num : HasDerivAt (fun x : ℝ ↦ -(1 - x ^ (2 * m) - x ^ q))
      ((2 * m : ℕ) * r ^ (2 * m - 1) + q * r ^ (q - 1)) r := by
    have h1 := hasDerivAt_pow (2 * m) r
    have h2 := hasDerivAt_pow q r
    convert (((hasDerivAt_const r (1 : ℝ)).sub h1).sub h2).neg using 1
    ring
  have hd_den : HasDerivAt (fun x : ℝ ↦ (1 + x ^ m) ^ 2)
      (2 * (1 + r ^ m) * (m * r ^ (m - 1))) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ m) ((m : ℝ) * r ^ (m - 1)) r := by
      convert (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow m r) using 1
      ring
    convert h1.pow 2 using 1
    ring
  have hden_pos : 0 < 1 + r ^ m := by linarith [pow_nonneg hr.1.le m]
  have hd : HasDerivAt (fun x : ℝ ↦ -(1 - x ^ (2 * m) - x ^ q) / (1 + x ^ m) ^ 2)
      (((((2 * m : ℕ) : ℝ) * r ^ (2 * m - 1) + (q : ℝ) * r ^ (q - 1)) * (1 + r ^ m) ^ 2 -
        -(1 - r ^ (2 * m) - r ^ q) * (2 * (1 + r ^ m) * ((m : ℝ) * r ^ (m - 1)))) /
        ((1 + r ^ m) ^ 2) ^ 2) r :=
    hd_num.div hd_den (pow_ne_zero 2 hden_pos.ne')
  rw [hd.deriv]
  have hpow2m : r ^ (2 * m - 1) = r ^ m * r ^ (m - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2m' : r ^ (2 * m) = r ^ m * r ^ m := by
    rw [← pow_add, two_mul]
  have hnum_eq :
      (((2 * m : ℕ) : ℝ) * r ^ (2 * m - 1) + (q : ℝ) * r ^ (q - 1)) * (1 + r ^ m) ^ 2 -
        -(1 - r ^ (2 * m) - r ^ q) * (2 * (1 + r ^ m) * ((m : ℝ) * r ^ (m - 1))) =
      (1 + r ^ m) * (2 * (m : ℝ) * r ^ (m - 1) * (1 + r ^ m - r ^ q) +
        (q : ℝ) * r ^ (q - 1) * (1 + r ^ m)) := by
    rw [hpow2m, hpow2m']
    push_cast
    ring
  rw [hnum_eq]
  have hrq_lt : r ^ q < 1 := pow_lt_one₀ hr.1.le hr.2 (by omega)
  have hrm_nonneg : 0 ≤ r ^ m := pow_nonneg hr.1.le m
  have h1 : 0 < 1 + r ^ m - r ^ q := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hrm1_pos : 0 < r ^ (m - 1) := pow_pos hr.1 (m - 1)
  have hrq1_pos : 0 < r ^ (q - 1) := pow_pos hr.1 (q - 1)
  positivity

private lemma thm3_3EqFun_second_strictMonoOn {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : 1 ≤ K) :
    StrictMonoOn (fun r : ℝ ↦ (r ^ p + beltramiEccentricity K) * r ^ p / (1 - r ^ p))
      (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hk0 : 0 ≤ beltramiEccentricity K := beltramiEccentricity_nonneg_of_one_le hK
  have hux : 0 ≤ x ^ p := pow_nonneg hx.1 p
  have huv : x ^ p < y ^ p := pow_lt_pow_left₀ hxy hx.1 (by omega)
  have hx1 : x ^ p < 1 := pow_lt_one₀ hx.1 hx.2 (by omega)
  have hy1 : y ^ p < 1 := pow_lt_one₀ hy.1 hy.2 (by omega)
  have hdx : 0 < 1 - x ^ p := sub_pos.mpr hx1
  have hdy : 0 < 1 - y ^ p := sub_pos.mpr hy1
  rw [div_lt_div_iff₀ hdx hdy]
  have hfac : 0 < (y ^ p - x ^ p) * (y ^ p * (1 - x ^ p) + x ^ p + beltramiEccentricity K) :=
    mul_pos (sub_pos.mpr huv) (by nlinarith)
  linarith

private lemma thm3_3EqFun_strictMonoOn {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    StrictMonoOn (thm3_3EqFun m p q K) (Ico (0 : ℝ) 1) := by
  have h1 := thm3_3EqFun_first_strictMonoOn hm hq
  have h2 := thm3_3EqFun_second_strictMonoOn hp hK
  intro x hx y hy hxy
  rw [thm3_3EqFun_def, thm3_3EqFun_def]
  exact add_lt_add (h1 hx hy hxy) (h2 hx hy hxy)

private lemma thm3_3EqFun_continuousOn {m p q : ℕ} (hp : 1 ≤ p) (K : ℝ) :
    ContinuousOn (thm3_3EqFun m p q K) (Ico (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ -(1 - r ^ (2 * m) - r ^ q) / (1 + r ^ m) ^ 2)
      (Ico (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
      have : 0 ≤ r ^ m := pow_nonneg hr.1 m
      positivity
  have h2 : ContinuousOn (fun r : ℝ ↦ (r ^ p + beltramiEccentricity K) * r ^ p / (1 - r ^ p))
      (Ico (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
      have : r ^ p < 1 := pow_lt_one₀ hr.1 hr.2 (by omega)
      linarith
  exact (h1.add h2).congr fun r _ ↦ thm3_3EqFun_def m p q K r

/-- Existence and uniqueness of the Bohr radius $r_{m,p,q,k} \in (0, 1)$ solving
$F_{m,p,q,k}(r) = 0$ for all $m, p, q \ge 1$ and $K \ge 1$ (`Biswas.tex:347, 366`). -/
theorem existsUnique_thm3_3Radius {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ thm3_3EqFun m p q K r = 0 := by
  set R := thm3_3UpperRadius m q
  have hR_mem : R ∈ Ioo (0 : ℝ) 1 := thm3_3UpperRadius_mem_Ioo hm hq
  have hR_root : 1 - R ^ (2 * m) - R ^ q = 0 := thm3_3UpperRadius_root_eq hm hq
  have h0 : thm3_3EqFun m p q K 0 = -1 := by
    rw [thm3_3EqFun_def, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega),
      zero_pow (by omega)]
    norm_num
  have hR_pos : 0 < thm3_3EqFun m p q K R := by
    rw [thm3_3EqFun_def, hR_root]
    have hRp_pos : 0 < R ^ p := pow_pos hR_mem.1 p
    have hRp_lt1 : R ^ p < 1 := pow_lt_one₀ hR_mem.1.le hR_mem.2 (by omega)
    have hk0 : 0 ≤ beltramiEccentricity K := beltramiEccentricity_nonneg_of_one_le hK
    have h1 : 0 < (R ^ p + beltramiEccentricity K) * R ^ p / (1 - R ^ p) := by
      have : 0 < 1 - R ^ p := sub_pos.mpr hRp_lt1
      positivity
    linarith [show -(0 : ℝ) / (1 + R ^ m) ^ 2 = 0 by ring]
  have hsub : Icc (0 : ℝ) R ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hR_mem.2⟩
  have hcont : ContinuousOn (thm3_3EqFun m p q K) (Icc (0 : ℝ) R) :=
    (thm3_3EqFun_continuousOn hp K).mono hsub
  have hmem : (0 : ℝ) ∈ Icc (thm3_3EqFun m p q K 0) (thm3_3EqFun m p q K R) :=
    ⟨by linarith, hR_pos.le⟩
  obtain ⟨r₀, hr₀_Icc, hr₀_eq⟩ := intermediate_value_Icc hR_mem.1.le hcont hmem
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_Icc.1 with rfl | hpos
    · linarith
    · exact hpos
  have hr₀_lt1 : r₀ < 1 := hr₀_Icc.2.trans_lt hR_mem.2
  refine ⟨r₀, ⟨⟨hr₀_pos, hr₀_lt1⟩, hr₀_eq⟩, ?_⟩
  intro y ⟨hy_Ioo, hy_eq⟩
  have hmono := thm3_3EqFun_strictMonoOn hm hp hq hK
  rcases lt_trichotomy y r₀ with hlt | rfl | hgt
  · exact absurd (hmono ⟨hy_Ioo.1.le, hy_Ioo.2⟩ ⟨hr₀_pos.le, hr₀_lt1⟩ hlt)
      (by rw [hy_eq, hr₀_eq]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hmono ⟨hr₀_pos.le, hr₀_lt1⟩ ⟨hy_Ioo.1.le, hy_Ioo.2⟩ hgt)
      (by rw [hy_eq, hr₀_eq]; exact lt_irrefl 0)

/-- The Bohr radius $r_{m,p,q,k} \in (0, 1)$ of Theorem 3.3 (`Biswas.tex:347, 366`). -/
noncomputable def thm3_3Radius (m p q : ℕ) (K : ℝ) : ℝ :=
  if h : 1 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ K then
    (existsUnique_thm3_3Radius h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

/-- Untagged unfolding lemma for `thm3_3Radius`. -/
theorem thm3_3Radius_def (m p q : ℕ) (K : ℝ) :
    thm3_3Radius m p q K =
      if h : 1 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ K then
        (existsUnique_thm3_3Radius h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
      else 0 := by rfl

/-- For $m, p, q \ge 1$ and $K \ge 1$, $r_{m,p,q,k} \in (0, 1)$. -/
theorem thm3_3Radius_mem_Ioo {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    thm3_3Radius m p q K ∈ Ioo (0 : ℝ) 1 := by
  rw [thm3_3Radius_def]
  split_ifs with h
  · exact (existsUnique_thm3_3Radius hm hp hq hK).exists.choose_spec.1
  · exact absurd ⟨hm, hp, hq, hK⟩ h

/-- For $m, p, q \ge 1$ and $K \ge 1$, $F_{m,p,q,k}(r_{m,p,q,k}) = 0$. -/
theorem thm3_3Radius_root_eq {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    thm3_3EqFun m p q K (thm3_3Radius m p q K) = 0 := by
  rw [thm3_3Radius_def]
  split_ifs with h
  · exact (existsUnique_thm3_3Radius hm hp hq hK).exists.choose_spec.2
  · exact absurd ⟨hm, hp, hq, hK⟩ h

/-- For $0 \le r \le r_{m,p,q,k}$, $F_{m,p,q,k}(r) \le 0$ (`Biswas.tex:364`). -/
theorem thm3_3EqFun_le_zero_of_le {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K r : ℝ} (hK : 1 ≤ K) (hr0 : 0 ≤ r) (hr : r ≤ thm3_3Radius m p q K) :
    thm3_3EqFun m p q K r ≤ 0 := by
  have hmem := thm3_3Radius_mem_Ioo hm hp hq hK
  rw [← thm3_3Radius_root_eq hm hp hq hK]
  exact (thm3_3EqFun_strictMonoOn hm hp hq hK).monotoneOn
    ⟨hr0, hr.trans_lt hmem.2⟩ ⟨hmem.1.le, hmem.2⟩ hr

/-- For $r_{m,p,q,k} < r < 1$, $F_{m,p,q,k}(r) > 0$ (`Biswas.tex:380`). -/
theorem thm3_3EqFun_pos_of_gt {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K r : ℝ} (hK : 1 ≤ K) (hr1 : thm3_3Radius m p q K < r) (hr2 : r < 1) :
    0 < thm3_3EqFun m p q K r := by
  have hmem := thm3_3Radius_mem_Ioo hm hp hq hK
  rw [← thm3_3Radius_root_eq hm hp hq hK]
  exact thm3_3EqFun_strictMonoOn hm hp hq hK ⟨hmem.1.le, hmem.2⟩ ⟨hmem.1.le.trans hr1.le, hr2⟩ hr1

/-- For $m, p, q \ge 1$ and $K \ge 1$, $r_{m,p,q,k} < R_{2,m,q}$ (`Biswas.tex:346, 367`). -/
theorem thm3_3Radius_lt_upperRadius {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    thm3_3Radius m p q K < thm3_3UpperRadius m q := by
  set R := thm3_3UpperRadius m q
  have hR_mem := thm3_3UpperRadius_mem_Ioo hm hq
  have hR_root : 1 - R ^ (2 * m) - R ^ q = 0 := thm3_3UpperRadius_root_eq hm hq
  have hR_pos : 0 < thm3_3EqFun m p q K R := by
    rw [thm3_3EqFun_def, hR_root]
    have hRp_pos : 0 < R ^ p := pow_pos hR_mem.1 p
    have hRp_lt1 : R ^ p < 1 := pow_lt_one₀ hR_mem.1.le hR_mem.2 (by omega)
    have hk0 : 0 ≤ beltramiEccentricity K := beltramiEccentricity_nonneg_of_one_le hK
    have h1 : 0 < (R ^ p + beltramiEccentricity K) * R ^ p / (1 - R ^ p) := by
      have : 0 < 1 - R ^ p := sub_pos.mpr hRp_lt1
      positivity
    linarith [show -(0 : ℝ) / (1 + R ^ m) ^ 2 = 0 by ring]
  by_contra hle
  push Not at hle
  have := thm3_3EqFun_le_zero_of_le hm hp hq hK hR_mem.1.le hle
  linarith

/-! ### 3. Proof of Theorem 3.3 -/

private lemma tsum_taylorCoeffZero_tail_two_le {h : ℂ → ℂ} (hh : IsDiskSchur h)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ρ ^ (n + 2)) ≤
      (1 - ‖h 0‖ ^ 2) * ρ ^ 2 / (1 - ρ) := by
  have hs_h :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh.differentiableOn hρ0 hρ1).comp_injective
      (add_left_injective 2)
  have hs_geom : Summable (fun n : ℕ ↦ ((1 - ‖h 0‖ ^ 2) * ρ ^ 2) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  calc (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ρ ^ (n + 2))
      ≤ ∑' n : ℕ, ((1 - ‖h 0‖ ^ 2) * ρ ^ 2) * ρ ^ n := by
        refine hs_h.tsum_le_tsum (fun n ↦ ?_) hs_geom
        have hc := lemma2_2_taylorCoeff_bound hh (n := n + 2) (by omega)
        rw [taylorCoeffZero_zero] at hc
        calc ‖taylorCoeffZero h (n + 2)‖ * ρ ^ (n + 2)
            ≤ (1 - ‖h 0‖ ^ 2) * ρ ^ (n + 2) :=
              mul_le_mul_of_nonneg_right hc (pow_nonneg hρ0 _)
          _ = ((1 - ‖h 0‖ ^ 2) * ρ ^ 2) * ρ ^ n := by rw [pow_add]; ring
    _ = ((1 - ‖h 0‖ ^ 2) * ρ ^ 2) * ∑' n : ℕ, ρ ^ n := tsum_mul_left
    _ = (1 - ‖h 0‖ ^ 2) * ρ ^ 2 / (1 - ρ) := by
        rw [tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

private lemma pick_ratio_mono {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    (a + x) / (1 + a * x) ≤ (a + y) / (1 + a * y) := by
  have hdx : 0 < 1 + a * x := by nlinarith
  have hdy : 0 < 1 + a * y := by nlinarith
  rw [div_le_div_iff₀ hdx hdy]
  have hfac : 0 ≤ (1 - a ^ 2) * (y - x) :=
    mul_nonneg (by nlinarith) (sub_nonneg.mpr hxy)
  linarith

/-- **Theorem 3.3** (`\label{T7}`, `Biswas.tex:344-367`): for a sense-preserving $K$-quasiconformal
harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$ with $h \in \mathcal{B}$, higher-order
Schwarz functions $\omega_m \in \mathcal{B}_m$, $\omega_p \in \mathcal{B}_p$,
$\omega_q \in \mathcal{B}_q$ ($m, p, q \ge 1$), and $|z| \le r_{m,p,q,k}$,
$|h(\omega_m(z))|^2 + |h'(\omega_m(z))| |\omega_q(z)| +
\sum_{n=2}^\infty |a_n| |\omega_p(z)|^n + \sum_{n=1}^\infty |b_n| |\omega_p(z)|^n \le 1$. -/
theorem theorem3_3_bohr_inequality {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} {h g ωm ωp ωq : ℂ → ℂ}
    (hh : IsDiskSchur h) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hωm : IsHigherOrderSchwarz m ωm) (hωp : IsHigherOrderSchwarz p ωp)
    (hωq : IsHigherOrderSchwarz q ωq)
    {z : ℂ} (hz : ‖z‖ ≤ thm3_3Radius m p q K) :
    ‖h (ωm z)‖ ^ 2 + ‖deriv h (ωm z)‖ * ‖ωq z‖ +
      schwarzTailMajorantSum h ωp 2 z + schwarzTailMajorantSum g ωp 1 z ≤ 1 := by
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hh.differentiableOn
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hg
  obtain ⟨hK, _, hdom⟩ := (isKQuasiconformalHarmonicOn_add_conj_iff hha hga).mp hqc
  set k := beltramiEccentricity K
  have hk0 : 0 ≤ k := beltramiEccentricity_nonneg_of_one_le hK
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_lt_R : r < thm3_3UpperRadius m q :=
    hz.trans_lt (thm3_3Radius_lt_upperRadius hm hp hq hK)
  have hr_lt1 : r < 1 := hr_lt_R.trans (thm3_3UpperRadius_mem_Ioo hm hq).2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr_lt1
  have hωm_ball : ωm z ∈ ball (0 : ℂ) 1 := hωm.mapsTo_ball hm hz_ball
  have hωm_le : ‖ωm z‖ ≤ r ^ m := hωm.norm_le_pow hz_ball
  have hωq_le : ‖ωq z‖ ≤ r ^ q := hωq.norm_le_pow hz_ball
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr0 hr_lt1 (by omega)
  have hrp_lt1 : r ^ p < 1 := pow_lt_one₀ hr0 hr_lt1 (by omega)
  have hr2m_eq : (r ^ m) ^ 2 = r ^ (2 * m) := by rw [← pow_mul, mul_comm]
  have hr2p_eq : (r ^ p) ^ 2 = r ^ (2 * p) := by rw [← pow_mul, mul_comm]
  have h1_r2m_pos : 0 < 1 - r ^ (2 * m) := by
    rw [← hr2m_eq]
    nlinarith [pow_nonneg hr0 m]
  have h1_ωm_ge : 1 - r ^ (2 * m) ≤ 1 - ‖ωm z‖ ^ 2 := by
    rw [← hr2m_eq]
    nlinarith [norm_nonneg (ωm z)]
  have h1_h_nonneg : 0 ≤ 1 - ‖h (ωm z)‖ ^ 2 := by
    have := hh.norm_le_one hωm_ball
    nlinarith [norm_nonneg (h (ωm z))]
  -- Step 1: Derivative term via Schwarz–Pick (Lemma 2.2, n = 1)
  have hderiv_le : ‖deriv h (ωm z)‖ * ‖ωq z‖ ≤
      (r ^ q / (1 - r ^ (2 * m))) * (1 - ‖h (ωm z)‖ ^ 2) := by
    have hd1 : ‖deriv h (ωm z)‖ ≤ (1 - ‖h (ωm z)‖ ^ 2) / (1 - ‖ωm z‖ ^ 2) :=
      hh.norm_deriv_le hωm_ball
    have hd2 : (1 - ‖h (ωm z)‖ ^ 2) / (1 - ‖ωm z‖ ^ 2) ≤
        (1 - ‖h (ωm z)‖ ^ 2) / (1 - r ^ (2 * m)) :=
      div_le_div_of_nonneg_left h1_h_nonneg h1_r2m_pos h1_ωm_ge
    have hd3 : ‖deriv h (ωm z)‖ * ‖ωq z‖ ≤
        ((1 - ‖h (ωm z)‖ ^ 2) / (1 - r ^ (2 * m))) * r ^ q :=
      mul_le_mul (hd1.trans hd2) hωq_le (norm_nonneg _) (by positivity)
    linarith [show ((1 - ‖h (ωm z)‖ ^ 2) / (1 - r ^ (2 * m))) * r ^ q =
      (r ^ q / (1 - r ^ (2 * m))) * (1 - ‖h (ωm z)‖ ^ 2) by ring]
  -- Step 2: Analytic tail via Lemma 2.2
  set a := ‖h 0‖
  have ha0 : 0 ≤ a := norm_nonneg (h 0)
  have ha1 : a ≤ 1 := hh.norm_le_one (mem_ball_self zero_lt_one)
  have htail_h : schwarzTailMajorantSum h ωp 2 z ≤ (1 - a ^ 2) * r ^ (2 * p) / (1 - r ^ p) := by
    calc schwarzTailMajorantSum h ωp 2 z
        ≤ ∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * (r ^ p) ^ (n + 2) :=
          hωp.schwarzTailMajorantSum_le_pow hp hh.differentiableOn 2 hz_ball
      _ ≤ (1 - a ^ 2) * (r ^ p) ^ 2 / (1 - r ^ p) :=
          tsum_taylorCoeffZero_tail_two_le hh (pow_nonneg hr0 p) hrp_lt1
      _ = (1 - a ^ 2) * r ^ (2 * p) / (1 - r ^ p) := by rw [hr2p_eq]
  -- Step 3: Co-analytic tail via Lemma 2.3
  have htail_g : schwarzTailMajorantSum g ωp 1 z ≤ k * (1 - a ^ 2) * (r ^ p / (1 - r ^ p)) := by
    calc schwarzTailMajorantSum g ωp 1 z
        ≤ ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * (r ^ p) ^ (n + 1) :=
          hωp.schwarzTailMajorantSum_le_pow hp hg 1 hz_ball
      _ ≤ k * (1 - a ^ 2) * (r ^ p / (1 - r ^ p)) :=
          lemma2_3_l1_coeff_bound hh hg hk0 hdom (pow_nonneg hr0 p) hrp_lt1
  -- Step 4: Bound |h(ω_m(z))| via Pick's lemma (Lemma 2.1)
  have hpick : ‖h (ωm z)‖ ≤ (a + r ^ m) / (1 + a * r ^ m) :=
    (lemma2_1_schwarz_pick hh hωm_ball).trans (pick_ratio_mono ha0 ha1 (norm_nonneg _) hωm_le)
  have hpick_sq : ‖h (ωm z)‖ ^ 2 ≤ ((a + r ^ m) / (1 + a * r ^ m)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hpick 2
  -- Step 5: Combine with 1 - r^(2m) - r^q ≥ 0 and monotonicity in a
  have hupper_nonneg : 0 ≤ 1 - r ^ (2 * m) - r ^ q :=
    thm3_3UpperEqFun_nonneg_of_le hm hq hr0 hr_lt_R.le
  have hcoeff_nonneg : 0 ≤ (1 - r ^ (2 * m) - r ^ q) / (1 - r ^ (2 * m)) :=
    div_nonneg hupper_nonneg h1_r2m_pos.le
  have hstep_comb :
      ‖h (ωm z)‖ ^ 2 + (r ^ q / (1 - r ^ (2 * m))) * (1 - ‖h (ωm z)‖ ^ 2) ≤
        1 - (1 - a ^ 2) * (1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 := by
    have hmul : ((1 - r ^ (2 * m) - r ^ q) / (1 - r ^ (2 * m))) * ‖h (ωm z)‖ ^ 2 ≤
        ((1 - r ^ (2 * m) - r ^ q) / (1 - r ^ (2 * m))) * ((a + r ^ m) / (1 + a * r ^ m)) ^ 2 :=
      mul_le_mul_of_nonneg_left hpick_sq hcoeff_nonneg
    have hden1 : (1 - r ^ (2 * m)) ≠ 0 := h1_r2m_pos.ne'
    have hden2 : (1 + a * r ^ m) ≠ 0 := by positivity
    have hid1 : ‖h (ωm z)‖ ^ 2 + (r ^ q / (1 - r ^ (2 * m))) * (1 - ‖h (ωm z)‖ ^ 2) =
        ((1 - r ^ (2 * m) - r ^ q) / (1 - r ^ (2 * m))) * ‖h (ωm z)‖ ^ 2 +
          r ^ q / (1 - r ^ (2 * m)) := by
      field_simp
      ring
    have hid2 : ((1 - r ^ (2 * m) - r ^ q) / (1 - r ^ (2 * m))) *
          ((a + r ^ m) / (1 + a * r ^ m)) ^ 2 + r ^ q / (1 - r ^ (2 * m)) =
        1 - (1 - a ^ 2) * (1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 := by
      have hsq : r ^ (2 * m) = (r ^ m) ^ 2 := hr2m_eq.symm
      field_simp
      rw [hsq]
      ring
    linarith
  have hF3_le : -(1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 +
        (r ^ p + k) * r ^ p / (1 - r ^ p) ≤ thm3_3EqFun m p q K r := by
    rw [thm3_3EqFun_def]
    have hden_a : 0 < (1 + a * r ^ m) ^ 2 := by positivity
    have hle_den : (1 + a * r ^ m) ^ 2 ≤ (1 + r ^ m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [pow_nonneg hr0 m]) 2
    have hdiv : (1 - r ^ (2 * m) - r ^ q) / (1 + r ^ m) ^ 2 ≤
        (1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 :=
      div_le_div_of_nonneg_left hupper_nonneg hden_a hle_den
    dsimp only [k]
    rw [neg_div, neg_div]
    linarith
  have hF_nonpos : thm3_3EqFun m p q K r ≤ 0 :=
    thm3_3EqFun_le_zero_of_le hm hp hq hK hr0 hz
  have h1a2_nonneg : 0 ≤ 1 - a ^ 2 := by nlinarith
  have htail_sum :
      (1 - a ^ 2) * r ^ (2 * p) / (1 - r ^ p) + k * (1 - a ^ 2) * (r ^ p / (1 - r ^ p)) =
        (1 - a ^ 2) * ((r ^ p + k) * r ^ p / (1 - r ^ p)) := by
    rw [← hr2p_eq]
    ring
  have hfinal_eq :
      1 - (1 - a ^ 2) * (1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 +
        (1 - a ^ 2) * ((r ^ p + k) * r ^ p / (1 - r ^ p)) =
      1 + (1 - a ^ 2) * (-(1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 +
        (r ^ p + k) * r ^ p / (1 - r ^ p)) := by
    ring
  have hprod_nonpos :
      (1 - a ^ 2) * (-(1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 +
        (r ^ p + k) * r ^ p / (1 - r ^ p)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1a2_nonneg (hF3_le.trans hF_nonpos)
  linarith

/-! ### 4. Sharpness of Theorem 3.3 -/

private lemma isBoundedHolomorphicOn_diskMoebiusAdd {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (diskMoebiusAdd a) :=
  (isDiskSchur_diskMoebiusAdd ⟨ha.1.le, ha.2.le⟩).isBoundedHolomorphicOn

private lemma supNorm_diskMoebiusAdd_eq_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (diskMoebiusAdd a) = 1 := by
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hbd := isBoundedHolomorphicOn_diskMoebiusAdd ha_Ioo
  have hle : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (diskMoebiusAdd a) ≤ 1 :=
    BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le zero_le_one fun z hz ↦
      (mem_ball_zero_iff.mp (mapsTo_ball_diskMoebiusAdd ha_Ioo hz)).le
  have hge : 1 ≤ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (diskMoebiusAdd a) := by
    have htend : Tendsto (fun t : ℝ ↦ (a + t) / (1 + a * t)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (a + t) / (1 + a * t)) 1 := by
        have h1 : 1 + a * (1 : ℝ) ≠ 0 := by linarith [ha.1]
        fun_prop (disch := assumption)
      have hv : (a + 1) / (1 + a * 1) = 1 := by
        have : 1 + a ≠ 0 := by linarith [ha.1]
        field_simp
        ring
      have hcw : Tendsto (fun t : ℝ ↦ (a + t) / (1 + a * t)) (𝓝[<] (1 : ℝ))
          (𝓝 ((a + 1) / (1 + a * 1))) := hc.continuousWithinAt
      rwa [hv] at hcw
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have hval : ‖diskMoebiusAdd a (t : ℂ)‖ = (a + t) / (1 + a * t) := by
      rw [diskMoebiusAdd_apply]
      have hcast : ((a : ℂ) + (t : ℂ)) / (1 + (a : ℂ) * (t : ℂ)) =
          (((a + t) / (1 + a * t) : ℝ) : ℂ) := by push_cast; ring
      have ha0 : 0 ≤ a := ha.1.le
      have ht0 : 0 ≤ t := ht.1.le
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← hval]
    exact BoundedHolomorphicAlg.norm_apply_le_supNorm hbd ht_ball
  exact le_antisymm hle hge

private lemma isKQuasiconformalHarmonicOn_diskMoebiusAdd_pair {K a : ℝ} (hK : 1 ≤ K)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    IsKQuasiconformalHarmonicOn K
      (fun z ↦ diskMoebiusAdd a z +
        conj ((beltramiEccentricity K : ℂ) * (diskMoebiusAdd a z - (a : ℂ))))
      (ball (0 : ℂ) 1) := by
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hdiff : DifferentiableOn ℂ (diskMoebiusAdd a) (ball (0 : ℂ) 1) :=
    (isDiskSchur_diskMoebiusAdd ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩).differentiableOn
  have hha : AnalyticOnNhd ℂ (diskMoebiusAdd a) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hdiff
  have hga : AnalyticOnNhd ℂ
      (fun z ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a z - (a : ℂ)))
      (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hha.sub analyticOnNhd_const)
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hha hga hK (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
  · have hden : (1 : ℂ) + (a : ℂ) * z ≠ 0 := by
      intro h0
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1 : ‖(a : ℂ) * z‖ = 1 := by
        have : (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1.le] at h1
      nlinarith [ha.2, norm_nonneg z]
    rw [deriv_diskMoebiusAdd hden]
    refine div_ne_zero ?_ (pow_ne_zero 2 hden)
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [ha.1, ha.2])
  · have hd : DifferentiableAt ℂ (diskMoebiusAdd a) z := (hha z hz).differentiableAt
    have hdg : deriv (fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))) z =
        (beltramiEccentricity K : ℂ) * deriv (diskMoebiusAdd a) z := by
      simpa using ((hd.hasDerivAt.sub_const (a : ℂ)).const_mul (beltramiEccentricity K : ℂ)).deriv
    rw [hdg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (beltramiEccentricity_nonneg_of_one_le hK)]

private lemma tsum_diskMoebiusAdd_tail_one {a ρ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ * ρ ^ (n + 1)) =
      (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have haρ0 : 0 ≤ a * ρ := mul_nonneg ha.1.le hρ0
  have haρ1 : a * ρ < 1 := by nlinarith [ha.2]
  have hterm : (fun n : ℕ ↦ ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ * ρ ^ (n + 1)) =
      (fun n : ℕ ↦ ((1 - a ^ 2) * ρ) * (a * ρ) ^ n) := by
    ext n
    rw [norm_taylorCoeffZero_diskMoebiusAdd_succ ha_Ioo (by omega),
      abs_of_nonneg ha.1.le, Nat.add_sub_cancel, pow_succ, mul_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one haρ0 haρ1, div_eq_mul_inv]

private lemma tsum_diskMoebiusAdd_tail_two {a ρ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ρ ^ (n + 2)) =
      (1 - a ^ 2) * a * ρ ^ 2 / (1 - a * ρ) := by
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have haρ0 : 0 ≤ a * ρ := mul_nonneg ha.1.le hρ0
  have haρ1 : a * ρ < 1 := by nlinarith [ha.2]
  have hterm : (fun n : ℕ ↦ ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ρ ^ (n + 2)) =
      (fun n : ℕ ↦ ((1 - a ^ 2) * a * ρ ^ 2) * (a * ρ) ^ n) := by
    ext n
    rw [norm_taylorCoeffZero_diskMoebiusAdd_succ ha_Ioo (by omega),
      abs_of_nonneg ha.1.le, show n + 2 - 1 = n + 1 by omega, pow_add, pow_succ, mul_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one haρ0 haρ1, div_eq_mul_inv]

private lemma taylorCoeffZero_scaled_diskMoebiusAdd {K a : ℝ} (hK : 1 ≤ K)
    (ha : a ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ‖taylorCoeffZero
      (fun z ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a z - (a : ℂ))) (n + 1)‖ =
      beltramiEccentricity K * ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ := by
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hdiff := (isDiskSchur_diskMoebiusAdd ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩).differentiableOn
  rw [taylorCoeffZero_const_mul]
  change ‖(beltramiEccentricity K : ℂ) *
      taylorCoeffZero (diskMoebiusAdd a - fun _ : ℂ ↦ (a : ℂ)) (n + 1)‖ = _
  rw [taylorCoeffZero_sub hdiff (differentiableOn_const (a : ℂ)) (n + 1),
    taylorCoeffZero_const_of_ne_zero (a : ℂ) (by omega), sub_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (beltramiEccentricity_nonneg_of_one_le hK)]

/-- **Sharpness of Theorem 3.3** (`Biswas.tex:348, 369-382`): for all $m, p, q \ge 1$, $K \ge 1$,
and $r \in (r_{m,p,q,k}, 1)$, there exists a sense-preserving $K$-quasiconformal harmonic mapping
$f_2 = h_2 + \overline{g_2}$ with $h_2 \in \mathcal{B}$, $\Vert h_2 \Vert_\infty = 1$,
$g_2(0) = 0$, and higher-order Schwarz functions $\omega_m, \omega_p, \omega_q$ such that at
$z = r$, the left-hand side of Theorem 3.3 strictly exceeds $1$. -/
theorem theorem3_3_radius_sharp {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Ioo (thm3_3Radius m p q K) 1) :
    ∃ h g ωm ωp ωq : ℂ → ℂ,
      IsDiskSchur h ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz m ωm ∧ IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz q ωq ∧
      1 < ‖h (ωm (r : ℂ))‖ ^ 2 + ‖deriv h (ωm (r : ℂ))‖ * ‖ωq (r : ℂ)‖ +
        schwarzTailMajorantSum h ωp 2 (r : ℂ) + schwarzTailMajorantSum g ωp 1 (r : ℂ) := by
  have hr0_mem := thm3_3Radius_mem_Ioo hm hp hq hK
  have hr_pos : 0 < r := hr0_mem.1.trans hr.1
  have hrp_lt1 : r ^ p < 1 := pow_lt_one₀ hr_pos.le hr.2 (by omega)
  set k := beltramiEccentricity K
  have hF_pos : 0 < thm3_3EqFun m p q K r := thm3_3EqFun_pos_of_gt hm hp hq hK hr.1 hr.2
  let F4 : ℝ → ℝ := fun a ↦
    -(1 - r ^ (2 * m) - r ^ q) / (1 + a * r ^ m) ^ 2 + (a * r ^ p + k) * r ^ p / (1 - a * r ^ p)
  have hcont : ContinuousAt F4 1 := by
    dsimp only [F4]
    have h1 : ((1 : ℝ) + 1 * r ^ m) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by linarith [pow_nonneg hr_pos.le m])
    have h2 : (1 : ℝ) - 1 * r ^ p ≠ 0 := by linarith
    fun_prop (disch := assumption)
  have hF4_one : F4 1 = thm3_3EqFun m p q K r := by
    simp only [F4, thm3_3EqFun_def, one_mul, k]
  have hev : ∀ᶠ a in 𝓝 (1 : ℝ), 0 < F4 a :=
    hcont.eventually (isOpen_Ioi.mem_nhds (by rw [hF4_one]; exact hF_pos))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set a := max (1 / 2 : ℝ) (1 - ε / 2)
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have ha_dist : dist a 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha.2)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
  have hF4_pos : 0 < F4 a := hball ha_dist
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  let h : ℂ → ℂ := diskMoebiusAdd a
  let g : ℂ → ℂ := fun z ↦ (k : ℂ) * (diskMoebiusAdd a z - (a : ℂ))
  refine ⟨h, g, (fun z : ℂ ↦ z ^ m), (fun z : ℂ ↦ z ^ p), (fun z : ℂ ↦ z ^ q),
    isDiskSchur_diskMoebiusAdd ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩,
    isBoundedHolomorphicOn_diskMoebiusAdd ha_Ioo,
    supNorm_diskMoebiusAdd_eq_one ha,
    (differentiableOn_const _).mul
      ((isDiskSchur_diskMoebiusAdd ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩).differentiableOn.sub
        (differentiableOn_const _)),
    by simp [g],
    isKQuasiconformalHarmonicOn_diskMoebiusAdd_pair hK ha,
    isHigherOrderSchwarz_pow m, isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow q, ?_⟩
  have hnorm_pow : ∀ n : ℕ, ‖((r : ℂ) ^ n)‖ = r ^ n := fun n ↦ by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hval_h : ‖h ((r : ℂ) ^ m)‖ = (a + r ^ m) / (1 + a * r ^ m) := by
    simp only [h, diskMoebiusAdd_apply]
    have hcast : ((a : ℂ) + (r : ℂ) ^ m) / (1 + (a : ℂ) * (r : ℂ) ^ m) =
        (((a + r ^ m) / (1 + a * r ^ m) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden_ne : (1 : ℂ) + (a : ℂ) * (r : ℂ) ^ m ≠ 0 := by
    have hcast : (1 : ℂ) + (a : ℂ) * (r : ℂ) ^ m = (((1 + a * r ^ m : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hval_dh : ‖deriv h ((r : ℂ) ^ m)‖ = (1 - a ^ 2) / (1 + a * r ^ m) ^ 2 := by
    simp only [h]
    rw [deriv_diskMoebiusAdd hden_ne]
    have hcast : (((1 - a ^ 2 : ℝ) : ℂ) / (1 + (a : ℂ) * (r : ℂ) ^ m) ^ 2) =
        (((1 - a ^ 2) / (1 + a * r ^ m) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by
      have : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      positivity)]
  have hval_tail_h : schwarzTailMajorantSum h (fun z : ℂ ↦ z ^ p) 2 (r : ℂ) =
      (1 - a ^ 2) * a * (r ^ p) ^ 2 / (1 - a * r ^ p) := by
    rw [schwarzTailMajorantSum_def]
    simp_rw [hnorm_pow p]
    exact tsum_diskMoebiusAdd_tail_two ha (pow_nonneg hr_pos.le p) hrp_lt1
  have hval_tail_g : schwarzTailMajorantSum g (fun z : ℂ ↦ z ^ p) 1 (r : ℂ) =
      k * (1 - a ^ 2) * r ^ p / (1 - a * r ^ p) := by
    rw [schwarzTailMajorantSum_def]
    have hterm : (fun n : ℕ ↦ ‖taylorCoeffZero g (n + 1)‖ * ‖((r : ℂ) ^ p)‖ ^ (n + 1)) =
        (fun n : ℕ ↦ k * (‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ * (r ^ p) ^ (n + 1))) := by
      ext n
      rw [hnorm_pow p, taylorCoeffZero_scaled_diskMoebiusAdd hK ha n, mul_assoc]
    rw [hterm, tsum_mul_left, tsum_diskMoebiusAdd_tail_one ha (pow_nonneg hr_pos.le p) hrp_lt1]
    ring
  rw [hval_h, hval_dh, hnorm_pow q, hval_tail_h, hval_tail_g]
  have hr2m_eq : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have hden1 : (1 + a * r ^ m) ≠ 0 := by positivity
  have hden2 : (1 - a * r ^ p) ≠ 0 := by nlinarith [ha.1, ha.2, pow_nonneg hr_pos.le p]
  have hid :
      ((a + r ^ m) / (1 + a * r ^ m)) ^ 2 +
        (1 - a ^ 2) / (1 + a * r ^ m) ^ 2 * r ^ q +
        (1 - a ^ 2) * a * (r ^ p) ^ 2 / (1 - a * r ^ p) +
        k * (1 - a ^ 2) * r ^ p / (1 - a * r ^ p) =
      1 + (1 - a ^ 2) * F4 a := by
    simp only [F4]
    rw [hr2m_eq]
    field_simp
    ring
  rw [hid]
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  nlinarith

/-! ### 5. Remark 3.4 -/

private lemma thm3_3EqFun_limit_eq {K r : ℝ} (hr1 : r ≠ 1) :
    -(1 - r) + (r + beltramiEccentricity K) * r / (1 - r) =
      ((beltramiEccentricity K + 2) * r - 1) / (1 - r) := by
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  field_simp
  ring

private lemma inv_beltramiEccentricity_add_two {K : ℝ} (hK : 1 ≤ K) :
    (beltramiEccentricity K + 2)⁻¹ = (K + 1) / (3 * K + 1) := by
  rw [beltramiEccentricity_def]
  have h1 : K + 1 ≠ 0 := by linarith
  have h2 : 3 * K + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Remark 3.4(i)** (`Biswas.tex:386`): setting $p = q = 1$ and letting $m \to \infty$ in
Theorem 3.3 recovers the Bohr radius $\frac{K + 1}{3K + 1}$ of Theorem B Part 2. -/
theorem remark3_4_tendsto_theoremB_part2_radius {K : ℝ} (hK : 1 ≤ K) :
    Tendsto (fun m : ℕ ↦ thm3_3Radius m 1 1 K) atTop (𝓝 ((K + 1) / (3 * K + 1))) := by
  set L := (K + 1) / (3 * K + 1)
  set k := beltramiEccentricity K
  have hL_pos : 0 < L := by positivity
  have hL_lt1 : L < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hk2_pos : 0 < k + 2 := by linarith [beltramiEccentricity_nonneg_of_one_le hK]
  have hk2_mul_L : (k + 2) * L = 1 := by
    rw [show L = (k + 2)⁻¹ from (inv_beltramiEccentricity_add_two hK).symm,
      mul_inv_cancel₀ hk2_pos.ne']
  have hlim_pt : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun m : ℕ ↦ thm3_3EqFun m 1 1 K x) atTop
        (𝓝 (((k + 2) * x - 1) / (1 - x))) := by
    intro x hx
    have hpow : Tendsto (fun m : ℕ ↦ x ^ m) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2
    have hpow2 : Tendsto (fun m : ℕ ↦ x ^ (2 * m)) atTop (𝓝 (0 : ℝ)) := by
      have : (fun m : ℕ ↦ x ^ (2 * m)) = fun m : ℕ ↦ (x ^ 2) ^ m := by
        ext m; rw [pow_mul]
      rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x)
        (by nlinarith [hx.1, hx.2])
    have h1 : Tendsto (fun m : ℕ ↦ -(1 - x ^ (2 * m) - x) / (1 + x ^ m) ^ 2) atTop
        (𝓝 (-(1 - 0 - x) / (1 + 0) ^ 2)) :=
      (((tendsto_const_nhds.sub hpow2).sub tendsto_const_nhds).neg).div
        ((tendsto_const_nhds.add hpow).pow 2) (by norm_num)
    have h2 : Tendsto (fun m : ℕ ↦ thm3_3EqFun m 1 1 K x) atTop
        (𝓝 (-(1 - x) + (x + k) * x / (1 - x))) := by
      have heq : (-(1 - (0 : ℝ) - x) / (1 + 0) ^ 2) + (x + k) * x / (1 - x) =
          -(1 - x) + (x + k) * x / (1 - x) := by ring
      rw [← heq]
      simpa only [thm3_3EqFun_def, pow_one] using h1.add tendsto_const_nhds
    rwa [thm3_3EqFun_limit_eq hx.2.ne] at h2
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set x := max (L / 2) a
    have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), (max_lt (by linarith) ha).trans hL_lt1⟩
    have hx_lt_L : x < L := max_lt (by linarith) ha
    have hneg : ((k + 2) * x - 1) / (1 - x) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (sub_pos.mpr hx_Ioo.2)
    have hev := (hlim_pt x hx_Ioo).eventually (gt_mem_nhds hneg)
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with m hm_neg hm1
    have hlt_rad : x < thm3_3Radius m 1 1 K := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [← heq, thm3_3Radius_root_eq hm1 le_rfl le_rfl hK] at hm_neg
        exact lt_irrefl 0 hm_neg
      · exact absurd (thm3_3EqFun_pos_of_gt hm1 le_rfl le_rfl hK hgt hx_Ioo.2) (by linarith)
    exact lt_of_le_of_lt (le_max_right _ _) hlt_rad
  · set y := min ((L + 1) / 2) b
    have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by linarith) (hL_pos.trans hb),
        lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hL_lt_y : L < y := lt_min (by linarith) hb
    have hpos : 0 < ((k + 2) * y - 1) / (1 - y) :=
      div_pos (by nlinarith) (sub_pos.mpr hy_Ioo.2)
    have hev := (hlim_pt y hy_Ioo).eventually (lt_mem_nhds hpos)
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with m hm_pos hm1
    have hrad_lt : thm3_3Radius m 1 1 K < y := by
      by_contra hle
      push Not at hle
      exact absurd (thm3_3EqFun_le_zero_of_le hm1 le_rfl le_rfl hK hy_Ioo.1.le hle) (by linarith)
    exact lt_of_lt_of_le hrad_lt (min_le_right _ _)

/-- **Remark 3.4(ii)** (`Biswas.tex:387`): specializing Theorem 3.3 to $m = p = q = 1$ and
$\omega_1(z) = z$ (`id`). -/
theorem remark3_4_unit_case {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsDiskSchur h) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ ≤ thm3_3Radius 1 1 1 K) :
    ‖h z‖ ^ 2 + ‖deriv h z‖ * ‖z‖ +
      schwarzTailMajorantSum h id 2 z + schwarzTailMajorantSum g id 1 z ≤ 1 := by
  have hid : IsHigherOrderSchwarz 1 id := by
    convert isHigherOrderSchwarz_pow 1 using 1
    ext w
    simp
  exact theorem3_3_bohr_inequality le_rfl le_rfl le_rfl hh hg hqc hid hid hid hz

/-! ### 6. Theorem B Part 2 (`Biswas.tex:116-118`) -/

private lemma tsum_taylorCoeffZero_tail_one_le {h : ℂ → ℂ} (hh : IsDiskSchur h)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1)) ≤
      (1 - ‖taylorCoeffZero h 0‖ ^ 2) * r / (1 - r) := by
  have hs_h :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh.differentiableOn hr0 hr1).comp_injective
      (add_left_injective 1)
  have hs_geom : Summable (fun n : ℕ ↦ ((1 - ‖taylorCoeffZero h 0‖ ^ 2) * r) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1))
      ≤ ∑' n : ℕ, ((1 - ‖taylorCoeffZero h 0‖ ^ 2) * r) * r ^ n := by
        refine hs_h.tsum_le_tsum (fun n ↦ ?_) hs_geom
        have hc := lemma2_2_taylorCoeff_bound hh (n := n + 1) (by omega)
        calc ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1)
            ≤ (1 - ‖taylorCoeffZero h 0‖ ^ 2) * r ^ (n + 1) :=
              mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 _)
          _ = ((1 - ‖taylorCoeffZero h 0‖ ^ 2) * r) * r ^ n := by rw [pow_succ]; ring
    _ = ((1 - ‖taylorCoeffZero h 0‖ ^ 2) * r) * ∑' n : ℕ, r ^ n := tsum_mul_left
    _ = (1 - ‖taylorCoeffZero h 0‖ ^ 2) * r / (1 - r) := by
        rw [tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- **Theorem B, Part 2** (`Biswas.tex:116-118`, Schur-normalized form
$\Vert h \Vert_\infty \le 1$): for a sense-preserving $K$-quasiconformal harmonic mapping
$f = h + \overline{g}$ on $\mathbb{D}$ with $h \in \mathcal{B}$ and
$0 \le r \le \frac{K + 1}{3K + 1}$,
$|a_0|^2 + \sum_{n=1}^\infty (|a_n| + |b_n|) r^n \le 1$. -/
theorem theoremB_part2_bohr_inequality {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsDiskSchur h) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (K + 1) / (3 * K + 1)) :
    ‖taylorCoeffZero h 0‖ ^ 2 +
      (∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1)) ≤
        1 := by
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hh.differentiableOn
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hg
  obtain ⟨hK, _, hdom⟩ := (isKQuasiconformalHarmonicOn_add_conj_iff hha hga).mp hqc
  set k := beltramiEccentricity K
  have hk0 : 0 ≤ k := beltramiEccentricity_nonneg_of_one_le hK
  have hr1 : r < 1 := hr.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hs_h :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh.differentiableOn hr0 hr1).comp_injective
      (add_left_injective 1)
  have hs_g := (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hg hr0 hr1).comp_injective
    (add_left_injective 1)
  have hsplit :
      (∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1)) =
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1)) +
          ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1) := by
    simp_rw [add_mul]
    exact hs_h.tsum_add hs_g
  rw [hsplit]
  have hb_h := tsum_taylorCoeffZero_tail_one_le hh hr0 hr1
  have hb_g := lemma2_3_l1_coeff_bound hh hg hk0 hdom hr0 hr1
  rw [← taylorCoeffZero_zero (f := h)] at hb_g
  set a := ‖taylorCoeffZero h 0‖
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    rw [taylorCoeffZero_zero]
    exact hh.norm_le_one (mem_ball_self zero_lt_one)
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith [norm_nonneg (taylorCoeffZero h 0)]
  have hkr : (k + 2) * r ≤ 1 := by
    have hk2_pos : 0 < k + 2 := by linarith
    have hk2_eq : k + 2 = (3 * K + 1) / (K + 1) := by
      rw [show k = (K - 1) / (K + 1) from beltramiEccentricity_def K]
      have : K + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hk2_eq]
    calc ((3 * K + 1) / (K + 1)) * r
        ≤ ((3 * K + 1) / (K + 1)) * ((K + 1) / (3 * K + 1)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 1 := by
          have h1 : K + 1 ≠ 0 := by linarith
          have h2 : 3 * K + 1 ≠ 0 := by linarith
          field_simp
  have hfrac : (1 + k) * r / (1 - r) ≤ 1 := by
    rw [div_le_one (sub_pos.mpr hr1)]
    linarith
  have hcomb :
      a ^ 2 + (1 - a ^ 2) * r / (1 - r) + k * (1 - a ^ 2) * (r / (1 - r)) =
        1 - (1 - a ^ 2) * (1 - (1 + k) * r / (1 - r)) := by
    ring
  have hnonneg : 0 ≤ (1 - a ^ 2) * (1 - (1 + k) * r / (1 - r)) :=
    mul_nonneg h1a2 (by linarith)
  linarith

/-- **Theorem B, Part 2 with unit supremum norm** (`Biswas.tex:116-118`): when
$\Vert h \Vert_\infty = 1$, the right-hand side equals $\Vert h \Vert_\infty$. -/
theorem theoremB_part2_bohr_inequality_unit_supNorm {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hnorm : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (K + 1) / (3 * K + 1)) :
    ‖taylorCoeffZero h 0‖ ^ 2 +
      (∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1)) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  have hschur : IsDiskSchur h :=
    isDiskSchur_iff_isBoundedHolomorphicOn_and_supNorm_le_one.mpr ⟨hh, hnorm.le⟩
  rw [hnorm]
  exact theoremB_part2_bohr_inequality hschur hg hqc hr0 hr

/-- **Theorem B, Part 2 in homogeneous scale-invariant form** (`Biswas.tex:116-118`): for any
bounded analytic $h \in H_\infty(\mathbb{D})$ forming a sense-preserving $K$-quasiconformal
harmonic mapping $f = h + \overline{g}$,
$|a_0|^2 / \Vert h \Vert_\infty + \sum_{n=1}^\infty (|a_n| + |b_n|) r^n \le \Vert h \Vert_\infty$
for $0 \le r \le \frac{K + 1}{3K + 1}$. -/
theorem theoremB_part2_bohr_inequality_homogeneous {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (K + 1) / (3 * K + 1)) :
    ‖taylorCoeffZero h 0‖ ^ 2 / BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h +
      (∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1)) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  set M := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h
  have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hh.differentiableOn
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hg
  obtain ⟨hK, hlt, hle⟩ := (isKQuasiconformalHarmonicOn_add_conj_iff hha hga).mp hqc
  have hM_nonneg : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) h
  have hM_pos : 0 < M := by
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hpos
    · exfalso
      have heq0 : EqOn h 0 (ball (0 : ℂ) 1) :=
        hh.eqOn_zero_of_supNorm_ball_eq_zero hM0.symm
      have hdh0 : deriv h 0 = 0 := by
        have hnhds : h =ᶠ[𝓝 (0 : ℂ)] (fun _ : ℂ ↦ (0 : ℂ)) :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq0
        rw [hnhds.deriv_eq, deriv_const]
      have := hlt 0 (mem_ball_self zero_lt_one)
      rw [hdh0, norm_zero] at this
      linarith [norm_nonneg (deriv g 0)]
    · exact hpos
  have hschur : IsDiskSchur (fun w ↦ h w / (M : ℂ)) := by
    rw [isDiskSchur_iff]
    exact ⟨hh.differentiableOn_div_supNorm,
      fun w hw ↦ mem_closedBall_zero_iff.mp (hh.mapsTo_closedBall_div_supNorm hw)⟩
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
        Real.norm_of_nonneg hM_pos.le]
      exact div_lt_div_of_pos_right (hlt w hw) hM_pos
    · rw [deriv_div_const, deriv_div_const, norm_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hM_pos.le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hle w hw) hM_pos.le
  have hmain := theoremB_part2_bohr_inequality hschur hgM hqcM hr0 hr
  have hmul := mul_le_mul_of_nonneg_left hmain hM_pos.le
  have h0 : M * ‖taylorCoeffZero (fun w ↦ h w / (M : ℂ)) 0‖ ^ 2 =
      ‖taylorCoeffZero h 0‖ ^ 2 / M := by
    rw [taylorCoeffZero_div_const, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    field_simp
  have hser :
      M * (∑' n : ℕ, (‖taylorCoeffZero (fun w ↦ h w / (M : ℂ)) (n + 1)‖ +
          ‖taylorCoeffZero (fun w ↦ g w / (M : ℂ)) (n + 1)‖) * r ^ (n + 1)) =
        ∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [taylorCoeffZero_div_const, taylorCoeffZero_div_const, norm_div, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    field_simp
  linarith

/-- **Sharpness of Theorem B, Part 2** (`Biswas.tex:118`): for every $K \ge 1$ and
$r \in \left(\frac{K + 1}{3K + 1}, 1\right)$, there exists a sense-preserving $K$-quasiconformal
harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$ with $h \in \mathcal{B}$,
$\Vert h \Vert_\infty = 1$, and $g(0) = 0$ such that
$|a_0|^2 + \sum_{n=1}^\infty (|a_n| + |b_n|) r^n > 1$. -/
theorem theoremB_part2_radius_sharp {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo ((K + 1) / (3 * K + 1)) 1) :
    ∃ h g : ℂ → ℂ,
      IsDiskSchur h ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      1 < ‖taylorCoeffZero h 0‖ ^ 2 +
        (∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1)) := by
  set k := beltramiEccentricity K
  have hk0 : 0 ≤ k := beltramiEccentricity_nonneg_of_one_le hK
  have hr_pos : 0 < r := (show (0 : ℝ) < (K + 1) / (3 * K + 1) by positivity).trans hr.1
  have hk2r : 1 < (k + 2) * r := by
    have hk2_eq : k + 2 = (3 * K + 1) / (K + 1) := by
      rw [show k = (K - 1) / (K + 1) from beltramiEccentricity_def K]
      have : K + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hk2_eq]
    calc (1 : ℝ) = ((3 * K + 1) / (K + 1)) * ((K + 1) / (3 * K + 1)) := by
          have ha : K + 1 ≠ 0 := by linarith
          have hb : 3 * K + 1 ≠ 0 := by linarith
          field_simp
      _ < ((3 * K + 1) / (K + 1)) * r := mul_lt_mul_of_pos_left hr.1 (by positivity)
  set c := (1 - (1 + k) * r) / r
  have hc_lt1 : c < 1 := by
    rw [div_lt_one hr_pos]
    linarith
  set a := max (1 / 2 : ℝ) ((c + 1) / 2)
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have ha_gt_c : c < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  let h : ℂ → ℂ := diskMoebiusAdd a
  let g : ℂ → ℂ := fun z ↦ (k : ℂ) * (diskMoebiusAdd a z - (a : ℂ))
  have hdiff_h := (isDiskSchur_diskMoebiusAdd ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩).differentiableOn
  have hdiff_g : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul (hdiff_h.sub (differentiableOn_const _))
  refine ⟨h, g, isDiskSchur_diskMoebiusAdd ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩,
    isBoundedHolomorphicOn_diskMoebiusAdd ha_Ioo, supNorm_diskMoebiusAdd_eq_one ha,
    hdiff_g, by simp [g],
    isKQuasiconformalHarmonicOn_diskMoebiusAdd_pair hK ha, ?_⟩
  have hs_h :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hdiff_h hr_pos.le hr.2).comp_injective
      (add_left_injective 1)
  have hs_g :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hdiff_g hr_pos.le hr.2).comp_injective
      (add_left_injective 1)
  have hsplit :
      (∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1)) =
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1)) +
          ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1) := by
    simp_rw [add_mul]
    exact hs_h.tsum_add hs_g
  rw [hsplit]
  have h0 : ‖taylorCoeffZero h 0‖ = a := by
    simp only [h, taylorCoeffZero_diskMoebiusAdd_zero, Complex.norm_real,
      Real.norm_of_nonneg ha.1.le]
  have htail_h := tsum_diskMoebiusAdd_tail_one ha hr_pos.le hr.2
  have htail_g : (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) =
      k * (1 - a ^ 2) * r / (1 - a * r) := by
    have hterm : (fun n : ℕ ↦ ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) =
        (fun n : ℕ ↦ k * (‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ * r ^ (n + 1))) := by
      ext n
      rw [taylorCoeffZero_scaled_diskMoebiusAdd hK ha n, mul_assoc]
    rw [hterm, tsum_mul_left, htail_h]
    ring
  rw [h0, htail_h, htail_g]
  have har_lt1 : a * r < 1 := by nlinarith [ha.1, ha.2, hr_pos, hr.2]
  have h1ar_pos : 0 < 1 - a * r := sub_pos.mpr har_lt1
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have har_gt : 1 - (1 + k) * r < a * r := by
    have := (div_lt_iff₀ hr_pos).mp ha_gt_c
    linarith
  have hfrac_gt : 1 < (1 + k) * r / (1 - a * r) := by
    rw [one_lt_div h1ar_pos]
    linarith
  have hid :
      a ^ 2 + ((1 - a ^ 2) * r / (1 - a * r) + k * (1 - a ^ 2) * r / (1 - a * r)) =
        1 + (1 - a ^ 2) * ((1 + k) * r / (1 - a * r) - 1) := by
    ring
  rw [hid]
  nlinarith

/-- **Counterexample to the literal unscaled display of Theorem B, Part 2** (`Biswas.tex:117`):
without the normalization $\Vert h \Vert_\infty \le 1$, the non-homogeneous inequality
$|a_0|^2 + \sum_{n=1}^\infty (|a_n| + |b_n|) r^n \le \Vert h \Vert_\infty$ fails for
$h(z) = 3 + z$, $g(z) = 0$, $K = 1$, $r = 0$, since $\Vert h \Vert_\infty \le 4 < 9 = |a_0|^2$. -/
theorem theoremB_part2_unscaled_counterexample :
    ∃ (h g : ℂ → ℂ) (K r : ℝ),
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      0 ≤ r ∧ r ≤ (K + 1) / (3 * K + 1) ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h <
        ‖taylorCoeffZero h 0‖ ^ 2 +
          ∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1) := by
  let h : ℂ → ℂ := fun z ↦ (3 : ℂ) + z
  let g : ℂ → ℂ := fun _ ↦ 0
  refine ⟨h, g, 1, 0, ?_, differentiableOn_const 0, rfl, ?_, le_rfl, by norm_num, ?_⟩
  · exact (isBoundedHolomorphicOn_const (ball (0 : ℂ) 1) 3).add isBoundedHolomorphicOn_id_ball
  · have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := analyticOnNhd_const.add analyticOnNhd_id
    have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const
    refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hha hga le_rfl (fun z _ ↦ ?_)
      (fun z _ ↦ ?_)
    · have hd : deriv h z = 1 := by simp [h]
      rw [hd]
      exact one_ne_zero
    · have hdg : deriv g z = 0 := deriv_const z (0 : ℂ)
      rw [hdg, norm_zero, beltramiEccentricity_one, zero_mul]
  · have hsup : BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h ≤ 4 := by
      refine BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le (by norm_num) fun z hz ↦ ?_
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      calc ‖(3 : ℂ) + z‖ ≤ ‖(3 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 3 + 1 := by rw [Complex.norm_ofNat]; linarith
        _ = 4 := by norm_num
    have h0 : ‖taylorCoeffZero h 0‖ = 3 := by
      rw [taylorCoeffZero_zero]
      simp [h]
    have htsum_nonneg :
        0 ≤ ∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) *
          (0 : ℝ) ^ (n + 1) :=
      tsum_nonneg fun _ ↦ by positivity
    rw [h0]
    linarith

/-! ### 7. Table 3 values and enclosures (`Biswas.tex:391-404`) -/

/-- **Table 3, Row 1** (`Biswas.tex:397-401`): $R_{2,1,1} = (\sqrt{5} - 1) / 2$. -/
theorem table3_m1_q1 : thm3_3UpperRadius 1 1 = (Real.sqrt 5 - 1) / 2 := by
  refine thm3_3UpperRadius_eq_of_root le_rfl le_rfl ?_ ?_
  · have h1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have h2 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact ⟨by linarith, by linarith⟩
  · rw [thm3_3UpperEqFun_def]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf
    linarith

/-- **Table 3, Row 2** (`Biswas.tex:397-401`): $R_{2,3,3} \approx 0.8518$
(certified enclosure $0.85179 < R_{2,3,3} < 0.85181$). -/
theorem table3_m3_q3 :
    (0.85179 : ℝ) < thm3_3UpperRadius 3 3 ∧ thm3_3UpperRadius 3 3 < 0.85181 := by
  refine ⟨lt_thm3_3UpperRadius_of_pos (by omega) (by omega) (by norm_num) ?_,
    thm3_3UpperRadius_lt_of_neg (by omega) (by omega) (by norm_num) ?_⟩
  · rw [thm3_3UpperEqFun_def]; norm_num
  · rw [thm3_3UpperEqFun_def]; norm_num

/-- **Table 3, Row 3** (`Biswas.tex:397-401`): $R_{2,3,2} \approx 0.826031$
(certified enclosure $0.826031 < R_{2,3,2} < 0.826032$). -/
theorem table3_m3_q2 :
    (0.826031 : ℝ) < thm3_3UpperRadius 3 2 ∧ thm3_3UpperRadius 3 2 < 0.826032 := by
  refine ⟨lt_thm3_3UpperRadius_of_pos (by omega) (by omega) (by norm_num) ?_,
    thm3_3UpperRadius_lt_of_neg (by omega) (by omega) (by norm_num) ?_⟩
  · rw [thm3_3UpperEqFun_def]; norm_num
  · rw [thm3_3UpperEqFun_def]; norm_num

/-- **Table 3, Row 4** (`Biswas.tex:397-401`): $R_{2,5,30} \approx 0.962497$
(certified enclosure $0.962496 < R_{2,5,30} < 0.962497$). -/
theorem table3_m5_q30 :
    (0.962496 : ℝ) < thm3_3UpperRadius 5 30 ∧ thm3_3UpperRadius 5 30 < 0.962497 := by
  refine ⟨lt_thm3_3UpperRadius_of_pos (by omega) (by omega) (by norm_num) ?_,
    thm3_3UpperRadius_lt_of_neg (by omega) (by omega) (by norm_num) ?_⟩
  · rw [thm3_3UpperEqFun_def]; norm_num
  · rw [thm3_3UpperEqFun_def]; norm_num

/-- **Table 3, Row 5** (`Biswas.tex:397-401`): $R_{2,10,30} \approx 0.972272$
(certified enclosure $0.972271 < R_{2,10,30} < 0.972272$). -/
theorem table3_m10_q30 :
    (0.972271 : ℝ) < thm3_3UpperRadius 10 30 ∧ thm3_3UpperRadius 10 30 < 0.972272 := by
  refine ⟨lt_thm3_3UpperRadius_of_pos (by omega) (by omega) (by norm_num) ?_,
    thm3_3UpperRadius_lt_of_neg (by omega) (by omega) (by norm_num) ?_⟩
  · rw [thm3_3UpperEqFun_def]; norm_num
  · rw [thm3_3UpperEqFun_def]; norm_num

/-! ### 8. Non-vacuity witness for Theorem 3.3 -/

/-- Non-degenerate simultaneous witness of all hypotheses and the conclusion of Theorem 3.3 for
arbitrary $m, p, q \ge 1$ and $K \ge 1$. -/
theorem theorem3_3_nonvacuity {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ (h g ωm ωp ωq : ℂ → ℂ) (z : ℂ),
      IsDiskSchur h ∧ h 0 ≠ 0 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz m ωm ∧ IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz q ωq ∧
      z ≠ 0 ∧ ‖z‖ ≤ thm3_3Radius m p q K ∧
      ‖h (ωm z)‖ ^ 2 + ‖deriv h (ωm z)‖ * ‖ωq z‖ +
        schwarzTailMajorantSum h ωp 2 z + schwarzTailMajorantSum g ωp 1 z ≤ 1 := by
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ha_Ioo : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  let h : ℂ → ℂ := diskMoebiusAdd (1 / 2)
  let g : ℂ → ℂ :=
    fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd (1 / 2) w - ((1 / 2 : ℝ) : ℂ))
  let z : ℂ := ((thm3_3Radius m p q K : ℝ) : ℂ)
  have hschur : IsDiskSchur h := isDiskSchur_diskMoebiusAdd ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul (hschur.differentiableOn.sub (differentiableOn_const _))
  have hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) :=
    isKQuasiconformalHarmonicOn_diskMoebiusAdd_pair hK ha
  have hr_pos : 0 < thm3_3Radius m p q K := (thm3_3Radius_mem_Ioo hm hp hq hK).1
  have hz_norm : ‖z‖ ≤ thm3_3Radius m p q K := by
    simp only [z, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, le_rfl]
  refine ⟨h, g, (fun w : ℂ ↦ w ^ m), (fun w : ℂ ↦ w ^ p), (fun w : ℂ ↦ w ^ q), z,
    hschur, by simp [h], hg, by simp [g],
    hqc, isHigherOrderSchwarz_pow m, isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow q,
    Complex.ofReal_ne_zero.mpr hr_pos.ne', hz_norm,
    theorem3_3_bohr_inequality hm hp hq hschur hg hqc
      (isHigherOrderSchwarz_pow m) (isHigherOrderSchwarz_pow p) (isHigherOrderSchwarz_pow q)
      hz_norm⟩

end Papers.arxiv_2510_00684
