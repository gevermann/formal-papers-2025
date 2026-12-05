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
# Multi-Schwarz Harmonic Bohr Inequality, Limiting Cases, and Radius Table

This module formalizes Theorem 3.2, Remark 3.3, Table 2, and Theorem B (Part 1) of Raju Biswas
and Rajib Mandal, *A unified framework for Bohr-type inequalities using multiple Schwarz
functions* (`arXiv:2510.00684v1`).

## Main declarations

* `Papers.arxiv_2510_00684.thm3_2UpperEqFun`, `Papers.arxiv_2510_00684.thm3_2UpperRadius`:
  the upper-bound radius $R_{m,q} \in (0, 1)$ solving $r^{2m} + 2r^q - 1 = 0$.
* `Papers.arxiv_2510_00684.thm3_2EqFun`, `Papers.arxiv_2510_00684.thm3_2Radius`:
  the sharp Bohr radius $r_{m,p,q,k} \in (0, R_{m,q})$.
* `Papers.arxiv_2510_00684.theorem3_2_bohr_inequality` and
  `Papers.arxiv_2510_00684.theorem3_2_radius_sharp`: the multi-Schwarz harmonic Bohr-type
  inequality and its sharpness.
* `Papers.arxiv_2510_00684.remark3_3_tendsto_theoremB_part1_radius` and
  `Papers.arxiv_2510_00684.remark3_3_unit_case`: the limiting and unit-order specializations.
* `Papers.arxiv_2510_00684.theoremB_part1_bohr_inequality_schur`,
  `Papers.arxiv_2510_00684.theoremB_part1_bohr_inequality`, and
  `Papers.arxiv_2510_00684.theoremB_part1_radius_sharp`: the sharp harmonic Bohr inequality
  with radius $(K + 1) / (5K + 1)$.
* `Papers.arxiv_2510_00684.table2_m1_q1`, `Papers.arxiv_2510_00684.table2_m3_q3`,
  `Papers.arxiv_2510_00684.table2_m3_q2`, `Papers.arxiv_2510_00684.table2_m5_q30`,
  `Papers.arxiv_2510_00684.table2_m10_q30`: exact value and decimal enclosures for $R_{m,q}$.
* `Papers.arxiv_2510_00684.theorem3_2_nonvacuity`: simultaneous witness for all hypotheses.
-/

public section

namespace Papers.arxiv_2510_00684

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

/-! ### 1. Upper-bound radius equation $r^{2m} + 2 r^q - 1 = 0$ -/

/-- Auxiliary polynomial $r^{2m} + 2 r^q - 1$ defining the upper-bound radius $R_{m,q}$. -/
def thm3_2UpperEqFun (m q : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * m) + 2 * r ^ q - 1

/-- Untagged unfolding lemma for `thm3_2UpperEqFun`. -/
theorem thm3_2UpperEqFun_def (m q : ℕ) (r : ℝ) :
    thm3_2UpperEqFun m q r = r ^ (2 * m) + 2 * r ^ q - 1 := by rfl

private lemma strictMonoOn_thm3_2UpperEqFun {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    StrictMonoOn (thm3_2UpperEqFun m q) (Ici (0 : ℝ)) := fun x hx y _ hxy ↦ by
  rw [thm3_2UpperEqFun_def, thm3_2UpperEqFun_def]
  linarith [pow_lt_pow_left₀ hxy hx (by omega : 2 * m ≠ 0),
    pow_lt_pow_left₀ hxy hx (by omega : q ≠ 0)]

/-- Existence and uniqueness of the root $R_{m,q} \in (0, 1)$ of $r^{2m} + 2r^q - 1 = 0$ for
$m \ge 1$ and $q \ge 1$. -/
theorem existsUnique_thm3_2UpperRadius {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ thm3_2UpperEqFun m q r = 0 := by
  have h0 : thm3_2UpperEqFun m q 0 = -1 := by
    rw [thm3_2UpperEqFun_def, zero_pow (by omega), zero_pow (by omega)]; ring
  have h1 : thm3_2UpperEqFun m q 1 = 2 := by
    rw [thm3_2UpperEqFun_def, one_pow, one_pow]; ring
  have hcont : Continuous (thm3_2UpperEqFun m q) := by unfold thm3_2UpperEqFun; fun_prop
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc (thm3_2UpperEqFun m q 0) (thm3_2UpperEqFun m q 1) by
      rw [h0, h1]; norm_num)
  have hrpos : 0 < r := lt_of_le_of_ne hrIcc.1 (by rintro rfl; linarith)
  have hrlt1 : r < 1 := lt_of_le_of_ne hrIcc.2 (by rintro rfl; linarith)
  exact ⟨r, ⟨⟨hrpos, hrlt1⟩, hr0⟩, fun s ⟨hsIoo, hs0⟩ ↦
    (strictMonoOn_thm3_2UpperEqFun hm hq).injOn hsIoo.1.le hrpos.le (hs0.trans hr0.symm)⟩

/-- The unique root $R_{m,q} \in (0, 1)$ of $r^{2m} + 2 r^q - 1 = 0$ for $m \ge 1, q \ge 1$
(and $0$ outside that range). -/
noncomputable def thm3_2UpperRadius (m q : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ 1 ≤ q then (existsUnique_thm3_2UpperRadius h.1 h.2).choose else 0

/-- Untagged unfolding lemma for `thm3_2UpperRadius`. -/
theorem thm3_2UpperRadius_def (m q : ℕ) :
    thm3_2UpperRadius m q =
      if h : 1 ≤ m ∧ 1 ≤ q then (existsUnique_thm3_2UpperRadius h.1 h.2).choose else 0 := by rfl

/-- The upper-bound radius $R_{m,q}$ lies in $(0, 1)$ for $m \ge 1, q \ge 1$. -/
theorem thm3_2UpperRadius_mem_Ioo {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    thm3_2UpperRadius m q ∈ Ioo (0 : ℝ) 1 := by
  rw [thm3_2UpperRadius_def, dite_eq_left ⟨hm, hq⟩]
  exact (existsUnique_thm3_2UpperRadius hm hq).choose_spec.1.1

/-- The upper-bound radius $R_{m,q}$ satisfies $R_{m,q}^{2m} + 2 R_{m,q}^q - 1 = 0$. -/
theorem thm3_2UpperRadius_root_eq {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    thm3_2UpperEqFun m q (thm3_2UpperRadius m q) = 0 := by
  rw [thm3_2UpperRadius_def, dite_eq_left ⟨hm, hq⟩]
  exact (existsUnique_thm3_2UpperRadius hm hq).choose_spec.1.2

private lemma thm3_2UpperRadius_eq_of_mem_Ioo {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hroot : thm3_2UpperEqFun m q r = 0) :
    thm3_2UpperRadius m q = r := by
  rw [thm3_2UpperRadius_def, dite_eq_left ⟨hm, hq⟩]
  exact ((existsUnique_thm3_2UpperRadius hm hq).choose_spec.2 r ⟨hr, hroot⟩).symm

/-- Non-positivity of $r^{2m} + 2 r^q - 1$ for $0 \le r \le R_{m,q}$. -/
theorem thm3_2UpperEqFun_le_zero_of_le {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ thm3_2UpperRadius m q) :
    thm3_2UpperEqFun m q r ≤ 0 := by
  rw [← thm3_2UpperRadius_root_eq hm hq]
  exact (strictMonoOn_thm3_2UpperEqFun hm hq).monotoneOn hr0
    (thm3_2UpperRadius_mem_Ioo hm hq).1.le hr

/-- Strict positivity of $r^{2m} + 2 r^q - 1$ for $r > R_{m,q}$. -/
theorem thm3_2UpperEqFun_pos_of_gt {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) {r : ℝ}
    (hr : thm3_2UpperRadius m q < r) :
    0 < thm3_2UpperEqFun m q r := by
  have hR0 : 0 ≤ thm3_2UpperRadius m q := (thm3_2UpperRadius_mem_Ioo hm hq).1.le
  rw [← thm3_2UpperRadius_root_eq hm hq]
  exact strictMonoOn_thm3_2UpperEqFun hm hq hR0 (hR0.trans hr.le) hr

/-! ### 2. Characteristic equation and sharp Bohr radius $r_{m,p,q,k}$ -/

/-- Characteristic function defining the sharp multi-Schwarz harmonic Bohr radius $r_{m,p,q,k}$. -/
noncomputable def thm3_2EqFun (m p q : ℕ) (K r : ℝ) : ℝ :=
  2 * r ^ q / (1 + r ^ m) +
    2 * (beltramiEccentricity K + r ^ p) * (1 + r ^ m) * r ^ p / (1 - r ^ p) - (1 - r ^ m)

/-- Untagged unfolding lemma for `thm3_2EqFun`. -/
theorem thm3_2EqFun_def (m p q : ℕ) (K r : ℝ) :
    thm3_2EqFun m p q K r =
      2 * r ^ q / (1 + r ^ m) +
        2 * (beltramiEccentricity K + r ^ p) * (1 + r ^ m) * r ^ p / (1 - r ^ p) -
        (1 - r ^ m) := by rfl

private lemma thm3_2EqFun_eq_upper_add {m p q : ℕ} {K r : ℝ} (hr0 : 0 ≤ r) :
    thm3_2EqFun m p q K r =
      thm3_2UpperEqFun m q r / (1 + r ^ m) +
        2 * (beltramiEccentricity K + r ^ p) * (1 + r ^ m) * r ^ p / (1 - r ^ p) := by
  have hden : (1 : ℝ) + r ^ m ≠ 0 := by positivity
  rw [thm3_2EqFun_def, thm3_2UpperEqFun_def, show r ^ (2 * m) =
    (r ^ m) ^ 2 by rw [mul_comm, pow_mul]]
  field_simp [hden]; ring

private lemma thm3_2EqFun_pos_of_mem_Ico_upper {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Ico (thm3_2UpperRadius m q) 1) :
    0 < thm3_2EqFun m p q K r := by
  have hrpos : 0 < r := (thm3_2UpperRadius_mem_Ioo hm hq).1.trans_le hr.1
  have hrp_pos : 0 < r ^ p := pow_pos hrpos p
  have hrp_lt1 : r ^ p < 1 := pow_lt_one₀ hrpos.le hr.2 (by omega)
  have hk0 : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hupper : 0 ≤ thm3_2UpperEqFun m q r := by
    rcases hr.1.eq_or_lt with rfl | hgt
    · rw [thm3_2UpperRadius_root_eq hm hq]
    · exact (thm3_2UpperEqFun_pos_of_gt hm hq hgt).le
  rw [thm3_2EqFun_eq_upper_add hrpos.le]
  have hterm1 : 0 ≤ thm3_2UpperEqFun m q r / (1 + r ^ m) := by positivity
  have hterm2 :
      0 < 2 * (beltramiEccentricity K + r ^ p) * (1 + r ^ m) * r ^ p / (1 - r ^ p) :=
    div_pos (by positivity) (by linarith)
  linarith

private lemma strictMonoOn_thm3_2EqFun_Icc_upper {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    StrictMonoOn (thm3_2EqFun m p q K) (Icc (0 : ℝ) (thm3_2UpperRadius m q)) := by
  intro x hx y hy hxy
  have hRlt1 : thm3_2UpperRadius m q < 1 := (thm3_2UpperRadius_mem_Ioo hm hq).2
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 < y := hx0.trans_lt hxy
  have hxm_lt : x ^ m < y ^ m := pow_lt_pow_left₀ hxy hx0 (by omega)
  have hxp_lt : x ^ p < y ^ p := pow_lt_pow_left₀ hxy hx0 (by omega)
  have hxq_lt : x ^ q < y ^ q := pow_lt_pow_left₀ hxy hx0 (by omega)
  have hxp1 : x ^ p < 1 := pow_lt_one₀ hx0 (hx.2.trans_lt hRlt1) (by omega)
  have hyp1 : y ^ p < 1 := pow_lt_one₀ hy0.le (hy.2.trans_lt hRlt1) (by omega)
  have hA : 2 * x ^ q / (1 + x ^ m) - (1 - x ^ m) < 2 * y ^ q / (1 + y ^ m) - (1 - y ^ m) := by
    have hux : x ^ (2 * m) + 2 * x ^ q - 1 ≤ 0 := thm3_2UpperEqFun_le_zero_of_le hm hq hx0 hx.2
    have hdenx : 0 < 1 + x ^ m := by positivity
    have hdeny : 0 < 1 + y ^ m := by positivity
    have hnum : 0 < (y ^ m - x ^ m) * ((1 + x ^ m) * (1 + y ^ m) - 2 * x ^ q) +
        2 * (y ^ q - x ^ q) * (1 + x ^ m) := by
      have hprod : 2 * x ^ q < (1 + x ^ m) * (1 + y ^ m) := by
        nlinarith [pow_nonneg hx0 (2 * m), pow_nonneg hx0 m, pow_pos hy0 m]
      nlinarith [mul_pos (sub_pos.mpr hxm_lt) (sub_pos.mpr hprod)]
    have hdiff :
        2 * y ^ q / (1 + y ^ m) - (1 - y ^ m) - (2 * x ^ q / (1 + x ^ m) - (1 - x ^ m)) =
          ((y ^ m - x ^ m) * ((1 + x ^ m) * (1 + y ^ m) - 2 * x ^ q) +
            2 * (y ^ q - x ^ q) * (1 + x ^ m)) / ((1 + x ^ m) * (1 + y ^ m)) := by
      field_simp [hdenx.ne', hdeny.ne']; ring
    linarith [div_pos hnum (mul_pos hdenx hdeny)]
  have hB :
      2 * (beltramiEccentricity K + x ^ p) * (1 + x ^ m) * x ^ p / (1 - x ^ p) <
        2 * (beltramiEccentricity K + y ^ p) * (1 + y ^ m) * y ^ p / (1 - y ^ p) := by
    have hk0 : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
    have h1 : 0 < 1 - y ^ p := by linarith
    have h2 : 0 < 1 - x ^ p := by linarith
    have hfrac : x ^ p / (1 - x ^ p) < y ^ p / (1 - y ^ p) := by
      rw [div_lt_div_iff₀ h2 h1]; nlinarith
    have hc1 : 0 ≤ 2 * (beltramiEccentricity K + x ^ p) * (1 + x ^ m) := by positivity
    have hc2 : 2 * (beltramiEccentricity K + x ^ p) * (1 + x ^ m) <
        2 * (beltramiEccentricity K + y ^ p) * (1 + y ^ m) := by
      nlinarith [pow_nonneg hx0 m, pow_nonneg hx0 p]
    have hfp : 0 < y ^ p / (1 - y ^ p) := div_pos (pow_pos hy0 p) h1
    calc
      2 * (beltramiEccentricity K + x ^ p) * (1 + x ^ m) * x ^ p / (1 - x ^ p)
          = (2 * (beltramiEccentricity K + x ^ p) * (1 + x ^ m)) * (x ^ p / (1 - x ^ p)) := by ring
      _ ≤ (2 * (beltramiEccentricity K + x ^ p) * (1 + x ^ m)) * (y ^ p / (1 - y ^ p)) :=
            mul_le_mul_of_nonneg_left hfrac.le hc1
      _ < (2 * (beltramiEccentricity K + y ^ p) * (1 + y ^ m)) * (y ^ p / (1 - y ^ p)) :=
            mul_lt_mul_of_pos_right hc2 hfp
      _ = 2 * (beltramiEccentricity K + y ^ p) * (1 + y ^ m) * y ^ p / (1 - y ^ p) := by ring
  rw [thm3_2EqFun_def, thm3_2EqFun_def]; linarith

private lemma continuousOn_thm3_2EqFun {m p q : ℕ} (hp : 1 ≤ p) (K : ℝ) :
    ContinuousOn (thm3_2EqFun m p q K) (Ico (0 : ℝ) 1) := by
  unfold thm3_2EqFun
  refine (((continuousOn_const.mul (continuousOn_pow q)).div
    (continuousOn_const.add (continuousOn_pow m)) fun x hx ↦ by
      change 1 + x ^ m ≠ 0; linarith [pow_nonneg hx.1 m]).add ?_).sub
    (continuousOn_const.sub (continuousOn_pow m))
  refine (((continuousOn_const.mul (continuousOn_const.add (continuousOn_pow p))).mul
    (continuousOn_const.add (continuousOn_pow m))).mul (continuousOn_pow p)).div
    (continuousOn_const.sub (continuousOn_pow p)) fun x hx ↦ ?_
  change 1 - x ^ p ≠ 0; linarith [pow_lt_one₀ hx.1 hx.2 (by omega : p ≠ 0)]

/-- Existence and uniqueness of the root $r_{m,p,q,k} \in (0, 1)$ of the characteristic equation
for $m, p, q \ge 1$ and $K \ge 1$. -/
theorem existsUnique_thm3_2Radius {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ thm3_2EqFun m p q K r = 0 := by
  have hR := thm3_2UpperRadius_mem_Ioo hm hq
  have h0 : thm3_2EqFun m p q K 0 = -1 := by
    rw [thm3_2EqFun_def, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]; norm_num
  have hRpos : 0 < thm3_2EqFun m p q K (thm3_2UpperRadius m q) :=
    thm3_2EqFun_pos_of_mem_Ico_upper hm hp hq hK ⟨le_rfl, hR.2⟩
  have hcont : ContinuousOn (thm3_2EqFun m p q K) (Icc (0 : ℝ) (thm3_2UpperRadius m q)) :=
    (continuousOn_thm3_2EqFun hp K).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hR.2⟩
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hR.1.le hcont ⟨by linarith, hRpos.le⟩
  have hrpos : 0 < r := lt_of_le_of_ne hrIcc.1 (by rintro rfl; linarith)
  have hrltR : r < thm3_2UpperRadius m q := lt_of_le_of_ne hrIcc.2 (by rintro rfl; linarith)
  refine ⟨r, ⟨⟨hrpos, hrltR.trans hR.2⟩, hr0⟩, fun s ⟨hsIoo, hs0⟩ ↦ ?_⟩
  have hsleR : s ≤ thm3_2UpperRadius m q := by
    by_contra hgt; push Not at hgt
    linarith [thm3_2EqFun_pos_of_mem_Ico_upper hm hp hq hK ⟨hgt.le, hsIoo.2⟩]
  exact (strictMonoOn_thm3_2EqFun_Icc_upper hm hp hq hK).injOn
    ⟨hsIoo.1.le, hsleR⟩ hrIcc (hs0.trans hr0.symm)

/-- The sharp multi-Schwarz harmonic Bohr radius $r_{m,p,q,k} \in (0, 1)$ for $m, p, q \ge 1$ and
$K \ge 1$ (and $0$ outside that range). -/
noncomputable def thm3_2Radius (m p q : ℕ) (K : ℝ) : ℝ :=
  if h : 1 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ K then
    (existsUnique_thm3_2Radius h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- Untagged unfolding lemma for `thm3_2Radius`. -/
theorem thm3_2Radius_def (m p q : ℕ) (K : ℝ) :
    thm3_2Radius m p q K =
      if h : 1 ≤ m ∧ 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ K then
        (existsUnique_thm3_2Radius h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else 0 := by rfl

/-- The sharp radius $r_{m,p,q,k}$ lies in $(0, 1)$. -/
theorem thm3_2Radius_mem_Ioo {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    thm3_2Radius m p q K ∈ Ioo (0 : ℝ) 1 := by
  rw [thm3_2Radius_def, dite_eq_left ⟨hm, hp, hq, hK⟩]
  exact (existsUnique_thm3_2Radius hm hp hq hK).choose_spec.1.1

/-- The sharp radius $r_{m,p,q,k}$ is a root of the characteristic equation. -/
theorem thm3_2Radius_root_eq {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    thm3_2EqFun m p q K (thm3_2Radius m p q K) = 0 := by
  rw [thm3_2Radius_def, dite_eq_left ⟨hm, hp, hq, hK⟩]
  exact (existsUnique_thm3_2Radius hm hp hq hK).choose_spec.1.2

/-- Strict upper bound $r_{m,p,q,k} < R_{m,q}$. -/
theorem thm3_2Radius_lt_upperRadius {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    thm3_2Radius m p q K < thm3_2UpperRadius m q := by
  by_contra hge; push Not at hge
  have hpos := thm3_2EqFun_pos_of_mem_Ico_upper hm hp hq hK
    ⟨hge, (thm3_2Radius_mem_Ioo hm hp hq hK).2⟩
  linarith [thm3_2Radius_root_eq hm hp hq hK]

/-- Non-positivity of the characteristic function on $[0, r_{m,p,q,k}]$. -/
theorem thm3_2EqFun_le_zero_of_le {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K r : ℝ} (hK : 1 ≤ K) (hr0 : 0 ≤ r) (hr : r ≤ thm3_2Radius m p q K) :
    thm3_2EqFun m p q K r ≤ 0 := by
  have hlt := thm3_2Radius_lt_upperRadius hm hp hq hK
  rw [← thm3_2Radius_root_eq hm hp hq hK]
  exact (strictMonoOn_thm3_2EqFun_Icc_upper hm hp hq hK).monotoneOn
    ⟨hr0, hr.trans hlt.le⟩ ⟨(thm3_2Radius_mem_Ioo hm hp hq hK).1.le, hlt.le⟩ hr

/-- Strict positivity of the characteristic function on $(r_{m,p,q,k}, 1)$. -/
theorem thm3_2EqFun_pos_of_gt {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Ioo (thm3_2Radius m p q K) 1) :
    0 < thm3_2EqFun m p q K r := by
  by_cases hle : r ≤ thm3_2UpperRadius m q
  · have hlt := thm3_2Radius_lt_upperRadius hm hp hq hK
    have hr0' := (thm3_2Radius_mem_Ioo hm hp hq hK).1.le
    rw [← thm3_2Radius_root_eq hm hp hq hK]
    exact strictMonoOn_thm3_2EqFun_Icc_upper hm hp hq hK
      ⟨hr0', hlt.le⟩ ⟨hr0'.trans hr.1.le, hle⟩ hr.1
  · push Not at hle
    exact thm3_2EqFun_pos_of_mem_Ico_upper hm hp hq hK ⟨hle.le, hr.2⟩

/-! ### 3. Multi-Schwarz harmonic Bohr inequality and sharpness -/

private lemma tsum_norm_taylorCoeffZero_add_le_geom {h : ℂ → ℂ} (hh : IsDiskSchur h)
    {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero h (n + N)‖ * ρ ^ (n + N)) ≤
      (1 - ‖h 0‖ ^ 2) * ρ ^ N / (1 - ρ) := by
  have hs1 := hh.summable_norm_taylorCoeffZero_add_mul_pow ⟨hρ0, hρ1⟩ N
  have hs2 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ((1 - ‖h 0‖ ^ 2) * ρ ^ N)
  have hle : ∀ n : ℕ, ‖taylorCoeffZero h (n + N)‖ * ρ ^ (n + N) ≤
      ((1 - ‖h 0‖ ^ 2) * ρ ^ N) * ρ ^ n := fun n ↦ by
    have hc : ‖taylorCoeffZero h (n + N)‖ ≤ 1 - ‖h 0‖ ^ 2 := by
      simpa [taylorCoeffZero_zero] using lemma2_2_taylorCoeff_bound hh (n := n + N) (by omega)
    rw [pow_add, mul_comm (ρ ^ n) (ρ ^ N), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (pow_nonneg hρ0 N)) (pow_nonneg hρ0 n)
  calc
    (∑' n : ℕ, ‖taylorCoeffZero h (n + N)‖ * ρ ^ (n + N))
        ≤ ∑' n : ℕ, ((1 - ‖h 0‖ ^ 2) * ρ ^ N) * ρ ^ n := hs1.tsum_le_tsum hle hs2
    _ = ((1 - ‖h 0‖ ^ 2) * ρ ^ N) * (1 - ρ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    _ = (1 - ‖h 0‖ ^ 2) * ρ ^ N / (1 - ρ) := by rw [div_eq_mul_inv]

/-- Multi-Schwarz Bohr-type inequality for sense-preserving $K$-quasiconformal harmonic mappings
$f = h + \overline{g}$ on the unit disk with $\Vert h \Vert_\infty \le 1$: for higher-order
Schwarz functions $\omega_m \in \mathcal{B}_m$, $\omega_p \in \mathcal{B}_p$,
$\omega_q \in \mathcal{B}_q$ ($m, p, q \ge 1$) and $|z| \le r_{m,p,q,k}$,
$|h(\omega_m(z))| + |h'(\omega_m(z))| |\omega_q(z)| +
\sum_{n=2}^\infty |a_n| |\omega_p(z)|^n + \sum_{n=1}^\infty |b_n| |\omega_p(z)|^n \le 1$. -/
theorem theorem3_2_bohr_inequality {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} {h g ωm ωp ωq : ℂ → ℂ}
    (hh : IsDiskSchur h) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hωm : IsHigherOrderSchwarz m ωm) (hωp : IsHigherOrderSchwarz p ωp)
    (hωq : IsHigherOrderSchwarz q ωq) {z : ℂ} (hzr : ‖z‖ ≤ thm3_2Radius m p q K) :
    ‖h (ωm z)‖ + ‖deriv h (ωm z)‖ * ‖ωq z‖ +
      schwarzTailMajorantSum h ωp 2 z + schwarzTailMajorantSum g ωp 1 z ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  set r : ℝ := ‖z‖
  set a : ℝ := ‖h 0‖
  set k : ℝ := beltramiEccentricity K
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hzr.trans_lt (thm3_2Radius_mem_Ioo hm hp hq hK).2
  have hz : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have hr_le_R : r ≤ thm3_2UpperRadius m q :=
    hzr.trans (thm3_2Radius_lt_upperRadius hm hp hq hK).le
  have hk0 : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have ha0 : 0 ≤ a := norm_nonneg (h 0)
  have ha1 : a ≤ 1 := hh.norm_le_one (mem_ball_self zero_lt_one)
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hrp1 : r ^ p < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hr2m1 : r ^ (2 * m) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hωm_ball : ωm z ∈ ball (0 : ℂ) 1 := hωm.mapsTo_ball hm hz
  have hωm_le : ‖ωm z‖ ≤ r ^ m := hωm.norm_le_pow hz
  have hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ k * ‖deriv h w‖ :=
    ((k_quasiconformal_harmonic_add_conj_iff
      (hh.differentiableOn.analyticOnNhd isOpen_ball)
      (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2
  have htail_g : schwarzTailMajorantSum g ωp 1 z ≤ k * (1 - a ^ 2) * (r ^ p / (1 - r ^ p)) :=
    (hωp.schwarzTailMajorantSum_le_pow hp hg 1 hz).trans
      (lemma2_3_l1_coeff_bound hh hg hk0 hdom (pow_nonneg hr0 p) hrp1)
  have htail_h : schwarzTailMajorantSum h ωp 2 z ≤ (1 - a ^ 2) * r ^ (2 * p) / (1 - r ^ p) := by
    have h1 := (hωp.schwarzTailMajorantSum_le_pow hp hh.differentiableOn 2 hz).trans
      (tsum_norm_taylorCoeffZero_add_le_geom hh (by omega) (pow_nonneg hr0 p) hrp1)
    rwa [← pow_mul, mul_comm p 2] at h1
  have hpick : ‖h (ωm z)‖ ≤ (a + r ^ m) / (1 + a * r ^ m) := by
    have h1 : ‖h (ωm z)‖ ≤ (a + ‖ωm z‖) / (1 + a * ‖ωm z‖) := lemma2_1_schwarz_pick hh hωm_ball
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : 0 ≤ (1 - a ^ 2) * (r ^ m - ‖ωm z‖) := mul_nonneg (by nlinarith) (by linarith)
    linarith
  have hderiv : ‖deriv h (ωm z)‖ * ‖ωq z‖ ≤
      r ^ q / (1 - r ^ (2 * m)) * (1 - ‖h (ωm z)‖ ^ 2) := by
    have h1 := lemma2_2_iteratedDeriv_bound hh le_rfl hωm_ball
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self,
      pow_zero, one_mul] at h1
    have hsq : ‖ωm z‖ ^ 2 ≤ r ^ (2 * m) := by
      rw [show r ^ (2 * m) = (r ^ m) ^ 2 by rw [mul_comm, pow_mul]]
      exact pow_le_pow_left₀ (norm_nonneg _) hωm_le 2
    have hden1 : 0 < 1 - r ^ (2 * m) := by linarith
    have hnum_nn : 0 ≤ 1 - ‖h (ωm z)‖ ^ 2 := by
      nlinarith [hh.norm_le_one hωm_ball, norm_nonneg (h (ωm z))]
    have h2 : ‖deriv h (ωm z)‖ ≤ (1 - ‖h (ωm z)‖ ^ 2) / (1 - r ^ (2 * m)) :=
      h1.trans (div_le_div_of_nonneg_left hnum_nn hden1 (by linarith))
    calc
      ‖deriv h (ωm z)‖ * ‖ωq z‖
          ≤ ((1 - ‖h (ωm z)‖ ^ 2) / (1 - r ^ (2 * m))) * r ^ q :=
            mul_le_mul h2 (hωq.norm_le_pow hz) (norm_nonneg _) (div_nonneg hnum_nn hden1.le)
      _ = r ^ q / (1 - r ^ (2 * m)) * (1 - ‖h (ωm z)‖ ^ 2) := by ring
  set α : ℝ := r ^ q / (1 - r ^ (2 * m))
  set β : ℝ := (a + r ^ m) / (1 + a * r ^ m)
  have hα_le : α ≤ 1 / 2 := by
    have hux : r ^ (2 * m) + 2 * r ^ q - 1 ≤ 0 := thm3_2UpperEqFun_le_zero_of_le hm hq hr0 hr_le_R
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hβ_le1 : β ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hG3 : ‖h (ωm z)‖ + α * (1 - ‖h (ωm z)‖ ^ 2) ≤ β + α * (1 - β ^ 2) := by
    have hα0 : 0 ≤ α := div_nonneg (pow_nonneg hr0 q) (by linarith)
    have hfac : 0 ≤ 1 - α * (β + ‖h (ωm z)‖) := by nlinarith [norm_nonneg (h (ωm z))]
    have hdiff : β + α * (1 - β ^ 2) - (‖h (ωm z)‖ + α * (1 - ‖h (ωm z)‖ ^ 2)) =
        (β - ‖h (ωm z)‖) * (1 - α * (β + ‖h (ωm z)‖)) := by ring
    nlinarith
  have halg : β + α * (1 - β ^ 2) + (1 - a ^ 2) * r ^ (2 * p) / (1 - r ^ p) +
      k * (1 - a ^ 2) * (r ^ p / (1 - r ^ p)) =
      1 + (1 - a) / (1 + a * r ^ m) *
        ((1 + a) * r ^ q / (1 + a * r ^ m) +
          (1 + a) * (1 + a * r ^ m) * (k + r ^ p) * r ^ p / (1 - r ^ p) - (1 - r ^ m)) := by
    have hd1 : (1 : ℝ) + a * r ^ m ≠ 0 := by positivity
    have hd2 : (1 : ℝ) - r ^ (2 * m) ≠ 0 := by linarith
    have hd3 : (1 : ℝ) - r ^ p ≠ 0 := by linarith
    have hpowm : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have hpowp : r ^ (2 * p) = (r ^ p) ^ 2 := by rw [mul_comm, pow_mul]
    simp only [α, β]
    rw [hpowm] at hd2 ⊢
    rw [hpowp]
    field_simp [hd1, hd2, hd3]; ring
  have hF1_le :
      (1 + a) * r ^ q / (1 + a * r ^ m) +
        (1 + a) * (1 + a * r ^ m) * (k + r ^ p) * r ^ p / (1 - r ^ p) - (1 - r ^ m) ≤
      thm3_2EqFun m p q K r := by
    rw [thm3_2EqFun_def]
    have h1 : (1 + a) * r ^ q / (1 + a * r ^ m) ≤ 2 * r ^ q / (1 + r ^ m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hrm1.le), pow_nonneg hr0 q]
    have h2 : (1 + a) * (1 + a * r ^ m) * (k + r ^ p) * r ^ p / (1 - r ^ p) ≤
        2 * (k + r ^ p) * (1 + r ^ m) * r ^ p / (1 - r ^ p) := by
      rw [div_le_div_iff_of_pos_right (by linarith)]
      have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
      have hfac : (1 + a) * (1 + a * r ^ m) ≤ 2 * (1 + r ^ m) := by
        nlinarith [mul_nonneg ha0 hrm0, mul_nonneg (sub_nonneg.mpr ha1) hrm0]
      nlinarith [show 0 ≤ (k + r ^ p) * r ^ p by positivity]
    linarith
  have hEq_le : thm3_2EqFun m p q K r ≤ 0 := thm3_2EqFun_le_zero_of_le hm hp hq hK hr0 hzr
  have hpref : 0 ≤ (1 - a) / (1 + a * r ^ m) := div_nonneg (by linarith) (by positivity)
  nlinarith

/-! ### 4. Extremal harmonic mapping and sharpness of Theorem 3.2 -/

private lemma supNorm_diskMoebiusAdd_eq_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (diskMoebiusAdd a) = 1 := by
  have hschur : IsDiskSchur (diskMoebiusAdd a) :=
    isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  refine le_antisymm hschur.supNorm_le_one ?_
  by_contra hlt; push Not at hlt
  set s : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (diskMoebiusAdd a)
  have h1 : (a + 1) / (1 + a * 1) = (1 : ℝ) := by
    have : (1 : ℝ) + a ≠ 0 := by linarith [ha.1]
    field_simp [this]; ring
  have hcont : ContinuousAt (fun t : ℝ ↦ (a + t) / (1 + a * t)) 1 := by
    fun_prop (disch := linarith [ha.1])
  have hlim : Tendsto (fun t : ℝ ↦ (a + t) / (1 + a * t)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rwa [h1] at h0
  obtain ⟨t, hst, ht0, ht1⟩ := ((hlim.eventually (Ioi_mem_nhds hlt)).and
    (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).exists
  have hball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
  have hval : ‖diskMoebiusAdd a (t : ℂ)‖ = (a + t) / (1 + a * t) := by
    rw [diskMoebiusAdd_apply, show (a : ℂ) + (t : ℂ) = ((a + t : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) + (a : ℂ) * (t : ℂ) = ((1 + a * t : ℝ) : ℂ) by push_cast; rfl,
      norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ha.1]), Real.norm_of_nonneg (by nlinarith [ha.1, ht0])]
  linarith [BoundedHolomorphicAlg.norm_apply_le_supNorm hschur.isBoundedHolomorphicOn hball]

private lemma extremal_harmonic_isKQuasiconformal {a K : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hK : 1 ≤ K) :
    IsKQuasiconformalHarmonicOn K
      (fun w ↦ diskMoebiusAdd a w +
        conj ((beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))))
      (ball (0 : ℂ) 1) := by
  have hh_schur : IsDiskSchur (diskMoebiusAdd a) :=
    isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  have hh_an : AnalyticOnNhd ℂ (diskMoebiusAdd a) (ball (0 : ℂ) 1) :=
    hh_schur.differentiableOn.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ
      (fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))) (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hh_an.sub analyticOnNhd_const)
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 + (a : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hnorm : ‖(a : ℂ) * z‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1.le] at hnorm
    nlinarith [ha.2, norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hdh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv (diskMoebiusAdd a) z ≠ 0 := fun z hz ↦ by
    rw [deriv_diskMoebiusAdd (hden_ne z hz)]
    refine div_ne_zero ?_ (pow_ne_zero 2 (hden_ne z hz))
    exact_mod_cast (by nlinarith [ha.1, ha.2] : (1 : ℝ) - a ^ 2 ≠ 0)
  have hdg : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv (fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))) z‖ ≤
        beltramiEccentricity K * ‖deriv (diskMoebiusAdd a) z‖ := fun z _ ↦ by
    rw [deriv_const_mul_field, deriv_sub_const, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (isBeltramiCoeff_beltramiEccentricity hK).nonneg]
  exact isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hh_an hg_an hK hdh_ne hdg

private lemma taylorCoeffZero_extremal_g {a K : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))) n =
      (beltramiEccentricity K : ℂ) * taylorCoeffZero (diskMoebiusAdd a) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hd : deriv (fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))) =
      fun w ↦ (beltramiEccentricity K : ℂ) * deriv (diskMoebiusAdd a) w := by
    ext w; rw [deriv_const_mul_field, deriv_sub_const]
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_succ', hd,
    iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']; ring

private lemma tsum_extremal_h_tail2 {a ρ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ρ ^ (n + 2)) =
      (1 - a ^ 2) * a * ρ ^ 2 / (1 - a * ρ) := by
  have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hterm : ∀ n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * ρ ^ (n + 2) =
      ((1 - a ^ 2) * a * ρ ^ 2) * (a * ρ) ^ n := fun n ↦ by
    rw [norm_taylorCoeffZero_diskMoebiusAdd_succ ha' (by omega), abs_of_nonneg ha.1.le,
      show n + 2 - 1 = n + 1 by omega, pow_succ, pow_add, mul_pow]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha.1.le hρ.1)
    (by nlinarith [ha.1, ha.2, hρ.1, hρ.2]), div_eq_mul_inv]

private lemma tsum_extremal_g_tail1 {a K ρ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hK : 1 ≤ K)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero
        (fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))) (n + 1)‖ *
        ρ ^ (n + 1)) =
      beltramiEccentricity K * (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hk0 : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hterm : ∀ n : ℕ,
      ‖taylorCoeffZero
          (fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd a w - (a : ℂ))) (n + 1)‖ *
          ρ ^ (n + 1) =
        (beltramiEccentricity K * (1 - a ^ 2) * ρ) * (a * ρ) ^ n := fun n ↦ by
    rw [taylorCoeffZero_extremal_g (by omega), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hk0, norm_taylorCoeffZero_diskMoebiusAdd_succ ha' (by omega),
      abs_of_nonneg ha.1.le, Nat.add_sub_cancel, pow_succ, mul_pow]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha.1.le hρ.1)
    (by nlinarith [ha.1, ha.2, hρ.1, hρ.2]), div_eq_mul_inv]

/-- Sharpness of the multi-Schwarz harmonic Bohr radius $r_{m,p,q,k}$: for every
$r \in (r_{m,p,q,k}, 1)$, there exist a sense-preserving $K$-quasiconformal harmonic mapping
$f = h + \overline{g}$ with $\Vert h \Vert_\infty = 1$ and $g(0) = 0$, higher-order Schwarz
functions $\omega_m \in \mathcal{B}_m$, $\omega_p \in \mathcal{B}_p$,
$\omega_q \in \mathcal{B}_q$, and a point $z$ with $|z| = r$ at which the Bohr-type sum
strictly exceeds $1$. -/
theorem theorem3_2_radius_sharp {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Ioo (thm3_2Radius m p q K) 1) :
    ∃ (h g ωm ωp ωq : ℂ → ℂ) (z : ℂ),
      IsDiskSchur h ∧ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz m ωm ∧ IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz q ωq ∧
      ‖z‖ = r ∧
      1 < ‖h (ωm z)‖ + ‖deriv h (ωm z)‖ * ‖ωq z‖ +
        schwarzTailMajorantSum h ωp 2 z + schwarzTailMajorantSum g ωp 1 z := by
  have hrpos : 0 < r := (thm3_2Radius_mem_Ioo hm hp hq hK).1.trans hr.1
  have hrp0 : 0 < r ^ p := pow_pos hrpos p
  have hrp1 : r ^ p < 1 := pow_lt_one₀ hrpos.le hr.2 (by omega)
  set k : ℝ := beltramiEccentricity K
  let F₂ : ℝ → ℝ := fun a ↦
    (1 + a) * r ^ q / (1 + a * r ^ m) ^ 2 + (1 + a) * a * r ^ (2 * p) / (1 - a * r ^ p) +
      (1 + a) * k * r ^ p / (1 - a * r ^ p) - (1 - r ^ m) / (1 + a * r ^ m)
  have hF2_one : F₂ 1 = (1 / (1 + r ^ m)) * thm3_2EqFun m p q K r := by
    simp only [F₂, thm3_2EqFun_def]
    have hd1 : (1 : ℝ) + r ^ m ≠ 0 := by positivity
    have hd2 : (1 : ℝ) - r ^ p ≠ 0 := by linarith
    rw [show r ^ (2 * p) = (r ^ p) ^ 2 by rw [mul_comm, pow_mul]]
    field_simp [hd1, hd2]; ring
  have hF2_pos : 0 < F₂ 1 := by
    rw [hF2_one]; exact mul_pos (by positivity) (thm3_2EqFun_pos_of_gt hm hp hq hK hr)
  have hF2_cont : ContinuousAt F₂ 1 := by
    have hd1 : (1 : ℝ) + 1 * r ^ m ≠ 0 := by positivity
    have hd1sq : ((1 : ℝ) + 1 * r ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
    have hd2 : (1 : ℝ) - 1 * r ^ p ≠ 0 := by linarith
    dsimp only [F₂]
    fun_prop (disch := simp [hd1, hd1sq, hd2])
  obtain ⟨a, hF2a, ha0, ha1⟩ :=
    (((hF2_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hF2_pos)).and
      (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).exists
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
  let h : ℂ → ℂ := diskMoebiusAdd a
  let g : ℂ → ℂ := fun w ↦ (k : ℂ) * (diskMoebiusAdd a w - (a : ℂ))
  have hh_schur : IsDiskSchur h := isDiskSchur_diskMoebiusAdd ⟨by linarith, ha1.le⟩
  refine ⟨h, g, fun w ↦ w ^ m, fun w ↦ w ^ p, fun w ↦ w ^ q, (r : ℂ), hh_schur,
    supNorm_diskMoebiusAdd_eq_one ha,
    (differentiableOn_const _).mul (hh_schur.differentiableOn.sub (differentiableOn_const _)),
    by simp [g], extremal_harmonic_isKQuasiconformal ha hK,
    isHigherOrderSchwarz_pow m, isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow q,
    by rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le], ?_⟩
  have hnorm_p : ‖(r : ℂ) ^ p‖ = r ^ p := by
    simp [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  have hnorm_q : ‖(r : ℂ) ^ q‖ = r ^ q := by
    simp [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  have hden_eq : (1 : ℂ) + (a : ℂ) * (r : ℂ) ^ m = ((1 + a * r ^ m : ℝ) : ℂ) := by push_cast; rfl
  have hval1 : ‖h ((r : ℂ) ^ m)‖ = (a + r ^ m) / (1 + a * r ^ m) := by
    simp only [h, diskMoebiusAdd_apply]
    rw [show (a : ℂ) + (r : ℂ) ^ m = ((a + r ^ m : ℝ) : ℂ) by push_cast; rfl, hden_eq,
      norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hval2 : ‖deriv h ((r : ℂ) ^ m)‖ = (1 - a ^ 2) / (1 + a * r ^ m) ^ 2 := by
    have hdne : (1 : ℂ) + (a : ℂ) * (r : ℂ) ^ m ≠ 0 := by
      rw [hden_eq]; exact_mod_cast (by positivity : (1 : ℝ) + a * r ^ m ≠ 0)
    simp only [h]; rw [deriv_diskMoebiusAdd hdne, hden_eq, norm_div, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by nlinarith),
      Real.norm_of_nonneg (by positivity)]
  have hval3 : schwarzTailMajorantSum h (fun w ↦ w ^ p) 2 (r : ℂ) =
      (1 - a ^ 2) * a * r ^ (2 * p) / (1 - a * r ^ p) := by
    rw [schwarzTailMajorantSum_def, hnorm_p, tsum_extremal_h_tail2 ha ⟨hrp0.le, hrp1⟩,
      ← pow_mul, mul_comm p 2]
  have hval4 : schwarzTailMajorantSum g (fun w ↦ w ^ p) 1 (r : ℂ) =
      k * (1 - a ^ 2) * r ^ p / (1 - a * r ^ p) := by
    rw [schwarzTailMajorantSum_def, hnorm_p]; exact tsum_extremal_g_tail1 ha hK ⟨hrp0.le, hrp1⟩
  have hsum : ‖h ((r : ℂ) ^ m)‖ + ‖deriv h ((r : ℂ) ^ m)‖ * ‖(r : ℂ) ^ q‖ +
      schwarzTailMajorantSum h (fun w ↦ w ^ p) 2 (r : ℂ) +
      schwarzTailMajorantSum g (fun w ↦ w ^ p) 1 (r : ℂ) = 1 + (1 - a) * F₂ a := by
    rw [hval1, hval2, hnorm_q, hval3, hval4]; dsimp only [F₂]
    have hd1 : (1 : ℝ) + a * r ^ m ≠ 0 := by positivity
    have hd2 : (1 : ℝ) - a * r ^ p ≠ 0 := by nlinarith
    field_simp [hd1, hd2]; ring
  rw [hsum]; nlinarith

/-! ### 5. Remark 3.3: limiting radius and unit-order specialization -/

private lemma remark3_3_limit_eval {K r : ℝ} (hK : 1 ≤ K) (hr1 : r < 1) :
    2 * r + 2 * (beltramiEccentricity K + r) * r / (1 - r) - 1 =
      ((5 * K + 1) * r - (K + 1)) / ((K + 1) * (1 - r)) := by
  rw [beltramiEccentricity_def]
  have hK1 : K + 1 ≠ 0 := by linarith
  have h1r : 1 - r ≠ 0 := by linarith
  field_simp [hK1, h1r]; ring

/-- As $m \to \infty$, the sharp radius $r_{m,1,1,k}$ converges to the harmonic Bohr radius
$(K + 1) / (5 K + 1)$ of Theorem B (Part 1). -/
theorem remark3_3_tendsto_theoremB_part1_radius {K : ℝ} (hK : 1 ≤ K) :
    Tendsto (fun m : ℕ ↦ thm3_2Radius m 1 1 K) atTop (𝓝 ((K + 1) / (5 * K + 1))) := by
  set rB : ℝ := (K + 1) / (5 * K + 1)
  have hrB_pos : 0 < rB := by positivity
  have hrB_lt1 : rB < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hlim_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun m : ℕ ↦ thm3_2EqFun m 1 1 K r) atTop
        (𝓝 (((5 * K + 1) * r - (K + 1)) / ((K + 1) * (1 - r)))) := fun r hr ↦ by
    rw [← remark3_3_limit_eval hK hr.2]
    let φ : ℝ → ℝ := fun t ↦
      2 * r / (1 + t) + 2 * (beltramiEccentricity K + r) * (1 + t) * r / (1 - r) - (1 - t)
    have hφ : ContinuousAt φ 0 := by
      dsimp only [φ]
      fun_prop (disch := linarith [hr.2])
    have hcomp := hφ.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)
    have hφ0 : φ 0 = 2 * r + 2 * (beltramiEccentricity K + r) * r / (1 - r) - 1 := by
      simp [φ]
    rw [hφ0] at hcomp
    refine hcomp.congr fun m ↦ ?_
    simp [φ, thm3_2EqFun_def]
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set r₁ : ℝ := (max a 0 + rB) / 2 with hr₁_def
    have hmax : max a 0 < rB := max_lt ha hrB_pos
    have hr₁_gt_a : a < r₁ := by linarith [hr₁_def, le_max_left a 0]
    have hr₁_pos : 0 < r₁ := by linarith [hr₁_def, le_max_right a 0]
    have hr₁_lt_rB : r₁ < rB := by linarith [hr₁_def]
    have hneg : ((5 * K + 1) * r₁ - (K + 1)) / ((K + 1) * (1 - r₁)) < 0 := by
      have hnum : (5 * K + 1) * r₁ - (K + 1) < 0 := by
        linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < 5 * K + 1)).mp hr₁_lt_rB]
      exact div_neg_of_neg_of_pos hnum (mul_pos (by linarith) (by linarith))
    filter_upwards [(hlim_eq r₁ ⟨hr₁_pos, hr₁_lt_rB.trans hrB_lt1⟩).eventually
      (Iio_mem_nhds hneg), eventually_ge_atTop 1] with m hm_neg hm1
    have hle : r₁ ≤ thm3_2Radius m 1 1 K := by
      by_contra hgt; push Not at hgt
      linarith [thm3_2EqFun_pos_of_gt hm1 le_rfl le_rfl hK ⟨hgt, hr₁_lt_rB.trans hrB_lt1⟩]
    exact hr₁_gt_a.trans_le hle
  · set r₂ : ℝ := (rB + min b 1) / 2 with hr₂_def
    have hmin : rB < min b 1 := lt_min hb hrB_lt1
    have hr₂_lt_b : r₂ < b := by linarith [hr₂_def, min_le_left b 1]
    have hr₂_gt_rB : rB < r₂ := by linarith [hr₂_def]
    have hr₂_lt1 : r₂ < 1 := by linarith [hr₂_def, min_le_right b 1]
    have hpos_lim : 0 < ((5 * K + 1) * r₂ - (K + 1)) / ((K + 1) * (1 - r₂)) := by
      have hnum : 0 < (5 * K + 1) * r₂ - (K + 1) := by
        linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < 5 * K + 1)).mp hr₂_gt_rB]
      exact div_pos hnum (mul_pos (by linarith) (by linarith))
    filter_upwards [(hlim_eq r₂ ⟨hrB_pos.trans hr₂_gt_rB, hr₂_lt1⟩).eventually
      (Ioi_mem_nhds hpos_lim), eventually_ge_atTop 1] with m hm_pos hm1
    have hlt : thm3_2Radius m 1 1 K < r₂ := by
      by_contra hge; push Not at hge
      linarith [thm3_2EqFun_le_zero_of_le hm1 le_rfl le_rfl hK (hrB_pos.trans hr₂_gt_rB).le hge]
    exact hlt.trans hr₂_lt_b

/-- Unit-order specialization ($m = p = q = 1$, $\omega_1(z) = z$) of Theorem 3.2. -/
theorem remark3_3_unit_case {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsDiskSchur h) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {z : ℂ} (hzr : ‖z‖ ≤ thm3_2Radius 1 1 1 K) :
    ‖h z‖ + ‖deriv h z‖ * ‖z‖ +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 2)‖ * ‖z‖ ^ (n + 2)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have hid : IsHigherOrderSchwarz 1 (id : ℂ → ℂ) := by
    convert isHigherOrderSchwarz_pow 1 using 1; ext w; simp
  simpa [schwarzTailMajorantSum_def] using
    theorem3_2_bohr_inequality le_rfl le_rfl le_rfl hh hg hqc hid hid hid hzr

/-! ### 6. Theorem B (Part 1): harmonic Bohr inequality with radius $(K + 1) / (5 K + 1)$ -/

/-- Harmonic Bohr inequality (Part 1 of Theorem B) in the Schur normalization
$\Vert h \Vert_\infty \le 1$: for a sense-preserving $K$-quasiconformal harmonic mapping
$f = h + \overline{g}$ on $\mathbb{D}$ and $0 \le r \le (K + 1) / (5 K + 1)$,
$\sum_{n=0}^\infty |a_n| r^n + \sum_{n=1}^\infty |b_n| r^n \le 1$. -/
theorem theoremB_part1_bohr_inequality_schur {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsDiskSchur h) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (K + 1) / (5 * K + 1)) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  set a : ℝ := ‖h 0‖
  set k : ℝ := beltramiEccentricity K
  have hr1 : r < 1 := hr.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have ha1 : a ≤ 1 := hh.norm_le_one (mem_ball_self zero_lt_one)
  have hk0 : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ k * ‖deriv h w‖ :=
    ((k_quasiconformal_harmonic_add_conj_iff
      (hh.differentiableOn.analyticOnNhd isOpen_ball)
      (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2
  have hh_split : (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) =
      a + ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1) := by
    rw [(hh.summable_norm_taylorCoeffZero_mul_pow ⟨hr0, hr1⟩).tsum_eq_zero_add,
      taylorCoeffZero_zero, pow_zero, mul_one]
  have hh_tail : (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1)) ≤
      (1 - a ^ 2) * r / (1 - r) := by
    simpa [pow_one] using tsum_norm_taylorCoeffZero_add_le_geom hh le_rfl hr0 hr1
  have hg_tail : (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) ≤
      k * (1 - a ^ 2) * (r / (1 - r)) := lemma2_3_l1_coeff_bound hh hg hk0 hdom hr0 hr1
  have hrad : 2 * (1 + k) * r ≤ 1 - r := by
    have hK1 : 0 < K + 1 := by linarith
    have hr' : (5 * K + 1) * r ≤ K + 1 := by
      linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < 5 * K + 1)).mp hr]
    have h1k : 1 + k = 2 * K / (K + 1) := by
      simp only [k, beltramiEccentricity_def]; field_simp [hK1.ne']; ring
    rw [h1k, show 2 * (2 * K / (K + 1)) * r = (4 * K * r) / (K + 1) by ring, div_le_iff₀ hK1]
    nlinarith
  have h1r : 0 < 1 - r := by linarith
  have hdiv : (1 + a) * (1 + k) * r / (1 - r) ≤ 1 :=
    (div_le_one h1r).mpr (by nlinarith [show 0 ≤ (1 + k) * r by positivity])
  have hid : a + (1 - a ^ 2) * r / (1 - r) + k * (1 - a ^ 2) * (r / (1 - r)) =
      1 + (1 - a) * ((1 + a) * (1 + k) * r / (1 - r) - 1) := by field_simp [h1r.ne']; ring
  nlinarith

/-- Full homogeneous harmonic Bohr inequality (Part 1 of Theorem B): for a sense-preserving
$K$-quasiconformal harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$ with $h$ bounded in
$\mathbb{D}$ and $0 \le r \le (K + 1) / (5 K + 1)$,
$\sum_{n=0}^\infty |a_n| r^n + \sum_{n=1}^\infty |b_n| r^n \le \Vert h \Vert_\infty$. -/
theorem theoremB_part1_bohr_inequality {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (K + 1) / (5 * K + 1)) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) ≤
        BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h
  have horig := (k_quasiconformal_harmonic_add_conj_iff
    (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc
  have hMpos : 0 < M := by
    refine lt_of_le_of_ne (BoundedHolomorphicAlg.supNorm_nonneg _ _) fun hMeq ↦ ?_
    have hzero : EqOn h (fun _ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) := fun w hw ↦
      norm_le_zero_iff.mp (hMeq ▸ BoundedHolomorphicAlg.norm_apply_le_supNorm hh hw)
    have hev : h =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, ball_mem_nhds 0 zero_lt_one, hzero⟩
    have hsp := horig.2.1 0 (mem_ball_self zero_lt_one)
    rw [hev.deriv_eq, deriv_const, norm_zero] at hsp
    exact not_lt_of_ge (norm_nonneg (deriv g 0)) hsp
  let h₁ : ℂ → ℂ := fun w ↦ ((M⁻¹ : ℝ) : ℂ) * h w
  let g₁ : ℂ → ℂ := fun w ↦ ((M⁻¹ : ℝ) : ℂ) * g w
  have hh₁_diff : DifferentiableOn ℂ h₁ (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul hh.differentiableOn
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := (differentiableOn_const _).mul hg
  have hMi_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
  have hh₁_schur : IsDiskSchur h₁ := by
    refine isDiskSchur_iff.mpr ⟨hh₁_diff, fun w hw ↦ ?_⟩
    simp only [h₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMi_nn]
    calc M⁻¹ * ‖h w‖ ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left (BoundedHolomorphicAlg.norm_apply_le_supNorm hh hw) hMi_nn
      _ = 1 := inv_mul_cancel₀ hMpos.ne'
  have hqc₁ : IsKQuasiconformalHarmonicOn K (fun w ↦ h₁ w + conj (g₁ w)) (ball (0 : ℂ) 1) := by
    have hdh : ∀ w, ‖deriv h₁ w‖ = M⁻¹ * ‖deriv h w‖ := fun w ↦ by
      dsimp only [h₁]
      rw [deriv_const_mul_field, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMi_nn]
    have hdg : ∀ w, ‖deriv g₁ w‖ = M⁻¹ * ‖deriv g w‖ := fun w ↦ by
      dsimp only [g₁]
      rw [deriv_const_mul_field, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMi_nn]
    refine (k_quasiconformal_harmonic_add_conj_iff
      (hh₁_diff.analyticOnNhd isOpen_ball) (hg₁_diff.analyticOnNhd isOpen_ball)).mpr
      ⟨horig.1, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [hdh, hdg]; exact mul_lt_mul_of_pos_left (horig.2.1 w hw) (inv_pos.mpr hMpos)
    · rw [hdh, hdg, ← mul_assoc, mul_comm (beltramiEccentricity K) M⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left (horig.2.2 w hw) hMi_nn
  have hschur := theoremB_part1_bohr_inequality_schur hh₁_schur hg₁_diff hqc₁ hr0 hr
  have hch : ∀ n : ℕ, ‖taylorCoeffZero h₁ n‖ * r ^ n = M⁻¹ * (‖taylorCoeffZero h n‖ * r ^ n) :=
    fun n ↦ by
      simp only [h₁, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hMi_nn, mul_assoc]
  have hcg : ∀ n : ℕ, ‖taylorCoeffZero g₁ (n + 1)‖ * r ^ (n + 1) =
      M⁻¹ * (‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) := fun n ↦ by
    simp only [g₁, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hMi_nn, mul_assoc]
  simp_rw [hch, hcg, tsum_mul_left] at hschur
  calc
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1))
        = M * (M⁻¹ * (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
            M⁻¹ * (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1))) := by
          field_simp [hMpos.ne']
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hschur hMpos.le
    _ = M := mul_one M

/-- Sharpness of the harmonic Bohr radius $(K + 1) / (5 K + 1)$ in Theorem B (Part 1). -/
theorem theoremB_part1_radius_sharp {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo ((K + 1) / (5 * K + 1)) 1) :
    ∃ (h g : ℂ → ℂ),
      IsDiskSchur h ∧ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) := by
  set k : ℝ := beltramiEccentricity K
  have hk0 : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hrpos : 0 < r := (by positivity : (0 : ℝ) < (K + 1) / (5 * K + 1)).trans hr.1
  have h32k : 1 < (3 + 2 * k) * r := by
    have hK1 : 0 < K + 1 := by linarith
    have hr' : K + 1 < (5 * K + 1) * r := by
      linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < 5 * K + 1)).mp hr.1]
    have heq : 3 + 2 * k = (5 * K + 1) / (K + 1) := by
      simp only [k, beltramiEccentricity_def]; field_simp [hK1.ne']; ring
    rw [heq, div_mul_eq_mul_div, one_lt_div hK1]; exact hr'
  set b : ℝ := (1 - (1 + k) * r) / ((2 + k) * r)
  have hden_pos : 0 < (2 + k) * r := by positivity
  have hb_lt1 : b < 1 := by rw [div_lt_one hden_pos]; linarith
  set a : ℝ := (max 0 b + 1) / 2 with ha_def
  have hmax_lt : max 0 b < 1 := max_lt (by norm_num) hb_lt1
  have ha0 : 0 < a := by linarith [ha_def, le_max_left 0 b]
  have ha1 : a < 1 := by linarith [ha_def]
  have hab : b < a := by linarith [ha_def, le_max_right 0 b]
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
  let h : ℂ → ℂ := diskMoebiusAdd a
  let g : ℂ → ℂ := fun w ↦ (k : ℂ) * (diskMoebiusAdd a w - (a : ℂ))
  have hh_schur : IsDiskSchur h := isDiskSchur_diskMoebiusAdd ⟨by linarith, ha1.le⟩
  refine ⟨h, g, hh_schur, supNorm_diskMoebiusAdd_eq_one ha,
    (differentiableOn_const _).mul (hh_schur.differentiableOn.sub (differentiableOn_const _)),
    by simp [g], extremal_harmonic_isKQuasiconformal ha hK, ?_⟩
  have hh_sum : (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) = a + (1 - a ^ 2) * r / (1 - a * r) := by
    simpa [bohrMajorantSum_def, h] using
      bohrMajorantSum_diskMoebiusAdd ⟨ha0.le, ha1⟩ ⟨hrpos.le, hr.2⟩
  have hg_sum : (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) =
      k * (1 - a ^ 2) * r / (1 - a * r) := tsum_extremal_g_tail1 ha hK ⟨hrpos.le, hr.2⟩
  rw [hh_sum, hg_sum]
  have h1ar : 0 < 1 - a * r := by nlinarith [hr.2]
  have hgt : 1 < (1 + a) * (1 + k) * r / (1 - a * r) := by
    rw [one_lt_div h1ar]; linarith [(div_lt_iff₀ hden_pos).mp hab]
  have hid : a + (1 - a ^ 2) * r / (1 - a * r) + k * (1 - a ^ 2) * r / (1 - a * r) =
      1 + (1 - a) * ((1 + a) * (1 + k) * r / (1 - a * r) - 1) := by field_simp [h1ar.ne']; ring
  rw [hid]; nlinarith

/-! ### 7. Table 2: exact value and decimal enclosures for $R_{m,q}$ -/

private lemma thm3_2UpperRadius_mem_Ioo_of_signs {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hneg : thm3_2UpperEqFun m q a < 0) (hpos : 0 < thm3_2UpperEqFun m q b) :
    thm3_2UpperRadius m q ∈ Ioo a b := by
  have hR0 : 0 ≤ thm3_2UpperRadius m q := (thm3_2UpperRadius_mem_Ioo hm hq).1.le
  refine ⟨?_, ?_⟩
  · by_contra hge; push Not at hge
    have hmono := (strictMonoOn_thm3_2UpperEqFun hm hq).monotoneOn hR0 ha0 hge
    rw [thm3_2UpperRadius_root_eq hm hq] at hmono; linarith
  · by_contra hge; push Not at hge
    have hmono := (strictMonoOn_thm3_2UpperEqFun hm hq).monotoneOn hb0 hR0 hge
    rw [thm3_2UpperRadius_root_eq hm hq] at hmono; linarith

/-- Exact closed form $R_{1,1} = \sqrt{2} - 1$. -/
theorem table2_m1_q1 : thm3_2UpperRadius 1 1 = Real.sqrt 2 - 1 := by
  refine thm3_2UpperRadius_eq_of_mem_Ioo le_rfl le_rfl ⟨?_, ?_⟩ ?_
  · rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  · rw [thm3_2UpperEqFun_def, mul_one, pow_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Decimal enclosure for $R_{3,3} \approx 0.745432$. -/
theorem table2_m3_q3 : thm3_2UpperRadius 3 3 ∈ Ioo (0.745432 : ℝ) 0.745433 := by
  refine thm3_2UpperRadius_mem_Ioo_of_signs (by omega) (by omega) (by norm_num) (by norm_num) ?_ ?_
  · rw [thm3_2UpperEqFun_def]; norm_num
  · rw [thm3_2UpperEqFun_def]; norm_num

/-- Decimal enclosure for $R_{3,2} \approx 0.673348$. -/
theorem table2_m3_q2 : thm3_2UpperRadius 3 2 ∈ Ioo (0.673348 : ℝ) 0.673349 := by
  refine thm3_2UpperRadius_mem_Ioo_of_signs (by omega) (by omega) (by norm_num) (by norm_num) ?_ ?_
  · rw [thm3_2UpperEqFun_def]; norm_num
  · rw [thm3_2UpperEqFun_def]; norm_num

/-- Decimal enclosure for $R_{5,30} \approx 0.948565$. -/
theorem table2_m5_q30 : thm3_2UpperRadius 5 30 ∈ Ioo (0.948565 : ℝ) 0.948566 := by
  refine thm3_2UpperRadius_mem_Ioo_of_signs (by omega) (by omega) (by norm_num) (by norm_num) ?_ ?_
  · rw [thm3_2UpperEqFun_def]; norm_num
  · rw [thm3_2UpperEqFun_def]; norm_num

/-- Decimal enclosure for $R_{10,30} \approx 0.958906$. -/
theorem table2_m10_q30 : thm3_2UpperRadius 10 30 ∈ Ioo (0.958906 : ℝ) 0.958907 := by
  refine thm3_2UpperRadius_mem_Ioo_of_signs (by omega) (by omega) (by norm_num) (by norm_num) ?_ ?_
  · rw [thm3_2UpperEqFun_def]; norm_num
  · rw [thm3_2UpperEqFun_def]; norm_num

/-! ### 8. Non-vacuity witness for Theorem 3.2 -/

/-- Simultaneous non-vacuity witness for all hypotheses of Theorem 3.2 on a genuine
non-degenerate $K$-quasiconformal harmonic mapping and nonzero evaluation point. -/
theorem theorem3_2_nonvacuity {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ (h g ωm ωp ωq : ℂ → ℂ) (z : ℂ),
      IsDiskSchur h ∧ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      h 0 ≠ 0 ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz m ωm ∧ IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz q ωq ∧
      0 < ‖z‖ ∧ ‖z‖ ≤ thm3_2Radius m p q K ∧
      ‖h (ωm z)‖ + ‖deriv h (ωm z)‖ * ‖ωq z‖ +
        schwarzTailMajorantSum h ωp 2 z + schwarzTailMajorantSum g ωp 1 z ≤ 1 := by
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let h : ℂ → ℂ := diskMoebiusAdd (1 / 2)
  let g : ℂ → ℂ :=
    fun w ↦ (beltramiEccentricity K : ℂ) * (diskMoebiusAdd (1 / 2) w - ((1 / 2 : ℝ) : ℂ))
  set r₀ : ℝ := thm3_2Radius m p q K
  have hr₀_pos : 0 < r₀ := (thm3_2Radius_mem_Ioo hm hp hq hK).1
  let z : ℂ := ((r₀ / 2 : ℝ) : ℂ)
  have hh_schur : IsDiskSchur h := isDiskSchur_diskMoebiusAdd (by norm_num)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul (hh_schur.differentiableOn.sub (differentiableOn_const _))
  have hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) :=
    extremal_harmonic_isKQuasiconformal ha hK
  have hz_norm : ‖z‖ = r₀ / 2 := by
    simp only [z, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r₀ / 2)]
  have hzr : ‖z‖ ≤ r₀ := by linarith
  refine ⟨h, g, fun w ↦ w ^ m, fun w ↦ w ^ p, fun w ↦ w ^ q, z, hh_schur,
    supNorm_diskMoebiusAdd_eq_one ha, by simp [h], hg_diff,
    by simp [g], hqc, isHigherOrderSchwarz_pow m,
    isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow q, by linarith, hzr,
    theorem3_2_bohr_inequality hm hp hq hh_schur hg_diff hqc
      (isHigherOrderSchwarz_pow m) (isHigherOrderSchwarz_pow p) (isHigherOrderSchwarz_pow q) hzr⟩

end Papers.arxiv_2510_00684
