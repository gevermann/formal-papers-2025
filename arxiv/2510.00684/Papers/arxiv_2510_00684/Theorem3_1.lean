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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Theorem 3.1, Remarks 3.1–3.2, Table 1, and Theorem C of `arXiv:2510.00684`

This module formalizes Theorem 3.1 (`\label{T6}`, `Biswas.tex:154-205`), Remark 3.1
(`Biswas.tex:206-214`), Remark 3.2 (`Biswas.tex:215-226`), Table 1 (`Biswas.tex:228-239`),
and Theorem C (`Biswas.tex:119-124`) of Raju Biswas and Rajib Mandal,
*A unified framework for Bohr-type inequalities using multiple Schwarz functions*
(`arXiv:2510.00684v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_00684.thm3_1EqFun`, `thm3_1Radius`, `thm3_1Bound`: the determining
  equation $G_{p,m,k}(r) = 0$ (`\label{p3}`, `Biswas.tex:186`), its unique root
  $r_{p,m,k} \in (0, 1)$, and the Bohr radius bound $\min\{r_{p,m,k}, 3^{-1/m}\}$.
* `Papers.arxiv_2510_00684.theorem3_1_bohr_inequality_schur`,
  `Papers.arxiv_2510_00684.theorem3_1_bohr_inequality`,
  `Papers.arxiv_2510_00684.theorem3_1_radius_sharp`: Theorem 3.1 (Schur-normalized, full
  bounded-analytic, and sharpness statements).
* `Papers.arxiv_2510_00684.remark3_1_radius_le_inv_rpow_three`,
  `Papers.arxiv_2510_00684.remark3_1_radius_lt_of_gt_or_gt`,
  `Papers.arxiv_2510_00684.remark3_1_boundary_eq_of_eq_and_K_eq_one`: Remark 3.1 (including
  the exact boundary equality $r_{p,p,0} = 3^{-1/p}$ at $m = p, K = 1$).
* `Papers.arxiv_2510_00684.remark3_2_sharp_theoremC`,
  `Papers.arxiv_2510_00684.remark3_2_sharp_theoremC_sharp`,
  `Papers.arxiv_2510_00684.remark3_2_tendsto_classical_bohr_radius`: Remark 3.2.
* `Papers.arxiv_2510_00684.theoremC_lowerEqFun`, `theoremC_lowerRadius`,
  `theoremC_lowerRadius_le_sharpRadius`, `theoremC_bohr_inequality`,
  `theoremC_upper_eq_iff`, `theoremC_upper_sharp`: Theorem C.
* `Papers.arxiv_2510_00684.table1_m1`, `Papers.arxiv_2510_00684.table1_strictMono`:
  Table 1 values and strict monotonicity of $3^{-1/m}$.
* `Papers.arxiv_2510_00684.theorem3_1_nonvacuity`: simultaneous non-degenerate witness of
  all Theorem 3.1 hypotheses.
-/

public section

namespace Papers.arxiv_2510_00684

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

/-! ### 1. Auxiliary real-analytic helpers -/

private lemma beltramiEccentricity_nonneg {K : ℝ} (hK : 1 ≤ K) :
    0 ≤ beltramiEccentricity K := by
  rw [beltramiEccentricity_def]
  exact div_nonneg (by linarith) (by linarith)

private lemma beltramiEccentricity_pos {K : ℝ} (hK : 1 < K) :
    0 < beltramiEccentricity K := by
  rw [beltramiEccentricity_def]
  exact div_pos (by linarith) (by linarith)

private lemma strictMonoOn_div_one_sub :
    StrictMonoOn (fun u : ℝ ↦ u / (1 - u)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  rw [div_lt_div_iff₀ hx1 hy1]
  nlinarith

private lemma strictMonoOn_logTerm :
    StrictMonoOn (fun u : ℝ ↦ u / (1 - u) + Real.log (1 - u)) (Ico 0 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u / (1 - u) + Real.log (1 - u)) (Ico 0 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        (fun x hx ↦ ne_of_gt (sub_pos.mpr hx.2))
    · exact (continuousOn_const.sub continuousOn_id).log
        (fun x hx ↦ ne_of_gt (sub_pos.mpr hx.2))
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hd1 : HasDerivAt (fun u : ℝ ↦ u / (1 - u)) (1 / (1 - x) ^ 2) x := by
    have h : HasDerivAt (fun u : ℝ ↦ u / (1 - u)) ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
      (hasDerivAt_id' x).div hsub (ne_of_gt hx1)
    have hval : (1 * (1 - x) - x * (-1)) / (1 - x) ^ 2 = 1 / (1 - x) ^ 2 := by ring
    rwa [hval] at h
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-(1 - x)⁻¹) x := by
    have h := hsub.log (ne_of_gt hx1)
    have hval : (-1 : ℝ) / (1 - x) = -(1 - x)⁻¹ := by ring
    rwa [hval] at h
  have hd : HasDerivAt (fun u : ℝ ↦ u / (1 - u) + Real.log (1 - u))
      (1 / (1 - x) ^ 2 + -(1 - x)⁻¹) x := hd1.add hd2
  rw [hd.deriv]
  have hrew : 1 / (1 - x) ^ 2 + -(1 - x)⁻¹ = x / (1 - x) ^ 2 := by
    field_simp
    ring
  rw [hrew]
  exact div_pos hx.1 (sq_pos_of_pos hx1)

private lemma logTerm_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ u / (1 - u) + Real.log (1 - u) := by
  rcases hu0.eq_or_lt with rfl | hpos
  · simp
  · have h := strictMonoOn_logTerm ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hpos
    simpa using h.le

private lemma logTerm_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < u / (1 - u) + Real.log (1 - u) := by
  have h := strictMonoOn_logTerm ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0
  simpa using h

private lemma inv_rpow_three_mem_Ioo {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹) ∈ Ioo (0 : ℝ) 1 := by
  have hm0 : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) hm0⟩

private lemma inv_rpow_three_pow_eq {m : ℕ} (hm : 1 ≤ m) :
    ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)) ^ m = 1 / 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_cancel₀ hm0, Real.rpow_one, one_div]

/-! ### 2. The determining equation $G_{p,m,k}(r) = 0$ and unique root $r_{p,m,k}$ -/

/-- The determining function $G_{p,m,k}(r)$ from Theorem 3.1 (`\label{p3}`, `Biswas.tex:186`):
$$G_{p,m,k}(r) = \frac{2r^p}{1 - r^p} + 2k\left(\frac{r^m}{1 - r^m} + \log(1 - r^m)\right) - 1,$$
where $k = (K - 1)/(K + 1) = \mathrm{beltramiEccentricity}(K)$. -/
noncomputable def thm3_1EqFun (p m : ℕ) (K r : ℝ) : ℝ :=
  2 * r ^ p / (1 - r ^ p) +
    2 * beltramiEccentricity K * (r ^ m / (1 - r ^ m) + Real.log (1 - r ^ m)) - 1

/-- Untagged unfolding lemma for `thm3_1EqFun`. -/
theorem thm3_1EqFun_def (p m : ℕ) (K r : ℝ) :
    thm3_1EqFun p m K r =
      2 * r ^ p / (1 - r ^ p) +
        2 * beltramiEccentricity K * (r ^ m / (1 - r ^ m) + Real.log (1 - r ^ m)) - 1 := by
  rfl

private lemma continuousOn_thm3_1EqFun {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (K : ℝ) :
    ContinuousOn (thm3_1EqFun p m K) (Ico 0 1) := by
  have heq : thm3_1EqFun p m K = fun r : ℝ ↦
      2 * r ^ p / (1 - r ^ p) +
        2 * beltramiEccentricity K * (r ^ m / (1 - r ^ m) + Real.log (1 - r ^ m)) - 1 :=
    funext (thm3_1EqFun_def p m K)
  rw [heq]
  have hp' : ∀ x ∈ Ico (0 : ℝ) 1, 1 - x ^ p ≠ 0 := fun x hx ↦
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 (by omega)))
  have hm' : ∀ x ∈ Ico (0 : ℝ) 1, 1 - x ^ m ≠ 0 := fun x hx ↦
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 (by omega)))
  refine (((continuousOn_const.mul (continuousOn_pow p)).div
    (continuousOn_const.sub (continuousOn_pow p)) hp').add
    (continuousOn_const.mul (((continuousOn_pow m).div
      (continuousOn_const.sub (continuousOn_pow m)) hm').add
      ((continuousOn_const.sub (continuousOn_pow m)).log hm')))).sub continuousOn_const

private lemma strictMonoOn_thm3_1EqFun {p m : ℕ} {K : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    StrictMonoOn (thm3_1EqFun p m K) (Ico 0 1) := by
  intro x hx y hy hxy
  rw [thm3_1EqFun_def, thm3_1EqFun_def]
  have hxp : x ^ p < y ^ p := pow_lt_pow_left₀ hxy hx.1 (by omega)
  have hxm : x ^ m ≤ y ^ m := pow_le_pow_left₀ hx.1 hxy.le m
  have hxp1 : x ^ p ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hx.1 p, pow_lt_one₀ hx.1 hx.2 (by omega)⟩
  have hyp1 : y ^ p ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hy.1 p, pow_lt_one₀ hy.1 hy.2 (by omega)⟩
  have hxm1 : x ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hx.1 m, pow_lt_one₀ hx.1 hx.2 (by omega)⟩
  have hym1 : y ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hy.1 m, pow_lt_one₀ hy.1 hy.2 (by omega)⟩
  have h1 : x ^ p / (1 - x ^ p) < y ^ p / (1 - y ^ p) :=
    strictMonoOn_div_one_sub hxp1 hyp1 hxp
  have h2 : x ^ m / (1 - x ^ m) + Real.log (1 - x ^ m) ≤
      y ^ m / (1 - y ^ m) + Real.log (1 - y ^ m) :=
    strictMonoOn_logTerm.monotoneOn hxm1 hym1 hxm
  have hk : 0 ≤ beltramiEccentricity K := beltramiEccentricity_nonneg hK
  have h3 : 2 * beltramiEccentricity K * (x ^ m / (1 - x ^ m) + Real.log (1 - x ^ m)) ≤
      2 * beltramiEccentricity K * (y ^ m / (1 - y ^ m) + Real.log (1 - y ^ m)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 2 * x ^ p / (1 - x ^ p) < 2 * y ^ p / (1 - y ^ p) := by
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  linarith

/-- Existence and uniqueness of the positive root $r_{p,m,k} \in (0, 1)$ of
$G_{p,m,k}(r) = 0$ for all $p \ge 1$, $m \ge 1$, and $K \ge 1$. -/
theorem existsUnique_thm3_1Radius {p m : ℕ} {K : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    ∃! r ∈ Ioo (0 : ℝ) 1, thm3_1EqFun p m K r = 0 := by
  let r₁ : ℝ := (2 : ℝ)⁻¹ ^ ((p : ℝ)⁻¹)
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hr₁0 : 0 < r₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp0
  have hr₁p : r₁ ^ p = 1 / 2 := by
    dsimp [r₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, one_div]
  have h0 : thm3_1EqFun p m K 0 = -1 := by
    rw [thm3_1EqFun_def, zero_pow (by omega), zero_pow (by omega)]
    norm_num
  have hr₁_pos : 0 < thm3_1EqFun p m K r₁ := by
    rw [thm3_1EqFun_def, hr₁p]
    have hlog := logTerm_nonneg (pow_nonneg hr₁0.le m) (pow_lt_one₀ hr₁0.le hr₁1 (by omega))
    have hk := beltramiEccentricity_nonneg hK
    have hterm : 0 ≤ 2 * beltramiEccentricity K *
        (r₁ ^ m / (1 - r₁ ^ m) + Real.log (1 - r₁ ^ m)) := by positivity
    linarith [show (2 : ℝ) * (1 / 2) / (1 - 1 / 2) - 1 = 1 by norm_num]
  have hcont : ContinuousOn (thm3_1EqFun p m K) (Icc 0 r₁) :=
    (continuousOn_thm3_1EqFun hp hm K).mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr₁1⟩)
  have hmem : (0 : ℝ) ∈ Icc (thm3_1EqFun p m K 0) (thm3_1EqFun p m K r₁) := by
    rw [h0]
    exact ⟨by norm_num, hr₁_pos.le⟩
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc hr₁0.le hcont hmem
  have hr_pos : 0 < r := by
    rcases hrIcc.1.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hrIoo : r ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos, hrIcc.2.trans_lt hr₁1⟩
  refine ⟨r, ⟨hrIoo, hr0⟩, fun r' ⟨hr'Ioo, hr'0⟩ ↦ ?_⟩
  exact (strictMonoOn_thm3_1EqFun hp hm hK).injOn
    ⟨hr'Ioo.1.le, hr'Ioo.2⟩ ⟨hrIoo.1.le, hrIoo.2⟩ (hr'0.trans hr0.symm)

/-- The unique root $r_{p,m,k} \in (0, 1)$ of $G_{p,m,k}(r) = 0$ (`Biswas.tex:157-158`). -/
noncomputable def thm3_1Radius (p m : ℕ) (K : ℝ) : ℝ :=
  Classical.epsilon (fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ thm3_1EqFun p m K r = 0)

/-- Untagged unfolding lemma for `thm3_1Radius`. -/
theorem thm3_1Radius_def (p m : ℕ) (K : ℝ) :
    thm3_1Radius p m K =
      Classical.epsilon (fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ thm3_1EqFun p m K r = 0) := by
  rfl

/-- The Bohr radius bound $\min\{r_{p,m,k}, 3^{-1/m}\}$ in Theorem 3.1 (`Biswas.tex:155`). -/
noncomputable def thm3_1Bound (p m : ℕ) (K : ℝ) : ℝ :=
  min (thm3_1Radius p m K) ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹))

/-- Untagged unfolding lemma for `thm3_1Bound`. -/
theorem thm3_1Bound_def (p m : ℕ) (K : ℝ) :
    thm3_1Bound p m K = min (thm3_1Radius p m K) ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)) := by
  rfl

/-- `thm3_1Radius p m K` lies in `(0, 1)` for `1 ≤ p`, `1 ≤ m`, `1 ≤ K`. -/
theorem thm3_1Radius_mem_Ioo {p m : ℕ} {K : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    thm3_1Radius p m K ∈ Ioo (0 : ℝ) 1 := by
  rw [thm3_1Radius_def]
  exact (Classical.epsilon_spec (existsUnique_thm3_1Radius hp hm hK).exists).1

/-- `thm3_1Radius p m K` satisfies $G_{p,m,k}(r_{p,m,k}) = 0$. -/
theorem thm3_1Radius_root_eq {p m : ℕ} {K : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    thm3_1EqFun p m K (thm3_1Radius p m K) = 0 := by
  rw [thm3_1Radius_def]
  exact (Classical.epsilon_spec (existsUnique_thm3_1Radius hp hm hK).exists).2

/-- Uniqueness characterization of `thm3_1Radius p m K`. -/
theorem thm3_1Radius_unique {p m : ℕ} {K r : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hr : r ∈ Ioo (0 : ℝ) 1) (heq : thm3_1EqFun p m K r = 0) :
    r = thm3_1Radius p m K :=
  (existsUnique_thm3_1Radius hp hm hK).unique ⟨hr, heq⟩
    ⟨thm3_1Radius_mem_Ioo hp hm hK, thm3_1Radius_root_eq hp hm hK⟩

/-- For $r \in [0, 1)$ with $r \le r_{p,m,k}$, $G_{p,m,k}(r) \le 0$. -/
theorem thm3_1EqFun_le_zero_of_le {p m : ℕ} {K r : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hr0 : 0 ≤ r) (hr : r ≤ thm3_1Radius p m K) :
    thm3_1EqFun p m K r ≤ 0 := by
  have hmem := thm3_1Radius_mem_Ioo hp hm hK
  have hle := (strictMonoOn_thm3_1EqFun hp hm hK).monotoneOn
    ⟨hr0, hr.trans_lt hmem.2⟩ ⟨hmem.1.le, hmem.2⟩ hr
  rwa [thm3_1Radius_root_eq hp hm hK] at hle

/-- For $r \in (r_{p,m,k}, 1)$, $G_{p,m,k}(r) > 0$. -/
theorem thm3_1EqFun_pos_of_gt {p m : ℕ} {K r : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hr : r ∈ Ioo (thm3_1Radius p m K) 1) :
    0 < thm3_1EqFun p m K r := by
  have hmem := thm3_1Radius_mem_Ioo hp hm hK
  have hlt := strictMonoOn_thm3_1EqFun hp hm hK
    ⟨hmem.1.le, hmem.2⟩ ⟨hmem.1.le.trans hr.1.le, hr.2⟩ hr.1
  rwa [thm3_1Radius_root_eq hp hm hK] at hlt

/-! ### 3. Theorem 3.1: multi-Schwarz Bohr inequality and sharpness -/

/-- **Theorem 3.1 (Schur-normalized form)** (`\label{T6}`, `Biswas.tex:154-188`):
for a sense-preserving $K$-quasiconformal harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$
with $h \in \mathcal{B}$, $g'(0) = 0$, $\omega_p \in \mathcal{B}_p$, $\omega_m \in \mathcal{B}_m$,
and $|z| \le \min\{r_{p,m,k}, 3^{-1/m}\}$,
$\sum_{n=0}^\infty |a_n| |\omega_p(z)|^n + \sum_{n=2}^\infty |b_n| |\omega_m(z)|^n \le 1$. -/
theorem theorem3_1_bohr_inequality_schur {p m : ℕ} {K : ℝ} {h g ωp ωm : ℂ → ℂ} {z : ℂ}
    (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hh : IsDiskSchur h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : deriv g 0 = 0)
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hωp : IsHigherOrderSchwarz p ωp)
    (hωm : IsHigherOrderSchwarz m ωm)
    (hz : ‖z‖ ≤ thm3_1Bound p m K) :
    schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωm 2 z ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  have hk : 0 ≤ beltramiEccentricity K := beltramiEccentricity_nonneg hK
  have hrad := thm3_1Radius_mem_Ioo hp hm hK
  rw [thm3_1Bound_def, le_min_iff] at hz
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.1.trans_lt hrad.2)
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hrm : ‖z‖ ^ m ≤ 1 / 3 := by
    calc ‖z‖ ^ m ≤ ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ hr0 hz.2 m
      _ = 1 / 3 := inv_rpow_three_pow_eq hm
  have hrp1 : ‖z‖ ^ p < 1 := pow_lt_one₀ hr0 (hz.1.trans_lt hrad.2) (by omega)
  have hrm1 : ‖z‖ ^ m < 1 := pow_lt_one₀ hr0 (hz.1.trans_lt hrad.2) (by omega)
  have hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ beltramiEccentricity K * ‖w * deriv h w‖ := by
    intro w hw
    have h1 := norm_deriv_le_mul_norm_of_isKQuasiconformalHarmonicOn_add_conj
      (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball) hqc hg0 hw
    simpa [norm_mul, mul_assoc] using h1
  have hg_tail : schwarzTailMajorantSum g ωm 2 z ≤
      beltramiEccentricity K * (1 - ‖h 0‖ ^ 2) *
        (‖z‖ ^ m / (1 - ‖z‖ ^ m) + Real.log (1 - ‖z‖ ^ m)) :=
    (hωm.schwarzTailMajorantSum_le_pow hm hg 2 hz1).trans
      (lemma2_4_integrated_tail_bound hh hg hk hdom (pow_nonneg hr0 m) hrm)
  have hh_tail : schwarzTailMajorantSum h ωp 1 z ≤
      (1 - ‖h 0‖ ^ 2) * ‖z‖ ^ p / (1 - ‖z‖ ^ p) := by
    have h1 := hωp.schwarzTailMajorantSum_le_pow hp hh.differentiableOn 1 hz1
    have h2 := lemma2_5_refined_bohr_tail_one hh (pow_nonneg hr0 p) hrp1
    have hnn : 0 ≤ (1 / (1 + ‖h 0‖) + ‖z‖ ^ p / (1 - ‖z‖ ^ p)) *
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * (‖z‖ ^ p) ^ (2 * (n + 1))) := by
      refine mul_nonneg (add_nonneg (by positivity)
        (div_nonneg (pow_nonneg hr0 p) (sub_pos.mpr hrp1).le)) (tsum_nonneg fun _ ↦ by positivity)
    linarith
  have hh_split : schwarzMajorantSum h ωp z = ‖h 0‖ + schwarzTailMajorantSum h ωp 1 z :=
    schwarzMajorantSum_eq_norm_zero_add_tail hh.differentiableOn (hωp.norm_lt_one hp hz1)
  have ha0 : 0 ≤ ‖h 0‖ := norm_nonneg _
  have ha1 : ‖h 0‖ ≤ 1 := hh.norm_le_one (mem_ball_self zero_lt_one)
  set a : ℝ := ‖h 0‖
  set A : ℝ := ‖z‖ ^ p / (1 - ‖z‖ ^ p)
  set B : ℝ := beltramiEccentricity K * (‖z‖ ^ m / (1 - ‖z‖ ^ m) + Real.log (1 - ‖z‖ ^ m))
  have hA0 : 0 ≤ A := div_nonneg (pow_nonneg hr0 p) (sub_pos.mpr hrp1).le
  have hB0 : 0 ≤ B := mul_nonneg hk (logTerm_nonneg (pow_nonneg hr0 m) hrm1)
  have hG : 2 * A + 2 * B - 1 ≤ 0 := by
    have hle := thm3_1EqFun_le_zero_of_le hp hm hK hr0 hz.1
    rw [thm3_1EqFun_def] at hle
    dsimp [A, B]
    linarith [show 2 * ‖z‖ ^ p / (1 - ‖z‖ ^ p) = 2 * (‖z‖ ^ p / (1 - ‖z‖ ^ p)) by ring]
  have hcomb : a + (1 - a ^ 2) * A + (1 - a ^ 2) * B ≤ 1 := by
    have hid : a + (1 - a ^ 2) * A + (1 - a ^ 2) * B =
        1 + (1 - a) * ((1 + a) * (A + B) - 1) := by ring
    rw [hid]
    have hfac : (1 + a) * (A + B) - 1 ≤ 0 := by nlinarith
    nlinarith
  have hh_tail' : schwarzTailMajorantSum h ωp 1 z ≤ (1 - a ^ 2) * A := by
    simpa [a, A, mul_div_assoc] using hh_tail
  have hg_tail' : schwarzTailMajorantSum g ωm 2 z ≤ (1 - a ^ 2) * B := by
    calc schwarzTailMajorantSum g ωm 2 z
        ≤ beltramiEccentricity K * (1 - a ^ 2) *
            (‖z‖ ^ m / (1 - ‖z‖ ^ m) + Real.log (1 - ‖z‖ ^ m)) := hg_tail
      _ = (1 - a ^ 2) * B := by dsimp [B]; ring
  linarith

private lemma supNorm_pos_of_isKQuasiconformalHarmonicOn {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1)) :
    0 < BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  have hnn := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) h
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso
    have hsp := (sense_preserving_add_conj_iff
      (fun w hw ↦ (hh.differentiableOn w hw).differentiableAt (isOpen_ball.mem_nhds hw))
      (fun w hw ↦ (hg w hw).differentiableAt (isOpen_ball.mem_nhds hw))).mp hqc.isSensePreservingOn
    have hdh0 : 0 < ‖deriv h 0‖ :=
      lt_of_le_of_lt (norm_nonneg _) (hsp 0 (mem_ball_self zero_lt_one))
    have hconst : EqOn h 0 (ball (0 : ℂ) 1) := fun w hw ↦ by
      have hle := BoundedHolomorphicAlg.norm_apply_le_supNorm hh hw
      rw [← hzero] at hle
      exact norm_le_zero_iff.mp hle
    have hderiv0 : deriv h 0 = 0 := by
      have hev : h =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds
          (mem_ball_self zero_lt_one), hconst⟩
      rw [hev.deriv_eq]
      exact deriv_const 0 (0 : ℂ)
    rw [hderiv0, norm_zero] at hdh0
    exact lt_irrefl 0 hdh0
  · exact hpos

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun w ↦ c * f w) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field]
  ring

/-- **Theorem 3.1 (full homogeneous form)** (`\label{T6}`, `Biswas.tex:154-159`):
for a sense-preserving $K$-quasiconformal harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$
with $h$ bounded analytic on $\mathbb{D}$, $g'(0) = 0$, $\omega_p \in \mathcal{B}_p$,
$\omega_m \in \mathcal{B}_m$, and $|z| \le \min\{r_{p,m,k}, 3^{-1/m}\}$,
$$\sum_{n=0}^\infty |a_n| |\omega_p(z)|^n + \sum_{n=2}^\infty |b_n| |\omega_m(z)|^n
  \le \Vert h \Vert_\infty.$$ -/
theorem theorem3_1_bohr_inequality {p m : ℕ} {K : ℝ} {h g ωp ωm : ℂ → ℂ} {z : ℂ}
    (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : deriv g 0 = 0)
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hωp : IsHigherOrderSchwarz p ωp)
    (hωm : IsHigherOrderSchwarz m ωm)
    (hz : ‖z‖ ≤ thm3_1Bound p m K) :
    schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωm 2 z ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h
  have hM : 0 < M := supNorm_pos_of_isKQuasiconformalHarmonicOn hh hg hqc
  let c : ℂ := (M⁻¹ : ℝ)
  let h₁ : ℂ → ℂ := fun w ↦ c * h w
  let g₁ : ℂ → ℂ := fun w ↦ c * g w
  have hh₁_diff : DifferentiableOn ℂ h₁ (ball (0 : ℂ) 1) :=
    hh.differentiableOn.const_mul c
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := hg.const_mul c
  have hh₁ : IsDiskSchur h₁ := by
    rw [isDiskSchur_iff]
    refine ⟨hh₁_diff, fun w hw ↦ ?_⟩
    change ‖c * h w‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
    calc M⁻¹ * ‖h w‖ ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left (BoundedHolomorphicAlg.norm_apply_le_supNorm hh hw)
            (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hg₁0 : deriv g₁ 0 = 0 := by
    change deriv (fun w ↦ c * g w) 0 = 0
    rw [deriv_const_mul_field, hg0, mul_zero]
  have hqc₁ : IsKQuasiconformalHarmonicOn K (fun w ↦ h₁ w + conj (g₁ w)) (ball (0 : ℂ) 1) := by
    rw [k_quasiconformal_harmonic_add_conj_iff
      (hh₁_diff.analyticOnNhd isOpen_ball) (hg₁_diff.analyticOnNhd isOpen_ball)]
    have horig := (k_quasiconformal_harmonic_add_conj_iff
      (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc
    have hc_pos : 0 < ‖c‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      exact inv_pos.mpr hM
    refine ⟨horig.1, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · change ‖deriv (fun u ↦ c * g u) w‖ < ‖deriv (fun u ↦ c * h u) w‖
      rw [deriv_const_mul_field, deriv_const_mul_field, norm_mul, norm_mul]
      exact mul_lt_mul_of_pos_left (horig.2.1 w hw) hc_pos
    · change ‖deriv (fun u ↦ c * g u) w‖ ≤
        beltramiEccentricity K * ‖deriv (fun u ↦ c * h u) w‖
      rw [deriv_const_mul_field, deriv_const_mul_field, norm_mul, norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (horig.2.2 w hw) hc_pos.le
  have hbound := theorem3_1_bohr_inequality_schur hp hm hh₁ hg₁_diff hg₁0 hqc₁ hωp hωm hz
  have hsum1 : schwarzMajorantSum h₁ ωp z = M⁻¹ * schwarzMajorantSum h ωp z := by
    rw [schwarzMajorantSum_def, schwarzMajorantSum_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [taylorCoeffZero_const_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_assoc]
  have hsum2 : schwarzTailMajorantSum g₁ ωm 2 z = M⁻¹ * schwarzTailMajorantSum g ωm 2 z := by
    rw [schwarzTailMajorantSum_def, schwarzTailMajorantSum_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [taylorCoeffZero_const_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_assoc]
  rw [hsum1, hsum2, ← mul_add] at hbound
  calc schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωm 2 z
      = M * (M⁻¹ * (schwarzMajorantSum h ωp z + schwarzTailMajorantSum g ωm 2 z)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hbound hM.le
    _ = M := mul_one M

/-! #### Sharpness of Theorem 3.1 -/

private noncomputable def extremalCoAnalytic (K a : ℝ) (z : ℂ) : ℂ :=
  ((beltramiEccentricity K * (1 - a ^ 2) / a ^ 2 : ℝ) : ℂ) *
    (Complex.log (1 + (a : ℂ) * z) - (a : ℂ) * z / (1 + (a : ℂ) * z))

private lemma one_add_mul_re_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (1 + (a : ℂ) * z).re := by
  have hzr : |z.re| ≤ ‖z‖ := abs_re_le_norm z
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : (1 + (a : ℂ) * z).re = 1 + a * z.re := by simp
  rw [hre]
  have h1 : -1 < z.re := (abs_lt.mp (hzr.trans_lt hz1)).1
  nlinarith [ha.1, ha.2]

private lemma one_add_mul_ne_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 + (a : ℂ) * z ≠ 0 := by
  intro h
  have hpos := one_add_mul_re_pos ha hz
  rw [h] at hpos
  simp at hpos

private lemma hasDerivAt_extremalCoAnalytic {K a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (extremalCoAnalytic K a)
      ((beltramiEccentricity K : ℂ) * z * deriv (diskMoebiusAdd a) z) z := by
  have hne : 1 + (a : ℂ) * z ≠ 0 := one_add_mul_ne_zero ha hz
  have hslit : 1 + (a : ℂ) * z ∈ Complex.slitPlane := Or.inl (one_add_mul_re_pos ha hz)
  have hd_mul : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (a : ℂ) z := by
    have h := (hasDerivAt_id' z).const_mul (a : ℂ)
    rwa [mul_one] at h
  have hd_aff : HasDerivAt (fun w : ℂ ↦ 1 + (a : ℂ) * w) (a : ℂ) z := by
    have h := (hasDerivAt_const z (1 : ℂ)).add hd_mul
    rwa [zero_add] at h
  have hd_log : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + (a : ℂ) * w))
      ((a : ℂ) / (1 + (a : ℂ) * z)) z :=
    hd_aff.clog hslit
  have hd_rat : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w / (1 + (a : ℂ) * w))
      ((a : ℂ) / (1 + (a : ℂ) * z) ^ 2) z := by
    have h := hd_mul.div hd_aff hne
    have hval : ((a : ℂ) * (1 + (a : ℂ) * z) - (a : ℂ) * z * (a : ℂ)) /
        (1 + (a : ℂ) * z) ^ 2 = (a : ℂ) / (1 + (a : ℂ) * z) ^ 2 := by
      ring
    rwa [hval] at h
  have hd_diff : HasDerivAt (extremalCoAnalytic K a)
      (((beltramiEccentricity K * (1 - a ^ 2) / a ^ 2 : ℝ) : ℂ) *
        ((a : ℂ) / (1 + (a : ℂ) * z) - (a : ℂ) / (1 + (a : ℂ) * z) ^ 2)) z :=
    (hd_log.sub hd_rat).const_mul ((beltramiEccentricity K * (1 - a ^ 2) / a ^ 2 : ℝ) : ℂ)
  rw [deriv_diskMoebiusAdd hne]
  have hval : ((beltramiEccentricity K * (1 - a ^ 2) / a ^ 2 : ℝ) : ℂ) *
      ((a : ℂ) / (1 + (a : ℂ) * z) - (a : ℂ) / (1 + (a : ℂ) * z) ^ 2) =
      (beltramiEccentricity K : ℂ) * z * (((1 - a ^ 2 : ℝ) : ℂ) / (1 + (a : ℂ) * z) ^ 2) := by
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.1.ne'
    push_cast
    field_simp
    ring
  rwa [hval] at hd_diff

private lemma supNorm_diskMoebiusAdd_eq_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (diskMoebiusAdd a) = 1 := by
  have hschur : IsDiskSchur (diskMoebiusAdd a) :=
    isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩
  have hbh := isDiskSchur_iff_isBoundedHolomorphicOn_and_supNorm_le_one.mp hschur
  refine le_antisymm hbh.2 ?_
  by_contra hlt
  push Not at hlt
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (diskMoebiusAdd a)
  have hM0 : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg _ _
  let t : ℝ := max (1 / 2) ((1 + M) / 2)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
  have htM : (1 + M) / 2 ≤ t := le_max_right _ _
  have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact ht1
  have hnorm_le : ‖diskMoebiusAdd a (t : ℂ)‖ ≤ M :=
    BoundedHolomorphicAlg.norm_apply_le_supNorm hbh.1 ht_mem
  have hval : ‖diskMoebiusAdd a (t : ℂ)‖ = (a + t) / (1 + a * t) := by
    rw [diskMoebiusAdd_apply]
    have h1 : ((a : ℂ) + (t : ℂ)) / (1 + (a : ℂ) * (t : ℂ)) =
      (((a + t) / (1 + a * t) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith [ha.1]) (by nlinarith [ha.1]))]
  rw [hval] at hnorm_le
  have hden : 0 < 1 + a * t := by nlinarith [ha.1]
  have hMt : M * t < 1 := by nlinarith [hM0, ht0, ht1, hlt]
  have hgt : M < (a + t) / (1 + a * t) := by
    rw [lt_div_iff₀ hden]
    nlinarith [ha.1, htM, hlt, hMt]
  linarith

private lemma norm_taylorCoeffZero_extremalCoAnalytic {K a : ℝ}
    (hK : 1 ≤ K) (ha : a ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ‖taylorCoeffZero (extremalCoAnalytic K a) (n + 2)‖ =
      beltramiEccentricity K * (((n + 1 : ℝ) / (n + 2 : ℝ)) * ((1 - a ^ 2) * a ^ n)) := by
  let g₀ := extremalCoAnalytic K a
  let h₀ := diskMoebiusAdd a
  have hh₀ : DifferentiableOn ℂ h₀ (ball (0 : ℂ) 1) :=
    (isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩).differentiableOn
  have hev : deriv g₀ =ᶠ[𝓝 (0 : ℂ)] (fun w ↦ (beltramiEccentricity K : ℂ) * (w * deriv h₀ w)) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1,
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), fun w hw ↦ ?_⟩
    rw [(hasDerivAt_extremalCoAnalytic ha hw).deriv, mul_assoc]
  have htc_eq : taylorCoeffZero (deriv g₀) (n + 1) =
      taylorCoeffZero (fun w ↦ (beltramiEccentricity K : ℂ) * (w * deriv h₀ w)) (n + 1) := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  have h1 : ((n + 2 : ℕ) : ℂ) * taylorCoeffZero g₀ (n + 2) =
      (beltramiEccentricity K : ℂ) * ((n + 1 : ℕ) : ℂ) * taylorCoeffZero h₀ (n + 1) := by
    rw [← taylorCoeffZero_deriv g₀ (n + 1), htc_eq, taylorCoeffZero_const_mul,
      taylorCoeffZero_id_mul_succ (hh₀.deriv isOpen_ball) n, taylorCoeffZero_deriv h₀ n, mul_assoc]
  have hnorm := congrArg norm h1
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (beltramiEccentricity_nonneg hK)] at hnorm
  have hcoeff := norm_taylorCoeffZero_diskMoebiusAdd_succ (a := a)
    ⟨by linarith [ha.1], ha.2⟩ (n := n + 1) (Nat.succ_pos n)
  rw [abs_of_pos ha.1, Nat.add_sub_cancel] at hcoeff
  rw [hcoeff] at hnorm
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ‖taylorCoeffZero g₀ (n + 2)‖ =
      beltramiEccentricity K * ((n + 1 : ℕ) : ℝ) * ((1 - a ^ 2) * a ^ n) /
        ((n + 2 : ℕ) : ℝ) := by
    rw [eq_div_iff hn2, mul_comm]
    exact hnorm
  rw [h2]
  push_cast
  ring

private lemma hasSum_weighted_tail {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ)) * x ^ (n + 2))
      (x / (1 - x) + Real.log (1 - x)) := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hgeom : HasSum (fun n : ℕ ↦ x ^ (n + 2)) (x ^ 2 / (1 - x)) := by
    have h := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (x ^ 2)
    convert h using 1
    · ext n; ring
    · ring
  have hlog0 : HasSum (fun n : ℕ ↦ x ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hlog : HasSum (fun n : ℕ ↦ x ^ (n + 2) / (n + 2 : ℝ)) (-Real.log (1 - x) - x) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ x ^ (n + 1) / (n + 1 : ℝ)) 1).mpr hlog0
    convert h using 1
    · ext n; push_cast; ring
    · simp
  have hsub := hgeom.sub hlog
  convert hsub using 1
  · ext n
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
    field_simp
    ring

/-- **Sharpness of Theorem 3.1** (`\label{T6}`, `Biswas.tex:159, 189-203`):
for every $p \ge 1$, $m \ge 1$, $K \ge 1$, and $r \in (r_{p,m,k}, 1)$, there exists a
sense-preserving $K$-quasiconformal harmonic mapping $f_0 = h_0 + \overline{g_0}$ on $\mathbb{D}$
with $h_0 \in \mathcal{B}$, $\Vert h_0 \Vert_\infty = 1$, $g_0(0) = g_0'(0) = 0$, and
$\omega_p(z) = z^p \in \mathcal{B}_p$, $\omega_m(z) = z^m \in \mathcal{B}_m$ such that
$\sum_{n=0}^\infty |A_n| |\omega_p(r)|^n + \sum_{n=2}^\infty |B_n| |\omega_m(r)|^n > 1$. -/
theorem theorem3_1_radius_sharp {p m : ℕ} {K r : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hr : r ∈ Ioo (thm3_1Radius p m K) 1) :
    ∃ (h g ωp ωm : ℂ → ℂ),
      IsDiskSchur h ∧ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz m ωm ∧
      1 < schwarzMajorantSum h ωp (r : ℂ) + schwarzTailMajorantSum g ωm 2 (r : ℂ) := by
  have hrad := thm3_1Radius_mem_Ioo hp hm hK
  have hr0 : 0 < r := hrad.1.trans hr.1
  have hrp1 : r ^ p < 1 := pow_lt_one₀ hr0.le hr.2 (by omega)
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr.2 (by omega)
  have hpos : 0 < thm3_1EqFun p m K r := thm3_1EqFun_pos_of_gt hp hm hK hr
  let k : ℝ := beltramiEccentricity K
  let H3 : ℝ → ℝ := fun a ↦
    (1 + a) * r ^ p / (1 - a * r ^ p) +
      (1 + a) * k / a ^ 2 * (a * r ^ m / (1 - a * r ^ m) + Real.log (1 - a * r ^ m)) - 1
  have hlim : Tendsto H3 (𝓝[<] (1 : ℝ)) (𝓝 (thm3_1EqFun p m K r)) := by
    have h1p : 1 - (1 : ℝ) * r ^ p ≠ 0 := by linarith
    have h1m : 1 - (1 : ℝ) * r ^ m ≠ 0 := by linarith
    have hc1 : ContinuousAt (fun a : ℝ ↦ (1 + a) * r ^ p / (1 - a * r ^ p)) 1 :=
      ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) h1p
    have hc2 : ContinuousAt (fun a : ℝ ↦ (1 + a) * k / a ^ 2) 1 :=
      ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
        (continuous_pow 2).continuousAt (by norm_num)
    have hc3 : ContinuousAt (fun a : ℝ ↦ a * r ^ m / (1 - a * r ^ m) +
      Real.log (1 - a * r ^ m)) 1 :=
      ((continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) h1m).add
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).log h1m)
    have hc : ContinuousAt H3 1 := ((hc1.add (hc2.mul hc3)).sub continuousAt_const)
    have hval : H3 1 = thm3_1EqFun p m K r := by
      dsimp [H3, k]
      rw [thm3_1EqFun_def]
      simp only [one_mul, one_pow, div_one]
      ring
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev_pos : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < H3 a :=
    hlim.eventually (Ioi_mem_nhds hpos)
  have hev_Ioo : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr
      (Filter.mem_of_superset (Ioi_mem_nhds zero_lt_one) fun _ ha hlt ↦ ⟨ha, hlt⟩)
  obtain ⟨a, haH3, ha⟩ := (hev_pos.and hev_Ioo).exists
  have hg₀_diff : DifferentiableOn ℂ (extremalCoAnalytic K a) (ball (0 : ℂ) 1) :=
    fun w hw ↦ (hasDerivAt_extremalCoAnalytic ha hw).differentiableAt.differentiableWithinAt
  refine ⟨diskMoebiusAdd a, extremalCoAnalytic K a, fun z ↦ z ^ p, fun z ↦ z ^ m,
    isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩,
    supNorm_diskMoebiusAdd_eq_one ha, hg₀_diff, ?_, ?_, ?_,
    isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow m, ?_⟩
  · simp [extremalCoAnalytic]
  · rw [(hasDerivAt_extremalCoAnalytic ha (mem_ball_self zero_lt_one)).deriv]
    simp
  · have hh₀_an : AnalyticOnNhd ℂ (diskMoebiusAdd a) (ball (0 : ℂ) 1) :=
      (isDiskSchur_diskMoebiusAdd ⟨by linarith [ha.1], ha.2.le⟩).differentiableOn.analyticOnNhd
        isOpen_ball
    have hg₀_an : AnalyticOnNhd ℂ (extremalCoAnalytic K a) (ball (0 : ℂ) 1) :=
      hg₀_diff.analyticOnNhd isOpen_ball
    refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hh₀_an hg₀_an hK ?_ ?_
    · intro w hw
      rw [deriv_diskMoebiusAdd (one_add_mul_ne_zero ha hw)]
      refine div_ne_zero (Complex.ofReal_ne_zero.mpr (by nlinarith [ha.1, ha.2]))
        (pow_ne_zero 2 (one_add_mul_ne_zero ha hw))
    · intro w hw
      rw [(hasDerivAt_extremalCoAnalytic ha hw).deriv, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (beltramiEccentricity_nonneg hK)]
      have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
      calc beltramiEccentricity K * ‖w‖ * ‖deriv (diskMoebiusAdd a) w‖
          ≤ beltramiEccentricity K * 1 * ‖deriv (diskMoebiusAdd a) w‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw1 (beltramiEccentricity_nonneg hK)) (norm_nonneg _)
        _ = beltramiEccentricity K * ‖deriv (diskMoebiusAdd a) w‖ := by rw [mul_one]
  · have hnorm_rp : ‖(r : ℂ) ^ p‖ = r ^ p := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hnorm_rm : ‖(r : ℂ) ^ m‖ = r ^ m := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hsum_h : schwarzMajorantSum (diskMoebiusAdd a) (fun z ↦ z ^ p) (r : ℂ) =
        a + (1 - a ^ 2) * r ^ p / (1 - a * r ^ p) := by
      rw [schwarzMajorantSum_eq_bohrMajorantSum, hnorm_rp]
      exact bohrMajorantSum_diskMoebiusAdd ⟨ha.1.le, ha.2⟩ ⟨pow_nonneg hr0.le p, hrp1⟩
    have hsum_g : schwarzTailMajorantSum (extremalCoAnalytic K a) (fun z ↦ z ^ m) 2 (r : ℂ) =
        k * (1 - a ^ 2) / a ^ 2 *
          (a * r ^ m / (1 - a * r ^ m) + Real.log (1 - a * r ^ m)) := by
      rw [schwarzTailMajorantSum_def]
      have hterm : ∀ n : ℕ,
          ‖taylorCoeffZero (extremalCoAnalytic K a) (n + 2)‖ * ‖(r : ℂ) ^ m‖ ^ (n + 2) =
            (k * (1 - a ^ 2) / a ^ 2) *
              (((n + 1 : ℝ) / (n + 2 : ℝ)) * (a * r ^ m) ^ (n + 2)) := by
        intro n
        rw [norm_taylorCoeffZero_extremalCoAnalytic hK ha n, hnorm_rm]
        have ha0 : a ≠ 0 := ha.1.ne'
        dsimp [k]
        rw [mul_pow]
        field_simp
        ring
      simp_rw [hterm, tsum_mul_left]
      have harm0 : 0 ≤ a * r ^ m := mul_nonneg ha.1.le (pow_nonneg hr0.le m)
      have harm1 : a * r ^ m < 1 := by nlinarith [ha.1, ha.2, pow_nonneg hr0.le m]
      rw [(hasSum_weighted_tail harm0 harm1).tsum_eq]
    rw [hsum_h, hsum_g]
    have hid : a + (1 - a ^ 2) * r ^ p / (1 - a * r ^ p) +
        k * (1 - a ^ 2) / a ^ 2 * (a * r ^ m / (1 - a * r ^ m) + Real.log (1 - a * r ^ m)) =
        1 + (1 - a) * H3 a := by
      dsimp [H3]
      ring
    rw [hid]
    nlinarith [ha.2]

/-- Corollary of `theorem3_1_radius_sharp`: whenever $r_{p,m,k} \le 3^{-1/m}$, the bound
`thm3_1Bound p m K = r_{p,m,k}` in Theorem 3.1 cannot be improved (`Biswas.tex:159`). -/
theorem theorem3_1_bound_sharp {p m : ℕ} {K r : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hle : thm3_1Radius p m K ≤ (3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹))
    (hr : r ∈ Ioo (thm3_1Bound p m K) 1) :
    ∃ (h g ωp ωm : ℂ → ℂ),
      IsDiskSchur h ∧ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz m ωm ∧
      1 < schwarzMajorantSum h ωp (r : ℂ) + schwarzTailMajorantSum g ωm 2 (r : ℂ) := by
  have heq : thm3_1Bound p m K = thm3_1Radius p m K := by
    rw [thm3_1Bound_def, min_eq_left hle]
  rw [heq] at hr
  exact theorem3_1_radius_sharp hp hm hK hr

/-! ### 4. Remark 3.1: comparison of $r_{p,m,k}$ with $3^{-1/m}$ -/

private lemma thm3_1EqFun_at_inv_rpow_three {p m : ℕ} {K : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    thm3_1EqFun p m K ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)) =
      (3 * ((3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ))) - 1) /
          (1 - (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ))) +
        2 * beltramiEccentricity K * (1 / 2 + Real.log (2 / 3)) := by
  rw [thm3_1EqFun_def, inv_rpow_three_pow_eq hm]
  have hp_pow : ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)) ^ p = (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), inv_mul_eq_div]
  rw [hp_pow]
  set u : ℝ := (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ))
  have hdiv_pos : 0 < (p : ℝ) / (m : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hu_lt : u < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hdiv_pos
  have h1u : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu_lt)
  have h1 : (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [h1, h2]
  field_simp [h1u]
  ring

/-- **Remark 3.1 (weak inequality)** (`Biswas.tex:206-214`): for $1 \le p \le m$ and $K \ge 1$,
$r_{p,m,k} \le 3^{-1/m}$. -/
theorem remark3_1_radius_le_inv_rpow_three {p m : ℕ} {K : ℝ}
    (hp : 1 ≤ p) (hpm : p ≤ m) (hK : 1 ≤ K) :
    thm3_1Radius p m K ≤ (3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹) := by
  have hm : 1 ≤ m := hp.trans hpm
  have hr₀_mem := inv_rpow_three_mem_Ioo hm
  have hrad_mem := thm3_1Radius_mem_Ioo hp hm hK
  have hge : 0 ≤ thm3_1EqFun p m K ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)) := by
    rw [thm3_1EqFun_at_inv_rpow_three hp hm]
    have hdiv_le : (p : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hpm)
    have hdiv_pos : 0 < (p : ℝ) / (m : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hpow_ge : (3 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) := by
      calc (3 : ℝ)⁻¹ = (3 : ℝ)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv_le
    have hpow_lt : (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hdiv_pos
    have h1 : 0 ≤ (3 * (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) - 1) /
        (1 - (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ))) :=
      div_nonneg (by linarith) (sub_pos.mpr hpow_lt).le
    have hlog : 0 < 1 / 2 + Real.log (2 / 3) := by
      have h := logTerm_pos (u := 1 / 3) (by norm_num) (by norm_num)
      norm_num at h
      linarith
    have h2 : 0 ≤ 2 * beltramiEccentricity K * (1 / 2 + Real.log (2 / 3)) :=
      mul_nonneg (mul_nonneg (by norm_num) (beltramiEccentricity_nonneg hK)) hlog.le
    linarith
  by_contra hlt
  push Not at hlt
  have hneg := strictMonoOn_thm3_1EqFun hp hm hK
    ⟨hr₀_mem.1.le, hr₀_mem.2⟩ ⟨hrad_mem.1.le, hrad_mem.2⟩ hlt
  rw [thm3_1Radius_root_eq hp hm hK] at hneg
  linarith

/-- **Remark 3.1 (strict inequality)** (`Biswas.tex:212-213`): for $1 \le p \le m$ and $K \ge 1$,
if either $p < m$ or $K > 1$, then strictly $r_{p,m,k} < 3^{-1/m}$. -/
theorem remark3_1_radius_lt_of_gt_or_gt {p m : ℕ} {K : ℝ}
    (hp : 1 ≤ p) (hpm : p ≤ m) (hK : 1 ≤ K) (hstrict : p < m ∨ 1 < K) :
    thm3_1Radius p m K < (3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹) := by
  have hm : 1 ≤ m := hp.trans hpm
  have hr₀_mem := inv_rpow_three_mem_Ioo hm
  have hrad_mem := thm3_1Radius_mem_Ioo hp hm hK
  have hpos : 0 < thm3_1EqFun p m K ((3 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)) := by
    rw [thm3_1EqFun_at_inv_rpow_three hp hm]
    have hdiv_le : (p : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hpm)
    have hdiv_pos : 0 < (p : ℝ) / (m : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hpow_ge : (3 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) := by
      calc (3 : ℝ)⁻¹ = (3 : ℝ)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv_le
    have hpow_lt : (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hdiv_pos
    have hlog : 0 < 1 / 2 + Real.log (2 / 3) := by
      have h := logTerm_pos (u := 1 / 3) (by norm_num) (by norm_num)
      norm_num at h
      linarith
    rcases hstrict with hlt_pm | hlt_K
    · have hdiv_lt : (p : ℝ) / (m : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hlt_pm)
      have hpow_gt : (3 : ℝ)⁻¹ < (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) := by
        calc (3 : ℝ)⁻¹ = (3 : ℝ)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ < (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) :=
            Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hdiv_lt
      have h1 : 0 < (3 * (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) - 1) /
          (1 - (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ))) :=
        div_pos (by linarith) (sub_pos.mpr hpow_lt)
      have h2 : 0 ≤ 2 * beltramiEccentricity K * (1 / 2 + Real.log (2 / 3)) :=
        mul_nonneg (mul_nonneg (by norm_num) (beltramiEccentricity_nonneg hK)) hlog.le
      linarith
    · have h1 : 0 ≤ (3 * (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ)) - 1) /
          (1 - (3 : ℝ)⁻¹ ^ ((p : ℝ) / (m : ℝ))) :=
        div_nonneg (by linarith) (sub_pos.mpr hpow_lt).le
      have h2 : 0 < 2 * beltramiEccentricity K * (1 / 2 + Real.log (2 / 3)) :=
        mul_pos (mul_pos (by norm_num) (beltramiEccentricity_pos hlt_K)) hlog
      linarith
  by_contra hge
  push Not at hge
  have hle := (strictMonoOn_thm3_1EqFun hp hm hK).monotoneOn
    ⟨hr₀_mem.1.le, hr₀_mem.2⟩ ⟨hrad_mem.1.le, hrad_mem.2⟩ hge
  rw [thm3_1Radius_root_eq hp hm hK] at hle
  linarith

/-- **Remark 3.1 boundary equality** (`Biswas.tex:212-213`): when $m = p \ge 1$ and $K = 1$
(so $k = 0$), $G_{p,p,0}(3^{-1/p}) = 0$ and $r_{p,p,0} = 3^{-1/p}$, witnessing that the strict
inequality $r_{p,m,k} < 3^{-1/m}$ in Remark 3.1 fails at the boundary $m = p, K = 1$. -/
theorem remark3_1_boundary_eq_of_eq_and_K_eq_one {p : ℕ} (hp : 1 ≤ p) :
    thm3_1EqFun p p 1 ((3 : ℝ)⁻¹ ^ ((p : ℝ)⁻¹)) = 0 ∧
      thm3_1Radius p p 1 = (3 : ℝ)⁻¹ ^ ((p : ℝ)⁻¹) := by
  have heq : thm3_1EqFun p p 1 ((3 : ℝ)⁻¹ ^ ((p : ℝ)⁻¹)) = 0 := by
    rw [thm3_1EqFun_at_inv_rpow_three hp hp, beltramiEccentricity_one,
      div_self (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    norm_num
  exact ⟨heq, (thm3_1Radius_unique hp hp le_rfl (inv_rpow_three_mem_Ioo hp) heq).symm⟩

/-! ### 5. Table 1: values and strict monotonicity of $3^{-1/m}$ -/

/-- **Table 1 at $m = 1$** (`Biswas.tex:228-239`): $3^{-1/1} = 1/3$. -/
theorem table1_m1 : (3 : ℝ)⁻¹ ^ ((1 : ℝ)⁻¹) = 1 / 3 := by
  norm_num

/-- **Table 1 monotonicity** (`Biswas.tex:227-239`): $m \mapsto 3^{-1/(m+1)}$ is strictly
increasing on $\mathbb{N}$. -/
theorem table1_strictMono :
    StrictMono (fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ (((m + 1 : ℕ) : ℝ)⁻¹)) := by
  intro a b hab
  have h1 : (((b + 1 : ℕ) : ℝ)⁻¹) < (((a + 1 : ℕ) : ℝ)⁻¹) :=
    inv_strictAnti₀ (Nat.cast_pos.mpr (Nat.succ_pos a)) (Nat.cast_lt.mpr (Nat.succ_lt_succ hab))
  exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h1

/-! ### 6. Remark 3.2: sharp Theorem C and classical Bohr radius limit -/

/-- **Remark 3.2(i) radius strict bound**: for $K > 1$, $r_{1,1,k} < 1/3$. -/
theorem remark3_2_radius_lt_one_third_of_one_lt_K {K : ℝ} (hK : 1 < K) :
    thm3_1Radius 1 1 K < 1 / 3 := by
  have h := remark3_1_radius_lt_of_gt_or_gt (p := 1) (m := 1) le_rfl le_rfl hK.le (Or.inr hK)
  simpa [table1_m1] using h

/-- **Remark 3.2(i) boundary at $K = 1$**: $r_{1,1,0} = 1/3$. -/
theorem remark3_2_radius_eq_one_third_of_K_eq_one :
    thm3_1Radius 1 1 1 = 1 / 3 := by
  simpa [table1_m1] using (remark3_1_boundary_eq_of_eq_and_K_eq_one (p := 1) le_rfl).2

/-- **Remark 3.2(i) (sharp version of Theorem C)** (`Biswas.tex:218-223`):
setting $p = m = 1$ and $\omega_1(z) = z$ in Theorem 3.1 yields
$\sum_{n=0}^\infty |a_n| r^n + \sum_{n=2}^\infty |b_n| r^n \le \Vert h \Vert_\infty$
for all $0 \le r \le r_{1,1,k}$. -/
theorem remark3_2_sharp_theoremC {K r : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : deriv g 0 = 0)
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hr0 : 0 ≤ r) (hr : r ≤ thm3_1Radius 1 1 K) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * r ^ (n + 2)) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  have hK : 1 ≤ K := hqc.one_le
  have hle : thm3_1Radius 1 1 K ≤ (3 : ℝ)⁻¹ ^ ((1 : ℝ)⁻¹) := by
    simpa using remark3_1_radius_le_inv_rpow_three (p := 1) (m := 1) le_rfl le_rfl hK
  have hbd : ‖(r : ℂ)‖ ≤ thm3_1Bound 1 1 K := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0, thm3_1Bound_def, Nat.cast_one, min_eq_left hle]
    exact hr
  have hmain := theorem3_1_bohr_inequality (p := 1) (m := 1) le_rfl le_rfl hh hg hg0 hqc
    (isHigherOrderSchwarz_pow 1) (isHigherOrderSchwarz_pow 1) hbd
  simpa [schwarzMajorantSum_def, schwarzTailMajorantSum_def, Real.norm_of_nonneg hr0] using hmain

/-- **Remark 3.2(i) sharpness** (`Biswas.tex:223`): $r_{1,1,k}$ is sharp in the sense that
for every $r \in (r_{1,1,k}, 1)$ there exists a $K$-quasiconformal harmonic mapping
$f_0 = h_0 + \overline{g_0}$ with $\Vert h_0 \Vert_\infty = 1$ and $g_0(0) = g_0'(0) = 0$
violating the inequality. -/
theorem remark3_2_sharp_theoremC_sharp {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo (thm3_1Radius 1 1 K) 1) :
    ∃ h g : ℂ → ℂ,
      IsDiskSchur h ∧ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * r ^ (n + 2)) := by
  have hr0 : 0 ≤ r := (thm3_1Radius_mem_Ioo le_rfl le_rfl hK).1.le.trans hr.1.le
  obtain ⟨h, g, ωp, ωm, hh, hsup, hg, hg0, hdg0, hqc, hωp, hωm, hgt⟩ :=
    theorem3_1_radius_sharp (p := 1) (m := 1) le_rfl le_rfl hK hr
  refine ⟨h, g, hh, hsup, hg, hg0, hdg0, hqc, ?_⟩
  have hz1 : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr.2
  have h1 : schwarzMajorantSum h ωp (r : ℂ) ≤ ∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n := by
    rw [schwarzMajorantSum_eq_norm_zero_add_tail hh.differentiableOn (hωp.norm_lt_one le_rfl hz1)]
    have hts := (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh.differentiableOn hr0
      hr.2).tsum_eq_zero_add
    rw [hts, taylorCoeffZero_zero, pow_zero, mul_one]
    have hle := hωp.schwarzTailMajorantSum_le_pow le_rfl hh.differentiableOn 1 hz1
    simp only [Complex.norm_real, Real.norm_of_nonneg hr0, pow_one] at hle
    linarith
  have h2 : schwarzTailMajorantSum g ωm 2 (r : ℂ) ≤
      ∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * r ^ (n + 2) := by
    have hle := hωm.schwarzTailMajorantSum_le_pow le_rfl hg 2 hz1
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0, pow_one] using hle
  linarith

/-- **Remark 3.2(ii)** (`Biswas.tex:224`): for any fixed $K \ge 1$,
$\lim_{m \to \infty} r_{1,m,k} = 1/3$, recovering the classical Bohr radius. -/
theorem remark3_2_tendsto_classical_bohr_radius {K : ℝ} (hK : 1 ≤ K) :
    Tendsto (fun m : ℕ ↦ thm3_1Radius 1 m K) atTop (𝓝 (1 / 3 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r₀ : ℝ := 1 / 3 - min (ε / 2) (1 / 6)
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    linarith [min_le_right (ε / 2) (1 / 6)]
  have hr₀_lt : r₀ < 1 / 3 := by
    dsimp [r₀]
    linarith [lt_min (half_pos hε) (show (0 : ℝ) < 1 / 6 by norm_num)]
  have hr₀_1 : r₀ < 1 := hr₀_lt.trans (by norm_num)
  have hlim_pow : Tendsto (fun m : ℕ ↦ r₀ ^ m) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_pos.le hr₀_1
  have hcont_log : ContinuousAt (fun u : ℝ ↦ u / (1 - u) + Real.log (1 - u)) 0 :=
    (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)).add
      ((continuousAt_const.sub continuousAt_id).log (by norm_num))
  have hlim_G : Tendsto (fun m : ℕ ↦ thm3_1EqFun 1 m K r₀) atTop
      (𝓝 (2 * r₀ / (1 - r₀) - 1)) := by
    have h1 : Tendsto (fun m : ℕ ↦
        2 * beltramiEccentricity K * (r₀ ^ m / (1 - r₀ ^ m) + Real.log (1 - r₀ ^ m)))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) / (1 - 0) + Real.log (1 - 0) = 0 := by simp
      have hc := (hcont_log.tendsto.comp hlim_pow).const_mul (2 * beltramiEccentricity K)
      simpa [h0] using hc
    have h2 := (tendsto_const_nhds (x := 2 * r₀ / (1 - r₀))).add h1
    have h3 := h2.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [thm3_1EqFun_def] using h3
  have hneg : 2 * r₀ / (1 - r₀) - 1 < 0 := by
    rw [sub_lt_zero, div_lt_one (by linarith)]
    linarith
  have hev : ∀ᶠ m : ℕ in atTop, thm3_1EqFun 1 m K r₀ < 0 :=
    hlim_G.eventually (Iio_mem_nhds hneg)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hrad := thm3_1Radius_mem_Ioo (p := 1) le_rfl hm1 hK
  have hupper : thm3_1Radius 1 m K ≤ 1 / 3 := by
    by_contra hgt
    push Not at hgt
    have hG_third : 0 ≤ thm3_1EqFun 1 m K (1 / 3) := by
      rw [thm3_1EqFun_def, pow_one]
      have hlt3 : (1 / 3 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hlog := logTerm_nonneg (pow_nonneg (by norm_num) m) hlt3
      have hk := beltramiEccentricity_nonneg hK
      have hterm : 0 ≤ 2 * beltramiEccentricity K *
          ((1 / 3 : ℝ) ^ m / (1 - (1 / 3 : ℝ) ^ m) + Real.log (1 - (1 / 3 : ℝ) ^ m)) := by
        positivity
      linarith [show (2 : ℝ) * (1 / 3) / (1 - 1 / 3) - 1 = 0 by norm_num]
    have hlt' := strictMonoOn_thm3_1EqFun le_rfl hm1 hK
      ⟨by norm_num, by norm_num⟩ ⟨hrad.1.le, hrad.2⟩ hgt
    rw [thm3_1Radius_root_eq le_rfl hm1 hK] at hlt'
    linarith
  have hlower : r₀ < thm3_1Radius 1 m K := by
    by_contra hle
    push Not at hle
    have hge := (strictMonoOn_thm3_1EqFun le_rfl hm1 hK).monotoneOn
      ⟨hrad.1.le, hrad.2⟩ ⟨hr₀_pos.le, hr₀_1⟩ hle
    rw [thm3_1Radius_root_eq le_rfl hm1 hK] at hge
    linarith [hN m (le_of_max_le_left hm)]
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  dsimp [r₀] at hlower
  linarith [min_le_left (ε / 2) (1 / 6)]

/-! ### 7. Theorem C (Kayumov–Ponnusamy–Shakirov, 2018) -/

/-- The lower-bound determining function in Theorem C (`Biswas.tex:122`):
$$F_K(r) = \frac{r}{1 - r} + \frac{K - 1}{K + 1} r^2 \sqrt{\frac{1 + r^2}{(1 - r^2)^3}}
  \sqrt{\frac{\pi^2}{6} - 1} - \frac{1}{2}.$$ -/
noncomputable def theoremC_lowerEqFun (K r : ℝ) : ℝ :=
  r / (1 - r) +
    beltramiEccentricity K * r ^ 2 * Real.sqrt ((1 + r ^ 2) / (1 - r ^ 2) ^ 3) *
      Real.sqrt (Real.pi ^ 2 / 6 - 1) - 1 / 2

/-- Untagged unfolding lemma for `theoremC_lowerEqFun`. -/
theorem theoremC_lowerEqFun_def (K r : ℝ) :
    theoremC_lowerEqFun K r =
      r / (1 - r) +
        beltramiEccentricity K * r ^ 2 * Real.sqrt ((1 + r ^ 2) / (1 - r ^ 2) ^ 3) *
          Real.sqrt (Real.pi ^ 2 / 6 - 1) - 1 / 2 := by
  rfl

private lemma strictMonoOn_theoremC_lowerEqFun {K : ℝ} (hK : 1 ≤ K) :
    StrictMonoOn (theoremC_lowerEqFun K) (Ico 0 1) := by
  intro x hx y hy hxy
  rw [theoremC_lowerEqFun_def, theoremC_lowerEqFun_def]
  have h1 : x / (1 - x) < y / (1 - y) := strictMonoOn_div_one_sub hx hy hxy
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.1 hxy.le 2
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hfrac : (1 + x ^ 2) / (1 - x ^ 2) ^ 3 ≤ (1 + y ^ 2) / (1 - y ^ 2) ^ 3 := by
    refine div_le_div₀ (by positivity) (by linarith) (pow_pos hy2 3) ?_
    exact pow_le_pow_left₀ hy2.le (by linarith) 3
  have hsqrt : Real.sqrt ((1 + x ^ 2) / (1 - x ^ 2) ^ 3) ≤
      Real.sqrt ((1 + y ^ 2) / (1 - y ^ 2) ^ 3) := Real.sqrt_le_sqrt hfrac
  have hprod : x ^ 2 * Real.sqrt ((1 + x ^ 2) / (1 - x ^ 2) ^ 3) ≤
      y ^ 2 * Real.sqrt ((1 + y ^ 2) / (1 - y ^ 2) ^ 3) :=
    mul_le_mul hsq hsqrt (Real.sqrt_nonneg _) (sq_nonneg y)
  have hterm : beltramiEccentricity K * x ^ 2 * Real.sqrt ((1 + x ^ 2) / (1 - x ^ 2) ^ 3) *
      Real.sqrt (Real.pi ^ 2 / 6 - 1) ≤
      beltramiEccentricity K * y ^ 2 * Real.sqrt ((1 + y ^ 2) / (1 - y ^ 2) ^ 3) *
        Real.sqrt (Real.pi ^ 2 / 6 - 1) := by
    have hk := beltramiEccentricity_nonneg hK
    have hpi := Real.sqrt_nonneg (Real.pi ^ 2 / 6 - 1)
    have h' := mul_le_mul_of_nonneg_left hprod hk
    have h'' := mul_le_mul_of_nonneg_right h' hpi
    linarith
  linarith

/-- Existence and uniqueness of the lower-bound root $r_K \in (0, 1)$ in Theorem C. -/
theorem existsUnique_theoremC_lowerRadius {K : ℝ} (hK : 1 ≤ K) :
    ∃! r ∈ Ioo (0 : ℝ) 1, theoremC_lowerEqFun K r = 0 := by
  have hcont : ContinuousOn (theoremC_lowerEqFun K) (Icc 0 (1 / 2)) := by
    have heq : theoremC_lowerEqFun K = fun r : ℝ ↦
        r / (1 - r) +
          beltramiEccentricity K * r ^ 2 * Real.sqrt ((1 + r ^ 2) / (1 - r ^ 2) ^ 3) *
            Real.sqrt (Real.pi ^ 2 / 6 - 1) - 1 / 2 :=
      funext (theoremC_lowerEqFun_def K)
    rw [heq]
    have h1 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 1 - x ≠ 0 := fun x hx ↦ by linarith [hx.2]
    have h2 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), (1 - x ^ 2) ^ 3 ≠ 0 := fun x hx ↦
      pow_ne_zero 3 (by nlinarith [hx.1, hx.2])
    refine ((continuousOn_id.div (continuousOn_const.sub continuousOn_id) h1).add
      ((((continuousOn_const.mul (continuousOn_pow 2)).mul
        (((continuousOn_const.add (continuousOn_pow 2)).div
          ((continuousOn_const.sub (continuousOn_pow 2)).pow 3) h2).sqrt)).mul
        continuousOn_const))).sub continuousOn_const
  have h0 : theoremC_lowerEqFun K 0 = -1 / 2 := by
    rw [theoremC_lowerEqFun_def]; norm_num
  have hhalf : 0 < theoremC_lowerEqFun K (1 / 2) := by
    rw [theoremC_lowerEqFun_def]
    have hk := beltramiEccentricity_nonneg hK
    have hnn : 0 ≤ beltramiEccentricity K * (1 / 2 : ℝ) ^ 2 *
        Real.sqrt ((1 + (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) ^ 3) *
        Real.sqrt (Real.pi ^ 2 / 6 - 1) := by positivity
    linarith [show (1 / 2 : ℝ) / (1 - 1 / 2) - 1 / 2 = 1 / 2 by norm_num]
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
    ⟨by linarith, hhalf.le⟩
  have hr_pos : 0 < r := by
    rcases hrIcc.1.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hrIoo : r ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos, hrIcc.2.trans_lt (by norm_num)⟩
  refine ⟨r, ⟨hrIoo, hr0⟩, fun r' ⟨hr'Ioo, hr'0⟩ ↦ ?_⟩
  exact (strictMonoOn_theoremC_lowerEqFun hK).injOn
    ⟨hr'Ioo.1.le, hr'Ioo.2⟩ ⟨hrIoo.1.le, hrIoo.2⟩ (hr'0.trans hr0.symm)

/-- The positive root $r_K \in (0, 1)$ in Theorem C (`Biswas.tex:121-122`). -/
noncomputable def theoremC_lowerRadius (K : ℝ) : ℝ :=
  Classical.epsilon (fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ theoremC_lowerEqFun K r = 0)

/-- Untagged unfolding lemma for `theoremC_lowerRadius`. -/
theorem theoremC_lowerRadius_def (K : ℝ) :
    theoremC_lowerRadius K =
      Classical.epsilon (fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ theoremC_lowerEqFun K r = 0) := by
  rfl

/-- `theoremC_lowerRadius K` lies in `(0, 1)` for `1 ≤ K`. -/
theorem theoremC_lowerRadius_mem_Ioo {K : ℝ} (hK : 1 ≤ K) :
    theoremC_lowerRadius K ∈ Ioo (0 : ℝ) 1 := by
  rw [theoremC_lowerRadius_def]
  exact (Classical.epsilon_spec (existsUnique_theoremC_lowerRadius hK).exists).1

/-- `theoremC_lowerRadius K` satisfies `theoremC_lowerEqFun K (theoremC_lowerRadius K) = 0`. -/
theorem theoremC_lowerRadius_root_eq {K : ℝ} (hK : 1 ≤ K) :
    theoremC_lowerEqFun K (theoremC_lowerRadius K) = 0 := by
  rw [theoremC_lowerRadius_def]
  exact (Classical.epsilon_spec (existsUnique_theoremC_lowerRadius hK).exists).2

/-- Uniqueness characterization of `theoremC_lowerRadius K`. -/
theorem theoremC_lowerRadius_unique {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo (0 : ℝ) 1) (heq : theoremC_lowerEqFun K r = 0) :
    r = theoremC_lowerRadius K :=
  (existsUnique_theoremC_lowerRadius hK).unique ⟨hr, heq⟩
    ⟨theoremC_lowerRadius_mem_Ioo hK, theoremC_lowerRadius_root_eq hK⟩

private lemma hasSum_inv_add_two_sq :
    HasSum (fun n : ℕ ↦ (1 / (n + 2 : ℝ)) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 2).mpr hasSum_zeta_two
  convert h using 1
  · ext n; push_cast; rw [one_div_pow]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num

private lemma hasSum_succ_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * x ^ n) (1 / (1 - x) ^ 2) := by
  have h0 := hasSum_geometric_of_lt_one hx0 hx1
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) * x ^ N)) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hx0 hx1
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n + 1 : ℝ) * x ^ n =
      ((∑ n ∈ Finset.range N, x ^ n) - (N : ℝ) * x ^ N) / (1 - x) := by
    intro N
    have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
    rw [eq_div_iff h1x]
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  simp_rw [hpart]
  have hnum : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, x ^ n) - (N : ℝ) * x ^ N)
      atTop (𝓝 ((1 - x)⁻¹ - 0)) := h0.tendsto_sum_nat.sub hlim
  have hdiv := hnum.div_const (1 - x)
  have hval : ((1 - x)⁻¹ - 0) / (1 - x) = 1 / (1 - x) ^ 2 := by
    have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
    field_simp
    ring
  rwa [hval] at hdiv

private lemma hasSum_succ_sq_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 * x ^ n) ((1 + x) / (1 - x) ^ 3) := by
  have h0 := hasSum_geometric_of_lt_one hx0 hx1
  have h1 := hasSum_succ_mul_pow hx0 hx1
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2 * x ^ N)) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 2 hx0 hx1
    simpa using h
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n + 1 : ℝ) ^ 2 * x ^ n =
      (2 * (∑ n ∈ Finset.range N, (n + 1 : ℝ) * x ^ n) - (∑ n ∈ Finset.range N, x ^ n) -
        (N : ℝ) ^ 2 * x ^ N) / (1 - x) := by
    intro N
    have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
    rw [eq_div_iff h1x]
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  simp_rw [hpart]
  have hnum := ((h1.tendsto_sum_nat.const_mul 2).sub h0.tendsto_sum_nat).sub hlim
  have hdiv := hnum.div_const (1 - x)
  have hval : (2 * (1 / (1 - x) ^ 2) - (1 - x)⁻¹ - 0) / (1 - x) = (1 + x) / (1 - x) ^ 3 := by
    have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
    field_simp
    ring
  rwa [hval] at hdiv

private lemma tsum_mul_le_sqrt_mul_sqrt_nat {a b : ℕ → ℝ} {S T : ℝ}
    (hS : HasSum (fun n ↦ a n ^ 2) S) (hT : HasSum (fun n ↦ b n ^ 2) T)
    (hab : Summable (fun n ↦ a n * b n)) :
    (∑' n : ℕ, a n * b n) ≤ Real.sqrt S * Real.sqrt T := by
  have hS0 : 0 ≤ S := hS.nonneg fun n ↦ sq_nonneg _
  have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * b n)
      atTop (𝓝 (∑' n : ℕ, a n * b n)) := hab.hasSum.tendsto_sum_nat
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
  have hA : ∑ n ∈ Finset.range N, a n ^ 2 ≤ S :=
    sum_le_hasSum (Finset.range N) (fun n _ ↦ sq_nonneg _) hS
  have hB : ∑ n ∈ Finset.range N, b n ^ 2 ≤ T :=
    sum_le_hasSum (Finset.range N) (fun n _ ↦ sq_nonneg _) hT
  have hsq : (∑ n ∈ Finset.range N, a n * b n) ^ 2 ≤ S * T :=
    hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS0)
  rw [← Real.sqrt_mul hS0]
  exact Real.le_sqrt_of_sq_le hsq

private lemma logTerm_le_theoremC_term {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r / (1 - r) + Real.log (1 - r) ≤
      r ^ 2 * Real.sqrt ((1 + r ^ 2) / (1 - r ^ 2) ^ 3) * Real.sqrt (Real.pi ^ 2 / 6 - 1) := by
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * r ^ (n + 2)
  let b : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ)
  have hsum_ab : HasSum (fun n : ℕ ↦ a n * b n) (r / (1 - r) + Real.log (1 - r)) := by
    convert hasSum_weighted_tail hr0 hr1 using 1
    ext n; dsimp [a, b]; ring
  have hsum_a2 : HasSum (fun n : ℕ ↦ a n ^ 2) (r ^ 4 * ((1 + r ^ 2) / (1 - r ^ 2) ^ 3)) := by
    have h := (hasSum_succ_sq_mul_pow (sq_nonneg r) (by nlinarith)).mul_left (r ^ 4)
    convert h using 1
    ext n; dsimp [a]; ring
  have hcs := tsum_mul_le_sqrt_mul_sqrt_nat hsum_a2 hasSum_inv_add_two_sq hsum_ab.summable
  rw [hsum_ab.tsum_eq] at hcs
  have hsqrt : Real.sqrt (r ^ 4 * ((1 + r ^ 2) / (1 - r ^ 2) ^ 3)) =
      r ^ 2 * Real.sqrt ((1 + r ^ 2) / (1 - r ^ 2) ^ 3) := by
    rw [Real.sqrt_mul (by positivity), show r ^ 4 = (r ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg r)]
  rwa [hsqrt] at hcs

/-- **Comparison of Theorem C's lower bound with the sharp radius $r_{1,1,k}$**
(`Biswas.tex:121-124, 218-223`): $r_K \le r_{1,1,k}$ for every $K \ge 1$. -/
theorem theoremC_lowerRadius_le_sharpRadius {K : ℝ} (hK : 1 ≤ K) :
    theoremC_lowerRadius K ≤ thm3_1Radius 1 1 K := by
  have hmem := theoremC_lowerRadius_mem_Ioo hK
  set r : ℝ := theoremC_lowerRadius K
  have hle : thm3_1EqFun 1 1 K r ≤ 0 := by
    rw [thm3_1EqFun_def, pow_one]
    have hcs := logTerm_le_theoremC_term hmem.1.le hmem.2
    have hroot : theoremC_lowerEqFun K r = 0 := theoremC_lowerRadius_root_eq hK
    rw [theoremC_lowerEqFun_def] at hroot
    have hk := beltramiEccentricity_nonneg hK
    have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * beltramiEccentricity K by linarith)
    linarith [show 2 * r / (1 - r) = 2 * (r / (1 - r)) by ring]
  by_contra hgt
  push Not at hgt
  have hpos := thm3_1EqFun_pos_of_gt (p := 1) (m := 1) le_rfl le_rfl hK ⟨hgt, hmem.2⟩
  linarith

/-- **Theorem C (Bohr inequality)** (`\begin{theoC}`, `Biswas.tex:119-122`):
for a sense-preserving $K$-quasiconformal harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$
with $h$ bounded analytic on $\mathbb{D}$ and $g'(0) = 0$,
$\sum_{n=0}^\infty |a_n| r^n + \sum_{n=2}^\infty |b_n| r^n \le \Vert h \Vert_\infty$
for all $0 \le r \le r_K$. -/
theorem theoremC_bohr_inequality {K r : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : deriv g 0 = 0)
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hr0 : 0 ≤ r) (hr : r ≤ theoremC_lowerRadius K) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * r ^ (n + 2)) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h :=
  remark3_2_sharp_theoremC hh hg hg0 hqc hr0
    (hr.trans (theoremC_lowerRadius_le_sharpRadius hqc.one_le))

/-- **Theorem C upper equation equivalence** (`Biswas.tex:123-124`):
for $K \ge 1$ and $R \ne 1$, $G_{1,1,k}(R) = 0$ is algebraically equivalent to
$\frac{4R}{1 - R}\left(\frac{K}{K + 1}\right) + 2\left(\frac{K - 1}{K + 1}\right)\log(1 - R)
= 1$. -/
theorem theoremC_upper_eq_iff {K R : ℝ} (hK : 1 ≤ K) (hR : R ≠ 1) :
    thm3_1EqFun 1 1 K R = 0 ↔
      4 * R / (1 - R) * (K / (K + 1)) +
        2 * ((K - 1) / (K + 1)) * Real.log (1 - R) = 1 := by
  rw [thm3_1EqFun_def, pow_one, beltramiEccentricity_def]
  have hK1 : K + 1 ≠ 0 := by linarith
  have h1R : 1 - R ≠ 0 := sub_ne_zero.mpr hR.symm
  have hid : 2 * R / (1 - R) + 2 * ((K - 1) / (K + 1)) * (R / (1 - R) + Real.log (1 - R)) =
      4 * R / (1 - R) * (K / (K + 1)) + 2 * ((K - 1) / (K + 1)) * Real.log (1 - R) := by
    field_simp
    ring
  rw [hid, sub_eq_zero]

/-- **Theorem C upper sharpness** (`Biswas.tex:123-124`):
$r_K$ cannot be replaced by any $r \in (R(K), 1)$, where $R(K) = r_{1,1,k}$ is the unique positive
root of $\frac{4R}{1 - R}\frac{K}{K + 1} + 2\frac{K - 1}{K + 1}\log(1 - R) = 1$. -/
theorem theoremC_upper_sharp {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo (thm3_1Radius 1 1 K) 1) :
    ∃ h g : ℂ → ℂ,
      IsDiskSchur h ∧ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero h n‖ * r ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * r ^ (n + 2)) :=
  remark3_2_sharp_theoremC_sharp hK hr

/-! ### 8. Non-vacuity witness for Theorem 3.1 -/

/-- **Simultaneous non-vacuity witness for Theorem 3.1**: for arbitrary $p \ge 1$, $m \ge 1$,
and $K \ge 1$, there exist non-degenerate functions $h, g, \omega_p, \omega_m$ and a nonzero point
$z \in \mathbb{D}$ satisfying every hypothesis of `theorem3_1_bohr_inequality_schur` and
`theorem3_1_bohr_inequality` simultaneously. -/
theorem theorem3_1_nonvacuity {p m : ℕ} {K : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    ∃ (h g ωp ωm : ℂ → ℂ) (z : ℂ),
      IsDiskSchur h ∧ IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      IsHigherOrderSchwarz p ωp ∧ IsHigherOrderSchwarz m ωm ∧
      z ≠ 0 ∧ ‖z‖ ≤ thm3_1Bound p m K := by
  let h : ℂ → ℂ := fun w ↦ w
  let g : ℂ → ℂ := fun w ↦ ((beltramiEccentricity K / 2 : ℝ) : ℂ) * w ^ 2
  let z : ℂ := (thm3_1Bound p m K : ℂ)
  have hbd_pos : 0 < thm3_1Bound p m K := by
    rw [thm3_1Bound_def]
    exact lt_min (thm3_1Radius_mem_Ioo hp hm hK).1 (inv_rpow_three_mem_Ioo hm).1
  refine ⟨h, g, fun w ↦ w ^ p, fun w ↦ w ^ m, z,
    by simpa [h] using isDiskSchur_monomial 1, isBoundedHolomorphicOn_id_ball,
    ((differentiableOn_pow 2).const_mul _), by simp [g], ?_, ?_,
    isHigherOrderSchwarz_pow p, isHigherOrderSchwarz_pow m, ?_, ?_⟩
  · have hd : HasDerivAt g
        (((beltramiEccentricity K / 2 : ℝ) : ℂ) * ((2 : ℕ) * (0 : ℂ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℂ)).const_mul ((beltramiEccentricity K / 2 : ℝ) : ℂ)
    simpa using hd.deriv
  · have hqc := isKQuasiconformalHarmonicOn_add_half_beltramiEccentricity_mul_conj_sq hK
    refine hqc.congr isOpen_ball fun w _ ↦ ?_
    dsimp only [h, g]
    rw [map_mul, Complex.conj_ofReal]
  · exact Complex.ofReal_ne_zero.mpr hbd_pos.ne'
  · rw [Complex.norm_real, Real.norm_of_nonneg hbd_pos.le]

end Papers.arxiv_2510_00684
