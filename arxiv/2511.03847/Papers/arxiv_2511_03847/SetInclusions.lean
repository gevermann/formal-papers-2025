module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Altizio, "Zeros of Stern polynomials in the complex plane", arXiv:2511.03847 (v1),
https://arxiv.org/abs/2511.03847. Original paper copyright (c) 2025 David Altizio, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2511_03847.Defs

import Mathlib.Analysis.Convex.Basic

/-!
# Set Inclusion Inequalities for the Stern Parabola

Section 4.4 (*Set Inclusion Inequalities*) of David Altizio, *Zeros of Stern polynomials in the
complex plane* (`arXiv:2511.03847v1`).

## Main declarations (in `namespace Papers.arxiv_2511_03847`)

* `Papers.arxiv_2511_03847.sq_sub_two_add_im_sq_le_one_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.one_third_le_re_inv_of_mem_sternDisk`,
  `Papers.arxiv_2511_03847.one_third_le_re_inv`,
  `Papers.arxiv_2511_03847.half_le_re_inv_sub_one_of_mem_sternDisk`: Cartesian and reciprocal
  real-part bounds on $\mathcal{B} = \overline{B}_1[2]$ and $\mathcal{B}^+$.
* `Papers.arxiv_2511_03847.arg_nonneg_of_mem_upperHalfSet_sternDisk`,
  `Papers.arxiv_2511_03847.arg_le_pi_div_six_of_mem_upperHalfSet_sternDisk`,
  `Papers.arxiv_2511_03847.abs_cos_four_mul_le_abs_cos_two_mul`,
  `Papers.arxiv_2511_03847.abs_re_zpow_neg_four_le_abs_re_zpow_neg_two`,
  `Papers.arxiv_2511_03847.abs_re_inv_pow_four_le_abs_re_inv_pow_two`,
  `Papers.arxiv_2511_03847.re_zpow_nonneg_of_abs_le_three`,
  `Papers.arxiv_2511_03847.re_pow_nonneg_of_le_three`,
  `Papers.arxiv_2511_03847.re_inv_pow_nonneg_of_le_three`,
  `Papers.arxiv_2511_03847.im_inv_pow_nonpos`: argument bounds, real-part sign/comparison
  estimates, and lower-half-plane bounds on $\mathcal{B}^+$.
* `Papers.arxiv_2511_03847.parabolaSetA`,
  `Papers.arxiv_2511_03847.closedBall_zero_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetA_subset_sternParabola`: disk $\mathcal{E}_a = B_{0.23}(0)
  \subseteq E_{\pi/12}$ and its closed-ball sharpening.
* `Papers.arxiv_2511_03847.parabolaSetB`,
  `Papers.arxiv_2511_03847.upperHalfSet_closedBall_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetB_subset_sternParabola`: upper half-disk
  $\mathcal{E}_b = B_{7/4}(3/2)^+ \subseteq E_{\pi/12}$ and its closed-ball sharpening.
* `Papers.arxiv_2511_03847.parabolaSetCLiteral`,
  `Papers.arxiv_2511_03847.not_parabolaSetCLiteral_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetC`,
  `Papers.arxiv_2511_03847.closedBall_add_upperHalfSet_closedBall_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetC_subset_sternParabola`: counterexample to the literal
  sumset $B_{1/5}(0) + B_1(2)^+$ and inclusion of the intended sumset $B_{1/5}(0) + B_1(1)^+$ (and
  its closed-ball sharpening) in $E_{\pi/12}$.
* `Papers.arxiv_2511_03847.parabolaSetDBallLiteral`,
  `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv`,
  `Papers.arxiv_2511_03847.one_mem_parabolaSetDBallLiteral_and_notMem_parabolaSetDHalfPlaneInv`,
  `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_ne_parabolaSetDBallLiteral`,
  `Papers.arxiv_2511_03847.not_parabolaSetDBallLiteral_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_eq_closedBall_diff_zero`,
  `Papers.arxiv_2511_03847.extInvSet_halfPlane_union_infty`,
  `Papers.arxiv_2511_03847.closedBall_ten_div_twentyThree_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_subset_sternParabola`: refutation of the
  literal open disk $B_{0.575}(0.575)$, exact inversion of $\{\mathrm{Re}\,w \ge 23/20\}$, and
  inclusion in $E_{\pi/12}$.
* `Papers.arxiv_2511_03847.parabolaSetE`,
  `Papers.arxiv_2511_03847.closedBall_quarter_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetE_subset_sternParabola`: disk
  $\mathcal{E}_e = B_{0.35}(0.25) \subseteq E_{\pi/12}$ and its closed-ball sharpening.

## Source correspondence

* `\label{prop:silli}`, `\label{eqn:re-ineq}` (`arXiv:2511.03847v1`,
  lines 871–895): `Papers.arxiv_2511_03847.arg_nonneg_of_mem_upperHalfSet_sternDisk`,
  `Papers.arxiv_2511_03847.arg_le_pi_div_six_of_mem_upperHalfSet_sternDisk`,
  `Papers.arxiv_2511_03847.abs_cos_four_mul_le_abs_cos_two_mul`,
  `Papers.arxiv_2511_03847.abs_re_zpow_neg_four_le_abs_re_zpow_neg_two`,
  `Papers.arxiv_2511_03847.abs_re_inv_pow_four_le_abs_re_inv_pow_two`.
* `\label{prop:sets-parabola}` (`arXiv:2511.03847v1`, lines 899–973):
  `Papers.arxiv_2511_03847.parabolaSetA_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetB_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetC_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_subset_sternParabola`,
  `Papers.arxiv_2511_03847.parabolaSetE_subset_sternParabola`.

## Formalization Notes

* Section 4.4, part (c) (`arXiv:2511.03847v1`, lines 908 and 1023–1025): the paper writes
  $\mathcal{E}_c := B_{1/5}(0) + B_1(2)^+$ (and $z - 1 \in B_1(2)^+$ for $z \in \mathcal{B}^+$).
  Literally $B_{1/5}(0) + B_1(2)^+ \not\subseteq E_{\pi/12}$ (witnessed by
  $\frac{29}{10} - \frac{17}{100}i$, proved in
  `Papers.arxiv_2511_03847.not_parabolaSetCLiteral_subset_sternParabola`). Because
  $z \in \mathcal{B}^+$ satisfies $z - 1 \in \overline{B}_1[1]^+$, the intended sumset is
  $B_{1/5}(0) + B_1(1)^+$ (`Papers.arxiv_2511_03847.parabolaSetC`), and even
  $\overline{B}_{1/5}[0] + \overline{B}_1[1]^+$ lies inside $E_{\pi/12}$.
* Section 4.4, part (d) (`arXiv:2511.03847v1`, line 909): the paper writes
  $\mathcal{E}_d := \{\mathrm{Re}\,w \ge 1.15\}^{-1} = B_{0.575}(0.575)$. Under $w \mapsto w^{-1}$,
  $\{\mathrm{Re}\,w \ge 23/20\}$ maps in $\mathbb{C}$ to the punctured closed disk
  $\overline{B}_{10/23}[10/23] \setminus \{0\}$
  (`Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv_eq_closedBall_diff_zero`), and with
  $\infty$ adjoined in $\hat{\mathbb{C}}$ to the full closed disk $\overline{B}_{10/23}[10/23]$
  (`Papers.arxiv_2511_03847.extInvSet_halfPlane_union_infty`), whereas $B_{0.575}(0.575)$
  contains both $1 \notin \{\mathrm{Re}\,w \ge 23/20\}^{-1}$ and
  $\frac{23}{40} - \frac{57}{100}i \notin E_{\pi/12}$. Both $\overline{B}_{10/23}[10/23]$ and
  `Papers.arxiv_2511_03847.parabolaSetDHalfPlaneInv` lie inside $E_{\pi/12}$.
-/

@[expose] public section

namespace Papers.arxiv_2511_03847

open scoped Pointwise

private lemma norm_sub_ofReal_sq (z : ℂ) (r : ℝ) :
    ‖z - (r : ℂ)‖ ^ 2 = (z.re - r) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-! ### 1. Proposition 9 and bounds on $\mathcal{B}$ and $\mathcal{B}^+$ -/

/-- Every $z \in \mathcal{B} = \overline{B}_1[2]$ satisfies $(x - 2)^2 + y^2 \le 1$. -/
theorem sq_sub_two_add_im_sq_le_one_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) :
    (z.re - 2) ^ 2 + z.im ^ 2 ≤ 1 := by
  have hnorm : ‖z - 2‖ ≤ 1 := mem_sternDisk_iff.mp hz
  have hsq : ‖z - ((2 : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.ofReal_ofNat]
    nlinarith [norm_nonneg (z - 2)]
  rwa [norm_sub_ofReal_sq] at hsq

/-- Every $z \in \mathcal{B}$ satisfies $\mathrm{Re}(z^{-1}) \ge 1/3$. -/
theorem one_third_le_re_inv_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) :
    1 / 3 ≤ (z⁻¹).re := by
  have hdisk := sq_sub_two_add_im_sq_le_one_of_mem_sternDisk hz
  have hre3 := re_le_three_of_mem_sternDisk hz
  have hnorm1 := one_le_norm_of_mem_sternDisk hz
  have hnsq_pos : 0 < Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]; positivity
  rw [Complex.inv_re, le_div_iff₀ hnsq_pos, Complex.normSq_apply]
  linarith [sq z.re, sq z.im]

/-- Every $z \in \mathcal{B}^+$ satisfies $\mathrm{Re}(z^{-1}) \ge 1/3$. -/
theorem one_third_le_re_inv {z : ℂ} (hz : z ∈ upperHalfSet sternDisk) :
    1 / 3 ≤ (z⁻¹).re :=
  one_third_le_re_inv_of_mem_sternDisk (mem_upperHalfSet_iff.mp hz).1

/-- Every $z \in \mathcal{B}$ with $z \neq 1$ satisfies $\mathrm{Re}((z - 1)^{-1}) \ge 1/2$. -/
theorem half_le_re_inv_sub_one_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) (hz1 : z ≠ 1) :
    1 / 2 ≤ ((z - 1)⁻¹).re := by
  have hdisk := sq_sub_two_add_im_sq_le_one_of_mem_sternDisk hz
  have hnsq_pos : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1)
  rw [Complex.inv_re, le_div_iff₀ hnsq_pos, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  linarith [sq z.re, sq z.im]

/-- Every $z \in \mathcal{B}^+$ satisfies $0 \le \arg z$. -/
theorem arg_nonneg_of_mem_upperHalfSet_sternDisk {z : ℂ} (hz : z ∈ upperHalfSet sternDisk) :
    0 ≤ Complex.arg z :=
  Complex.arg_nonneg_iff.mpr (mem_upperHalfSet_iff.mp hz).2

/-- Every $z \in \mathcal{B}^+$ satisfies $\arg z \le \pi / 6$. -/
theorem arg_le_pi_div_six_of_mem_upperHalfSet_sternDisk {z : ℂ}
    (hz : z ∈ upperHalfSet sternDisk) : Complex.arg z ≤ Real.pi / 6 := by
  obtain ⟨hB, him⟩ := mem_upperHalfSet_iff.mp hz
  have hre : 1 ≤ z.re := one_le_re_of_mem_sternDisk hB
  have hdisk := sq_sub_two_add_im_sq_le_one_of_mem_sternDisk hB
  have hne : z ≠ 0 := ne_zero_of_mem_sternDisk hB
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hquad : 0 ≤ z.re ^ 2 - 3 * z.im ^ 2 := by
    have hid : z.re ^ 2 - 3 * z.im ^ 2 =
        4 * (z.re - 3 / 2) ^ 2 + 3 * (1 - ((z.re - 2) ^ 2 + z.im ^ 2)) := by ring
    linarith [sq_nonneg (z.re - 3 / 2)]
  have hsq : (Real.sqrt 3 * ‖z‖) ^ 2 ≤ (2 * z.re) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    linarith [sq z.re, sq z.im]
  have hle_mul : Real.sqrt 3 * ‖z‖ ≤ 2 * z.re := by nlinarith [Real.sqrt_nonneg 3]
  have hcos_le : Real.cos (Real.pi / 6) ≤ Real.cos (Complex.arg z) := by
    rw [Real.cos_pi_div_six, Complex.cos_arg hne, div_le_div_iff₀ (by norm_num) hnorm_pos]
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩
    ⟨arg_nonneg_of_mem_upperHalfSet_sternDisk hz, Complex.arg_le_pi z⟩).mp hcos_le

/-- For every $\theta \in [0, \pi / 6]$, $|\cos(4\theta)| \le |\cos(2\theta)|$. -/
theorem abs_cos_four_mul_le_abs_cos_two_mul {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 6) :
    |Real.cos (4 * θ)| ≤ |Real.cos (2 * θ)| := by
  set x := Real.cos (2 * θ)
  have hx1 : x ≤ 1 := Real.cos_le_one (2 * θ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hxhalf : 1 / 2 ≤ x := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcos4 : Real.cos (4 * θ) = 2 * x ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  rw [hcos4, abs_of_nonneg (by linarith : 0 ≤ x), abs_le]
  constructor <;> nlinarith

private lemma exp_arg_zpow_eq (z : ℂ) (k : ℤ) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) ^ k =
      ↑(Real.cos ((k : ℝ) * Complex.arg z)) +
        ↑(Real.sin ((k : ℝ) * Complex.arg z)) * Complex.I := by
  rw [← Complex.exp_int_mul,
    show (k : ℂ) * ((Complex.arg z : ℂ) * Complex.I) =
      (((k : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma zpow_re_eq (z : ℂ) (k : ℤ) :
    (z ^ k).re = ‖z‖ ^ k * Real.cos ((k : ℝ) * Complex.arg z) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_zpow, ← Complex.ofReal_zpow, exp_arg_zpow_eq, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]
  ring

private lemma zpow_im_eq (z : ℂ) (k : ℤ) :
    (z ^ k).im = ‖z‖ ^ k * Real.sin ((k : ℝ) * Complex.arg z) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_zpow, ← Complex.ofReal_zpow, exp_arg_zpow_eq, Complex.im_ofReal_mul]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

/-- For every $z \in \mathcal{B}^+$, $|\mathrm{Re}(z^{-4})| \le |\mathrm{Re}(z^{-2})|$. -/
theorem abs_re_zpow_neg_four_le_abs_re_zpow_neg_two {z : ℂ} (hz : z ∈ upperHalfSet sternDisk) :
    |(z ^ (-4 : ℤ)).re| ≤ |(z ^ (-2 : ℤ)).re| := by
  have hnorm1 : 1 ≤ ‖z‖ := one_le_norm_of_mem_sternDisk (mem_upperHalfSet_iff.mp hz).1
  have hcos : |Real.cos (4 * Complex.arg z)| ≤ |Real.cos (2 * Complex.arg z)| :=
    abs_cos_four_mul_le_abs_cos_two_mul (arg_nonneg_of_mem_upperHalfSet_sternDisk hz)
      (arg_le_pi_div_six_of_mem_upperHalfSet_sternDisk hz)
  rw [zpow_re_eq, zpow_re_eq]
  push_cast
  rw [show (-4 : ℝ) * Complex.arg z = -(4 * Complex.arg z) by ring,
    show (-2 : ℝ) * Complex.arg z = -(2 * Complex.arg z) by ring,
    Real.cos_neg, Real.cos_neg, abs_mul, abs_mul,
    abs_of_nonneg (zpow_nonneg (norm_nonneg z) _),
    abs_of_nonneg (zpow_nonneg (norm_nonneg z) _)]
  have hr : ‖z‖ ^ (-4 : ℤ) ≤ ‖z‖ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg]
    norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hnorm1 (by decide))
  exact mul_le_mul hr hcos (abs_nonneg _) (zpow_nonneg (norm_nonneg z) _)

/-- For every $z \in \mathcal{B}^+$, $|\mathrm{Re}((z^4)^{-1})| \le |\mathrm{Re}((z^2)^{-1})|$.
-/
theorem abs_re_inv_pow_four_le_abs_re_inv_pow_two {z : ℂ} (hz : z ∈ upperHalfSet sternDisk) :
    |((z ^ 4)⁻¹).re| ≤ |((z ^ 2)⁻¹).re| := by
  simpa [zpow_neg, zpow_natCast] using abs_re_zpow_neg_four_le_abs_re_zpow_neg_two hz

/-- For every $z \in \mathcal{B}^+$ and integer $k$ with $|k| \le 3$, $\mathrm{Re}(z^k) \ge 0$. -/
theorem re_zpow_nonneg_of_abs_le_three {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {k : ℤ} (hk : |k| ≤ 3) : 0 ≤ (z ^ k).re := by
  rw [zpow_re_eq]
  have h0 : 0 ≤ Complex.arg z := arg_nonneg_of_mem_upperHalfSet_sternDisk hz
  have hpi6 : Complex.arg z ≤ Real.pi / 6 := arg_le_pi_div_six_of_mem_upperHalfSet_sternDisk hz
  have hk_real : -(3 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 3 := by
    have habs : -3 ≤ k ∧ k ≤ 3 := abs_le.mp hk
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hcos : 0 ≤ Real.cos ((k : ℝ) * Complex.arg z) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  exact mul_nonneg (zpow_nonneg (norm_nonneg z) k) hcos

/-- For every $z \in \mathcal{B}^+$ and $j \le 3$, $\mathrm{Re}(z^j) \ge 0$. -/
theorem re_pow_nonneg_of_le_three {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {j : ℕ} (hj : j ≤ 3) : 0 ≤ (z ^ j).re := by
  have hk : |(j : ℤ)| ≤ 3 := by rw [abs_of_nonneg (Nat.cast_nonneg j)]; omega
  simpa [zpow_natCast] using re_zpow_nonneg_of_abs_le_three hz hk

/-- For every $z \in \mathcal{B}^+$ and $j \le 3$, $\mathrm{Re}((z^j)^{-1}) \ge 0$. -/
theorem re_inv_pow_nonneg_of_le_three {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {j : ℕ} (hj : j ≤ 3) : 0 ≤ ((z ^ j)⁻¹).re := by
  have hk : |-(j : ℤ)| ≤ 3 := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]; omega
  simpa [zpow_neg, zpow_natCast] using re_zpow_nonneg_of_abs_le_three hz hk

/-- For every $z \in \mathcal{B}^+$ and $j \le 4$, $\mathrm{Im}((z^j)^{-1}) \le 0$. -/
theorem im_inv_pow_nonpos {z : ℂ} (hz : z ∈ upperHalfSet sternDisk)
    {j : ℕ} (hj : j ≤ 4) : ((z ^ j)⁻¹).im ≤ 0 := by
  have h0 : 0 ≤ Complex.arg z := arg_nonneg_of_mem_upperHalfSet_sternDisk hz
  have hpi6 : Complex.arg z ≤ Real.pi / 6 := arg_le_pi_div_six_of_mem_upperHalfSet_sternDisk hz
  have hj_real : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have hsin : 0 ≤ Real.sin ((j : ℝ) * Complex.arg z) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg j) h0)
      (by nlinarith [Real.pi_pos])
  rw [← zpow_natCast z j, ← zpow_neg, zpow_im_eq]
  push_cast
  rw [neg_mul, Real.sin_neg, mul_neg, neg_nonpos]
  exact mul_nonneg (zpow_nonneg (norm_nonneg z) _) hsin

/-! ### 2. Private Cartesian and convexity helpers for `sternParabola` -/

private lemma cos_pi_div_twelve_sq_eq :
    Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
  rw [Real.cos_sq, show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  ring

private lemma sternParabola_norm_le_iff {a : ℂ} :
    a ∈ sternParabola ↔
      ‖a‖ ≤ (Real.sqrt 3 / 2) * a.re + (1 / 2) * a.im + (2 + Real.sqrt 3) / 8 := by
  rw [mem_sternParabola_iff, mem_parabolaElementSet_iff, cos_pi_div_twelve_sq_eq]
  have hexp : Complex.exp (-(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I) =
      ↑(Real.sqrt 3 / 2) - ↑(1 / 2 : ℝ) * Complex.I := by
    rw [show -(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [show Complex.cos ((Real.pi / 6 : ℝ) : ℂ) = ↑(Real.cos (Real.pi / 6)) by norm_cast,
      show Complex.sin ((Real.pi / 6 : ℝ) : ℂ) = ↑(Real.sin (Real.pi / 6)) by norm_cast,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hre : (a * Complex.exp (-(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I)).re =
      (Real.sqrt 3 / 2) * a.re + (1 / 2) * a.im := by
    rw [hexp, Complex.mul_re]; simp; ring
  rw [hre]
  constructor <;> intro h <;> linarith

private lemma mem_sternParabola_of_sq_le {a : ℂ}
    (hL : 0 ≤ (Real.sqrt 3 / 2) * a.re + (1 / 2) * a.im + (2 + Real.sqrt 3) / 8)
    (hsq : a.re ^ 2 + a.im ^ 2 ≤
      ((Real.sqrt 3 / 2) * a.re + (1 / 2) * a.im + (2 + Real.sqrt 3) / 8) ^ 2) :
    a ∈ sternParabola := by
  rw [sternParabola_norm_le_iff]
  have hnsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg a]

private lemma sternParabola_convex : Convex ℝ sternParabola := by
  intro x hx y hy a b ha hb hab
  rw [mem_sternParabola_iff, mem_parabolaElementSet_iff] at hx hy ⊢
  set w : ℂ := Complex.exp (-(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I)
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by
      rw [Complex.real_smul, Complex.real_smul, norm_mul, norm_mul,
        Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb])
  have hre : ((a • x + b • y) * w).re = a * (x * w).re + b * (y * w).re := by
    rw [Complex.real_smul, Complex.real_smul]
    simp only [add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul]
  have hrhs : a * (1 / 2 * Real.cos (Real.pi / 12) ^ 2) +
      b * (1 / 2 * Real.cos (Real.pi / 12) ^ 2) = 1 / 2 * Real.cos (Real.pi / 12) ^ 2 := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-! ### 3. Proposition 10, closed-ball sharpenings, and errata -/

/-- Open disk $\mathcal{E}_a = B_{0.23}(0)$. -/
noncomputable def parabolaSetA : Set ℂ := Metric.ball (0 : ℂ) (23 / 100)

theorem parabolaSetA_def : parabolaSetA = Metric.ball (0 : ℂ) (23 / 100) := rfl

@[simp, grind =]
theorem mem_parabolaSetA_iff {z : ℂ} : z ∈ parabolaSetA ↔ ‖z‖ < 23 / 100 := by
  rw [parabolaSetA_def, Metric.mem_ball, dist_zero_right]

/-- The closed disk $\overline{B}_{0.23}[0]$ is contained in $E_{\pi/12}$. -/
theorem closedBall_zero_subset_sternParabola :
    Metric.closedBall (0 : ℂ) (23 / 100) ⊆ sternParabola := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [mem_sternParabola_iff, mem_parabolaElementSet_iff, cos_pi_div_twelve_sq_eq]
  have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hexp_norm : ‖Complex.exp (-(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have habs := Complex.abs_re_le_norm (z * Complex.exp (-(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I))
  rw [norm_mul, hexp_norm, mul_one] at habs
  linarith [neg_le_of_abs_le habs]

/-- The open disk $\mathcal{E}_a = B_{0.23}(0)$ is contained in $E_{\pi/12}$. -/
theorem parabolaSetA_subset_sternParabola : parabolaSetA ⊆ sternParabola :=
  fun _ hz ↦ closedBall_zero_subset_sternParabola (Metric.ball_subset_closedBall hz)

/-- Upper half-disk $\mathcal{E}_b = B_{7/4}(3/2)^+$. -/
noncomputable def parabolaSetB : Set ℂ := upperHalfSet (Metric.ball (3 / 2 : ℂ) (7 / 4))

theorem parabolaSetB_def : parabolaSetB = upperHalfSet (Metric.ball (3 / 2 : ℂ) (7 / 4)) := rfl

@[simp, grind =]
theorem mem_parabolaSetB_iff {z : ℂ} :
    z ∈ parabolaSetB ↔ ‖z - 3 / 2‖ < 7 / 4 ∧ 0 ≤ z.im := by
  rw [parabolaSetB_def, mem_upperHalfSet_iff, Metric.mem_ball, dist_eq_norm]

/-- The closed upper half-disk $\overline{B}_{7/4}[3/2]^+$ is contained in $E_{\pi/12}$. -/
theorem upperHalfSet_closedBall_subset_sternParabola :
    upperHalfSet (Metric.closedBall (3 / 2 : ℂ) (7 / 4)) ⊆ sternParabola := by
  intro z hz
  obtain ⟨hball, hy⟩ := mem_upperHalfSet_iff.mp hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have hsq_ball : (z.re - 3 / 2) ^ 2 + z.im ^ 2 ≤ (7 / 4) ^ 2 := by
    rw [← norm_sub_ofReal_sq]; push_cast; nlinarith [norm_nonneg (z - 3 / 2)]
  set u : ℝ := z.re + 1 / 4
  set y : ℝ := z.im
  set s : ℝ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hdisk : 0 ≤ (7 / 2) * u - u ^ 2 - y ^ 2 := by dsimp [u, y]; linarith
  have hu0 : 0 ≤ u := by nlinarith
  have huy : (2 / 7) * y ^ 2 ≤ u := by nlinarith
  have hL : 0 ≤ (s / 2) * z.re + (1 / 2) * y + (2 + s) / 8 := by
    have hL_eq : (s / 2) * z.re + (1 / 2) * y + (2 + s) / 8 =
        (s / 2) * u + (1 / 2) * y + 1 / 4 := by dsimp [u]; ring
    rw [hL_eq]; positivity
  refine mem_sternParabola_of_sq_le hL ?_
  set μ : ℝ := (2 + s) / 14
  have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
  have hid : ((s / 2) * z.re + (1 / 2) * y + (2 + s) / 8) ^ 2 - (z.re ^ 2 + y ^ 2) -
      μ * ((7 / 2) * u - u ^ 2 - y ^ 2) =
      ((2 * s - 3) / 28) * u ^ 2 + (s / 2) * u * y + ((2 * s - 17) / 28) * y ^ 2 +
        (1 / 4) * y := by
    dsimp [u, μ]; ring_nf; rw [hs2]; ring
  have hcu2 : 0 ≤ ((2 * s - 3) / 28) * u ^ 2 := by
    have h2s : 3 ≤ 2 * s := by nlinarith
    positivity
  have hcuy : (s / 7) * y ^ 3 ≤ (s / 2) * u * y := by
    have hmul := mul_le_mul_of_nonneg_left huy (by positivity : 0 ≤ (s / 2) * y)
    linarith
  have hquad_y : 0 ≤ (s / 7) * y ^ 2 + ((2 * s - 17) / 28) * y + 1 / 4 := by
    have hdisc : 0 ≤ 180 * s - 301 := by
      have hsq180 : (301 : ℝ) ^ 2 ≤ (180 * s) ^ 2 := by rw [mul_pow, hs2]; norm_num
      nlinarith
    have hcomplete : 4 * (s / 7) * ((s / 7) * y ^ 2 + ((2 * s - 17) / 28) * y + 1 / 4) =
        (2 * (s / 7) * y + (2 * s - 17) / 28) ^ 2 + (180 * s - 301) / 784 := by
      ring_nf; rw [hs2]; ring
    have hs_pos : 0 < 4 * (s / 7) := by nlinarith
    nlinarith [sq_nonneg (2 * (s / 7) * y + (2 * s - 17) / 28)]
  have hy_cub : 0 ≤ (s / 7) * y ^ 3 + ((2 * s - 17) / 28) * y ^ 2 + (1 / 4) * y := by
    nlinarith [mul_nonneg hy hquad_y]
  nlinarith [mul_nonneg hμ0 hdisk]

/-- The open upper half-disk $\mathcal{E}_b = B_{7/4}(3/2)^+$ is contained in $E_{\pi/12}$. -/
theorem parabolaSetB_subset_sternParabola : parabolaSetB ⊆ sternParabola :=
  fun _ hz ↦
    upperHalfSet_closedBall_subset_sternParabola
      ⟨Metric.ball_subset_closedBall (mem_upperHalfSet_iff.mp hz).1,
        (mem_upperHalfSet_iff.mp hz).2⟩

/-- Sumset $B_{1/5}(0) + B_1(2)^+$ (the literal sumset written in the source). -/
noncomputable def parabolaSetCLiteral : Set ℂ :=
  Metric.ball (0 : ℂ) (1 / 5) + upperHalfSet (Metric.ball (2 : ℂ) 1)

theorem parabolaSetCLiteral_def :
    parabolaSetCLiteral = Metric.ball (0 : ℂ) (1 / 5) + upperHalfSet (Metric.ball (2 : ℂ) 1) :=
  rfl

@[simp, grind =]
theorem mem_parabolaSetCLiteral_iff {z : ℂ} :
    z ∈ parabolaSetCLiteral ↔
      ∃ w₁ : ℂ, ‖w₁‖ < 1 / 5 ∧ ∃ w₂ : ℂ, (‖w₂ - 2‖ < 1 ∧ 0 ≤ w₂.im) ∧ w₁ + w₂ = z := by
  rw [parabolaSetCLiteral_def, Set.mem_add]
  simp only [Metric.mem_ball, mem_upperHalfSet_iff, dist_eq_norm, sub_zero]

/-- The sumset $B_{1/5}(0) + B_1(2)^+$ is not a subset of $E_{\pi/12}$. -/
theorem not_parabolaSetCLiteral_subset_sternParabola :
    ¬ parabolaSetCLiteral ⊆ sternParabola := by
  intro hsub
  set w₁ : ℂ := -(9 / 50 : ℂ) * Complex.I
  set w₂ : ℂ := (29 / 10 : ℂ) + (1 / 100 : ℂ) * Complex.I
  have hw₁ : ‖w₁‖ < 1 / 5 := by
    have : w₁ = ↑(-(9 / 50 : ℝ)) * Complex.I := by push_cast; rfl
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hw₂_ball : ‖w₂ - 2‖ < 1 := by
    have hnsq : ‖w₂ - ((2 : ℝ) : ℂ)‖ ^ 2 < 1 := by
      rw [norm_sub_ofReal_sq]; dsimp [w₂]; norm_num
    rw [Complex.ofReal_ofNat] at hnsq
    nlinarith [norm_nonneg (w₂ - 2)]
  have hw₂_im : 0 ≤ w₂.im := by dsimp [w₂]; norm_num
  have hmem : w₁ + w₂ ∈ parabolaSetCLiteral :=
    mem_parabolaSetCLiteral_iff.mpr ⟨w₁, hw₁, w₂, ⟨hw₂_ball, hw₂_im⟩, rfl⟩
  have hE := sternParabola_norm_le_iff.mp (hsub hmem)
  have hre : (w₁ + w₂).re = 29 / 10 := by dsimp [w₁, w₂]; norm_num
  have him : (w₁ + w₂).im = -(17 / 100) := by dsimp [w₁, w₂]; norm_num
  have hnorm_ge : 29 / 10 ≤ ‖w₁ + w₂‖ := by
    have := Complex.abs_re_le_norm (w₁ + w₂)
    rw [hre] at this; exact (le_abs_self _).trans this
  have hs3 : Real.sqrt 3 < 1733 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hre, him] at hE; linarith

/-- Sumset $\mathcal{E}_c = B_{1/5}(0) + B_1(1)^+$. -/
noncomputable def parabolaSetC : Set ℂ :=
  Metric.ball (0 : ℂ) (1 / 5) + upperHalfSet (Metric.ball (1 : ℂ) 1)

theorem parabolaSetC_def :
    parabolaSetC = Metric.ball (0 : ℂ) (1 / 5) + upperHalfSet (Metric.ball (1 : ℂ) 1) := rfl

@[simp, grind =]
theorem mem_parabolaSetC_iff {z : ℂ} :
    z ∈ parabolaSetC ↔
      ∃ w₁ : ℂ, ‖w₁‖ < 1 / 5 ∧ ∃ w₂ : ℂ, (‖w₂ - 1‖ < 1 ∧ 0 ≤ w₂.im) ∧ w₁ + w₂ = z := by
  rw [parabolaSetC_def, Set.mem_add]
  simp only [Metric.mem_ball, mem_upperHalfSet_iff, dist_eq_norm, sub_zero]

private lemma corners_mem_sternParabola :
    (0 : ℂ) ∈ sternParabola ∧ -(1 / 5 : ℂ) * Complex.I ∈ sternParabola ∧
      (11 / 5 : ℂ) ∈ sternParabola ∧ (11 / 5 : ℂ) - (1 / 5 : ℂ) * Complex.I ∈ sternParabola := by
  have hs1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine mem_sternParabola_of_sq_le ?_ ?_ <;>
    simp <;> norm_num <;> nlinarith

/-- The closed sumset $\overline{B}_{1/5}[0] + \overline{B}_1[1]^+$ is contained in
$E_{\pi/12}$. -/
theorem closedBall_add_upperHalfSet_closedBall_subset_sternParabola :
    Metric.closedBall (0 : ℂ) (1 / 5) + upperHalfSet (Metric.closedBall (1 : ℂ) 1) ⊆
      sternParabola := by
  rintro z ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw₁
  obtain ⟨hw₂_ball, hw₂_im⟩ := mem_upperHalfSet_iff.mp hw₂
  rw [Metric.mem_closedBall, dist_eq_norm] at hw₂_ball
  by_cases him : 0 ≤ (w₁ + w₂).im
  · refine upperHalfSet_closedBall_subset_sternParabola ⟨?_, him⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : w₁ + w₂ - 3 / 2 = w₁ + (w₂ - 1) - (1 / 2 : ℂ) := by ring
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [heq]
    linarith [norm_sub_le (w₁ + (w₂ - 1)) (1 / 2 : ℂ), norm_add_le w₁ (w₂ - 1)]
  · push Not at him
    have hw₁_sq : w₁.re ^ 2 + w₁.im ^ 2 ≤ (1 / 5) ^ 2 := by
      have := Complex.normSq_eq_norm_sq w₁
      rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg w₁]
    have hw₂_re : 0 ≤ w₂.re ∧ w₂.re ≤ 2 := by
      have habs := abs_le.mp ((Complex.abs_re_le_norm (w₂ - 1)).trans hw₂_ball)
      rw [Complex.sub_re, Complex.one_re] at habs; exact ⟨by linarith, by linarith⟩
    have hw₁_re := abs_le.mp ((Complex.abs_re_le_norm w₁).trans hw₁)
    have hw₁_im := abs_le.mp ((Complex.abs_im_le_norm w₁).trans hw₁)
    by_cases hre : (w₁ + w₂).re < 0
    · refine closedBall_zero_subset_sternParabola ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : w₁.re + w₂.re < 0 := by simpa [Complex.add_re] using hre
      have h2 : w₁.im + w₂.im < 0 := by simpa [Complex.add_im] using him
      have hre_le : (w₁.re + w₂.re) ^ 2 ≤ w₁.re ^ 2 := by nlinarith
      have him_le : (w₁.im + w₂.im) ^ 2 ≤ w₁.im ^ 2 := by nlinarith
      have hsq : ‖w₁ + w₂‖ ^ 2 ≤ (23 / 100) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im]
        nlinarith [sq w₁.re, sq w₁.im]
      nlinarith [norm_nonneg (w₁ + w₂)]
    · push Not at hre
      have hbox_re : (w₁ + w₂).re ≤ 11 / 5 := by rw [Complex.add_re]; linarith
      have hbox_im : -(1 / 5 : ℝ) ≤ (w₁ + w₂).im := by rw [Complex.add_im]; linarith
      set t : ℝ := (w₁ + w₂).re / (11 / 5)
      set s : ℝ := -(w₁ + w₂).im / (1 / 5)
      have ht0 : 0 ≤ t := div_nonneg hre (by norm_num)
      have ht1 : t ≤ 1 := (div_le_one (by norm_num)).mpr hbox_re
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by norm_num)
      have hs1 : s ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
      obtain ⟨hc00, hc01, hc10, hc11⟩ := corners_mem_sternParabola
      have hq0 := sternParabola_convex hc00 hc01 (a := 1 - s) (b := s) (by linarith) hs0 (by ring)
      have hq1 := sternParabola_convex hc10 hc11 (a := 1 - s) (b := s) (by linarith) hs0 (by ring)
      have hcomb := sternParabola_convex hq0 hq1 (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
      have heq : (1 - t) • ((1 - s) • (0 : ℂ) + s • (-(1 / 5 : ℂ) * Complex.I)) +
          t • ((1 - s) • (11 / 5 : ℂ) + s • ((11 / 5 : ℂ) - (1 / 5 : ℂ) * Complex.I)) =
          w₁ + w₂ := by
        apply Complex.ext <;> simp <;> dsimp [t, s] <;> ring
      rwa [heq] at hcomb

/-- The sumset $\mathcal{E}_c = B_{1/5}(0) + B_1(1)^+$ is contained in $E_{\pi/12}$. -/
theorem parabolaSetC_subset_sternParabola : parabolaSetC ⊆ sternParabola := by
  rintro z hz
  obtain ⟨w₁, hw₁, w₂, ⟨hw₂, hw₂_im⟩, rfl⟩ := mem_parabolaSetC_iff.mp hz
  refine closedBall_add_upperHalfSet_closedBall_subset_sternParabola ⟨w₁, ?_, w₂, ?_, rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hw₁.le
  · refine mem_upperHalfSet_iff.mpr ⟨?_, hw₂_im⟩
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hw₂.le

/-- Open disk $B_{0.575}(0.575)$ written in the source for the inverted half-plane. -/
noncomputable def parabolaSetDBallLiteral : Set ℂ := Metric.ball (575 / 1000 : ℂ) (575 / 1000)

theorem parabolaSetDBallLiteral_def :
    parabolaSetDBallLiteral = Metric.ball (575 / 1000 : ℂ) (575 / 1000) := rfl

@[simp, grind =]
theorem mem_parabolaSetDBallLiteral_iff {z : ℂ} :
    z ∈ parabolaSetDBallLiteral ↔ ‖z - 575 / 1000‖ < 575 / 1000 := by
  rw [parabolaSetDBallLiteral_def, Metric.mem_ball, dist_eq_norm]

/-- Complex reciprocal image $\{\mathrm{Re}\,w \ge 23/20\}^{-1} \subseteq \mathbb{C}$. -/
noncomputable def parabolaSetDHalfPlaneInv : Set ℂ := complexInvSet {w : ℂ | 23 / 20 ≤ w.re}

theorem parabolaSetDHalfPlaneInv_def :
    parabolaSetDHalfPlaneInv = complexInvSet {w : ℂ | 23 / 20 ≤ w.re} := rfl

@[simp, grind =]
theorem mem_parabolaSetDHalfPlaneInv_iff {z : ℂ} :
    z ∈ parabolaSetDHalfPlaneInv ↔ 23 / 20 ≤ (z⁻¹).re := by
  rw [parabolaSetDHalfPlaneInv_def, mem_complexInvSet_iff, Set.mem_ofPred_eq]

/-- Separation witness: $1 \in B_{0.575}(0.575)$ while $1 \notin \{\mathrm{Re}\,w \ge 23/20\}^{-1}$.
-/
theorem one_mem_parabolaSetDBallLiteral_and_notMem_parabolaSetDHalfPlaneInv :
    (1 : ℂ) ∈ parabolaSetDBallLiteral ∧ (1 : ℂ) ∉ parabolaSetDHalfPlaneInv := by
  refine ⟨?_, ?_⟩
  · rw [mem_parabolaSetDBallLiteral_iff]
    have h : (1 : ℂ) - 575 / 1000 = ↑(425 / 1000 : ℝ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_eq_abs]; norm_num
  · rw [mem_parabolaSetDHalfPlaneInv_iff]; norm_num

/-- Distinctness of the inverted half-plane and the open disk $B_{0.575}(0.575)$. -/
theorem parabolaSetDHalfPlaneInv_ne_parabolaSetDBallLiteral :
    parabolaSetDHalfPlaneInv ≠ parabolaSetDBallLiteral := by
  intro h
  obtain ⟨hmem, hnot⟩ := one_mem_parabolaSetDBallLiteral_and_notMem_parabolaSetDHalfPlaneInv
  exact hnot (h ▸ hmem)

/-- The open disk $B_{0.575}(0.575)$ is not a subset of $E_{\pi/12}$. -/
theorem not_parabolaSetDBallLiteral_subset_sternParabola :
    ¬ parabolaSetDBallLiteral ⊆ sternParabola := by
  intro hsub
  set z : ℂ := (23 / 40 : ℂ) - (57 / 100 : ℂ) * Complex.I
  have hz_ball : z ∈ parabolaSetDBallLiteral := by
    rw [mem_parabolaSetDBallLiteral_iff]
    have hdiff : z - 575 / 1000 = ↑(-(57 / 100 : ℝ)) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hE := sternParabola_norm_le_iff.mp (hsub hz_ball)
  have hs3 : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hre : z.re = 23 / 40 := by dsimp [z]; norm_num
  have him : z.im = -(57 / 100) := by dsimp [z]; norm_num
  have hnorm_sq : ‖z‖ ^ 2 = (23 / 40 : ℝ) ^ 2 + (57 / 100 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  rw [hre, him] at hE; nlinarith [norm_nonneg z]

private lemma re_inv_ge_twentyThree_div_twenty_iff {z : ℂ} :
    23 / 20 ≤ (z⁻¹).re ↔ z ∈ Metric.closedBall (10 / 23 : ℂ) (10 / 23) ∧ z ≠ 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    rw [Complex.inv_re, le_div_iff₀ hnsq_pos, Complex.normSq_apply] at hz
    have hsq : ‖z - ((10 / 23 : ℝ) : ℂ)‖ ^ 2 ≤ (10 / 23) ^ 2 := by
      rw [norm_sub_ofReal_sq]; linarith [sq z.re, sq z.im]
    push_cast at hsq
    exact ⟨by nlinarith [norm_nonneg (z - 10 / 23)], hz0⟩
  · rintro ⟨hball, hz0⟩
    have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have hsq : ‖z - ((10 / 23 : ℝ) : ℂ)‖ ^ 2 ≤ (10 / 23) ^ 2 := by
      push_cast; nlinarith [norm_nonneg (z - 10 / 23)]
    rw [norm_sub_ofReal_sq] at hsq
    rw [Complex.inv_re, le_div_iff₀ hnsq_pos, Complex.normSq_apply]
    linarith [sq z.re, sq z.im]

/-- Exact inversion of the half-plane in $\mathbb{C}$:
$\{\mathrm{Re}\,w \ge 23/20\}^{-1} = \overline{B}_{10/23}[10/23] \setminus \{0\}$. -/
theorem parabolaSetDHalfPlaneInv_eq_closedBall_diff_zero :
    parabolaSetDHalfPlaneInv = Metric.closedBall (10 / 23 : ℂ) (10 / 23) \ {0} := by
  ext z
  rw [mem_parabolaSetDHalfPlaneInv_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  exact re_inv_ge_twentyThree_div_twenty_iff

/-- Exact inversion on the Riemann sphere $\hat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$:
adjoining $\infty$ to $\{\mathrm{Re}\,w \ge 23/20\}$ yields the full closed disk
$\overline{B}_{10/23}[10/23]$. -/
theorem extInvSet_halfPlane_union_infty :
    extInvSet (((OnePoint.some : ℂ → OnePoint ℂ) '' {w : ℂ | (23 / 20 : ℝ) ≤ w.re}) ∪
        {OnePoint.infty}) =
      (OnePoint.some : ℂ → OnePoint ℂ) '' Metric.closedBall (10 / 23 : ℂ) (10 / 23) := by
  ext p
  rw [mem_extInvSet_iff, Set.mem_union, Set.mem_singleton_iff]
  induction p using OnePoint.rec with
  | infty =>
    simp only [riemannInv_infty, Set.mem_image, Set.mem_ofPred_eq,
      OnePoint.coe_ne_infty, or_false]
    constructor
    · rintro ⟨w, hw, h0⟩
      have hw0 : w = 0 := OnePoint.coe_injective h0
      subst hw0; simp at hw; linarith
    · rintro ⟨_, _, h⟩; exact False.elim h
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp only [riemannInv_zero, or_true, true_iff]
      refine ⟨0, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_left, norm_div]; norm_num
    · rw [riemannInv_coe_of_ne_zero hz]
      simp only [OnePoint.coe_ne_infty, or_false, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, hwz⟩
        rw [OnePoint.coe_eq_coe] at hwz
        rw [hwz] at hw
        exact ⟨z, (re_inv_ge_twentyThree_div_twenty_iff.mp hw).1, rfl⟩
      · rintro ⟨w, hw, hwz⟩
        rw [OnePoint.coe_eq_coe] at hwz
        rw [hwz] at hw
        exact ⟨z⁻¹, re_inv_ge_twentyThree_div_twenty_iff.mpr ⟨hw, hz⟩, rfl⟩

/-- The closed disk $\overline{B}_{10/23}[10/23]$ is contained in $E_{\pi/12}$. -/
theorem closedBall_ten_div_twentyThree_subset_sternParabola :
    Metric.closedBall (10 / 23 : ℂ) (10 / 23) ⊆ sternParabola := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  set x : ℝ := z.re
  set y : ℝ := z.im
  set s : ℝ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hdisk : 0 ≤ (20 / 23) * x - x ^ 2 - y ^ 2 := by
    have hsq : ‖z - ((10 / 23 : ℝ) : ℂ)‖ ^ 2 ≤ (10 / 23) ^ 2 := by
      push_cast; nlinarith [norm_nonneg (z - 10 / 23)]
    rw [norm_sub_ofReal_sq] at hsq; dsimp [x, y]; linarith
  have hx0 : 0 ≤ x := by nlinarith
  have hy_bound : -(10 / 23 : ℝ) ≤ y := by
    have hy2 : y ^ 2 ≤ (10 / 23) ^ 2 := by nlinarith [sq_nonneg (x - 10 / 23)]
    nlinarith
  have hL : 0 ≤ (s / 2) * x + (1 / 2) * y + (2 + s) / 8 := by nlinarith
  refine mem_sternParabola_of_sq_le hL ?_
  set u : ℝ := x + 5 * s / 26 * y + 5 * s / 52 - 895 / 2392
  set v : ℝ := y + 5 / 62 + 7465 / 31372 * s
  set c : ℝ := 1493 / 11408 * s - 2589937 / 11544896
  have hid : ((s / 2) * x + (1 / 2) * y + (2 + s) / 8) ^ 2 - (x ^ 2 + y ^ 2) -
      (31 / 20) * ((20 / 23) * x - x ^ 2 - y ^ 2) =
      (13 / 10) * u ^ 2 + (341 / 520) * v ^ 2 + c := by
    dsimp [u, v, c]; ring_nf; rw [hs2]; ring
  have hc0 : 0 ≤ c := by
    dsimp [c]
    have hsqc : (2589937 : ℝ) ^ 2 ≤ (1510916 * s) ^ 2 := by rw [mul_pow, hs2]; norm_num
    nlinarith
  nlinarith [sq_nonneg u, sq_nonneg v]

/-- The inverted half-plane $\{\mathrm{Re}\,w \ge 23/20\}^{-1}$ is contained in $E_{\pi/12}$. -/
theorem parabolaSetDHalfPlaneInv_subset_sternParabola :
    parabolaSetDHalfPlaneInv ⊆ sternParabola := by
  rw [parabolaSetDHalfPlaneInv_eq_closedBall_diff_zero]
  exact Set.sdiff_subset.trans closedBall_ten_div_twentyThree_subset_sternParabola

/-- Open disk $\mathcal{E}_e = B_{0.35}(0.25)$. -/
noncomputable def parabolaSetE : Set ℂ := Metric.ball (1 / 4 : ℂ) (7 / 20)

theorem parabolaSetE_def : parabolaSetE = Metric.ball (1 / 4 : ℂ) (7 / 20) := rfl

@[simp, grind =]
theorem mem_parabolaSetE_iff {z : ℂ} : z ∈ parabolaSetE ↔ ‖z - 1 / 4‖ < 7 / 20 := by
  rw [parabolaSetE_def, Metric.mem_ball, dist_eq_norm]

/-- The closed disk $\overline{B}_{0.35}[0.25]$ is contained in $E_{\pi/12}$. -/
theorem closedBall_quarter_subset_sternParabola :
    Metric.closedBall (1 / 4 : ℂ) (7 / 20) ⊆ sternParabola := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  set x : ℝ := z.re
  set y : ℝ := z.im
  set s : ℝ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hdisk : 0 ≤ (7 / 20) ^ 2 - (x - 1 / 4) ^ 2 - y ^ 2 := by
    have hsq : ‖z - ((1 / 4 : ℝ) : ℂ)‖ ^ 2 ≤ (7 / 20) ^ 2 := by
      push_cast; nlinarith [norm_nonneg (z - 1 / 4)]
    rw [norm_sub_ofReal_sq] at hsq; dsimp [x, y]; linarith
  have hx_bound : -(1 / 10 : ℝ) ≤ x := by nlinarith [sq_nonneg y]
  have hy_bound : -(7 / 20 : ℝ) ≤ y := by nlinarith [sq_nonneg (x - 1 / 4)]
  have hs_le : s ≤ 2 := by nlinarith [hs2]
  have hL : 0 ≤ (s / 2) * x + (1 / 2) * y + (2 + s) / 8 := by nlinarith
  refine mem_sternParabola_of_sq_le hL ?_
  set u : ℝ := x - 7 / 20 + s / 10 + (s / 4) * (y + 1 / 10 + 3 * s / 10)
  set v : ℝ := y + 1 / 10 + 3 * s / 10
  set c : ℝ := 3 * s / 40 - 37 / 320
  have hid : ((s / 2) * x + (1 / 2) * y + (2 + s) / 8) ^ 2 - (x ^ 2 + y ^ 2) -
      (5 / 4) * ((7 / 20) ^ 2 - (x - 1 / 4) ^ 2 - y ^ 2) =
      u ^ 2 + (5 / 16) * v ^ 2 + c := by
    dsimp [u, v, c]
    have hs3 : s ^ 3 = 3 * s := by rw [pow_succ, hs2]
    have hs4 : s ^ 4 = 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
    ring_nf; rw [hs4, hs3, hs2]; ring
  have hc0 : 0 ≤ c := by
    dsimp [c]
    have hsqc : (37 : ℝ) ^ 2 ≤ (24 * s) ^ 2 := by rw [mul_pow, hs2]; norm_num
    nlinarith
  nlinarith [sq_nonneg u, sq_nonneg v]

/-- The open disk $\mathcal{E}_e = B_{0.35}(0.25)$ is contained in $E_{\pi/12}$. -/
theorem parabolaSetE_subset_sternParabola : parabolaSetE ⊆ sternParabola :=
  fun _ hz ↦ closedBall_quarter_subset_sternParabola (Metric.ball_subset_closedBall hz)

end Papers.arxiv_2511_03847
