module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqing Hou, Qihan Wang, Boyong Long,
   "Several generalized Bohr-type inequalities with two parameters", arXiv:2502.02828,
   https://arxiv.org/abs/2502.02828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Papers.arxiv_2502_02828.Lemmas
public import Papers.arxiv_2502_02828.PowerBohr

import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classical and One-Parameter Bohr-Type Inequalities (Section 1 Background)

This module formalizes under standard Lean axioms the background Bohr-type theorems stated in
Section 1 of Wanqing Hou, Qihan Wang, and Boyong Long, *Several generalized Bohr-type inequalities
with two parameters* (`arXiv:2502.02828`):

1. **Classical Bohr inequality**: $\sum_{n=0}^{\infty} |a_n| |z|^n \le 1$ for
   $|z| \le 1/3$, with sharp radius $1/3$.
2. **Kayumov--Ponnusamy Bohr--Rogosinski inequalities**:
   $|f(z)| + \sum_{k=1}^{\infty} |a_k| |z|^k \le 1$ for $|z| \le \sqrt{5} - 2$ (sharp) and
   $|f(z)|^2 + \sum_{k=1}^{\infty} |a_k| |z|^k \le 1$ for $|z| \le 1/3$ (sharp).
3. **Liu--Shang--Xu higher-derivative inequality**: for $N \ge 2$ and
   $f(z) = \sum_{k=N}^{\infty} a_k z^k$,
   $|f(z)| + \sum_{k=N}^{\infty} |f^{(k)}(z)/k!| |z|^k \le 1$ for $|z| \le R_N$, where $R_N$ is
   the unique positive root of $(1 + r)(1 - 2r)(1 - r)^{N-1} - 2r^N = 0$, together with a
   counterexample showing that $R_N$ is not sharp under the vanishing condition $a_0 = \cdots =
   a_{N-1} = 0$ (specifically, at $N = 2$ and $r = 19/50 > R_2$, the inequality still holds
   uniformly for all such functions).
4. **Wu--Wang--Long one-parameter Bohr inequality**: for $\lambda > 0$,
   $|f(z)| + \lambda \sum_{k=1}^{\infty} |a_k| |z|^k \le 1$ for $|z| \le R$, where $R \in (0, 1)$
   is the unique root of $2r\lambda(1 + r) - (1 - r)^2 = 0$, with sharp radius $R$.

## Main declarations

- `Papers.arxiv_2502_02828.classicalBohr_le_one`,
  `Papers.arxiv_2502_02828.classicalBohr_sharp`.
- `Papers.arxiv_2502_02828.kayumovPonnusamy_first_le_one`,
  `Papers.arxiv_2502_02828.kayumovPonnusamy_first_sharp`,
  `Papers.arxiv_2502_02828.kayumovPonnusamy_second_le_one`,
  `Papers.arxiv_2502_02828.kayumovPonnusamy_second_sharp`.
- `Papers.arxiv_2502_02828.liuShangXuPoly`,
  `Papers.arxiv_2502_02828.existsUnique_root_liuShangXuPoly`,
  `Papers.arxiv_2502_02828.liuShangXuRadius`,
  `Papers.arxiv_2502_02828.liuShangXuRadius_pos`,
  `Papers.arxiv_2502_02828.liuShangXuRadius_lt_half`,
  `Papers.arxiv_2502_02828.liuShangXuRadius_root`,
  `Papers.arxiv_2502_02828.liuShangXu_bohr_le_one`,
  `Papers.arxiv_2502_02828.not_liuShangXu_bohr_sharp_two`.
- `Papers.arxiv_2502_02828.wuWangLongRadius`,
  `Papers.arxiv_2502_02828.wuWangLongRadius_mem_Ioo`,
  `Papers.arxiv_2502_02828.wuWangLongRadius_root`,
  `Papers.arxiv_2502_02828.wuWangLongRadius_unique`,
  `Papers.arxiv_2502_02828.wuWangLong_bohr_le_one`,
  `Papers.arxiv_2502_02828.wuWangLong_bohr_sharp`.

## Source correspondence

In `main.tex` (Section 1, lines 72--125):

- Equation (1.1) (`\label{1.1}`, lines 72--76): `classicalBohr_le_one`, `classicalBohr_sharp`.
- Theorem 1.1 (`\label{theorem1.1}`, lines 99--105): `kayumovPonnusamy_first_le_one`,
  `kayumovPonnusamy_first_sharp`, `kayumovPonnusamy_second_le_one`,
  `kayumovPonnusamy_second_sharp`.
- Theorem 1.2 (`\label{theorem1.2}`, lines 108--113): `liuShangXuPoly`,
  `existsUnique_root_liuShangXuPoly`, `liuShangXuRadius`, `liuShangXuRadius_pos`,
  `liuShangXuRadius_lt_half`, `liuShangXuRadius_root`, `liuShangXuRadius_unique`,
  `liuShangXuPoly_nonneg_iff`, `liuShangXu_bohr_le_one`, and counterexample
  `not_liuShangXu_bohr_sharp_two`.
- Theorem 1.3 (`\label{theorem1.3}`, lines 115--125): `wuWangLongRadius`,
  `wuWangLongRadius_pos`, `wuWangLongRadius_lt_one`, `wuWangLongRadius_mem_Ioo`,
  `wuWangLongRadius_root`, `wuWangLongRadius_unique`, `wuWangLong_bohr_le_one`,
  `wuWangLong_bohr_sharp`.

## Formalization Notes

In `arXiv:2502.02828` (Section 1, Theorem 1.2, lines 108--113), the quoted statement asserts that
for $N \ge 2$ and analytic maps $f(z) = \sum_{k=N}^{\infty} a_k z^k$ with $|f(z)| < 1$ on
$\mathbb{D}$, the radius $R_N$ (the unique positive root of
$(1 + r)(1 - 2r)(1 - r)^{N-1} - 2r^N = 0$) is best possible for the inequality
$|f(z)| + \sum_{k=N}^{\infty} |f^{(k)}(z)/k!| r^k \le 1$. While the inequality holds for all
$|z| \le R_N$ (`liuShangXu_bohr_le_one`), $R_N$ is not sharp under the vanishing condition
$a_0 = \cdots = a_{N-1} = 0$: for $N = 2$ and $r = 19/50 > R_2$, every holomorphic map
$f : \mathbb{D} \to \mathbb{D}$ with $f(0) = f'(0) = 0$ still satisfies
$|f(z)| + \sum_{k=2}^{\infty} |f^{(k)}(z)/k!| |z|^k \le 1$ at $|z| = 19/50$
(`not_liuShangXu_bohr_sharp_two`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2502_02828

/-! ### Classical Bohr inequality -/

section ClassicalBohr

/-- **Classical Bohr inequality**: for every holomorphic function `f` on `Metric.ball (0 : ℂ) 1`
with `‖f w‖ < 1` throughout the unit disk and every `z : ℂ` with `‖z‖ ≤ 1 / 3`,
`∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n ≤ 1`. -/
theorem classicalBohr_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n ≤ 1 := by
  rw [← Complex.bohrMajorantSum_def]
  exact (isDiskSchur_of_forall_norm_lt_one hf hlt).bohrMajorantSum_le_one ⟨norm_nonneg z, hz⟩

/-- **Sharpness of the classical Bohr radius `1 / 3`**: for every `r ∈ (1 / 3, 1)`, there exist a
holomorphic strict self-map `f` of `Metric.ball (0 : ℂ) 1` and a point `z` with `‖z‖ = r` such that
`1 < ∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n`. -/
theorem classicalBohr_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n := by
  have hr0 : 0 ≤ r := by linarith [hr.1]
  obtain ⟨a, _, hf_schur, hmaps, hgt⟩ := Complex.exists_diskMoebiusAdd_one_lt_bohrMajorantSum hr
  refine ⟨Complex.diskMoebiusAdd a, (r : ℂ), hf_schur.differentiableOn,
    fun w hw ↦ mem_ball_zero_iff.mp (hmaps hw),
    by rw [Complex.norm_real, Real.norm_of_nonneg hr0], ?_⟩
  simpa [Complex.bohrMajorantSum_def, Complex.norm_real, Real.norm_of_nonneg hr0] using hgt

end ClassicalBohr

/-! ### Kayumov--Ponnusamy Bohr--Rogosinski inequalities -/

section KayumovPonnusamy

/-- **Kayumov--Ponnusamy first Bohr--Rogosinski inequality**: for every holomorphic function `f` on
`Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` throughout the unit disk and every `z : ℂ` with
`‖z‖ ≤ Real.sqrt 5 - 2`,
`‖f z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1`. -/
theorem kayumovPonnusamy_first_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ Real.sqrt 5 - 2) :
    ‖f z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1 := by
  have h := powerBohr_le_one hf hlt (Or.inl isPowerBohrRegimeI_one_one)
    (by rwa [powerBohrRadius_one_one])
  simpa using h

/-- **Sharpness of `Real.sqrt 5 - 2` in the first Kayumov--Ponnusamy inequality**: for every
`r ∈ (Real.sqrt 5 - 2, 1)`, there exist a holomorphic strict self-map `f` of `Metric.ball (0 : ℂ) 1`
and a point `z` with `‖z‖ = r` violating the inequality. -/
theorem kayumovPonnusamy_first_sharp {r : ℝ} (hr : r ∈ Set.Ioo (Real.sqrt 5 - 2) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) := by
  obtain ⟨f, z, hf, hlt, hz, hgt⟩ :=
    powerBohr_sharp (Or.inl isPowerBohrRegimeI_one_one) (by rwa [powerBohrRadius_one_one])
  exact ⟨f, z, hf, hlt, hz, by simpa using hgt⟩

/-- **Kayumov--Ponnusamy second Bohr--Rogosinski inequality**: for every holomorphic function `f`
on `Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` throughout the unit disk and every `z : ℂ` with
`‖z‖ ≤ 1 / 3`,
`‖f z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1`. -/
theorem kayumovPonnusamy_second_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖f z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1 := by
  set r : ℝ := ‖z‖
  set a : ℝ := ‖f 0‖
  have hr_lt : r < 1 := by linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr_lt
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := hlt 0 (mem_ball_self one_pos)
  rcases eq_or_lt_of_le (norm_nonneg z) with hr0 | hr_pos
  · have hr0' : r = 0 := hr0.symm
    have hsum0 : (∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) = 0 := by
      simp [hr0']
    have hfz0 : f z = f 0 := by
      have hz0 : z = 0 := norm_eq_zero.mp hr0.symm
      rw [hz0]
    change ‖f z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤ 1
    rw [hsum0, add_zero, hfz0]
    nlinarith
  · have hpick : ‖f z‖ ≤ (a + r) / (1 + a * r) := by
      simpa [add_comm, a, r] using schwarzPick_norm_le hf hlt hz_ball
    have hsq_le : ‖f z‖ ^ 2 ≤ ((a + r) / (1 + a * r)) ^ 2 := by
      nlinarith [norm_nonneg (f z)]
    have hschur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
    have hsum_f : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1)) :=
      summable_norm_taylorCoeffZero_succ_mul_pow hf hr_lt
    have hgeom : Summable (fun k : ℕ ↦ ((1 - a ^ 2) * r) * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left ((1 - a ^ 2) * r)
    have htail_le :
        ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤
          (1 - a ^ 2) * (r / (1 - r)) := by
      refine (hsum_f.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
      · have hw := wiener_taylorCoeffZero_le hschur (Nat.le_add_left 1 k)
        rw [Complex.taylorCoeffZero_zero] at hw
        exact (mul_le_mul_of_nonneg_right hw (pow_nonneg hr_pos.le (k + 1))).trans_eq
          (by rw [pow_succ']; ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, ← div_eq_mul_inv]
        ring
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have h1ar_pos : 0 < 1 + a * r := by positivity
    have hden_pos : 0 < (1 - r) * (1 + a * r) ^ 2 := by positivity
    have h1a2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith
    have har_le : 1 + a * r ≤ 1 + r := by nlinarith
    have hpoly_nonpos : r * (1 + a * r) ^ 2 - (1 - r) * (1 - r ^ 2) ≤ 0 := by
      have hsq : (1 + a * r) ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
      nlinarith [sq_nonneg r, sq_nonneg (1 / 3 - r)]
    have hbound : ((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r / (1 - r)) ≤ 1 := by
      rw [← sub_nonpos]
      have hid : (((a + r) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * (r / (1 - r)) - 1) *
          ((1 - r) * (1 + a * r) ^ 2) =
          (1 - a ^ 2) * (r * (1 + a * r) ^ 2 - (1 - r) * (1 - r ^ 2)) := by
        field_simp [h1r_pos.ne', h1ar_pos.ne']
        ring
      exact nonpos_of_mul_nonpos_left
        (hid.symm ▸ mul_nonpos_of_nonneg_of_nonpos h1a2_nn hpoly_nonpos) hden_pos
    linarith

/-- **Sharpness of `1 / 3` in the second Kayumov--Ponnusamy inequality**: for every
`r ∈ (1 / 3, 1)`, there exist a holomorphic strict self-map `f` of `Metric.ball (0 : ℂ) 1` and a
point `z` with `‖z‖ = r` violating the quadratic Bohr--Rogosinski inequality. -/
theorem kayumovPonnusamy_second_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ‖f z‖ ^ 2 + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := hr.2
  let br : ℝ → ℝ := fun a ↦ r * (1 + a * r) ^ 2 - (1 - a * r) * (1 - r ^ 2)
  have hcont : ContinuousAt br 1 := by
    dsimp [br]
    fun_prop
  have hbr1 : 0 < br 1 := by
    have heq : br 1 = (1 + r) * (3 * r - 1) := by
      dsimp [br]
      ring
    rw [heq]
    nlinarith [hr.1]
  have hmem : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < br a :=
    hmem.and ((hcont.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hbr1))
  obtain ⟨a, ha, hbra⟩ := hev.exists
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  refine ⟨Complex.diskMoebiusSub a, -(r : ℂ),
    (Complex.isDiskSchur_diskMoebiusSub ⟨ha_oo.1.le, ha_oo.2.le⟩).differentiableOn,
    fun w hw ↦ mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebiusSub ha_oo hw), ?_, ?_⟩
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  · have hz_norm : ‖-(r : ℂ)‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h1ar_pos : 0 < 1 + a * r := by nlinarith [ha.1, hr0]
    have h1ar_sub_pos : 0 < 1 - a * r := by nlinarith [ha.2, hr1]
    have har_pos : 0 < a + r := by linarith [ha.1]
    have hfz_norm : ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ = (a + r) / (1 + a * r) := by
      rw [Complex.diskMoebiusSub_apply, sub_neg_eq_add, mul_neg, sub_neg_eq_add]
      have hcast : ((a : ℂ) + (r : ℂ)) / (1 + (a : ℂ) * (r : ℂ)) =
          (((a + r) / (1 + a * r) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg har_pos.le h1ar_pos.le)]
    have har_lt : a * r < 1 := by nlinarith [ha.2, hr1]
    have hterm :
        (fun k : ℕ ↦ ‖Complex.taylorCoeffZero (Complex.diskMoebiusSub a) (k + 1)‖ *
          ‖-(r : ℂ)‖ ^ (k + 1)) = fun k : ℕ ↦ ((1 - a ^ 2) * r) * (a * r) ^ k := by
      ext k
      rw [hz_norm, Complex.norm_taylorCoeffZero_diskMoebiusSub_succ ha_oo (Nat.le_add_left 1 k),
        Nat.add_sub_cancel, abs_of_nonneg ha.1.le, pow_succ', mul_pow]
      ring
    rw [hfz_norm, hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (mul_nonneg ha.1.le hr0.le) har_lt, ← div_eq_mul_inv, ← sub_pos]
    have hden_pos : 0 < (1 - a * r) * (1 + a * r) ^ 2 := by positivity
    have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    have hid : (((a + r) / (1 + a * r)) ^ 2 + ((1 - a ^ 2) * r) / (1 - a * r) - 1) *
        ((1 - a * r) * (1 + a * r) ^ 2) = (1 - a ^ 2) * br a := by
      dsimp [br]
      field_simp [h1ar_sub_pos.ne', h1ar_pos.ne']
      ring
    exact pos_of_mul_pos_left (hid.symm ▸ mul_pos h1a2_pos hbra) hden_pos.le

end KayumovPonnusamy

/-! ### Liu--Shang--Xu higher-derivative inequality and sharpness counterexample -/

section LiuShangXu

/-- The defining polynomial $(1 + r)(1 - 2r)(1 - r)^{N-1} - 2r^N$ of the radius $R_N$ in
Liu--Shang--Xu's higher-derivative Bohr inequality. -/
noncomputable def liuShangXuPoly (N : ℕ) (r : ℝ) : ℝ :=
  (1 + r) * (1 - 2 * r) * (1 - r) ^ (N - 1) - 2 * r ^ N

/-- Explicit function-level formula for `liuShangXuPoly`. -/
theorem liuShangXuPoly_def (N : ℕ) :
    liuShangXuPoly N = fun r : ℝ ↦ (1 + r) * (1 - 2 * r) * (1 - r) ^ (N - 1) - 2 * r ^ N := by
  rfl

/-- Pointwise evaluation of `liuShangXuPoly`. -/
@[simp, grind =] theorem liuShangXuPoly_apply (N : ℕ) (r : ℝ) :
    liuShangXuPoly N r = (1 + r) * (1 - 2 * r) * (1 - r) ^ (N - 1) - 2 * r ^ N := by
  rfl

/-- Strict antitonicity of `liuShangXuPoly N` on `[0, 1 / 2]` for every `N ≥ 2`. -/
theorem strictAntiOn_liuShangXuPoly {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (liuShangXuPoly N) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [liuShangXuPoly_apply, liuShangXuPoly_apply]
  have hquad_lt : (1 + r₂) * (1 - 2 * r₂) < (1 + r₁) * (1 - 2 * r₁) := by
    have hdiff : (1 + r₁) * (1 - 2 * r₁) - (1 + r₂) * (1 - 2 * r₂) =
        (r₂ - r₁) * (1 + 2 * (r₁ + r₂)) := by ring
    have hpos : 0 < (r₂ - r₁) * (1 + 2 * (r₁ + r₂)) :=
      mul_pos (sub_pos.mpr hlt) (by linarith [hr₁.1, hr₂.1])
    linarith
  have hquad_nn : 0 ≤ (1 + r₂) * (1 - 2 * r₂) :=
    mul_nonneg (by linarith [hr₂.1]) (by linarith [hr₂.2])
  have hpow_le : (1 - r₂) ^ (N - 1) ≤ (1 - r₁) ^ (N - 1) :=
    pow_le_pow_left₀ (by linarith [hr₂.2]) (by linarith) (N - 1)
  have hpow_pos : 0 < (1 - r₁) ^ (N - 1) := pow_pos (by linarith [hr₁.2]) (N - 1)
  have hfirst_lt :
      (1 + r₂) * (1 - 2 * r₂) * (1 - r₂) ^ (N - 1) <
        (1 + r₁) * (1 - 2 * r₁) * (1 - r₁) ^ (N - 1) := by
    calc (1 + r₂) * (1 - 2 * r₂) * (1 - r₂) ^ (N - 1)
        ≤ (1 + r₂) * (1 - 2 * r₂) * (1 - r₁) ^ (N - 1) :=
          mul_le_mul_of_nonneg_left hpow_le hquad_nn
      _ < (1 + r₁) * (1 - 2 * r₁) * (1 - r₁) ^ (N - 1) :=
          mul_lt_mul_of_pos_right hquad_lt hpow_pos
  have hrpow_lt : r₁ ^ N < r₂ ^ N := pow_lt_pow_left₀ hlt hr₁.1 (by omega)
  linarith

/-- On `[1 / 2, 1]`, `liuShangXuPoly N r < 0` for every `N ≥ 2`. -/
theorem liuShangXuPoly_neg_of_half_le {N : ℕ} (_hN : 2 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1) : liuShangXuPoly N r < 0 := by
  rw [liuShangXuPoly_apply]
  have h1 : (1 + r) * (1 - 2 * r) * (1 - r) ^ (N - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.1]) (by linarith [hr.1]))
      (pow_nonneg (by linarith [hr.2]) _)
  have h2 : 0 < 2 * r ^ N := mul_pos two_pos (pow_pos (by linarith [hr.1]) N)
  linarith

/-- For every `N ≥ 2`, `liuShangXuPoly N` has a unique positive root in `(0, 1)`. -/
theorem existsUnique_root_liuShangXuPoly {N : ℕ} (hN : 2 ≤ N) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ liuShangXuPoly N r = 0 := by
  have hcont : ContinuousOn (liuShangXuPoly N) (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hc : Continuous (liuShangXuPoly N) := by
      rw [liuShangXuPoly_def]
      fun_prop
    exact hc.continuousOn
  have h0_val : liuShangXuPoly N 0 = 1 := by
    rw [liuShangXuPoly_apply]
    simp [zero_pow (show N ≠ 0 by omega)]
  have hhalf_val : liuShangXuPoly N (1 / 2) = -2 * (1 / 2 : ℝ) ^ N := by
    rw [liuShangXuPoly_apply]
    ring
  have h0_mem : (0 : ℝ) ∈ Set.Icc (liuShangXuPoly N (1 / 2)) (liuShangXuPoly N 0) := by
    rw [h0_val, hhalf_val]
    refine ⟨?_, zero_le_one⟩
    have : 0 < (1 / 2 : ℝ) ^ N := by positivity
    linarith
  obtain ⟨r, hr_icc, hr_root⟩ := intermediate_value_Icc' (by norm_num) hcont h0_mem
  have hr0 : 0 < r := by
    rcases eq_or_lt_of_le hr_icc.1 with rfl | hpos
    · linarith [h0_val]
    · exact hpos
  have hr_half : r < 1 / 2 := by
    rcases eq_or_lt_of_le hr_icc.2 with rfl | hlt
    · have : 0 < (1 / 2 : ℝ) ^ N := by positivity
      linarith [hhalf_val]
    · exact hlt
  refine ⟨r, ⟨⟨hr0, by linarith⟩, hr_root⟩, ?_⟩
  intro s ⟨hs_ioo, hs_root⟩
  have hs_le_half : s ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    linarith [liuShangXuPoly_neg_of_half_le hN ⟨hgt.le, hs_ioo.2.le⟩]
  exact (strictAntiOn_liuShangXuPoly hN).injOn ⟨hs_ioo.1.le, hs_le_half⟩ hr_icc
    (hs_root.trans hr_root.symm)

/-- The Liu--Shang--Xu radius $R_N$ for `N ≥ 2` (defaulting to `0` for `N < 2`), defined as the
unique positive root in `(0, 1)` of `(1 + r)(1 - 2r)(1 - r)^{N-1} - 2r^N = 0`. -/
noncomputable def liuShangXuRadius (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then (existsUnique_root_liuShangXuPoly hN).exists.choose else 0

/-- Positivity of `liuShangXuRadius N` for `N ≥ 2`. -/
theorem liuShangXuRadius_pos {N : ℕ} (hN : 2 ≤ N) : 0 < liuShangXuRadius N := by
  simp only [liuShangXuRadius, hN, ↓reduceDIte]
  exact (existsUnique_root_liuShangXuPoly hN).exists.choose_spec.1.1

/-- Upper bound `liuShangXuRadius N < 1` for `N ≥ 2`. -/
theorem liuShangXuRadius_lt_one {N : ℕ} (hN : 2 ≤ N) : liuShangXuRadius N < 1 := by
  simp only [liuShangXuRadius, hN, ↓reduceDIte]
  exact (existsUnique_root_liuShangXuPoly hN).exists.choose_spec.1.2

/-- Defining root identity `liuShangXuPoly N (liuShangXuRadius N) = 0` for `N ≥ 2`. -/
theorem liuShangXuRadius_root {N : ℕ} (hN : 2 ≤ N) :
    liuShangXuPoly N (liuShangXuRadius N) = 0 := by
  simp only [liuShangXuRadius, hN, ↓reduceDIte]
  exact (existsUnique_root_liuShangXuPoly hN).exists.choose_spec.2

/-- Sharp upper bound `liuShangXuRadius N < 1 / 2` for `N ≥ 2`. -/
theorem liuShangXuRadius_lt_half {N : ℕ} (hN : 2 ≤ N) : liuShangXuRadius N < 1 / 2 := by
  by_contra hge
  push Not at hge
  have hneg := liuShangXuPoly_neg_of_half_le hN ⟨hge, (liuShangXuRadius_lt_one hN).le⟩
  linarith [liuShangXuRadius_root hN]

/-- Uniqueness characterization of `liuShangXuRadius N` among roots in `(0, 1)` for `N ≥ 2`. -/
theorem liuShangXuRadius_unique {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : liuShangXuPoly N r = 0) : r = liuShangXuRadius N := by
  simp only [liuShangXuRadius, hN, ↓reduceDIte]
  exact (existsUnique_root_liuShangXuPoly hN).unique ⟨hr, hroot⟩
    (existsUnique_root_liuShangXuPoly hN).exists.choose_spec

/-- Sign equivalence on `[0, 1 / 2)` for `liuShangXuPoly N`:
`0 ≤ liuShangXuPoly N r ↔ r ≤ liuShangXuRadius N`. -/
theorem liuShangXuPoly_nonneg_iff {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    0 ≤ liuShangXuPoly N r ↔ r ≤ liuShangXuRadius N := by
  have hanti := strictAntiOn_liuShangXuPoly hN
  have hR_mem : liuShangXuRadius N ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨(liuShangXuRadius_pos hN).le, (liuShangXuRadius_lt_half hN).le⟩
  have hr_mem : r ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hr.1, hr.2.le⟩
  constructor
  · intro hnn
    by_contra hgt
    push Not at hgt
    have hlt := hanti hR_mem hr_mem hgt
    linarith [liuShangXuRadius_root hN]
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [liuShangXuRadius_root hN]
    · have hlt' := hanti hr_mem hR_mem hlt
      linarith [liuShangXuRadius_root hN]

/-- **Liu--Shang--Xu higher-derivative Bohr inequality**: for every integer `N ≥ 2`, every
holomorphic function `f` on `Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` on `Metric.ball (0 : ℂ) 1`
and `iteratedDeriv k f 0 = 0` for all `k < N`, and every `z : ℂ` with
`‖z‖ ≤ liuShangXuRadius N`,
`‖f z‖ + ∑' k : ℕ, ‖iteratedDeriv (k + N) f z / (k + N)!‖ * ‖z‖ ^ (k + N) ≤ 1`. -/
theorem liuShangXu_bohr_le_one {N : ℕ} (hN : 2 ≤ N) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1)
    (hvan : ∀ k < N, iteratedDeriv k f 0 = 0)
    {z : ℂ} (hz : ‖z‖ ≤ liuShangXuRadius N) :
    ‖f z‖ + ∑' k : ℕ,
      ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ * ‖z‖ ^ (k + N) ≤ 1 := by
  set r : ℝ := ‖z‖
  have hR_lt : liuShangXuRadius N < 1 / 2 := liuShangXuRadius_lt_half hN
  have hr_half : r < 1 / 2 := hz.trans_lt hR_lt
  have hr1 : r < 1 := by linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  rcases eq_or_lt_of_le (norm_nonneg z) with hr0 | hr_pos
  · have hr0' : r = 0 := hr0.symm
    have hsum0 : (∑' k : ℕ,
        ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ * r ^ (k + N)) = 0 := by
      simp [hr0', show N ≠ 0 by omega]
    have hfz0 : f z = 0 := by
      have hz0 : z = 0 := norm_eq_zero.mp hr0.symm
      rw [hz0]
      simpa using hvan 0 (by omega)
    change ‖f z‖ +
        ∑' k : ℕ, ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ * r ^ (k + N) ≤ 1
    rw [hsum0, add_zero, hfz0, norm_zero]
    exact zero_le_one
  · have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h12r_pos : 0 < 1 - 2 * r := by linarith
    have h1pr_pos : 0 < 1 + r := by linarith
    have hq0 : 0 ≤ r / (1 - r) := div_nonneg hr_pos.le h1r_pos.le
    have hq1 : r / (1 - r) < 1 := (div_lt_one h1r_pos).mpr (by linarith)
    set C : ℝ := (1 - ‖f z‖ ^ 2) / (1 + r) * (r / (1 - r)) ^ N
    have hsum_f : Summable (fun k : ℕ ↦
        ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ * r ^ (k + N)) := by
      have hfull := summable_norm_iteratedDeriv_div_factorial_mul_pow hf hlt hr_half
      have hshift := (summable_nat_add_iff (N - 1)).mpr hfull
      refine hshift.congr fun k ↦ ?_
      have hk_eq : k + (N - 1) + 1 = k + N := by omega
      change ‖iteratedDeriv (k + (N - 1) + 1) f z /
          ((k + (N - 1) + 1).factorial : ℂ)‖ * r ^ (k + (N - 1) + 1) =
        ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ * r ^ (k + N)
      rw [hk_eq]
    have hgeom : Summable (fun k : ℕ ↦ C * (r / (1 - r)) ^ k) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left C
    have hschur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
    have htail_le :
        ∑' k : ℕ, ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ * r ^ (k + N) ≤
          r ^ N / ((1 + r) * (1 - 2 * r) * (1 - r) ^ (N - 1)) * (1 - ‖f z‖ ^ 2) := by
      refine (hsum_f.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
      · have hdp := daiPan_iteratedDeriv_div_factorial_le hschur (Nat.le_add_left 1 (k + N - 1))
          hz_ball
        have hk_eq : k + N - 1 + 1 = k + N := by omega
        rw [hk_eq] at hdp
        change ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ ≤
          (1 - ‖f z‖ ^ 2) / ((1 - r) ^ (k + N) * (1 + r)) at hdp
        have hmul := mul_le_mul_of_nonneg_right hdp (pow_nonneg hr_pos.le (k + N))
        refine hmul.trans_eq ?_
        dsimp [C]
        change (1 - ‖f z‖ ^ 2) / ((1 - r) ^ (k + N) * (1 + r)) * r ^ (k + N) =
          (1 - ‖f z‖ ^ 2) / (1 + r) * (r / (1 - r)) ^ N * (r / (1 - r)) ^ k
        rw [pow_add r k N, pow_add (1 - r) k N, div_pow, div_pow]
        field_simp [h1r_pos.ne', h1pr_pos.ne']
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        dsimp [C]
        have hsub : 1 - r / (1 - r) = (1 - 2 * r) / (1 - r) := by
          field_simp [h1r_pos.ne']
          ring
        have hpow_N : (1 - r) ^ N = (1 - r) ^ (N - 1) * (1 - r) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
        rw [hsub, inv_div, div_pow, hpow_N]
        field_simp [h1r_pos.ne', h1pr_pos.ne', h12r_pos.ne']
    set A : ℝ := r ^ N / ((1 + r) * (1 - 2 * r) * (1 - r) ^ (N - 1))
    have hdenA_pos : 0 < (1 + r) * (1 - 2 * r) * (1 - r) ^ (N - 1) := by positivity
    have hA_nn : 0 ≤ A := div_nonneg (pow_nonneg hr_pos.le N) hdenA_pos.le
    have hpoly_nn : 0 ≤ liuShangXuPoly N r :=
      (liuShangXuPoly_nonneg_iff hN ⟨hr_pos.le, hr_half⟩).mpr hz
    rw [liuShangXuPoly_apply] at hpoly_nn
    have hA_le : A ≤ 1 / 2 := by
      dsimp [A]
      rw [div_le_div_iff₀ hdenA_pos two_pos]
      linarith
    have hfz_le : ‖f z‖ ≤ r ^ N :=
      hschur.norm_le_pow_of_iteratedDeriv_zero_eq_zero hvan hz_ball
    have hrN_le1 : r ^ N ≤ 1 := pow_le_one₀ hr_pos.le hr1.le
    have hmono := monotoneOn_phiAux_of_nonneg (p := 1) (by norm_num) ⟨hA_nn, hA_le⟩
    have hphi_le : phiAux 1 A ‖f z‖ ≤ phiAux 1 A (r ^ N) :=
      hmono ⟨norm_nonneg _, (hlt z hz_ball).le⟩ ⟨pow_nonneg hr_pos.le N, hrN_le1⟩ hfz_le
    have hstep1 : ‖f z‖ +
        ∑' k : ℕ, ‖iteratedDeriv (k + N) f z / ((k + N).factorial : ℂ)‖ * r ^ (k + N) ≤
          phiAux 1 A ‖f z‖ := by
      rw [phiAux_apply, Real.rpow_one]
      dsimp [A]
      linarith
    have hstep2 : phiAux 1 A (r ^ N) ≤ 1 := by
      rw [phiAux_apply, Real.rpow_one]
      have h1rN : 0 ≤ 1 - (r ^ N) ^ 2 := by nlinarith [pow_nonneg hr_pos.le N]
      nlinarith [sq_nonneg (1 - r ^ N)]
    exact hstep1.trans (hphi_le.trans hstep2)

/-- **Counterexample to sharpness in Theorem 1.2 (`N = 2`, `r = 19 / 50`)**:
`liuShangXuRadius 2 < 19 / 50`, yet for *every* holomorphic map `f` on `Metric.ball (0 : ℂ) 1`
with `‖f w‖ < 1` on `Metric.ball (0 : ℂ) 1` and `f 0 = deriv f 0 = 0`, and *every* `z : ℂ` with
`‖z‖ = 19 / 50`, the inequality
`‖f z‖ + ∑' k : ℕ, ‖iteratedDeriv (k + 2) f z / (k + 2)!‖ * ‖z‖ ^ (k + 2) ≤ 1` still holds. -/
theorem not_liuShangXu_bohr_sharp_two :
    liuShangXuRadius 2 < 19 / 50 ∧
      ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball 0 1) →
        (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        (∀ k < 2, iteratedDeriv k f 0 = 0) →
        ∀ {z : ℂ}, ‖z‖ = 19 / 50 →
          ‖f z‖ + ∑' k : ℕ,
            ‖iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℂ)‖ * ‖z‖ ^ (k + 2) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hge
    push Not at hge
    have hnn := (liuShangXuPoly_nonneg_iff (by norm_num)
      (r := 19 / 50) (by norm_num)).mpr hge
    rw [liuShangXuPoly_apply] at hnn
    norm_num at hnn
  · intro f hf hlt hvan z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz]
      norm_num
    have hschur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
    have hfz_le : ‖f z‖ ≤ (19 / 50 : ℝ) ^ 2 := by
      simpa [hz] using hschur.norm_le_pow_of_iteratedDeriv_zero_eq_zero hvan hz_ball
    have hsum_f : Summable (fun k : ℕ ↦
        ‖iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℂ)‖ * (19 / 50 : ℝ) ^ (k + 2)) := by
      have hfull := summable_norm_iteratedDeriv_div_factorial_mul_pow hf hlt
        (by rw [hz]; norm_num)
      have hshift := (summable_nat_add_iff 1).mpr hfull
      refine hshift.congr fun k ↦ ?_
      have hk_eq : k + 1 + 1 = k + 2 := by omega
      simp [hz, hk_eq]
    have hgeom : Summable (fun k : ℕ ↦ ((18050 : ℝ) / 66309) * (19 / 31 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail_le :
        ∑' k : ℕ, ‖iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℂ)‖ * (19 / 50 : ℝ) ^ (k + 2) ≤
          9025 / 12834 := by
      refine (hsum_f.tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
      · have hdp := daiPan_iteratedDeriv_div_factorial_le hschur (Nat.le_add_left 1 (k + 1)) hz_ball
        have hk_eq : k + 1 + 1 = k + 2 := by omega
        rw [hk_eq, hz] at hdp
        change ‖iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℂ)‖ ≤
          (1 - ‖f z‖ ^ 2) / ((1 - (19 / 50 : ℝ)) ^ (k + 2) * (1 + (19 / 50 : ℝ))) at hdp
        have h1fz : 1 - ‖f z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f z)]
        have hden_pos : 0 < (1 - (19 / 50 : ℝ)) ^ (k + 2) * (1 + (19 / 50 : ℝ)) := by positivity
        have hdp' : ‖iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℂ)‖ ≤
            1 / ((1 - (19 / 50 : ℝ)) ^ (k + 2) * (1 + (19 / 50 : ℝ))) :=
          hdp.trans (div_le_div_of_nonneg_right h1fz hden_pos.le)
        have hmul := mul_le_mul_of_nonneg_right hdp' (by norm_num : (0 : ℝ) ≤ (19 / 50) ^ (k + 2))
        refine hmul.trans_eq ?_
        rw [pow_add (19 / 50 : ℝ) k 2, pow_add (1 - (19 / 50 : ℝ)) k 2,
          show 1 - (19 / 50 : ℝ) = 31 / 50 by norm_num,
          show 1 + (19 / 50 : ℝ) = 69 / 50 by norm_num, div_pow, div_pow, div_pow, div_pow, div_pow]
        field_simp
        norm_num
      · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    change ‖f z‖ + ∑' k : ℕ,
      ‖iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℂ)‖ * ‖z‖ ^ (k + 2) ≤ 1
    rw [hz]
    linarith

end LiuShangXu

/-! ### Wu--Wang--Long one-parameter Bohr inequality -/

section WuWangLong

/-- The sharp Wu--Wang--Long one-parameter Bohr radius $R(\lambda) = R_{\lambda, 1}$ for
$\lambda > 0$, defined as the unique root in `(0, 1)` of $2 r \lambda (1 + r) - (1 - r)^2 = 0$. -/
noncomputable def wuWangLongRadius (lam : ℝ) : ℝ := powerBohrRadius lam 1

/-- Explicit function-level formula for `wuWangLongRadius`. -/
theorem wuWangLongRadius_def : wuWangLongRadius = fun lam : ℝ ↦ powerBohrRadius lam 1 := by rfl

/-- Pointwise evaluation of `wuWangLongRadius`. -/
@[simp, grind =] theorem wuWangLongRadius_apply (lam : ℝ) :
    wuWangLongRadius lam = powerBohrRadius lam 1 := by rfl

/-- Positivity of `wuWangLongRadius lam` for `0 < lam`. -/
theorem wuWangLongRadius_pos {lam : ℝ} (hlam : 0 < lam) : 0 < wuWangLongRadius lam :=
  powerBohrRadius_pos hlam zero_lt_one

/-- Upper bound `wuWangLongRadius lam < 1` for `0 < lam`. -/
theorem wuWangLongRadius_lt_one {lam : ℝ} (hlam : 0 < lam) : wuWangLongRadius lam < 1 :=
  powerBohrRadius_lt_one hlam zero_lt_one

/-- Membership `wuWangLongRadius lam ∈ (0, 1)` for `0 < lam`. -/
theorem wuWangLongRadius_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    wuWangLongRadius lam ∈ Set.Ioo (0 : ℝ) 1 :=
  powerBohrRadius_mem_Ioo hlam zero_lt_one

/-- Defining equation `2 * r * lam * (1 + r) - (1 - r) ^ 2 = 0` satisfied by
`r = wuWangLongRadius lam` for `0 < lam`. -/
theorem wuWangLongRadius_root {lam : ℝ} (hlam : 0 < lam) :
    2 * wuWangLongRadius lam * lam * (1 + wuWangLongRadius lam) -
      (1 - wuWangLongRadius lam) ^ 2 = 0 := by
  simpa [wuWangLongRadius_apply] using powerBohrRadius_root hlam zero_lt_one

/-- Uniqueness of `wuWangLongRadius lam` as the root in `(0, 1)` of
`2 * r * lam * (1 + r) - (1 - r) ^ 2 = 0` for `0 < lam`. -/
theorem wuWangLongRadius_unique {lam r : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : 2 * r * lam * (1 + r) - (1 - r) ^ 2 = 0) :
    r = wuWangLongRadius lam := by
  set R : ℝ := wuWangLongRadius lam
  have hR : R ∈ Set.Ioo (0 : ℝ) 1 := wuWangLongRadius_mem_Ioo hlam
  have hR_root := wuWangLongRadius_root hlam
  have hdiff : (2 * r * lam * (1 + r) - (1 - r) ^ 2) -
      (2 * R * lam * (1 + R) - (1 - R) ^ 2) =
      (r - R) * (2 * lam * (1 + r + R) + (2 - r - R)) := by ring
  have hfac_pos : 0 < 2 * lam * (1 + r + R) + (2 - r - R) := by
    nlinarith [hr.1, hr.2, hR.1, hR.2]
  rw [hroot, hR_root, sub_self, zero_eq_mul] at hdiff
  exact sub_eq_zero.mp (hdiff.resolve_right hfac_pos.ne')

/-- **Wu--Wang--Long one-parameter Bohr inequality**: for every holomorphic function `f` on
`Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` throughout the unit disk, every `lam > 0`, and every
`z : ℂ` with `‖z‖ ≤ wuWangLongRadius lam`,
`‖f z‖ + lam * ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1`. -/
theorem wuWangLong_bohr_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {lam : ℝ} (hlam : 0 < lam) {z : ℂ}
    (hz : ‖z‖ ≤ wuWangLongRadius lam) :
    ‖f z‖ + lam * ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1 := by
  have hI : IsPowerBohrRegimeI 1 lam := isPowerBohrRegimeI_iff.mpr ⟨zero_lt_one, le_rfl, hlam⟩
  have h := powerBohr_le_one hf hlt (Or.inl hI) (by simpa [wuWangLongRadius_apply] using hz)
  simpa using h

/-- **Sharpness of `wuWangLongRadius lam` in the Wu--Wang--Long inequality**: for every `lam > 0`
and every `r ∈ (wuWangLongRadius lam, 1)`, there exist a holomorphic strict self-map `f` of
`Metric.ball (0 : ℂ) 1` and a point `z` with `‖z‖ = r` violating the inequality. -/
theorem wuWangLong_bohr_sharp {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (wuWangLongRadius lam) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + lam * ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * ‖z‖ ^ (k + 1) := by
  have hI : IsPowerBohrRegimeI 1 lam := isPowerBohrRegimeI_iff.mpr ⟨zero_lt_one, le_rfl, hlam⟩
  obtain ⟨f, z, hf, hlt, hz, hgt⟩ :=
    powerBohr_sharp (Or.inl hI) (by simpa [wuWangLongRadius_apply] using hr)
  exact ⟨f, z, hf, hlt, hz, by simpa using hgt⟩

end WuWangLong

end Papers.arxiv_2502_02828
