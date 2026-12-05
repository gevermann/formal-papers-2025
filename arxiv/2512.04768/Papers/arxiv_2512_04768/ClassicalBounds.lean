module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04768.Defs
public import Papers.arxiv_2512_04768.AlgebraicOptimaBase

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Bohr, Rogosinski, Bohr–Rogosinski, and Area-Bohr Bounds (Section 1)

This module formalizes the Section 1 complex-analytic inequalities and sharpness results up through
Theorem E from `arXiv:2512.04768` under standard Lean axioms:

1. **Classical Bohr inequality**: sharp $1/3$ bound on $H^\infty(\mathbb{D})$ and
   `Complex.IsDiskSchur`, plus the exact characterization
   `‖diskMoebiusSub a‖_∞ < bohrMajorantSum (diskMoebiusSub a) r ↔ 1 / (1 + 2 * a) < r`.
2. **Tomić and Ponnusamy Section 1 remarks**: the $1/2$ radius for $f(0) = 0$, the sharp $1/2$
   radius for $|a_0|^2 + B_1(f, r) \le 1$, and the sharp $\sqrt{5} - 2$ radius for
   $|f(z)| + B_1(f, r) \le 1$.
3. **Theorem A**: Rogosinski's partial-sum inequality
   $\left|\sum_{n=0}^{N-1} b_n z^n\right| \le 1$ on $|z| \le 1/2$ and sharpness of $1/2$.
4. **Theorem B**: Kayumov–Khammatova–Ponnusamy Bohr–Rogosinski radii $R_N$ and
   $R'_N$ for $|f(z)| + B_N(f, r) \le 1$ and $|f(z)|^2 + B_N(f, r) \le 1$, together with sharpness
   on `Complex.diskMoebiusSub a` at $z = -r$ as $a \to 1^-$.
5. **Theorem E**: Kayumov–Ponnusamy area-Bohr inequalities (i) and (ii) and
   sharpness of both radii ($1/3$, $1/2$) and area constants ($16/9$, $9/8$).

## Main declarations

- `Papers.arxiv_2512_04768.bohr_inequality_of_isBoundedHolomorphicOn`,
  `Papers.arxiv_2512_04768.bohr_inequality_of_isDiskSchur`,
  `Papers.arxiv_2512_04768.one_lt_bohrMajorantSum_diskMoebiusSub_iff`,
  `Papers.arxiv_2512_04768.bohr_inequality_sharp`: classical Bohr inequality and sharpness.
- `Papers.arxiv_2512_04768.bohrMajorantSum_le_one_of_apply_zero_eq_zero`,
  `Papers.arxiv_2512_04768.norm_zero_sq_add_bohrTail_one_le_one`,
  `Papers.arxiv_2512_04768.norm_zero_sq_add_bohrTail_one_sharp`,
  `Papers.arxiv_2512_04768.norm_add_bohrTail_one_le_one`,
  `Papers.arxiv_2512_04768.norm_add_bohrTail_one_sharp`: Tomić and Ponnusamy Section 1 remarks.
- `Papers.arxiv_2512_04768.thmA_rogosinski`,
  `Papers.arxiv_2512_04768.thmA_rogosinski_sharp`: Theorem A.
- `Papers.arxiv_2512_04768.bohrRogosinskiRadiusOnePoly`,
  `Papers.arxiv_2512_04768.bohrRogosinskiRadiusTwoPoly`,
  `Papers.arxiv_2512_04768.bohrRogosinskiRadiusOne`,
  `Papers.arxiv_2512_04768.bohrRogosinskiRadiusTwo`,
  `Papers.arxiv_2512_04768.thmB_one`, `Papers.arxiv_2512_04768.thmB_one_sharp`,
  `Papers.arxiv_2512_04768.thmB_two`, `Papers.arxiv_2512_04768.thmB_two_sharp`: Theorem B.
- `Papers.arxiv_2512_04768.thmE_one`, `Papers.arxiv_2512_04768.thmE_one_sharp_radius`,
  `Papers.arxiv_2512_04768.thmE_one_sharp_const`,
  `Papers.arxiv_2512_04768.thmE_two`, `Papers.arxiv_2512_04768.thmE_two_sharp_radius`,
  `Papers.arxiv_2512_04768.thmE_two_sharp_const`: Theorem E.

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1 (`\label{Eq-1.1}`, Tomić and Ponnusamy remarks):
  `bohr_inequality_of_isBoundedHolomorphicOn`, `bohr_inequality_of_isDiskSchur`,
  `one_lt_bohrMajorantSum_diskMoebiusSub_iff`, `bohr_inequality_sharp`,
  `bohrMajorantSum_le_one_of_apply_zero_eq_zero`, `norm_zero_sq_add_bohrTail_one_le_one`,
  `norm_zero_sq_add_bohrTail_one_sharp`, `norm_add_bohrTail_one_le_one`,
  `norm_add_bohrTail_one_sharp`.
- Section 1.1: `thmA_rogosinski`, `thmA_rogosinski_sharp`.
- Section 1.1: `bohrRogosinskiRadiusOnePoly`, `bohrRogosinskiRadiusTwoPoly`,
  `bohrRogosinskiRadiusOne`, `bohrRogosinskiRadiusTwo`, `thmB_one`, `thmB_one_sharp`,
  `thmB_two`, `thmB_two_sharp`.
- Section 1.2: `thmE_one`, `thmE_one_sharp_radius`, `thmE_one_sharp_const`,
  `thmE_two`, `thmE_two_sharp_radius`, `thmE_two_sharp_const`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_04768

/-! ### Classical Bohr Inequality -/

/-- **Classical Bohr inequality on $H^\infty(\mathbb{D})$**: for every bounded holomorphic
function `f` on `Metric.ball (0 : ℂ) 1` and `r ∈ [0, 1 / 3]`,
`bohrMajorantSum f r ≤ supNorm (ball 0 1) f`. -/
theorem bohr_inequality_of_isBoundedHolomorphicOn {f : ℂ → ℂ}
    (hf : Complex.IsBoundedHolomorphicOn (Metric.ball 0 1) f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    Complex.bohrMajorantSum f r ≤
      Complex.BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) f :=
  hf.bohrMajorantSum_le_supNorm hr

/-- **Classical Bohr inequality on $\mathcal{B}$**: for `Complex.IsDiskSchur f` and
`r ∈ [0, 1 / 3]`, `bohrMajorantSum f r ≤ 1`. -/
theorem bohr_inequality_of_isDiskSchur {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    Complex.bohrMajorantSum f r ≤ 1 :=
  hf.bohrMajorantSum_le_one hr

/-- Exact threshold for `Complex.diskMoebiusSub a` (`a, r ∈ [0, 1)`):
`‖f_a‖_∞ < bohrMajorantSum f_a r ↔ 1 / (1 + 2 * a) < r`. -/
theorem one_lt_bohrMajorantSum_diskMoebiusSub_iff {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) (Complex.diskMoebiusSub a) <
        Complex.bohrMajorantSum (Complex.diskMoebiusSub a) r ↔
      1 / (1 + 2 * a) < r := by
  rw [supNorm_diskMoebiusSub ha, bohrMajorantSum_diskMoebiusSub ha hr]
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha.2
  have h1ar_pos : 0 < 1 - a * r := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  have h12a_pos : 0 < 1 + 2 * a := by linarith [ha.1]
  have hdiff : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
      (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by
    field_simp [h1ar_pos.ne']
    ring
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right h1ar_pos, mul_pos_iff_of_pos_left h1a_pos,
    sub_pos, div_lt_iff₀' h12a_pos]

/-- **Sharpness of the Bohr radius `1 / 3`**: for every `r ∈ (1 / 3, 1)`, there exists
`f ∈ Complex.IsDiskSchur` with `1 < Complex.bohrMajorantSum f r`. -/
theorem bohr_inequality_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧ 1 < Complex.bohrMajorantSum f r := by
  obtain ⟨f, hf, -, hlt⟩ := Complex.exists_isDiskSchur_one_lt_bohrMajorantSum hr
  exact ⟨f, hf, hlt⟩

/-! ### Tomić and Early Ponnusamy Remarks (`|a_0| = 0` and `|a_0|^2 + B_1`) -/

/-- **Tomić's remark**: if `Complex.IsDiskSchur f` and `f 0 = 0`, then `bohrMajorantSum f r ≤ 1`
for all `r ∈ [0, 1 / 2]`. -/
theorem bohrMajorantSum_le_one_of_apply_zero_eq_zero {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (hf0 : f 0 = 0) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Complex.bohrMajorantSum f r ≤ 1 := by
  have hr1 : r < 1 := by linarith [hr.2]
  rw [bohrMajorantSum_eq_norm_zero_add_bohrTail hf.differentiableOn hr.1 hr1, hf0, norm_zero,
    zero_add, bohrTail_def]
  have hcs :=
    (IsDiskSchur.toBoundedByOne hf).tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt hr.1 hr1
  simp only [hf0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.sqrt_one, mul_one, taylorCoeffAtZero_eq_taylorCoeffZero] at hcs
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hdiv : r / Real.sqrt (1 - r ^ 2) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr h1r2_pos)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [hr.1, hr.2])
  exact hcs.trans hdiv

/-- **Quadratic-origin Bohr inequality**: for `Complex.IsDiskSchur f` and `r ∈ [0, 1 / 2]`,
`‖f 0‖ ^ 2 + bohrTail f 1 r ≤ 1`. -/
theorem norm_zero_sq_add_bohrTail_one_le_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ‖f 0‖ ^ 2 + bohrTail f 1 r ≤ 1 := by
  have hkp := (IsDiskSchur.toBoundedByOne
    hf).norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one hr.1 hr.2
  simp only [taylorCoeffAtZero_eq_taylorCoeffZero, discSubdiskArea_eq_diskDirichletArea] at hkp
  have harea : 0 ≤ 9 / (8 * Real.pi) * Complex.diskDirichletArea f r :=
    mul_nonneg (by positivity) (Complex.diskDirichletArea_nonneg f r)
  rw [bohrTail_def]
  linarith

/-- **Sharpness of `1 / 2` in `‖f 0‖ ^ 2 + bohrTail f 1 r ≤ 1`**: for every `r ∈ (1 / 2, 1)`,
there exists `a ∈ [0, 1)` such that `1 < ‖f_a 0‖ ^ 2 + bohrTail f_a 1 r`. -/
theorem norm_zero_sq_add_bohrTail_one_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1,
      1 < ‖Complex.diskMoebiusSub a 0‖ ^ 2 + bohrTail (Complex.diskMoebiusSub a) 1 r := by
  have hr_pos : 0 < r := by linarith [hr.1]
  let a : ℝ := 1 / (2 * r)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := (div_lt_one (by positivity)).mpr (by linarith [hr.1])
  have ha : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha0, ha1⟩
  have hr_co : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr.2⟩
  refine ⟨a, ha, ?_⟩
  rw [Complex.diskMoebiusSub_zero, Complex.norm_real, Real.norm_of_nonneg ha0,
    bohrTail_diskMoebiusSub ha hr_co le_rfl]
  simp only [Nat.sub_self, pow_zero, pow_one, mul_one]
  have har : a * r = 1 / 2 := by
    dsimp [a]
    field_simp [hr_pos.ne']
  rw [har, show (1 - a ^ 2) * r / (1 - 1 / 2) = 2 * r * (1 - a ^ 2) by ring]
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  nlinarith [hr.1]

/-! ### Theorem A -/

/-- **Theorem A (Rogosinski's theorem)**: for `Complex.IsDiskSchur g`, `1 ≤ N`, and
`‖z‖ ≤ 1 / 2`, `‖Complex.taylorPartialSum g N z‖ ≤ 1`. -/
theorem thmA_rogosinski {g : ℂ → ℂ} (hg : Complex.IsDiskSchur g) {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.taylorPartialSum g N z‖ ≤ 1 := by
  have hcont :
      Continuous (fun c : ℝ ↦ ‖(c : ℂ) * Complex.taylorPartialSum g N ((c : ℂ) * z)‖) := by
    rw [Complex.taylorPartialSum_def]
    fun_prop
  have hlim : Tendsto (fun c : ℝ ↦ ‖(c : ℂ) * Complex.taylorPartialSum g N ((c : ℂ) * z)‖)
      (𝓝[<] (1 : ℝ)) (𝓝 ‖Complex.taylorPartialSum g N z‖) := by
    simpa using hcont.continuousAt (x := 1).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
  let gc : ℂ → ℂ := fun w ↦ (c : ℂ) * g w
  have hgc_lt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖gc w‖ < 1 := fun w hw ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1.le]
    exact (mul_le_of_le_one_right hc.1.le (hg.norm_le_one hw)).trans_lt hc.2
  have hcz : (c : ℂ) * z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1.le]
    nlinarith [hc.1, hc.2, norm_nonneg z, hz]
  have htc : ∀ n : ℕ, Complex.taylorCoeffZero gc n = (c : ℂ) * Complex.taylorCoeffZero g n :=
    fun n ↦ Complex.taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun k ↦ (c : ℂ) * Complex.taylorCoeffZero g k)
      (fun w hw ↦ ((Complex.hasSum_taylorCoeffZero_mul_pow hg.differentiableOn hw).mul_left
        (c : ℂ)).congr_fun fun _ ↦ by ring) n
  have hps : Complex.taylorPartialSum gc N ((c : ℂ) * z) =
      (c : ℂ) * Complex.taylorPartialSum g N ((c : ℂ) * z) := by
    simp only [Complex.taylorPartialSum_apply, Finset.mul_sum, htc, mul_assoc]
  rw [← hps]
  exact (Complex.norm_taylorPartialSum_lt_one
    (hg.differentiableOn.const_mul (c : ℂ)) hgc_lt hN hcz).le

/-- **Sharpness of Rogosinski's radius `1 / 2`**: for every `r ∈ (1 / 2, 1)`, there exist a
strict disk self-map `g` and `z : ℂ` with `‖z‖ = r` and
`1 < ‖Complex.taylorPartialSum g 2 z‖`. -/
theorem thmA_rogosinski_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ (g : ℂ → ℂ) (z : ℂ), Complex.IsDiskSchur g ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ < 1) ∧ ‖z‖ = r ∧
      1 < ‖Complex.taylorPartialSum g 2 z‖ := by
  obtain ⟨g, z, hg_diff, hlt, hz, hgt⟩ :=
    Complex.exists_norm_lt_one_and_one_lt_norm_taylorPartialSum hr
  exact ⟨g, z, Complex.isDiskSchur_iff.mpr ⟨hg_diff, fun w hw ↦ (hlt w hw).le⟩, hlt, hz, hgt⟩

/-! ### Theorem B: Bohr–Rogosinski Radii $R_N$ and $R'_N$ -/

/-- Defining polynomial `2 * (1 + r) * r ^ N - (1 - r) ^ 2` for the Bohr–Rogosinski radius
$R_N$. -/
def bohrRogosinskiRadiusOnePoly (N : ℕ) (r : ℝ) : ℝ :=
  2 * (1 + r) * r ^ N - (1 - r) ^ 2

/-- Evaluation formula for `bohrRogosinskiRadiusOnePoly`. -/
@[simp]
theorem bohrRogosinskiRadiusOnePoly_apply (N : ℕ) (r : ℝ) :
    bohrRogosinskiRadiusOnePoly N r = 2 * (1 + r) * r ^ N - (1 - r) ^ 2 := by
  rfl

/-- Defining polynomial `(1 + r) * r ^ N - (1 - r) ^ 2` for the quadratic Bohr–Rogosinski
radius $R'_N$. -/
def bohrRogosinskiRadiusTwoPoly (N : ℕ) (r : ℝ) : ℝ :=
  (1 + r) * r ^ N - (1 - r) ^ 2

/-- Evaluation formula for `bohrRogosinskiRadiusTwoPoly`. -/
@[simp]
theorem bohrRogosinskiRadiusTwoPoly_apply (N : ℕ) (r : ℝ) :
    bohrRogosinskiRadiusTwoPoly N r = (1 + r) * r ^ N - (1 - r) ^ 2 := by
  rfl

private lemma strictMonoOn_one_add_mul_pow {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun r : ℝ ↦ (1 + r) * r ^ N) (Set.Icc 0 1) := by
  intro x hx y _ hxy
  have hpow : x ^ N < y ^ N := pow_lt_pow_left₀ hxy hx.1 (by omega)
  have h1 : (1 + x) * x ^ N < (1 + x) * y ^ N :=
    mul_lt_mul_of_pos_left hpow (by linarith [hx.1])
  have h2 : (1 + x) * y ^ N ≤ (1 + y) * y ^ N :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hx.1.trans hxy.le) N)
  exact h1.trans_le h2

/-- `bohrRogosinskiRadiusOnePoly N` is strictly increasing on `[0, 1]` for `1 ≤ N`. -/
theorem strictMonoOn_bohrRogosinskiRadiusOnePoly {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (bohrRogosinskiRadiusOnePoly N) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hmul : (1 + x) * x ^ N < (1 + y) * y ^ N := strictMonoOn_one_add_mul_pow hN hx hy hxy
  have hsq : (1 - y) ^ 2 < (1 - x) ^ 2 := by
    nlinarith [hx.2, hy.2, hxy]
  simp only [bohrRogosinskiRadiusOnePoly_apply]
  linarith

/-- `bohrRogosinskiRadiusTwoPoly N` is strictly increasing on `[0, 1]` for `1 ≤ N`. -/
theorem strictMonoOn_bohrRogosinskiRadiusTwoPoly {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (bohrRogosinskiRadiusTwoPoly N) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hmul : (1 + x) * x ^ N < (1 + y) * y ^ N := strictMonoOn_one_add_mul_pow hN hx hy hxy
  have hsq : (1 - y) ^ 2 < (1 - x) ^ 2 := by
    nlinarith [hx.2, hy.2, hxy]
  simp only [bohrRogosinskiRadiusTwoPoly_apply]
  linarith

/-- Existence and uniqueness of the root $R_N \in (0, 1)$ of
`bohrRogosinskiRadiusOnePoly N` for `1 ≤ N`. -/
theorem existsUnique_bohrRogosinskiRadiusOnePoly {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ bohrRogosinskiRadiusOnePoly N r = 0 := by
  have hcont : ContinuousOn (bohrRogosinskiRadiusOnePoly N) (Set.Icc 0 1) := by
    unfold bohrRogosinskiRadiusOnePoly
    fun_prop
  have h0 : bohrRogosinskiRadiusOnePoly N 0 < 0 := by
    simp [bohrRogosinskiRadiusOnePoly_apply, zero_pow (by omega : N ≠ 0)]
  have h1 : 0 < bohrRogosinskiRadiusOnePoly N 1 := by
    simp [bohrRogosinskiRadiusOnePoly_apply]
  exact (existsUnique_and_bounds_of_strictMonoOn hcont
    (strictMonoOn_bohrRogosinskiRadiusOnePoly hN) le_rfl le_rfl zero_lt_one le_rfl h0 h1
    (fun _ ht ↦ absurd ht.1 ht.2.not_ge)).1

/-- Existence and uniqueness of the root $R'_N \in (0, 1)$ of
`bohrRogosinskiRadiusTwoPoly N` for `1 ≤ N`. -/
theorem existsUnique_bohrRogosinskiRadiusTwoPoly {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ bohrRogosinskiRadiusTwoPoly N r = 0 := by
  have hcont : ContinuousOn (bohrRogosinskiRadiusTwoPoly N) (Set.Icc 0 1) := by
    unfold bohrRogosinskiRadiusTwoPoly
    fun_prop
  have h0 : bohrRogosinskiRadiusTwoPoly N 0 < 0 := by
    simp [bohrRogosinskiRadiusTwoPoly_apply, zero_pow (by omega : N ≠ 0)]
  have h1 : 0 < bohrRogosinskiRadiusTwoPoly N 1 := by
    simp [bohrRogosinskiRadiusTwoPoly_apply]
  exact (existsUnique_and_bounds_of_strictMonoOn hcont
    (strictMonoOn_bohrRogosinskiRadiusTwoPoly hN) le_rfl le_rfl zero_lt_one le_rfl h0 h1
    (fun _ ht ↦ absurd ht.1 ht.2.not_ge)).1

/-- The Bohr–Rogosinski radius $R_N$ (`1 ≤ N`), defined as the unique root in `(0, 1)` of
`2 * (1 + r) * r ^ N - (1 - r) ^ 2 = 0` (and `0` at the totalized index `N = 0`). -/
noncomputable def bohrRogosinskiRadiusOne (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then Classical.choose (existsUnique_bohrRogosinskiRadiusOnePoly hN).exists
  else 0

/-- Totalization value of `bohrRogosinskiRadiusOne` at `N = 0`. -/
@[simp]
theorem bohrRogosinskiRadiusOne_zero : bohrRogosinskiRadiusOne 0 = 0 := by
  rw [bohrRogosinskiRadiusOne]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- For `1 ≤ N`, `bohrRogosinskiRadiusOne N ∈ Set.Ioo 0 1`. -/
theorem bohrRogosinskiRadiusOne_mem_Ioo {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiRadiusOne N ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bohrRogosinskiRadiusOne]
  split_ifs
  exact (Classical.choose_spec (existsUnique_bohrRogosinskiRadiusOnePoly hN).exists).1

/-- Defining equation `2 * (1 + R_N) * R_N ^ N - (1 - R_N) ^ 2 = 0` for `1 ≤ N`. -/
theorem bohrRogosinskiRadiusOne_eq {N : ℕ} (hN : 1 ≤ N) :
    2 * (1 + bohrRogosinskiRadiusOne N) * bohrRogosinskiRadiusOne N ^ N -
        (1 - bohrRogosinskiRadiusOne N) ^ 2 = 0 := by
  rw [bohrRogosinskiRadiusOne]
  split_ifs
  rw [← bohrRogosinskiRadiusOnePoly_apply]
  exact (Classical.choose_spec (existsUnique_bohrRogosinskiRadiusOnePoly hN).exists).2

/-- Uniqueness characterization of `bohrRogosinskiRadiusOne N` on `(0, 1)` for `1 ≤ N`. -/
theorem bohrRogosinskiRadiusOne_eq_of_mem_Ioo {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (heq : bohrRogosinskiRadiusOnePoly N r = 0) :
    r = bohrRogosinskiRadiusOne N :=
  (existsUnique_bohrRogosinskiRadiusOnePoly hN).unique ⟨hr, heq⟩
    ⟨bohrRogosinskiRadiusOne_mem_Ioo hN, bohrRogosinskiRadiusOne_eq hN⟩

/-- Explicit closed form $R_1 = \sqrt{5} - 2$. -/
theorem bohrRogosinskiRadiusOne_one_eq : bohrRogosinskiRadiusOne 1 = Real.sqrt 5 - 2 := by
  symm
  refine bohrRogosinskiRadiusOne_eq_of_mem_Ioo le_rfl ?_ ?_
  · have h2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact ⟨by linarith, by linarith⟩
  · simp only [bohrRogosinskiRadiusOnePoly_apply, pow_one]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination hs5

/-- The quadratic Bohr–Rogosinski radius $R'_N$ (`1 ≤ N`), defined as the unique root in `(0, 1)`
of `(1 + r) * r ^ N - (1 - r) ^ 2 = 0` (and `0` at the totalized index `N = 0`). -/
noncomputable def bohrRogosinskiRadiusTwo (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then Classical.choose (existsUnique_bohrRogosinskiRadiusTwoPoly hN).exists
  else 0

/-- Totalization value of `bohrRogosinskiRadiusTwo` at `N = 0`. -/
@[simp]
theorem bohrRogosinskiRadiusTwo_zero : bohrRogosinskiRadiusTwo 0 = 0 := by
  rw [bohrRogosinskiRadiusTwo]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- For `1 ≤ N`, `bohrRogosinskiRadiusTwo N ∈ Set.Ioo 0 1`. -/
theorem bohrRogosinskiRadiusTwo_mem_Ioo {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiRadiusTwo N ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bohrRogosinskiRadiusTwo]
  split_ifs
  exact (Classical.choose_spec (existsUnique_bohrRogosinskiRadiusTwoPoly hN).exists).1

/-- Defining equation `(1 + R'_N) * (R'_N) ^ N - (1 - R'_N) ^ 2 = 0` for `1 ≤ N`. -/
theorem bohrRogosinskiRadiusTwo_eq {N : ℕ} (hN : 1 ≤ N) :
    (1 + bohrRogosinskiRadiusTwo N) * bohrRogosinskiRadiusTwo N ^ N -
        (1 - bohrRogosinskiRadiusTwo N) ^ 2 = 0 := by
  rw [bohrRogosinskiRadiusTwo]
  split_ifs
  rw [← bohrRogosinskiRadiusTwoPoly_apply]
  exact (Classical.choose_spec (existsUnique_bohrRogosinskiRadiusTwoPoly hN).exists).2

/-- Uniqueness characterization of `bohrRogosinskiRadiusTwo N` on `(0, 1)` for `1 ≤ N`. -/
theorem bohrRogosinskiRadiusTwo_eq_of_mem_Ioo {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (heq : bohrRogosinskiRadiusTwoPoly N r = 0) :
    r = bohrRogosinskiRadiusTwo N :=
  (existsUnique_bohrRogosinskiRadiusTwoPoly hN).unique ⟨hr, heq⟩
    ⟨bohrRogosinskiRadiusTwo_mem_Ioo hN, bohrRogosinskiRadiusTwo_eq hN⟩

/-- Explicit closed form $R'_1 = 1 / 3$. -/
theorem bohrRogosinskiRadiusTwo_one_eq : bohrRogosinskiRadiusTwo 1 = 1 / 3 := by
  symm
  refine bohrRogosinskiRadiusTwo_eq_of_mem_Ioo le_rfl ⟨by norm_num, by norm_num⟩ ?_
  simp [bohrRogosinskiRadiusTwoPoly_apply]
  norm_num

private lemma isDiskSchur_norm_apply_le_of_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr1 : r < 1) :
    ‖f z‖ ≤ (r + ‖f 0‖) / (1 + ‖f 0‖ * r) := by
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr1)
  have hsp := hf.norm_le_add_div_one_add_mul hz_mem
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  have hdenz : 0 < 1 + ‖f 0‖ * ‖z‖ := by positivity
  have hdenr : 0 < 1 + ‖f 0‖ * r := by nlinarith [norm_nonneg z]
  refine hsp.trans ?_
  rw [div_le_div_iff₀ hdenz hdenr]
  have ha2 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith
  nlinarith [mul_nonneg ha2 (sub_nonneg.mpr hz)]

private lemma isDiskSchur_bohrTail_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrTail f N r ≤ (1 - ‖f 0‖ ^ 2) * r ^ N / (1 - r) := by
  have hs_tail : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + N)‖ * r ^ (n + N)) :=
    (summable_nat_add_iff N).mpr
      (Complex.summable_norm_taylorCoeffZero_mul_pow hf.differentiableOn ⟨hr0, hr1⟩)
  have hs_geom : Summable (fun n : ℕ ↦ ((1 - ‖f 0‖ ^ 2) * r ^ N) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  rw [bohrTail_def]
  refine (hs_tail.tsum_le_tsum (fun n ↦ ?_) hs_geom).trans_eq ?_
  · have htc := hf.norm_taylorCoeffZero_le (by omega : 1 ≤ n + N)
    rw [Complex.taylorCoeffZero_zero] at htc
    rw [pow_add, mul_comm (r ^ n) (r ^ N), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htc (pow_nonneg hr0 N)) (pow_nonneg hr0 n)
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- **Theorem B (Kayumov–Khammatova–Ponnusamy, first inequality)**: for `Complex.IsDiskSchur f`,
`1 ≤ N`, `‖z‖ ≤ r`, and `r ≤ bohrRogosinskiRadiusOne N`, `‖f z‖ + bohrTail f N r ≤ 1`. -/
theorem thmB_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ bohrRogosinskiRadiusOne N) :
    ‖f z‖ + bohrTail f N r ≤ 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hR_mem := bohrRogosinskiRadiusOne_mem_Ioo hN
  have hr1 : r < 1 := hr.trans_lt hR_mem.2
  have hfz := isDiskSchur_norm_apply_le_of_le hf hz hr1
  have htail := isDiskSchur_bohrTail_le hf hN hr0 hr1
  let a : ℝ := ‖f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1ar_pos : 0 < 1 + a * r := by positivity
  have h1r : 1 - r ≠ 0 := h1r_pos.ne'
  have h1ar : 1 + a * r ≠ 0 := h1ar_pos.ne'
  have hpoly_le : bohrRogosinskiRadiusOnePoly N r ≤ 0 := by
    calc bohrRogosinskiRadiusOnePoly N r
        ≤ bohrRogosinskiRadiusOnePoly N (bohrRogosinskiRadiusOne N) :=
          (strictMonoOn_bohrRogosinskiRadiusOnePoly hN).monotoneOn
            ⟨hr0, hr1.le⟩ ⟨hR_mem.1.le, hR_mem.2.le⟩ hr
      _ = 0 := by
          rw [bohrRogosinskiRadiusOnePoly_apply]
          exact bohrRogosinskiRadiusOne_eq hN
  rw [bohrRogosinskiRadiusOnePoly_apply] at hpoly_le
  have hmul_le : (1 + a) * (1 + a * r) * r ^ N ≤ (1 - r) ^ 2 := by
    have h1a : 1 + a ≤ 2 := by linarith
    have h1ar : 1 + a * r ≤ 1 + r := by nlinarith
    have hmul1 : (1 + a) * (1 + a * r) ≤ 2 * (1 + r) :=
      mul_le_mul h1a h1ar (by positivity) (by norm_num)
    have hmul2 : (1 + a) * (1 + a * r) * r ^ N ≤ 2 * (1 + r) * r ^ N :=
      mul_le_mul_of_nonneg_right hmul1 (pow_nonneg hr0 N)
    linarith
  have hid : 1 - (r + a) / (1 + a * r) - (1 - a ^ 2) * r ^ N / (1 - r) =
      (1 - a) * ((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r ^ N) / ((1 - r) * (1 + a * r)) := by
    field_simp [h1r, h1ar]
    ring
  have hnn : 0 ≤ (1 - a) * ((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r ^ N) /
      ((1 - r) * (1 + a * r)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hmul_le))
      (mul_pos h1r_pos h1ar_pos).le
  change ‖f z‖ ≤ (r + a) / (1 + a * r) at hfz
  change bohrTail f N r ≤ (1 - a ^ 2) * r ^ N / (1 - r) at htail
  linarith

/-- **Sharpness of $R_N$ in Theorem B**: for `1 ≤ N` and `bohrRogosinskiRadiusOne N < r < 1`,
there exists `a ∈ [0, 1)` such that `1 < ‖f_a(-r)‖ + bohrTail f_a N r`. -/
theorem thmB_one_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : bohrRogosinskiRadiusOne N < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1,
      1 < ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ + bohrTail (Complex.diskMoebiusSub a) N r := by
  have hR_mem := bohrRogosinskiRadiusOne_mem_Ioo hN
  have hr_pos : 0 < r := hR_mem.1.trans hr0
  have hpoly_pos : 0 < bohrRogosinskiRadiusOnePoly N r := by
    calc 0 = bohrRogosinskiRadiusOnePoly N (bohrRogosinskiRadiusOne N) := by
            rw [bohrRogosinskiRadiusOnePoly_apply]
            exact (bohrRogosinskiRadiusOne_eq hN).symm
      _ < bohrRogosinskiRadiusOnePoly N r :=
            strictMonoOn_bohrRogosinskiRadiusOnePoly hN
              ⟨hR_mem.1.le, hR_mem.2.le⟩ ⟨hr_pos.le, hr1.le⟩ hr0
  let g : ℝ → ℝ := fun a ↦
    (1 + a) * (1 + a * r) * a ^ (N - 1) * r ^ N - (1 - r) * (1 - a * r)
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg1 : 0 < g 1 := by
    rw [bohrRogosinskiRadiusOnePoly_apply] at hpoly_pos
    have hrew : g 1 = bohrRogosinskiRadiusOnePoly N r := by
      dsimp only [g]
      rw [bohrRogosinskiRadiusOnePoly_apply, one_pow, mul_one]
      ring
    rw [hrew, bohrRogosinskiRadiusOnePoly_apply]
    exact hpoly_pos
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha0, ha1⟩, hga⟩ := hne.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hg1))
  have ha_co : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha0.le, ha1⟩
  have hr_co : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr1⟩
  refine ⟨a, ha_co, ?_⟩
  have h1ar_pos : 0 < 1 - a * r := by nlinarith
  have h1arp_pos : 0 < 1 + a * r := by positivity
  have h1ar : 1 - a * r ≠ 0 := h1ar_pos.ne'
  have h1arp : 1 + a * r ≠ 0 := h1arp_pos.ne'
  have hnorm : ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ = (r + a) / (1 + a * r) := by
    rw [diskMoebiusSub_neg_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by positivity) h1arp_pos.le), add_comm a r]
  rw [hnorm, bohrTail_diskMoebiusSub ha_co hr_co hN]
  have hid : (r + a) / (1 + a * r) + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) - 1 =
      (1 - a) * g a / ((1 - a * r) * (1 + a * r)) := by
    dsimp only [g]
    refine (eq_div_iff (mul_ne_zero h1ar h1arp)).mpr ?_
    have hm1 : (r + a) / (1 + a * r) * ((1 - a * r) * (1 + a * r)) =
        (r + a) * (1 - a * r) := by
      rw [div_mul_eq_mul_div, div_eq_iff h1arp]; ring
    have hm2 : (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) * ((1 - a * r) * (1 + a * r)) =
        (1 - a ^ 2) * a ^ (N - 1) * r ^ N * (1 + a * r) := by
      rw [div_mul_eq_mul_div, div_eq_iff h1ar]; ring
    rw [sub_mul, add_mul, hm1, hm2]
    ring
  have hpos : 0 < (1 - a) * g a / ((1 - a * r) * (1 + a * r)) :=
    div_pos (mul_pos (sub_pos.mpr ha1) hga) (mul_pos h1ar_pos h1arp_pos)
  linarith

/-- **Theorem B (Kayumov–Khammatova–Ponnusamy, second inequality)**: for `Complex.IsDiskSchur f`,
`1 ≤ N`, `‖z‖ ≤ r`, and `r ≤ bohrRogosinskiRadiusTwo N`,
`‖f z‖ ^ 2 + bohrTail f N r ≤ 1`. -/
theorem thmB_two {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ bohrRogosinskiRadiusTwo N) :
    ‖f z‖ ^ 2 + bohrTail f N r ≤ 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hR_mem := bohrRogosinskiRadiusTwo_mem_Ioo hN
  have hr1 : r < 1 := hr.trans_lt hR_mem.2
  have hfz := isDiskSchur_norm_apply_le_of_le hf hz hr1
  have hfz_sq : ‖f z‖ ^ 2 ≤ ((r + ‖f 0‖) / (1 + ‖f 0‖ * r)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfz 2
  have htail := isDiskSchur_bohrTail_le hf hN hr0 hr1
  let a : ℝ := ‖f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1ar_pos : 0 < 1 + a * r := by positivity
  have h1r : 1 - r ≠ 0 := h1r_pos.ne'
  have h1pr : 1 + r ≠ 0 := h1pr_pos.ne'
  have h1ar : 1 + a * r ≠ 0 := h1ar_pos.ne'
  have hpoly_le : bohrRogosinskiRadiusTwoPoly N r ≤ 0 := by
    calc bohrRogosinskiRadiusTwoPoly N r
        ≤ bohrRogosinskiRadiusTwoPoly N (bohrRogosinskiRadiusTwo N) :=
          (strictMonoOn_bohrRogosinskiRadiusTwoPoly hN).monotoneOn
            ⟨hr0, hr1.le⟩ ⟨hR_mem.1.le, hR_mem.2.le⟩ hr
      _ = 0 := by
          rw [bohrRogosinskiRadiusTwoPoly_apply]
          exact bohrRogosinskiRadiusTwo_eq hN
  rw [bohrRogosinskiRadiusTwoPoly_apply] at hpoly_le
  have hsq_id : 1 - ((r + a) / (1 + a * r)) ^ 2 =
      (1 - a ^ 2) * (1 - r ^ 2) / (1 + a * r) ^ 2 := by
    field_simp
    ring
  have hge_rad : (1 - r) / (1 + r) ≤ (1 - r ^ 2) / (1 + a * r) ^ 2 := by
    have h1 : (1 - r) / (1 + r) = (1 - r ^ 2) / (1 + r) ^ 2 := by
      field_simp
      ring
    rw [h1]
    refine div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos h1ar_pos) ?_
    have har_le : 1 + a * r ≤ 1 + r := by nlinarith
    exact pow_le_pow_left₀ h1ar_pos.le har_le 2
  have hrad_diff : 0 ≤ (1 - r) / (1 + r) - r ^ N / (1 - r) := by
    have hdiv : (1 - r) / (1 + r) - r ^ N / (1 - r) =
        ((1 - r) ^ 2 - (1 + r) * r ^ N) / ((1 - r) * (1 + r)) := by
      field_simp
    rw [hdiv]
    exact div_nonneg (sub_nonneg.mpr (by linarith)) (mul_pos h1r_pos h1pr_pos).le
  have hcomb : 0 ≤ (1 - a ^ 2) * ((1 - r ^ 2) / (1 + a * r) ^ 2 - r ^ N / (1 - r)) :=
    mul_nonneg h1a2 (by linarith)
  have hmerge : (1 - a ^ 2) * ((1 - r ^ 2) / (1 + a * r) ^ 2 - r ^ N / (1 - r)) =
      1 - ((r + a) / (1 + a * r)) ^ 2 - (1 - a ^ 2) * r ^ N / (1 - r) := by
    rw [hsq_id]
    ring
  change ‖f z‖ ^ 2 ≤ ((r + a) / (1 + a * r)) ^ 2 at hfz_sq
  change bohrTail f N r ≤ (1 - a ^ 2) * r ^ N / (1 - r) at htail
  linarith

/-- **Sharpness of $R'_N$ in Theorem B**: for `1 ≤ N` and `bohrRogosinskiRadiusTwo N < r < 1`,
there exists `a ∈ [0, 1)` such that `1 < ‖f_a(-r)‖ ^ 2 + bohrTail f_a N r`. -/
theorem thmB_two_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : bohrRogosinskiRadiusTwo N < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1,
      1 < ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ ^ 2 + bohrTail (Complex.diskMoebiusSub a) N r := by
  have hR_mem := bohrRogosinskiRadiusTwo_mem_Ioo hN
  have hr_pos : 0 < r := hR_mem.1.trans hr0
  have hpoly_pos : 0 < bohrRogosinskiRadiusTwoPoly N r := by
    calc 0 = bohrRogosinskiRadiusTwoPoly N (bohrRogosinskiRadiusTwo N) := by
            rw [bohrRogosinskiRadiusTwoPoly_apply]
            exact (bohrRogosinskiRadiusTwo_eq hN).symm
      _ < bohrRogosinskiRadiusTwoPoly N r :=
            strictMonoOn_bohrRogosinskiRadiusTwoPoly hN
              ⟨hR_mem.1.le, hR_mem.2.le⟩ ⟨hr_pos.le, hr1.le⟩ hr0
  let g : ℝ → ℝ := fun a ↦
    a ^ (N - 1) * r ^ N * (1 + a * r) ^ 2 - (1 - r ^ 2) * (1 - a * r)
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg1 : 0 < g 1 := by
    dsimp only [g]
    simp only [one_pow, one_mul]
    have hfac : r ^ N * (1 + r) ^ 2 - (1 - r ^ 2) * (1 - r) =
        (1 + r) * bohrRogosinskiRadiusTwoPoly N r := by
      rw [bohrRogosinskiRadiusTwoPoly_apply]
      ring
    rw [hfac]
    exact mul_pos (by linarith) hpoly_pos
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha0, ha1⟩, hga⟩ := hne.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hg1))
  have ha_co : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha0.le, ha1⟩
  have hr_co : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr1⟩
  refine ⟨a, ha_co, ?_⟩
  have h1ar_pos : 0 < 1 - a * r := by nlinarith
  have h1arp_pos : 0 < 1 + a * r := by positivity
  have h1ar : 1 - a * r ≠ 0 := h1ar_pos.ne'
  have h1arp : 1 + a * r ≠ 0 := h1arp_pos.ne'
  have hnorm : ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ = (r + a) / (1 + a * r) := by
    rw [diskMoebiusSub_neg_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by positivity) h1arp_pos.le), add_comm a r]
  rw [hnorm, bohrTail_diskMoebiusSub ha_co hr_co hN]
  have hid : ((r + a) / (1 + a * r)) ^ 2 + (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) - 1 =
      (1 - a ^ 2) * g a / ((1 - a * r) * (1 + a * r) ^ 2) := by
    dsimp only [g]
    refine (eq_div_iff (mul_ne_zero h1ar (pow_ne_zero 2 h1arp))).mpr ?_
    have hm1 : ((r + a) / (1 + a * r)) ^ 2 * ((1 - a * r) * (1 + a * r) ^ 2) =
        (r + a) ^ 2 * (1 - a * r) := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h1arp)]; ring
    have hm2 : (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) *
        ((1 - a * r) * (1 + a * r) ^ 2) =
        (1 - a ^ 2) * a ^ (N - 1) * r ^ N * (1 + a * r) ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff h1ar]; ring
    rw [sub_mul, add_mul, hm1, hm2]
    ring
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hpos : 0 < (1 - a ^ 2) * g a / ((1 - a * r) * (1 + a * r) ^ 2) :=
    div_pos (mul_pos h1a2_pos hga) (mul_pos h1ar_pos (sq_pos_of_pos h1arp_pos))
  linarith

/-- **Ponnusamy's remark ($N = 1$ case of Theorem B)**: for `Complex.IsDiskSchur f` and
`‖z‖ ≤ r ≤ Real.sqrt 5 - 2`, `‖f z‖ + bohrTail f 1 r ≤ 1`. -/
theorem norm_add_bohrTail_one_le_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ Real.sqrt 5 - 2) :
    ‖f z‖ + bohrTail f 1 r ≤ 1 := by
  rw [← bohrRogosinskiRadiusOne_one_eq] at hr
  exact thmB_one hf le_rfl hz hr

/-- **Sharpness of $\sqrt{5} - 2$ in `‖f z‖ + bohrTail f 1 r ≤ 1`**: for every
`r ∈ (Real.sqrt 5 - 2, 1)`, there exists `a ∈ [0, 1)` with
`1 < ‖f_a(-r)‖ + bohrTail f_a 1 r`. -/
theorem norm_add_bohrTail_one_sharp {r : ℝ} (hr0 : Real.sqrt 5 - 2 < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1,
      1 < ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ + bohrTail (Complex.diskMoebiusSub a) 1 r := by
  rw [← bohrRogosinskiRadiusOne_one_eq] at hr0
  exact thmB_one_sharp le_rfl hr0 hr1

/-! ### Theorem E: Kayumov–Ponnusamy Area-Bohr Inequalities -/

private lemma isUnitDiscSelfMap_to_isDiskSchur {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) :
    Complex.IsDiskSchur f :=
  isDiskSchur_iff_isBoundedByOneOnDisc.mpr hf.isBoundedByOneOnDisc

/-- **Theorem E(i) (Kayumov–Ponnusamy)**: for `Complex.IsDiskSchur f` and `r ∈ [0, 1 / 3]`,
`bohrMajorantSum f r + 16 / 9 * (diskDirichletArea f r / Real.pi) ≤ 1`. -/
theorem thmE_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    Complex.bohrMajorantSum f r + 16 / 9 * (Complex.diskDirichletArea f r / Real.pi) ≤ 1 := by
  have h := (IsDiskSchur.toBoundedByOne
    hf).bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one hr.1 hr.2
  rw [bohrMajorant_eq_bohrMajorantSum, discSubdiskArea_eq_diskDirichletArea,
    show (16 : ℝ) / (9 * Real.pi) * Complex.diskDirichletArea f r =
      16 / 9 * (Complex.diskDirichletArea f r / Real.pi) by ring] at h
  exact h

/-- **Sharpness of radius `1 / 3` in Theorem E(i)**: for every `r ∈ (1 / 3, 1)`, there exists
`f ∈ Complex.IsDiskSchur` violating `bohrMajorantSum f r + 16 / 9 * (S_r / π) ≤ 1`. -/
theorem thmE_one_sharp_radius {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < Complex.bohrMajorantSum f r + 16 / 9 * (Complex.diskDirichletArea f r / Real.pi) := by
  obtain ⟨f, hf, hlt⟩ := Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area hr.1 hr.2
  rw [bohrMajorant_eq_bohrMajorantSum, discSubdiskArea_eq_diskDirichletArea,
    show (16 : ℝ) / (9 * Real.pi) * Complex.diskDirichletArea f r =
      16 / 9 * (Complex.diskDirichletArea f r / Real.pi) by ring] at hlt
  exact ⟨f, isUnitDiscSelfMap_to_isDiskSchur hf, hlt⟩

/-- **Sharpness of constant `16 / 9` in Theorem E(i)** at `r = 1 / 3`. -/
theorem thmE_one_sharp_const {lam : ℝ} (hlam : 16 / 9 < lam) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < Complex.bohrMajorantSum f (1 / 3) +
        lam * (Complex.diskDirichletArea f (1 / 3) / Real.pi) := by
  obtain ⟨f, hf, hlt⟩ :=
    Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt hlam
  rw [bohrMajorant_eq_bohrMajorantSum, discSubdiskArea_eq_diskDirichletArea,
    show lam / Real.pi * Complex.diskDirichletArea f (1 / 3) =
      lam * (Complex.diskDirichletArea f (1 / 3) / Real.pi) by ring] at hlt
  exact ⟨f, isUnitDiscSelfMap_to_isDiskSchur hf, hlt⟩

/-- **Theorem E(ii) (Kayumov–Ponnusamy)**: for `Complex.IsDiskSchur f` and `r ∈ [0, 1 / 2]`,
`‖f 0‖ ^ 2 + bohrTail f 1 r + 9 / 8 * (diskDirichletArea f r / Real.pi) ≤ 1`. -/
theorem thmE_two {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ‖f 0‖ ^ 2 + bohrTail f 1 r + 9 / 8 * (Complex.diskDirichletArea f r / Real.pi) ≤ 1 := by
  have h := (IsDiskSchur.toBoundedByOne
    hf).norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one hr.1 hr.2
  simp only [taylorCoeffAtZero_eq_taylorCoeffZero, discSubdiskArea_eq_diskDirichletArea] at h
  rw [bohrTail_def, show 9 / 8 * (Complex.diskDirichletArea f r / Real.pi) =
    9 / (8 * Real.pi) * Complex.diskDirichletArea f r by ring]
  exact h

/-- **Sharpness of radius `1 / 2` in Theorem E(ii)**: for every `r ∈ (1 / 2, 1)`, there exists
`f ∈ Complex.IsDiskSchur` violating `‖f 0‖ ^ 2 + bohrTail f 1 r + 9 / 8 * (S_r / π) ≤ 1`. -/
theorem thmE_two_sharp_radius {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < ‖f 0‖ ^ 2 + bohrTail f 1 r + 9 / 8 * (Complex.diskDirichletArea f r / Real.pi) := by
  obtain ⟨f, hf, hlt⟩ :=
    Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_area hr.1 hr.2
  simp only [taylorCoeffAtZero_eq_taylorCoeffZero, discSubdiskArea_eq_diskDirichletArea] at hlt
  refine ⟨f, isUnitDiscSelfMap_to_isDiskSchur hf, ?_⟩
  rw [bohrTail_def, show 9 / 8 * (Complex.diskDirichletArea f r / Real.pi) =
    9 / (8 * Real.pi) * Complex.diskDirichletArea f r by ring]
  exact hlt

/-- **Sharpness of constant `9 / 8` in Theorem E(ii)** at `r = 1 / 2`. -/
theorem thmE_two_sharp_const {lam : ℝ} (hlam : 9 / 8 < lam) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < ‖f 0‖ ^ 2 + bohrTail f 1 (1 / 2) +
        lam * (Complex.diskDirichletArea f (1 / 2) / Real.pi) := by
  obtain ⟨f, hf, hlt⟩ :=
    Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_mul_area_of_gt hlam
  simp only [taylorCoeffAtZero_eq_taylorCoeffZero, discSubdiskArea_eq_diskDirichletArea] at hlt
  refine ⟨f, isUnitDiscSelfMap_to_isDiskSchur hf, ?_⟩
  rw [bohrTail_def, show lam * (Complex.diskDirichletArea f (1 / 2) / Real.pi) =
    lam / Real.pi * Complex.diskDirichletArea f (1 / 2) by ring]
  exact hlt

end Papers.arxiv_2512_04768
