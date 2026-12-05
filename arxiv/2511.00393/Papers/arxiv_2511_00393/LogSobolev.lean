module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi, Chengjie Yu, "Sharp
   Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices",
   arXiv:2511.00393, https://arxiv.org/abs/2511.00393v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntCuboid
public import PaperLib.Combinatorics.SimpleGraph.OneForm

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Papers.arxiv_2511_00393.BrascampLiebInequality
import Papers.arxiv_2511_00393.BrascampLiebRigidity
import Papers.arxiv_2511_00393.EntropyVariation
import Papers.arxiv_2511_00393.GagliardoNirenberg

/-!
# Sharp Discrete Logarithmic Sobolev and Logarithmic Brascamp–Lieb Inequalities

This module formalizes the sharp discrete logarithmic Sobolev inequalities, the repaired
logarithmic-type discrete Brascamp–Lieb inequality, their equality rigidity characterizations,
their $p = 1$ and $p = n / (n - 1)$ specializations, the counterexample showing necessity of the
$1 / n$ normalization factor in the logarithmic Brascamp–Lieb inequality, and a non-square cuboid
witness separating Gagliardo–Nirenberg extremizers from Sobolev extremizers on $\mathbb{Z}^n$
(`Fin n → ℤ`, $n \ge 2$), from Yongjie Shi and Chengjie Yu, *"Sharp Gagliardo-Nirenberg
inequality and logarithmic Sobolev inequality on integer lattices"* (`arXiv:2511.00393v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_log_latticePartial`,
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_log_latticePartial_iff`: first sharp discrete
  logarithmic Sobolev inequality and cuboid-indicator rigidity on $\mathbb{Z}^n$.
- `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_log_oneFormLpNorm_graphDiff`,
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_log_oneFormLpNorm_graphDiff_iff`: second
  sharp discrete logarithmic Sobolev inequality and cube-indicator rigidity on $\mathbb{Z}^n$.
- `Papers.arxiv_2511_00393.inv_mul_integral_mul_log_le_log_oneFormLpNorm_graphDiff`,
  `Papers.arxiv_2511_00393.inv_mul_integral_mul_log_eq_log_oneFormLpNorm_graphDiff_iff`:
  $p = 1$ discrete $L^1$ logarithmic Sobolev inequality and cube-indicator rigidity.
- `Papers.arxiv_2511_00393.zero_le_neg_log_two_add_mean_log_latticePartial`,
  `Papers.arxiv_2511_00393.zero_le_log_inv_two_mul_oneFormLpNorm_graphDiff`: vanishing-prefactor
  specializations at $p = n / (n - 1)$.
- `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_mean_log_coordMax`,
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_mean_log_coordMax_iff`,
  `Papers.arxiv_2511_00393.zero_le_mean_log_coordMax`: repaired logarithmic-type discrete
  Brascamp–Lieb inequality, Cartesian-product rigidity, and $p = n / (n - 1)$ specialization.
- `Papers.arxiv_2511_00393.exists_counterexample_unscaled_log_brascamp_lieb`: unit-square
  counterexample showing the unscaled sum $\sum_{i=1}^n \log \|f_i\|_1$ without $1 / n$ fails.
- `Papers.arxiv_2511_00393.exists_cuboid_not_cube_strict_sobolev`: non-square cuboid witness
  $R = [0, 2] \times [0, 1] \subseteq \mathbb{Z}^2$ attaining equality in Gagliardo–Nirenberg
  and the first logarithmic Sobolev inequality while remaining strict in the Sobolev and $L^1$
  logarithmic Sobolev inequalities.

## Source correspondence

- `Sharp-Gagliardo-Nirenberg-2025-10-30.tex` (`arXiv:2511.00393v1`), Section 1 and Section 3:
  - First sharp logarithmic Sobolev inequality and cuboid rigidity
    (`\label{cor-log-Sobolev-1}`, lines 163–169, 177–178, and 370):
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_log_latticePartial`,
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_log_latticePartial_iff`,
    `Papers.arxiv_2511_00393.zero_le_neg_log_two_add_mean_log_latticePartial`.
  - Second sharp logarithmic Sobolev inequality, cube rigidity, and $L^1$ specialization
    (`\label{cor-log-Sobolev-2}`, lines 170–178 and 370):
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_log_oneFormLpNorm_graphDiff`,
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_log_oneFormLpNorm_graphDiff_iff`,
    `Papers.arxiv_2511_00393.inv_mul_integral_mul_log_le_log_oneFormLpNorm_graphDiff`,
    `Papers.arxiv_2511_00393.inv_mul_integral_mul_log_eq_log_oneFormLpNorm_graphDiff_iff`,
    `Papers.arxiv_2511_00393.zero_le_log_inv_two_mul_oneFormLpNorm_graphDiff`.
  - Logarithmic-type discrete Brascamp–Lieb inequality and rigidity (`\label{cor-log-BL}`, lines
    190–198 and 319–330):
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_mean_log_coordMax`,
    `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_mean_log_coordMax_iff`,
    `Papers.arxiv_2511_00393.zero_le_mean_log_coordMax`,
    `Papers.arxiv_2511_00393.exists_counterexample_unscaled_log_brascamp_lieb`.

## Formalization Notes

- In Section 1 and Section 3 (`Sharp-Gagliardo-Nirenberg-2025-10-30.tex`, `arXiv:2511.00393v1`),
  `\label{cor-log-BL}` and `\label{eq-log-BL}` (lines 190–197 and 319–330) write
  $\sum_{i=1}^n \log \|f_i\|_1$ on the right-hand side instead of
  $\frac{1}{n} \sum_{i=1}^n \log \|f_i\|_1$. Taking logarithms of `\eqref{eq-BL}` yields the
  factor $1 / n$; without it, any normalized product-set indicator with
  $\sum_{i=1}^n \log \|f_i\|_1 < 0$ violates the unscaled bound, as witnessed by
  `Papers.arxiv_2511_00393.exists_counterexample_unscaled_log_brascamp_lieb`. The sharp scaled
  statement and its rigidity are proved in
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_le_mean_log_coordMax` and
  `Papers.arxiv_2511_00393.mul_integral_rpow_log_eq_mean_log_coordMax_iff`.
- Two minor exponent slips appear in the prose: line 177 writes $p = \frac{n-1}{n}$ when
  specializing `\eqref{eq-log-Sobolev-1}` and `\eqref{eq-log-Sobolev-2}` to recover the
  Gagliardo–Nirenberg and Sobolev inequalities, whereas the prefactor $\frac{1}{n} + \frac{1}{p}
  - 1$ vanishes at the dual exponent $p = \frac{n}{n-1}$ (as correctly stated in line 198, and
  formalized in `Papers.arxiv_2511_00393.zero_le_neg_log_two_add_mean_log_latticePartial` and
  `Papers.arxiv_2511_00393.zero_le_log_inv_two_mul_oneFormLpNorm_graphDiff`); and line 323
  prints $\log \|f\|_{\frac{n-1}{n}}$ on the left-hand side of `\eqref{eq-Jensen}` in place of
  $\log \|f\|_{\frac{n}{n-1}}$ (matching $\frac{n-1}{n} \log \int f^{\frac{n}{n-1}}$ on the
  right-hand side).
-/

public section

namespace Papers.arxiv_2511_00393

open scoped ENNReal
open Combinatorics.Grid SimpleGraph

/-! ### Logarithmic and normalization helpers -/

section AlgebraicHelpers

private lemma log_prod_rpow_eq {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    Real.log ((∏ i : Fin n, a i) ^ (1 / (n : ℝ))) =
      (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (a i) := by
  have hprod_pos : 0 < ∏ i : Fin n, a i := Finset.prod_pos fun i _ ↦ ha i
  rw [Real.log_rpow hprod_pos, Real.log_prod fun i _ ↦ (ha i).ne']

private lemma log_half_mul_prod_rpow_eq {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    Real.log ((1 / 2 : ℝ) * ∏ i : Fin n, a i ^ (1 / (n : ℝ))) =
      -Real.log 2 + (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (a i) := by
  have hrpow_pos : ∀ i : Fin n, 0 < a i ^ (1 / (n : ℝ)) :=
    fun i ↦ Real.rpow_pos_of_pos (ha i) _
  have hprod_pos : 0 < ∏ i : Fin n, a i ^ (1 / (n : ℝ)) :=
    Finset.prod_pos fun i _ ↦ hrpow_pos i
  rw [Real.log_mul (by positivity) hprod_pos.ne', one_div 2, Real.log_inv,
    Real.log_prod fun i _ ↦ (hrpow_pos i).ne', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Real.log_rpow (ha i) (1 / (n : ℝ))

private lemma eq_ncard_rpow_neg_inv_of_lpNorm_eq_one {n : ℕ} {p : ℝ} (hp : 0 < p)
    {c : ℝ} {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty)
    {f : (Fin n → ℤ) → ℝ} (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1)
    (hfA : f = c • A.indicator (1 : (Fin n → ℤ) → ℝ)) :
    c = (A.ncard : ℝ) ^ (-(1 / p)) := by
  obtain ⟨z₀, hz₀⟩ := hAne
  have hc0 : 0 ≤ c := by
    have hz := hf0 z₀
    rwa [hfA, Pi.smul_apply, Set.indicator_of_mem hz₀, Pi.one_apply, smul_eq_mul, mul_one] at hz
  have hpos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hA).mpr ⟨z₀, hz₀⟩)
  have hprod : c * (A.ncard : ℝ) ^ (1 / p) = 1 := by
    rw [hfA, MeasureTheory.lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc0,
      lpNorm_indicator_one_count hp hA] at hnorm
    exact hnorm
  calc
    c = c * ((A.ncard : ℝ) ^ (1 / p) * (A.ncard : ℝ) ^ (-(1 / p))) := by
        rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = (c * (A.ncard : ℝ) ^ (1 / p)) * (A.ncard : ℝ) ^ (-(1 / p)) := (mul_assoc _ _ _).symm
    _ = (A.ncard : ℝ) ^ (-(1 / p)) := by rw [hprod, one_mul]

private lemma mul_integral_rpow_log_eq_log_lpNorm_of_eq_smul {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) {A : Set (Fin n → ℤ)} (hA : A.Finite) (hAne : A.Nonempty)
    {f : (Fin n → ℤ) → ℝ}
    (hfA : f = ((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator (1 : (Fin n → ℤ) → ℝ)) :
    (1 / (n : ℝ) + 1 / p - 1) *
        (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p) ∂MeasureTheory.Measure.count) =
      Real.log
        (MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
          MeasureTheory.Measure.count) := by
  rw [hfA]
  exact mul_integral_rpow_log_eq_log_lpNorm_smul_indicator hn hp hA hAne

end AlgebraicHelpers

/-! ### Sharp discrete logarithmic Sobolev inequalities and rigidity -/

section LogSobolev

/-- **First sharp discrete logarithmic Sobolev inequality** on $\mathbb{Z}^n$: for $n \ge 2$,
$p > 0$, and any nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ with
$\|f\|_p = 1$,
$$\left(\frac{1}{n} + \frac{1}{p} - 1\right) \int_{\mathbb{Z}^n} f(z)^p \log(f(z)^p)\,dz
  \le -\log 2 + \frac{1}{n} \sum_{i=1}^n \log \|\partial_i f\|_1.$$ -/
theorem mul_integral_rpow_log_le_log_latticePartial {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p)
        ∂MeasureTheory.Measure.count) ≤
      -Real.log 2 + (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.log (MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hf_ne := ne_zero_of_lpNorm_count_eq_one hp hnorm
  have hlp_pos := lpNorm_count_pos_of_ne_zero hq_pos hf hf_ne
  rw [← log_half_mul_prod_rpow_eq
    (fun i ↦ lpNorm_one_latticePartial_pos_of_ne_zero i hf hf_ne)]
  exact (mul_integral_rpow_log_le_log_lpNorm hn hp hf hf0 hnorm).trans
    (Real.log_le_log hlp_pos (lpNorm_le_half_prod_latticePartial_rpow hn hf))

/-- **Rigidity of the first sharp discrete logarithmic Sobolev inequality** on $\mathbb{Z}^n$: for
$n \ge 2$, $p > 0$, and any nonnegative finitely supported function $f : \mathbb{Z}^n \to
\mathbb{R}$ with $\|f\|_p = 1$, equality holds in
$$\left(\frac{1}{n} + \frac{1}{p} - 1\right) \int_{\mathbb{Z}^n} f(z)^p \log(f(z)^p)\,dz
  = -\log 2 + \frac{1}{n} \sum_{i=1}^n \log \|\partial_i f\|_1$$
if and only if $f = |A|^{-1/p} \cdot \mathbf{1}_A$ for some integer cuboid $A \subseteq
\mathbb{Z}^n$. -/
theorem mul_integral_rpow_log_eq_log_latticePartial_iff {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p)
        ∂MeasureTheory.Measure.count) =
      -Real.log 2 + (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.log (MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) ↔
      ∃ A : Set (Fin n → ℤ),
        IsIntCuboid A ∧ f = ((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator 1 := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hf_ne := ne_zero_of_lpNorm_count_eq_one hp hnorm
  have hlp_pos := lpNorm_count_pos_of_ne_zero hq_pos hf hf_ne
  have hlog_rhs := log_half_mul_prod_rpow_eq
    (fun i ↦ lpNorm_one_latticePartial_pos_of_ne_zero i hf hf_ne)
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hjensen := mul_integral_rpow_log_le_log_lpNorm hn hp hf hf0 hnorm
    have hgn := lpNorm_le_half_prod_latticePartial_rpow hn hf
    have hlog_gn := Real.log_le_log hlp_pos hgn
    have hlog_eq :
        Real.log
            (MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
              MeasureTheory.Measure.count) =
          Real.log
            ((1 / 2 : ℝ) * ∏ i : Fin n,
              MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
                (1 / (n : ℝ))) :=
      le_antisymm hlog_gn (by linarith [hjensen, heq, hlog_rhs])
    have hgn_eq :
        MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
            MeasureTheory.Measure.count =
          (1 / 2 : ℝ) * ∏ i : Fin n,
            MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
              (1 / (n : ℝ)) :=
      Real.strictMonoOn_log.injOn hlp_pos (lt_of_lt_of_le hlp_pos hgn) hlog_eq
    obtain ⟨c, A, hA, hfA⟩ := (lpNorm_eq_half_prod_latticePartial_rpow_iff hn hf).mp hgn_eq
    have hc_eq := eq_ncard_rpow_neg_inv_of_lpNorm_eq_one hp hA.finite hA.nonempty hf0 hnorm hfA
    exact ⟨A, hA, hc_eq ▸ hfA⟩
  · rintro ⟨A, hA, hfA⟩
    have hjensen_eq :=
      mul_integral_rpow_log_eq_log_lpNorm_of_eq_smul hn hp hA.finite hA.nonempty hfA
    have hgn_eq := (lpNorm_eq_half_prod_latticePartial_rpow_iff hn hf).mpr ⟨_, A, hA, hfA⟩
    rw [hjensen_eq, hgn_eq, hlog_rhs]

/-- **Second sharp discrete logarithmic Sobolev inequality** on $\mathbb{Z}^n$: for $n \ge 2$,
$p > 0$, and any nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ with
$\|f\|_p = 1$,
$$\left(\frac{1}{n} + \frac{1}{p} - 1\right) \int_{\mathbb{Z}^n} f(z)^p \log(f(z)^p)\,dz
  \le \log\left(\frac{1}{2n} \|df\|_1\right).$$ -/
theorem mul_integral_rpow_log_le_log_oneFormLpNorm_graphDiff {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p)
        ∂MeasureTheory.Measure.count) ≤
      Real.log
        ((1 / (2 * (n : ℝ))) *
          (SimpleGraph.intLatticeGraph n).oneFormLpNorm 1
            ((SimpleGraph.intLatticeGraph n).graphDiff f)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hlp_pos := lpNorm_count_pos_of_ne_zero hq_pos hf (ne_zero_of_lpNorm_count_eq_one hp hnorm)
  exact (mul_integral_rpow_log_le_log_lpNorm hn hp hf hf0 hnorm).trans
    (Real.log_le_log hlp_pos (lpNorm_le_inv_two_mul_oneFormLpNorm_graphDiff hn hf))

/-- **Rigidity of the second sharp discrete logarithmic Sobolev inequality** on $\mathbb{Z}^n$: for
$n \ge 2$, $p > 0$, and any nonnegative finitely supported function $f : \mathbb{Z}^n \to
\mathbb{R}$ with $\|f\|_p = 1$, equality holds in
$$\left(\frac{1}{n} + \frac{1}{p} - 1\right) \int_{\mathbb{Z}^n} f(z)^p \log(f(z)^p)\,dz
  = \log\left(\frac{1}{2n} \|df\|_1\right)$$
if and only if $f = |Q|^{-1/p} \cdot \mathbf{1}_Q$ for some integer cube $Q \subseteq
\mathbb{Z}^n$. -/
theorem mul_integral_rpow_log_eq_log_oneFormLpNorm_graphDiff_iff {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p)
        ∂MeasureTheory.Measure.count) =
      Real.log
        ((1 / (2 * (n : ℝ))) *
          (SimpleGraph.intLatticeGraph n).oneFormLpNorm 1
            ((SimpleGraph.intLatticeGraph n).graphDiff f)) ↔
      ∃ Q : Set (Fin n → ℤ),
        IsIntCube Q ∧ f = ((Q.ncard : ℝ) ^ (-(1 / p))) • Q.indicator 1 := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hf_ne := ne_zero_of_lpNorm_count_eq_one hp hnorm
  have hlp_pos := lpNorm_count_pos_of_ne_zero hq_pos hf hf_ne
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hjensen := mul_integral_rpow_log_le_log_lpNorm hn hp hf hf0 hnorm
    have hsob := lpNorm_le_inv_two_mul_oneFormLpNorm_graphDiff hn hf
    have hlog_sob := Real.log_le_log hlp_pos hsob
    have hlog_eq :
        Real.log
            (MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
              MeasureTheory.Measure.count) =
          Real.log
            ((1 / (2 * (n : ℝ))) *
              (SimpleGraph.intLatticeGraph n).oneFormLpNorm 1
                ((SimpleGraph.intLatticeGraph n).graphDiff f)) :=
      le_antisymm hlog_sob (by linarith [hjensen, heq])
    have hsob_eq :=
      Real.strictMonoOn_log.injOn hlp_pos (lt_of_lt_of_le hlp_pos hsob) hlog_eq
    obtain ⟨c, Q, hQ, hfQ⟩ :=
      (lpNorm_eq_inv_two_mul_oneFormLpNorm_graphDiff_iff hn hf).mp hsob_eq
    have hc_eq := eq_ncard_rpow_neg_inv_of_lpNorm_eq_one hp hQ.isIntCuboid.finite
      hQ.isIntCuboid.nonempty hf0 hnorm hfQ
    exact ⟨Q, hQ, hc_eq ▸ hfQ⟩
  · rintro ⟨Q, hQ, hfQ⟩
    have hjensen_eq := mul_integral_rpow_log_eq_log_lpNorm_of_eq_smul hn hp
      hQ.isIntCuboid.finite hQ.isIntCuboid.nonempty hfQ
    have hsob_eq :=
      (lpNorm_eq_inv_two_mul_oneFormLpNorm_graphDiff_iff hn hf).mpr ⟨_, Q, hQ, hfQ⟩
    rw [hjensen_eq, hsob_eq]

/-- **Discrete $L^1$ logarithmic Sobolev inequality** on $\mathbb{Z}^n$ ($p = 1$ specialization):
for $n \ge 2$ and any nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$
with $\|f\|_1 = 1$,
$$\frac{1}{n} \int_{\mathbb{Z}^n} f(z) \log f(z)\,dz \le \log\left(\frac{1}{2n} \|df\|_1\right).$$
-/
theorem inv_mul_integral_mul_log_le_log_oneFormLpNorm_graphDiff {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f 1 MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ)) *
      (∫ z : Fin n → ℤ, f z * Real.log (f z)
        ∂MeasureTheory.Measure.count) ≤
      Real.log
        ((1 / (2 * (n : ℝ))) *
          (SimpleGraph.intLatticeGraph n).oneFormLpNorm 1
            ((SimpleGraph.intLatticeGraph n).graphDiff f)) := by
  have hnorm1 : MeasureTheory.lpNorm f (ENNReal.ofReal 1) MeasureTheory.Measure.count = 1 := by
    rwa [ENNReal.ofReal_one]
  have h := mul_integral_rpow_log_le_log_oneFormLpNorm_graphDiff hn zero_lt_one hf hf0 hnorm1
  simpa [Real.rpow_one] using h

/-- **Rigidity of the discrete $L^1$ logarithmic Sobolev inequality** on $\mathbb{Z}^n$: for
$n \ge 2$ and any nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ with
$\|f\|_1 = 1$, equality holds in
$$\frac{1}{n} \int_{\mathbb{Z}^n} f(z) \log f(z)\,dz = \log\left(\frac{1}{2n} \|df\|_1\right)$$
if and only if $f = |Q|^{-1} \cdot \mathbf{1}_Q$ for some integer cube $Q \subseteq \mathbb{Z}^n$.
-/
theorem inv_mul_integral_mul_log_eq_log_oneFormLpNorm_graphDiff_iff {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f 1 MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ)) *
      (∫ z : Fin n → ℤ, f z * Real.log (f z)
        ∂MeasureTheory.Measure.count) =
      Real.log
        ((1 / (2 * (n : ℝ))) *
          (SimpleGraph.intLatticeGraph n).oneFormLpNorm 1
            ((SimpleGraph.intLatticeGraph n).graphDiff f)) ↔
      ∃ Q : Set (Fin n → ℤ),
        IsIntCube Q ∧ f = (Q.ncard : ℝ)⁻¹ • Q.indicator 1 := by
  have hnorm1 : MeasureTheory.lpNorm f (ENNReal.ofReal 1) MeasureTheory.Measure.count = 1 := by
    rwa [ENNReal.ofReal_one]
  have hiff :=
    mul_integral_rpow_log_eq_log_oneFormLpNorm_graphDiff_iff hn zero_lt_one hf hf0 hnorm1
  simp only [div_one, add_sub_cancel_right, Real.rpow_one, Real.rpow_neg_one] at hiff
  exact hiff

/-- Specialization of `mul_integral_rpow_log_le_log_latticePartial` at $p = n / (n - 1)$, where
the entropy prefactor $\frac{1}{n} + \frac{1}{p} - 1$ vanishes and one recovers the unit-norm
logarithmic form of the sharp discrete Gagliardo–Nirenberg inequality. -/
theorem zero_le_neg_log_two_add_mean_log_latticePartial {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm :
      MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
        MeasureTheory.Measure.count = 1) :
    0 ≤ -Real.log 2 + (1 / (n : ℝ)) * ∑ i : Fin n,
      Real.log (MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
  have h := mul_integral_rpow_log_le_log_latticePartial hn hp_pos hf hf0 hnorm
  have hcoef : 1 / (n : ℝ) + 1 / ((n : ℝ) / ((n : ℝ) - 1)) - 1 = 0 := by
    field_simp [hn_pos.ne']
    ring
  rwa [hcoef, zero_mul] at h

/-- Specialization of `mul_integral_rpow_log_le_log_oneFormLpNorm_graphDiff` at
$p = n / (n - 1)$, where the entropy prefactor $\frac{1}{n} + \frac{1}{p} - 1$ vanishes and one
recovers the unit-norm logarithmic form of the sharp discrete Sobolev inequality. -/
theorem zero_le_log_inv_two_mul_oneFormLpNorm_graphDiff {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm :
      MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
        MeasureTheory.Measure.count = 1) :
    0 ≤ Real.log
      ((1 / (2 * (n : ℝ))) *
        (SimpleGraph.intLatticeGraph n).oneFormLpNorm 1
          ((SimpleGraph.intLatticeGraph n).graphDiff f)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
  have h := mul_integral_rpow_log_le_log_oneFormLpNorm_graphDiff hn hp_pos hf hf0 hnorm
  have hcoef : 1 / (n : ℝ) + 1 / ((n : ℝ) / ((n : ℝ) - 1)) - 1 = 0 := by
    field_simp [hn_pos.ne']
    ring
  rwa [hcoef, zero_mul] at h

end LogSobolev

/-! ### Logarithmic-type Brascamp–Lieb inequality, rigidity, and unscaled counterexample -/

section LogBrascampLieb

/-- **Logarithmic-type discrete Brascamp–Lieb inequality** on $\mathbb{Z}^n$: for $n \ge 2$,
$p > 0$, and any nonnegative finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ with
$\|f\|_p = 1$,
$$\left(\frac{1}{n} + \frac{1}{p} - 1\right) \int_{\mathbb{Z}^n} f(z)^p \log(f(z)^p)\,dz
  \le \frac{1}{n} \sum_{i=1}^n \log \|f_i\|_1,$$
where $f_i = \mathrm{coordMax}\;i\;f$. -/
theorem mul_integral_rpow_log_le_mean_log_coordMax {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p)
        ∂MeasureTheory.Measure.count) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.log (MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hf_ne := ne_zero_of_lpNorm_count_eq_one hp hnorm
  have hlp_pos := lpNorm_count_pos_of_ne_zero hq_pos hf hf_ne
  rw [← log_prod_rpow_eq (fun i ↦ lpNorm_one_coordMax_pos_of_ne_zero i hf hf0 hf_ne)]
  exact (mul_integral_rpow_log_le_log_lpNorm hn hp hf hf0 hnorm).trans
    (Real.log_le_log hlp_pos (lpNorm_le_prod_coordMax_rpow hn hf hf0))

/-- **Rigidity of the logarithmic-type discrete Brascamp–Lieb inequality** on $\mathbb{Z}^n$: for
$n \ge 2$, $p > 0$, and any nonnegative finitely supported function $f : \mathbb{Z}^n \to
\mathbb{R}$ with $\|f\|_p = 1$, equality holds in
$$\left(\frac{1}{n} + \frac{1}{p} - 1\right) \int_{\mathbb{Z}^n} f(z)^p \log(f(z)^p)\,dz
  = \frac{1}{n} \sum_{i=1}^n \log \|f_i\|_1$$
if and only if $f = |A|^{-1/p} \cdot \mathbf{1}_A$ for some subset $A \subseteq \mathbb{Z}^n$
satisfying $A = \prod_{i=1}^n \pi_i(A)$. -/
theorem mul_integral_rpow_log_eq_mean_log_coordMax_iff {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 0 < p) {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count = 1) :
    (1 / (n : ℝ) + 1 / p - 1) *
      (∫ z : Fin n → ℤ, (f z ^ p) * Real.log (f z ^ p)
        ∂MeasureTheory.Measure.count) =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.log (MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ↔
      ∃ A : Set (Fin n → ℤ),
        A = (Set.pi Set.univ fun i : Fin n ↦ (· i) '' A) ∧
          f = ((A.ncard : ℝ) ^ (-(1 / p))) • A.indicator 1 := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hf_ne := ne_zero_of_lpNorm_count_eq_one hp hnorm
  have hlp_pos := lpNorm_count_pos_of_ne_zero hq_pos hf hf_ne
  have hlog_rhs := log_prod_rpow_eq (fun i ↦ lpNorm_one_coordMax_pos_of_ne_zero i hf hf0 hf_ne)
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hjensen := mul_integral_rpow_log_le_log_lpNorm hn hp hf hf0 hnorm
    have hbl := lpNorm_le_prod_coordMax_rpow hn hf hf0
    have hlog_bl := Real.log_le_log hlp_pos hbl
    have hlog_eq :
        Real.log
            (MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
              MeasureTheory.Measure.count) =
          Real.log
            ((∏ i : Fin n,
              MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
              (1 / (n : ℝ))) :=
      le_antisymm hlog_bl (by linarith [hjensen, heq, hlog_rhs])
    have hbl_eq := Real.strictMonoOn_log.injOn hlp_pos (lt_of_lt_of_le hlp_pos hbl) hlog_eq
    obtain ⟨c, A, _, hprod, hfA⟩ := (lpNorm_eq_prod_coordMax_rpow_iff hn hf hf0).mp hbl_eq
    obtain ⟨hA_fin, hA_ne, _⟩ := finite_and_nonempty_of_smul_indicator_ne_zero hf hf_ne hfA
    have hc_eq := eq_ncard_rpow_neg_inv_of_lpNorm_eq_one hp hA_fin hA_ne hf0 hnorm hfA
    exact ⟨A, hprod, hc_eq ▸ hfA⟩
  · rintro ⟨A, hprod, hfA⟩
    obtain ⟨hA_fin, hA_ne, _⟩ := finite_and_nonempty_of_smul_indicator_ne_zero hf hf_ne hfA
    have hA_pos : (0 : ℝ) < A.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hA_fin).mpr hA_ne)
    have hc_pos : 0 < (A.ncard : ℝ) ^ (-(1 / p)) := Real.rpow_pos_of_pos hA_pos _
    have hjensen_eq :=
      mul_integral_rpow_log_eq_log_lpNorm_of_eq_smul hn hp hA_fin hA_ne hfA
    have hbl_eq := (lpNorm_eq_prod_coordMax_rpow_iff hn hf hf0).mpr ⟨_, A, hc_pos, hprod, hfA⟩
    rw [hjensen_eq, hbl_eq, hlog_rhs]

/-- Specialization of `mul_integral_rpow_log_le_mean_log_coordMax` at $p = n / (n - 1)$, where
the entropy prefactor $\frac{1}{n} + \frac{1}{p} - 1$ vanishes and one recovers the unit-norm
logarithmic form of the discrete Brascamp–Lieb inequality. -/
theorem zero_le_mean_log_coordMax {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (hnorm :
      MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
        MeasureTheory.Measure.count = 1) :
    0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
      Real.log (MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos (by linarith)
  have h := mul_integral_rpow_log_le_mean_log_coordMax hn hp_pos hf hf0 hnorm
  have hcoef : 1 / (n : ℝ) + 1 / ((n : ℝ) / ((n : ℝ) - 1)) - 1 = 0 := by
    field_simp [hn_pos.ne']
    ring
  rwa [hcoef, zero_mul] at h

/-- On $\mathbb{Z}^2$ ($n = 2$, $p = 1$), the unit square $Q = \{0, 1\}^2$ and its $L^1$-normalized
indicator $f = |Q|^{-1} \mathbf{1}_Q = \frac{1}{4} \mathbf{1}_Q$ satisfy all hypotheses of the
logarithmic-type Brascamp–Lieb inequality and its rigidity condition $Q = \prod_{i=1}^2 \pi_i(Q)$,
yet violate the unscaled inequality without the factor $1 / n$ before $\sum_{i=1}^n \log \|f_i\|_1$.
-/
theorem exists_counterexample_unscaled_log_brascamp_lieb :
    ∃ (Q : Set (Fin 2 → ℤ)) (f : (Fin 2 → ℤ) → ℝ),
      IsIntCube Q ∧
        (Q = Set.pi Set.univ fun i : Fin 2 ↦ (· i) '' Q) ∧
        f.support.Finite ∧ 0 ≤ f ∧
        MeasureTheory.lpNorm f (ENNReal.ofReal 1) MeasureTheory.Measure.count = 1 ∧
        f = ((Q.ncard : ℝ) ^ (-(1 / (1 : ℝ)))) • Q.indicator 1 ∧
        (∀ i : Fin 2,
          0 < MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ∧
        ¬ ((1 / (2 : ℝ) + 1 / (1 : ℝ) - 1) *
          (∫ z : Fin 2 → ℤ, (f z ^ (1 : ℝ)) * Real.log (f z ^ (1 : ℝ))
            ∂MeasureTheory.Measure.count) ≤
          ∑ i : Fin 2,
            Real.log (MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count)) := by
  let Q : Set (Fin 2 → ℤ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℤ) 1
  let f : (Fin 2 → ℤ) → ℝ := ((Q.ncard : ℝ) ^ (-(1 / (1 : ℝ)))) • Q.indicator 1
  have hcube : IsIntCube Q := isIntCube_iff.mpr ⟨0, 1, fun _ ↦ zero_le_one, fun _ _ ↦ rfl, rfl⟩
  have hprod : Q = Set.pi Set.univ fun i : Fin 2 ↦ (· i) '' Q := hcube.isIntCuboid.eq_pi_proj
  have hQ_fin : Q.Finite := hcube.isIntCuboid.finite
  have hQ_ne : Q.Nonempty := hcube.isIntCuboid.nonempty
  have hf_fin : f.support.Finite := support_smul_indicator_one_finite _ hQ_fin
  have hc_nn : 0 ≤ (Q.ncard : ℝ) ^ (-(1 / (1 : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hf0 : 0 ≤ f := fun z ↦
    mul_nonneg hc_nn (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  have hnorm : MeasureTheory.lpNorm f (ENNReal.ofReal 1) MeasureTheory.Measure.count = 1 :=
    lpNorm_rpow_neg_inv_smul_indicator_eq_one zero_lt_one hQ_fin hQ_ne
  have hf_ne := ne_zero_of_lpNorm_count_eq_one zero_lt_one hnorm
  have hcm_pos : ∀ i : Fin 2,
      0 < MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count :=
    fun i ↦ lpNorm_one_coordMax_pos_of_ne_zero i hf_fin hf0 hf_ne
  have hQ_card : (Q.ncard : ℝ) = 4 := by
    refine (ncard_pi_Icc_cast (n := 2) (a := 0) (b := 1) (fun _ ↦ zero_le_one)).trans ?_
    rw [Fin.prod_univ_two]
    norm_num
  have hmean_eq := (mul_integral_rpow_log_eq_mean_log_coordMax_iff (by decide : 2 ≤ 2)
    zero_lt_one hf_fin hf0 hnorm).mpr ⟨Q, hprod, rfl⟩
  have hlhs_val := mul_integral_rpow_log_smul_indicator_eq zero_lt_one hQ_fin hQ_ne
  change (1 / (2 : ℝ) + 1 / (1 : ℝ) - 1) *
      (∫ z : Fin 2 → ℤ, (f z ^ (1 : ℝ)) * Real.log (f z ^ (1 : ℝ))
        ∂MeasureTheory.Measure.count) =
    (1 - 1 / (2 : ℝ) - 1 / (1 : ℝ)) * Real.log (Q.ncard : ℝ) at hlhs_val
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨Q, f, hcube, hprod, hf_fin, hf0, hnorm, rfl, hcm_pos, fun hunscaled ↦ ?_⟩
  rw [hQ_card] at hlhs_val
  linarith

end LogBrascampLieb

/-! ### Non-square cuboid witness separating Gagliardo–Nirenberg and Sobolev extremizers -/

section NonVacuityWitness

/-- Concrete witness on $\mathbb{Z}^2$ exhibiting the non-square cuboid
$R = [0, 2] \times [0, 1]$ ($|R| = 6$) and its $L^1$-normalized indicator $f = \frac{1}{6}
\mathbf{1}_R$: $R$ is an integer cuboid that is not an integer cube, equality holds in the sharp
Gagliardo–Nirenberg inequality and in the first logarithmic Sobolev inequality ($p = 1$), and
strict inequality holds in both the sharp Sobolev inequality and the $L^1$ logarithmic Sobolev
inequality. -/
theorem exists_cuboid_not_cube_strict_sobolev :
    ∃ (R : Set (Fin 2 → ℤ)) (f : (Fin 2 → ℤ) → ℝ),
      IsIntCuboid R ∧ ¬ IsIntCube R ∧ R.ncard = 6 ∧
        f.support.Finite ∧ 0 ≤ f ∧
        MeasureTheory.lpNorm f 1 MeasureTheory.Measure.count = 1 ∧
        f = (6 : ℝ)⁻¹ • R.indicator 1 ∧
        MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
          MeasureTheory.Measure.count =
          (1 / 2 : ℝ) * ∏ i : Fin 2,
            MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count ^
              (1 / (2 : ℝ)) ∧
        (1 / (2 : ℝ) + 1 / (1 : ℝ) - 1) *
          (∫ z : Fin 2 → ℤ, (f z ^ (1 : ℝ)) * Real.log (f z ^ (1 : ℝ))
            ∂MeasureTheory.Measure.count) =
          -Real.log 2 + (1 / (2 : ℝ)) * ∑ i : Fin 2,
            Real.log (MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count) ∧
        MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
          MeasureTheory.Measure.count <
          (1 / (2 * (2 : ℝ))) *
            (SimpleGraph.intLatticeGraph 2).oneFormLpNorm 1
              ((SimpleGraph.intLatticeGraph 2).graphDiff f) ∧
        (1 / (2 : ℝ)) *
          (∫ z : Fin 2 → ℤ, f z * Real.log (f z)
            ∂MeasureTheory.Measure.count) <
          Real.log
            ((1 / (2 * (2 : ℝ))) *
              (SimpleGraph.intLatticeGraph 2).oneFormLpNorm 1
                ((SimpleGraph.intLatticeGraph 2).graphDiff f)) := by
  let a : Fin 2 → ℤ := 0
  let b : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 1
  let R : Set (Fin 2 → ℤ) := Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (a i) (b i)
  let f : (Fin 2 → ℤ) → ℝ := (6 : ℝ)⁻¹ • R.indicator 1
  have hab : ∀ i : Fin 2, a i ≤ b i := by intro i; fin_cases i <;> decide
  have hcub : IsIntCuboid R := isIntCuboid_iff.mpr ⟨a, b, hab, rfl⟩
  have hcard_real : (R.ncard : ℝ) = 6 := by
    refine (ncard_pi_Icc_cast hab).trans ?_
    rw [Fin.prod_univ_two]
    norm_num [a, b]
  have hcard : R.ncard = 6 := by exact_mod_cast hcard_real
  have hnot_cube : ¬ IsIntCube R := by
    intro hcube
    have heq01 := hcub.isIntCube_iff_lpNorm_eq.mp hcube 0 1
    have h0 := lpNorm_one_latticePartial_indicator_pi_Icc (0 : Fin 2) hab
    have h1 := lpNorm_one_latticePartial_indicator_pi_Icc (1 : Fin 2) hab
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he0, Finset.prod_singleton] at h0
    rw [he1, Finset.prod_singleton] at h1
    change
        MeasureTheory.lpNorm (latticePartial 0 (R.indicator 1)) 1 MeasureTheory.Measure.count =
          2 * ((b 1 : ℝ) - a 1 + 1) at h0
    change
        MeasureTheory.lpNorm (latticePartial 1 (R.indicator 1)) 1 MeasureTheory.Measure.count =
          2 * ((b 0 : ℝ) - a 0 + 1) at h1
    rw [h0, h1] at heq01
    norm_num [a, b] at heq01
  have hf_fin : f.support.Finite := support_smul_indicator_one_finite _ hcub.finite
  have hf0 : 0 ≤ f := fun z ↦
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  have hf_rpow : f = ((R.ncard : ℝ) ^ (-(1 / (1 : ℝ)))) • R.indicator 1 := by
    rw [hcard_real, div_one, Real.rpow_neg_one]
  have hnorm_ofReal1 :
      MeasureTheory.lpNorm f (ENNReal.ofReal 1) MeasureTheory.Measure.count = 1 := by
    rw [hf_rpow]
    exact lpNorm_rpow_neg_inv_smul_indicator_eq_one zero_lt_one hcub.finite hcub.nonempty
  have hnorm1 : MeasureTheory.lpNorm f 1 MeasureTheory.Measure.count = 1 := by
    rwa [← ENNReal.ofReal_one]
  have hgn_eq := (lpNorm_eq_half_prod_latticePartial_rpow_iff (by decide : 2 ≤ 2) hf_fin).mpr
    ⟨(6 : ℝ)⁻¹, R, hcub, rfl⟩
  have hls1_eq := (mul_integral_rpow_log_eq_log_latticePartial_iff (by decide : 2 ≤ 2)
    zero_lt_one hf_fin hf0 hnorm_ofReal1).mpr ⟨R, hcub, hf_rpow⟩
  have hR_eq_of_smul : ∀ (c : ℝ) (Q : Set (Fin 2 → ℤ)),
      f = c • Q.indicator 1 → R = Q := by
    intro c Q hfQ
    obtain ⟨z₀, hz₀⟩ := hcub.nonempty
    have hc_ne : c ≠ 0 := by
      rintro rfl
      have hv := congr_fun hfQ z₀
      simp [f, hz₀] at hv
    ext z
    constructor <;> intro hz
    · by_contra hzQ
      have hv := congr_fun hfQ z
      simp [f, hz, hzQ] at hv
    · by_contra hzR
      have hv := congr_fun hfQ z
      simp [f, hz, hzR] at hv
      exact hc_ne hv.symm
  have hsob_lt :
      MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
          MeasureTheory.Measure.count <
        (1 / (2 * (2 : ℝ))) *
          (SimpleGraph.intLatticeGraph 2).oneFormLpNorm 1
            ((SimpleGraph.intLatticeGraph 2).graphDiff f) := by
    refine lt_of_le_of_ne
      (lpNorm_le_inv_two_mul_oneFormLpNorm_graphDiff (by decide : 2 ≤ 2) hf_fin) fun heq ↦ ?_
    obtain ⟨c, Q, hQ, hfQ⟩ :=
      (lpNorm_eq_inv_two_mul_oneFormLpNorm_graphDiff_iff (by decide : 2 ≤ 2) hf_fin).mp heq
    exact hnot_cube (hR_eq_of_smul c Q hfQ ▸ hQ)
  have hls2_lt :
      (1 / (2 : ℝ)) *
          (∫ z : Fin 2 → ℤ, f z * Real.log (f z) ∂MeasureTheory.Measure.count) <
        Real.log
          ((1 / (2 * (2 : ℝ))) *
            (SimpleGraph.intLatticeGraph 2).oneFormLpNorm 1
              ((SimpleGraph.intLatticeGraph 2).graphDiff f)) := by
    refine lt_of_le_of_ne
      (inv_mul_integral_mul_log_le_log_oneFormLpNorm_graphDiff (by decide : 2 ≤ 2)
        hf_fin hf0 hnorm1) fun heq ↦ ?_
    obtain ⟨Q, hQ, hfQ⟩ :=
      (inv_mul_integral_mul_log_eq_log_oneFormLpNorm_graphDiff_iff (by decide : 2 ≤ 2)
        hf_fin hf0 hnorm1).mp heq
    exact hnot_cube (hR_eq_of_smul (Q.ncard : ℝ)⁻¹ Q hfQ ▸ hQ)
  exact ⟨R, f, hcub, hnot_cube, hcard, hf_fin, hf0, hnorm1,
    rfl, hgn_eq, hls1_eq, hsob_lt, hls2_lt⟩

end NonVacuityWitness

end Papers.arxiv_2511_00393
