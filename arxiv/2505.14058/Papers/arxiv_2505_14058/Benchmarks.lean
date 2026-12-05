module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Adwan and Nicola Sottocornola,
   "A Characterization of a Subclass of Separate Ratio-Type Copulas", arXiv:2505.14058 (v1),
   https://arxiv.org/abs/2505.14058. Original paper copyright (c) 2025 Ziad Adwan and Nicola
   Sottocornola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_14058.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Benchmark Generator Families and Parameter-Range Analysis

This module formalizes the univariate benchmark generator families and bivariate generator pairs
analyzed for separate ratio-type copulas, verifying regularity (`ContDiffOn ℝ 1 _ (Set.Icc 0 1)`),
boundary normalization (`B1`), strict decrease (`B2`), concavity (`B3`), endpoint derivatives
$-f'(1)$, the derivative-bound condition (`B4`)
$$H(u, v) = f(u)(1 - v g'(v)) + g(v)(1 - u f'(u)) \le \max\{-f'(1), -g'(1)\} + 1,$$
and the product bound (`A3`) $f(u) g(v) \le 1 - u v$ on $[0, 1]^2$, together with sharp
parameter-range theorems and counterexamples where `A3` or `B2` fails.

## Main declarations

* `Papers.arxiv_2505_14058.powerBenchGen`, `Papers.arxiv_2505_14058.logBenchGen`,
  `Papers.arxiv_2505_14058.cosBenchGen`, `Papers.arxiv_2505_14058.affineBenchGen`,
  `Papers.arxiv_2505_14058.expProdBenchGen`, `Papers.arxiv_2505_14058.expRatioBenchGen`: the
  six smooth univariate benchmark generator families $1 - u^n$, $\log_b(u + b(1 - u))$,
  $\cos(\pi u / 2)$, $1 - u$, $(1 - u) e^{c u}$, and $(e^{a u} - e^a)/(1 - e^a)$.
* Univariate `ContDiffOn`, boundary (`B1`), `StrictAntiOn` (`B2`), `ConcaveOn` (`B3`), and
  endpoint-derivative theorems for each smooth benchmark generator family on `Set.Icc (0 : ℝ) 1`.
* `Papers.arxiv_2505_14058.powerBenchGen_B4`,
  `Papers.arxiv_2505_14058.powerBenchGen_A3_of_le_two`,
  `Papers.arxiv_2505_14058.not_powerBenchGen_A3_of_two_lt`: symmetric power-generator pair
  (`1 ≤ n`).
* `Papers.arxiv_2505_14058.logBenchGen_B4`,
  `Papers.arxiv_2505_14058.logBenchGen_A3_of_le_forty_one`,
  `Papers.arxiv_2505_14058.not_logBenchGen_A3_sixty_four`: symmetric logarithmic-generator pair
  (`1 < b`).
* `Papers.arxiv_2505_14058.cosBenchGen_B4`, `Papers.arxiv_2505_14058.cosBenchGen_A3`: symmetric
  cosine-generator pair.
* `Papers.arxiv_2505_14058.affineBenchGen_logBenchGen_B4`,
  `Papers.arxiv_2505_14058.affineBenchGen_logBenchGen_A3`,
  `Papers.arxiv_2505_14058.affineBenchGen_logBenchGen_A3_forty_two`: mixed affine-logarithmic pair
  (`1 < b`).
* `Papers.arxiv_2505_14058.cosBenchGen_affineBenchGen_B4`,
  `Papers.arxiv_2505_14058.cosBenchGen_affineBenchGen_A3`: mixed cosine-affine pair.
* `Papers.arxiv_2505_14058.logBenchGen_cosBenchGen_B4`,
  `Papers.arxiv_2505_14058.logBenchGen_cosBenchGen_A3_of_le_forty_one`,
  `Papers.arxiv_2505_14058.not_logBenchGen_cosBenchGen_A3_large`: mixed logarithmic-cosine pair
  (`1 < b`).
* `Papers.arxiv_2505_14058.expProdBenchGen_B4`, `Papers.arxiv_2505_14058.expProdBenchGen_A3`:
  symmetric exponential-product pair (`0 ≤ c ≤ 1`).
* `Papers.arxiv_2505_14058.expRatioBenchGen_B4`,
  `Papers.arxiv_2505_14058.expRatioBenchGen_A3_of_le`,
  `Papers.arxiv_2505_14058.expRatioBenchGen_A3_ninety_three_twenty_fifths`,
  `Papers.arxiv_2505_14058.not_expRatioBenchGen_A3_four`: symmetric exponential-ratio pair
  (`0 < a`).
* `Papers.arxiv_2505_14058.piecewiseLinearCap_B1`,
  `Papers.arxiv_2505_14058.antitoneOn_piecewiseLinearCap_Icc`,
  `Papers.arxiv_2505_14058.concaveOn_piecewiseLinearCap_Icc`,
  `Papers.arxiv_2505_14058.neg_derivWithin_piecewiseLinearCap_Icc_one`,
  `Papers.arxiv_2505_14058.not_piecewiseLinearCap_B2`,
  `Papers.arxiv_2505_14058.not_piecewiseLinearCap_A3`,
  `Papers.arxiv_2505_14058.not_piecewiseLinearCap_B4`: symmetric piecewise-linear cap pair $h_M$
  (`1 < M < 2`).

## Source correspondence

* Appendix Table 1 (`\label{table1}`, `lines 805–845` of
  `2025.A_characterization....tex` in `arXiv:2505.14058v1`):
  - Row 1 (`lines 817–818`, $f(u) = 1 - u^n$, $g(v) = 1 - v^n$): `powerBenchGen_B4`,
    `powerBenchGen_A3_of_le_two`, `not_powerBenchGen_A3_of_two_lt`.
  - Row 2 (`line 821`, $f(u) = \log_b(u + b(1 - u))$, $g(v) = \log_b(v + b(1 - v))$):
    `logBenchGen_B4`, `logBenchGen_A3_of_le_forty_one`, `not_logBenchGen_A3_sixty_four`.
  - Row 3 (`line 824`, $f(u) = \cos(\pi u / 2)$, $g(v) = \cos(\pi v / 2)$):
    `cosBenchGen_B4`, `cosBenchGen_A3`.
  - Row 4 (`lines 826–827`, $f(u) = 1 - u$, $g(v) = \log_b(v + b(1 - v))$):
    `affineBenchGen_logBenchGen_B4`, `affineBenchGen_logBenchGen_A3`,
    `affineBenchGen_logBenchGen_A3_forty_two`.
  - Row 5 (`line 829`, $f(u) = \cos(\pi u / 2)$, $g(v) = 1 - v$):
    `cosBenchGen_affineBenchGen_B4`, `cosBenchGen_affineBenchGen_A3`.
  - Row 6 (`line 831`, $f(u) = \log_b(u + b(1 - u))$, $g(v) = \cos(\pi v / 2)$):
    `logBenchGen_cosBenchGen_B4`, `logBenchGen_cosBenchGen_A3_of_le_forty_one`,
    `not_logBenchGen_cosBenchGen_A3_large`.
  - Row 7 (`line 833`, $f(u) = (1 - u) e^{c u}$, $g(v) = (1 - v) e^{c v}$):
    `expProdBenchGen_B4`, `expProdBenchGen_A3`.
  - Row 8 (`lines 835–836`, $f(u) = (e^{a u} - e^a)/(1 - e^a)$ symmetrically):
    `expRatioBenchGen_B4`, `expRatioBenchGen_A3_of_le`,
    `expRatioBenchGen_A3_ninety_three_twenty_fifths`, `not_expRatioBenchGen_A3_four`.
  - Row 9 (`line 838`, $f(u) = h_M(u)$, $g(v) = h_M(v)$, $1 < M < 2$):
    `piecewiseLinearCap_B1`, `antitoneOn_piecewiseLinearCap_Icc`,
    `concaveOn_piecewiseLinearCap_Icc`, `not_piecewiseLinearCap_B2`,
    `not_piecewiseLinearCap_A3`, `not_piecewiseLinearCap_B4`.

## Formalization Notes

In Appendix Table 1 (`\label{table}`, `lines 817–839` of `arXiv:2505.14058v1`), all `B1`, `B3`, and
`B4` entries are verified as printed, whereas several `A3` entries (and the `B2, A3` entries on
Row 9) exhibit statement discrepancies:

1. **Row 2 (`line 821`)**: `A3` is listed as `T` for all $1 < b$. It holds for $1 < b \le 41$
   (`logBenchGen_A3_of_le_forty_one`, via inverse duality with `expRatioBenchGen` at $a = 93/25$)
   and fails for large $b$, e.g. at $b = 64$, $u = v = 7/8$ (`not_logBenchGen_A3_sixty_four`).
2. **Row 4 (`lines 826–827`)**: `A3` is split at $b = 41$ and marked `F` for $41 < b$. Because
   $0 \le \log_b(v + b(1 - v)) \le 1$, $(1 - u) \log_b(v + b(1 - v)) \le 1 - u \le 1 - u v$ holds
   for every $1 < b$ (`affineBenchGen_logBenchGen_A3`, `affineBenchGen_logBenchGen_A3_forty_two`).
3. **Row 6 (`line 831`, first column prints $v$ for $u$)**: `A3` is listed as `T` for all $1 < b$.
   It holds for $1 < b \le 41$ (`logBenchGen_cosBenchGen_A3_of_le_forty_one`) and fails as
   $b \to \infty$, e.g. $b = 2^{20}$ at $u = 3/4, v = 1/2$ (`not_logBenchGen_cosBenchGen_A3_large`).
4. **Row 8 (`lines 835–836`)**: the printed threshold $3.7$ rounds the quarter-circle tangency
   value ($\approx 3.723$); `A3` holds on $(0, 37/10]$ (`expRatioBenchGen_A3_of_le`) and at
   $a = 93/25 > 37/10$ (`expRatioBenchGen_A3_ninety_three_twenty_fifths`), failing at $a = 4$
   (`not_expRatioBenchGen_A3_four`).
5. **Row 9 (`line 838`)**: for $1 < M < 2$, $h_M = 1$ on $[0, 1 - 1/M]$ ($1 - 1/M > 0$), so $h_M$ is
   antitone (`antitoneOn_piecewiseLinearCap_Icc`) rather than strictly decreasing
   (`not_piecewiseLinearCap_B2`), and `A3` fails at $u = v = 1 - 1/M$ (`not_piecewiseLinearCap_A3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_14058

open Finset Function Set ProbabilityTheory

/-! ### Section 1: Smooth Benchmark Generator Definitions -/

/-- Power benchmark generator $f(u) = 1 - u^n$. -/
def powerBenchGen (n : ℝ) (u : ℝ) : ℝ := 1 - u ^ n

theorem powerBenchGen_def (n : ℝ) (u : ℝ) : powerBenchGen n u = 1 - u ^ n := (rfl)

@[simp, grind =]
theorem powerBenchGen_apply (n : ℝ) (u : ℝ) : powerBenchGen n u = 1 - u ^ n := (rfl)

/-- Logarithmic benchmark generator $f(u) = \frac{\ln(u + b(1 - u))}{\ln b}$. -/
def logBenchGen (b : ℝ) (u : ℝ) : ℝ := Real.log (u + b * (1 - u)) / Real.log b

theorem logBenchGen_def (b : ℝ) (u : ℝ) :
    logBenchGen b u = Real.log (u + b * (1 - u)) / Real.log b := (rfl)

@[simp, grind =]
theorem logBenchGen_apply (b : ℝ) (u : ℝ) :
    logBenchGen b u = Real.log (u + b * (1 - u)) / Real.log b := (rfl)

/-- Cosine benchmark generator $f(u) = \cos(\pi u / 2)$. -/
def cosBenchGen (u : ℝ) : ℝ := Real.cos (Real.pi * u / 2)

theorem cosBenchGen_def (u : ℝ) : cosBenchGen u = Real.cos (Real.pi * u / 2) := (rfl)

@[simp, grind =]
theorem cosBenchGen_apply (u : ℝ) : cosBenchGen u = Real.cos (Real.pi * u / 2) := (rfl)

/-- Affine benchmark generator $f(u) = 1 - u$. -/
def affineBenchGen (u : ℝ) : ℝ := 1 - u

theorem affineBenchGen_def (u : ℝ) : affineBenchGen u = 1 - u := (rfl)

@[simp, grind =]
theorem affineBenchGen_apply (u : ℝ) : affineBenchGen u = 1 - u := (rfl)

/-- Exponential-product benchmark generator $f(u) = (1 - u) e^{c u}$. -/
def expProdBenchGen (c : ℝ) (u : ℝ) : ℝ := (1 - u) * Real.exp (c * u)

theorem expProdBenchGen_def (c : ℝ) (u : ℝ) :
    expProdBenchGen c u = (1 - u) * Real.exp (c * u) := (rfl)

@[simp, grind =]
theorem expProdBenchGen_apply (c : ℝ) (u : ℝ) :
    expProdBenchGen c u = (1 - u) * Real.exp (c * u) := (rfl)

/-- Exponential-ratio benchmark generator $f(u) = \frac{e^{a u} - e^a}{1 - e^a}$. -/
def expRatioBenchGen (a : ℝ) (u : ℝ) : ℝ := (Real.exp (a * u) - Real.exp a) / (1 - Real.exp a)

theorem expRatioBenchGen_def (a : ℝ) (u : ℝ) :
    expRatioBenchGen a u = (Real.exp (a * u) - Real.exp a) / (1 - Real.exp a) := (rfl)

@[simp, grind =]
theorem expRatioBenchGen_apply (a : ℝ) (u : ℝ) :
    expRatioBenchGen a u = (Real.exp (a * u) - Real.exp a) / (1 - Real.exp a) := (rfl)

/-! ### Section 2: Reusable Bilinear `B4`, Quarter-Circle `A3`, and Calculus Helpers -/

private lemma derivWithin_Icc_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ}
    (hd : HasDerivAt f d x) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin f (Set.Icc 0 1) x = d := by
  rw [derivWithin_Icc_zero_one_eq_deriv hd.differentiableAt hx, hd.deriv]

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  rw [show (-1 : ℝ) = 0 - 1 by ring]
  exact (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  rw [show c * Real.exp (c * x) = Real.exp (c * x) * (c * 1) by ring]
  exact (Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)

private lemma convexOn_exp_const_mul (c : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (c * t)) :=
  convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ c)

private lemma bilinear_one_sub_bound {M x y Bx By : ℝ} (hM : 1 ≤ M)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1)
    (hBx : Bx ≤ M * (1 - x)) (hBy : By ≤ M * (1 - y)) :
    x * (1 + By) + y * (1 + Bx) ≤ M + 1 := by
  have h1 := mul_le_mul_of_nonneg_left (show 1 + By ≤ 1 + M * (1 - y) by linarith) hx₀
  have h2 := mul_le_mul_of_nonneg_left (show 1 + Bx ≤ 1 + M * (1 - x) by linarith) hy₀
  have hp1 : 0 ≤ (M + 1) * (1 - x) * (1 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hp2 : 0 ≤ (M - 1) * x * y := mul_nonneg (mul_nonneg (by linarith) hx₀) hy₀
  nlinarith

private lemma separateRatioH_le_of_mul_one_sub {f g : ℝ → ℝ} {a b : ℝ} {u v : unitInterval}
    (ha₁ : 1 ≤ a) (hfu : f u ∈ Set.Icc (0 : ℝ) 1) (hgv : g v ∈ Set.Icc (0 : ℝ) 1)
    (hdf : -(u : ℝ) * derivWithin f (Set.Icc 0 1) u ≤ a * (1 - f u))
    (hdg : -(v : ℝ) * derivWithin g (Set.Icc 0 1) v ≤ b * (1 - g v)) :
    separateRatioH f g u v ≤ max a b + 1 := by
  have hdfM := hdf.trans (mul_le_mul_of_nonneg_right (le_max_left a b) (sub_nonneg.mpr hfu.2))
  have hdgM := hdg.trans (mul_le_mul_of_nonneg_right (le_max_right a b) (sub_nonneg.mpr hgv.2))
  rw [separateRatioH_apply]
  convert bilinear_one_sub_bound (ha₁.trans (le_max_left a b))
    hfu.1 hfu.2 hgv.1 hgv.2 hdfM hdgM using 1
  ring

private lemma separateRatioH_le_of_cos_type {f g : ℝ → ℝ} {M : ℝ} {u v : unitInterval}
    (hM : 3 / 2 ≤ M) (hfu : f u ∈ Set.Icc (0 : ℝ) 1) (hgv : g v ∈ Set.Icc (0 : ℝ) 1)
    (hdf₁ : -(u : ℝ) * derivWithin f (Set.Icc 0 1) u ≤ max 2 M * (1 - f u))
    (hdf₂ : -(u : ℝ) * derivWithin f (Set.Icc 0 1) u ≤ M - f u)
    (hdg₁ : -(v : ℝ) * derivWithin g (Set.Icc 0 1) v ≤ max 2 M * (1 - g v))
    (hdg₂ : -(v : ℝ) * derivWithin g (Set.Icc 0 1) v ≤ M - g v) :
    separateRatioH f g u v ≤ M + 1 := by
  set x := f u; set y := g v
  set Bx := -(u : ℝ) * derivWithin f (Set.Icc 0 1) u
  set By := -(v : ℝ) * derivWithin g (Set.Icc 0 1) v
  rw [show separateRatioH f g u v = x * (1 + By) + y * (1 + Bx) by rw [separateRatioH_apply]; ring]
  rcases le_total 2 M with hM2 | hM2
  · rw [max_eq_right hM2] at hdf₁ hdg₁
    exact bilinear_one_sub_bound (by linarith) hfu.1 hfu.2 hgv.1 hgv.2 hdf₁ hdg₁
  · rw [max_eq_left hM2] at hdf₁ hdg₁
    have hx_m := mul_le_mul_of_nonneg_left (show 1 + By ≤ 1 + M - y by linarith) hfu.1
    have hx_2 := mul_le_mul_of_nonneg_left (show 1 + By ≤ 1 + 2 * (1 - y) by linarith) hfu.1
    have hy_m := mul_le_mul_of_nonneg_left (show 1 + Bx ≤ 1 + M - x by linarith) hgv.1
    have hy_2 := mul_le_mul_of_nonneg_left (show 1 + Bx ≤ 1 + 2 * (1 - x) by linarith) hgv.1
    rcases le_total x (2 - M) with hx | hx <;> rcases le_total y (2 - M) with hy | hy
    · have hp1 : 0 ≤ (M + 1) * (1 - x - y) := mul_nonneg (by linarith) (by linarith)
      have hp2 : 0 ≤ 2 * x * y := mul_nonneg (mul_nonneg (by norm_num) hfu.1) hgv.1
      nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hgv.2) (show 0 ≤ M + 1 - 3 * x by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hfu.2) (show 0 ≤ M + 1 - 3 * y by linarith)]
    · have hident : (M - 1) * ((M + 1) - (x * (1 + 2 * (1 - y)) + y * (1 + 2 * (1 - x)))) =
          (x - (2 - M)) * (y - (2 - M)) + (4 * M - 5) * (1 - x) * (1 - y) := by ring
      have hrhs : 0 ≤ (x - (2 - M)) * (y - (2 - M)) + (4 * M - 5) * (1 - x) * (1 - y) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hfu.2)) (sub_nonneg.mpr hgv.2))
      have hm : 0 ≤ (M - 1) * ((M + 1) - (x * (1 + 2 * (1 - y)) + y * (1 + 2 * (1 - x)))) := by
        linarith
      linarith [nonneg_of_mul_nonneg_right hm (show 0 < M - 1 by linarith)]

private lemma mul_le_one_sub_mul_of_le_sqrt {f g : ℝ → ℝ} {u v : unitInterval}
    (hgv₀ : 0 ≤ g v)
    (hfu : f u ≤ Real.sqrt (1 - (u : ℝ) ^ 2)) (hgv : g v ≤ Real.sqrt (1 - (v : ℝ) ^ 2)) :
    f u * g v ≤ 1 - (u : ℝ) * v := by
  have hu2 : 0 ≤ 1 - (u : ℝ) ^ 2 := by nlinarith [u.2.1, u.2.2]
  have huv : 0 ≤ 1 - (u : ℝ) * v := by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]
  calc
    f u * g v ≤ Real.sqrt (1 - (u : ℝ) ^ 2) * Real.sqrt (1 - (v : ℝ) ^ 2) :=
      mul_le_mul hfu hgv hgv₀ (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 - (u : ℝ) ^ 2) * (1 - (v : ℝ) ^ 2)) := (Real.sqrt_mul hu2 _).symm
    _ ≤ 1 - (u : ℝ) * v := (Real.sqrt_le_left huv).mpr (by nlinarith [sq_nonneg ((u : ℝ) - v)])

private lemma mem_Icc_zero_one_of_B1_B2 {f : ℝ → ℝ} (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    f u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [← hf1]; exact hf_anti.antitoneOn hu (right_mem_Icc.mpr zero_le_one) hu.2,
   by rw [← hf0]; exact hf_anti.antitoneOn (left_mem_Icc.mpr zero_le_one) hu hu.1⟩

/-! ### Section 3: Univariate Properties of the Six Smooth Benchmark Families -/

/-! #### 3.1 Power generator `powerBenchGen n` (`1 ≤ n`) -/

/-- For `1 ≤ n`, `powerBenchGen n` is $C^1$ on `Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_powerBenchGen {n : ℝ} (hn : 1 ≤ n) :
    ContDiffOn ℝ 1 (powerBenchGen n) (Set.Icc 0 1) :=
  (contDiff_const.sub (Real.contDiff_rpow_const_of_le (n := 1) (by exact_mod_cast hn))).contDiffOn

/-- For `1 ≤ n`, `powerBenchGen n 0 = 1`. -/
theorem powerBenchGen_zero {n : ℝ} (hn : 1 ≤ n) : powerBenchGen n 0 = 1 := by
  rw [powerBenchGen_apply, Real.zero_rpow (by linarith), sub_zero]

/-- For every `n : ℝ`, `powerBenchGen n 1 = 0`. -/
theorem powerBenchGen_one (n : ℝ) : powerBenchGen n 1 = 0 := by simp [powerBenchGen_apply]

/-- For `1 ≤ n`, `powerBenchGen n` is strictly decreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem strictAntiOn_powerBenchGen {n : ℝ} (hn : 1 ≤ n) :
    StrictAntiOn (powerBenchGen n) (Set.Icc 0 1) := fun x hx _ _ hxy ↦ by
  simp only [powerBenchGen_apply, sub_lt_sub_iff_left]
  exact Real.rpow_lt_rpow hx.1 hxy (by linarith)

private lemma powerBenchGen_mem_Icc {n u : ℝ} (hn : 1 ≤ n) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    powerBenchGen n u ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_zero_one_of_B1_B2 (powerBenchGen_zero hn) (powerBenchGen_one n)
    (strictAntiOn_powerBenchGen hn) hu

/-- For `1 ≤ n`, `powerBenchGen n` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_powerBenchGen {n : ℝ} (hn : 1 ≤ n) :
    ConcaveOn ℝ (Set.Icc 0 1) (powerBenchGen n) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  simp only [powerBenchGen_apply, smul_eq_mul]
  have h := (convexOn_rpow hn).2 hx.1 hy.1 hp hq hpq
  simp only [smul_eq_mul] at h
  linarith

private lemma hasDerivAt_powerBenchGen {n : ℝ} (hn : 1 ≤ n) (u : ℝ) :
    HasDerivAt (powerBenchGen n) (-(n * u ^ (n - 1))) u := by
  rw [show -(n * u ^ (n - 1)) = 0 - n * u ^ (n - 1) by ring]
  exact (hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_rpow_const (Or.inr hn))

/-- For `1 ≤ n`, `-derivWithin (powerBenchGen n) (Set.Icc 0 1) 1 = n`. -/
theorem neg_derivWithin_powerBenchGen_one {n : ℝ} (hn : 1 ≤ n) :
    -derivWithin (powerBenchGen n) (Set.Icc 0 1) 1 = n := by
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_powerBenchGen hn 1) (right_mem_Icc.mpr zero_le_one),
    Real.one_rpow, mul_one, neg_neg]

private lemma neg_mul_derivWithin_powerBenchGen_le {n u : ℝ} (hn : 1 ≤ n)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -u * derivWithin (powerBenchGen n) (Set.Icc 0 1) u ≤ n * (1 - powerBenchGen n u) := by
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_powerBenchGen hn u) hu, powerBenchGen_apply]
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [Real.zero_rpow (by linarith : n ≠ 0)]
  · have hpow : u * u ^ (n - 1) = u ^ n := by
      nth_rw 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos, add_sub_cancel]
    linarith [congrArg (n * ·) hpow]

/-! #### 3.2 Logarithmic generator `logBenchGen b` (`1 < b`) -/

private lemma logBenchGen_arg_pos {b u : ℝ} (hb : 1 < b) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < u + b * (1 - u) := by nlinarith [hu.1, hu.2]

/-- For `1 < b`, `logBenchGen b` is $C^1$ on `Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_logBenchGen {b : ℝ} (hb : 1 < b) :
    ContDiffOn ℝ 1 (logBenchGen b) (Set.Icc 0 1) := by
  have hinner : ContDiffOn ℝ 1 (fun u : ℝ ↦ u + b * (1 - u)) (Set.Icc 0 1) :=
    contDiffOn_id.add (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
  exact (hinner.log fun u hu ↦ (logBenchGen_arg_pos hb hu).ne').div_const (Real.log b)

/-- For `1 < b`, `logBenchGen b 0 = 1`. -/
theorem logBenchGen_zero {b : ℝ} (hb : 1 < b) : logBenchGen b 0 = 1 := by
  simp only [logBenchGen_apply, zero_add, sub_zero, mul_one]
  exact div_self (Real.log_pos hb).ne'

/-- For every `b : ℝ`, `logBenchGen b 1 = 0`. -/
theorem logBenchGen_one (b : ℝ) : logBenchGen b 1 = 0 := by simp [logBenchGen_apply]

/-- For `1 < b`, `logBenchGen b` is strictly decreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem strictAntiOn_logBenchGen {b : ℝ} (hb : 1 < b) :
    StrictAntiOn (logBenchGen b) (Set.Icc 0 1) := fun _ _ y hy hxy ↦ by
  simp only [logBenchGen_apply]
  exact div_lt_div_of_pos_right (Real.log_lt_log (logBenchGen_arg_pos hb hy) (by nlinarith))
    (Real.log_pos hb)

private lemma logBenchGen_mem_Icc {b u : ℝ} (hb : 1 < b) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    logBenchGen b u ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_zero_one_of_B1_B2 (logBenchGen_zero hb) (logBenchGen_one b)
    (strictAntiOn_logBenchGen hb) hu

/-- For `1 < b`, `logBenchGen b` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_logBenchGen {b : ℝ} (hb : 1 < b) :
    ConcaveOn ℝ (Set.Icc 0 1) (logBenchGen b) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  simp only [logBenchGen_apply, smul_eq_mul]
  have hlin : (p * x + q * y) + b * (1 - (p * x + q * y)) =
      p * (x + b * (1 - x)) + q * (y + b * (1 - y)) := by
    have := congrArg (b * ·) hpq; linarith
  have hdiv : p * (Real.log (x + b * (1 - x)) / Real.log b) +
      q * (Real.log (y + b * (1 - y)) / Real.log b) =
      (p * Real.log (x + b * (1 - x)) + q * Real.log (y + b * (1 - y))) / Real.log b := by ring
  rw [hlin, hdiv]
  exact div_le_div_of_nonneg_right
    (strictConcaveOn_log_Ioi.concaveOn.2 (logBenchGen_arg_pos hb hx)
      (logBenchGen_arg_pos hb hy) hp hq hpq) (Real.log_pos hb).le

private lemma hasDerivAt_logBenchGen {b u : ℝ} (hb : 1 < b) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (logBenchGen b) ((1 - b) / ((u + b * (1 - u)) * Real.log b)) u := by
  have hinner : HasDerivAt (fun t : ℝ ↦ t + b * (1 - t)) (1 - b) u := by
    rw [show (1 - b : ℝ) = 1 + b * -1 by ring]
    exact (hasDerivAt_id u).fun_add ((hasDerivAt_one_sub u).const_mul b)
  rw [← div_div]
  exact (hinner.log (logBenchGen_arg_pos hb hu).ne').div_const (Real.log b)

/-- For `1 < b`, `-derivWithin (logBenchGen b) (Set.Icc 0 1) 1 = (b - 1) / Real.log b`. -/
theorem neg_derivWithin_logBenchGen_one {b : ℝ} (hb : 1 < b) :
    -derivWithin (logBenchGen b) (Set.Icc 0 1) 1 = (b - 1) / Real.log b := by
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_logBenchGen hb (right_mem_Icc.mpr zero_le_one))
    (right_mem_Icc.mpr zero_le_one)]
  ring

private lemma one_le_neg_derivWithin_logBenchGen_one {b : ℝ} (hb : 1 < b) :
    1 ≤ (b - 1) / Real.log b := by
  rw [le_div_iff₀ (Real.log_pos hb), one_mul]
  linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hb)]

private lemma neg_mul_derivWithin_logBenchGen_le {b u : ℝ} (hb : 1 < b)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -u * derivWithin (logBenchGen b) (Set.Icc 0 1) u ≤
      ((b - 1) / Real.log b) * (1 - logBenchGen b u) := by
  set w := u + b * (1 - u)
  have hw_pos : 0 < w := logBenchGen_arg_pos hb hu
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have ht₀ : 0 ≤ u / w := div_nonneg hu.1 hw_pos.le
  have ht₁ : 0 ≤ 1 - u / w :=
    sub_nonneg.mpr ((div_le_one hw_pos).mpr (by simp only [w]; nlinarith [hu.2]))
  have hcomb : (1 - u / w) * (1 : ℝ) + (u / w) * b = b / w := by
    field_simp [hw_pos.ne']; simp only [w]; ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    hb_pos ht₁ ht₀ (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  rw [hcomb, Real.log_div hb_pos.ne' hw_pos.ne'] at hconc
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_logBenchGen hb hu) hu, logBenchGen_apply]
  change -u * ((1 - b) / (w * Real.log b)) ≤ (b - 1) / Real.log b * (1 - Real.log w / Real.log b)
  have hrew1 : -u * ((1 - b) / (w * Real.log b)) = (b - 1) / Real.log b * (u / w) := by
    field_simp [hw_pos.ne', hlogb.ne']; ring
  have hrew2 : 1 - Real.log w / Real.log b = (Real.log b - Real.log w) / Real.log b := by
    field_simp [hlogb.ne']
  rw [hrew1, hrew2]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hlogb).mpr hconc)
    (div_nonneg (by linarith) hlogb.le)

/-! #### 3.3 Cosine generator `cosBenchGen` -/

/-- `cosBenchGen` is $C^1$ on `Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_cosBenchGen : ContDiffOn ℝ 1 cosBenchGen (Set.Icc 0 1) :=
  (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)).contDiffOn

/-- `cosBenchGen 0 = 1`. -/
theorem cosBenchGen_zero : cosBenchGen 0 = 1 := by simp [cosBenchGen_apply]

/-- `cosBenchGen 1 = 0`. -/
theorem cosBenchGen_one : cosBenchGen 1 = 0 := by simp [cosBenchGen_apply]

/-- `cosBenchGen` is strictly decreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem strictAntiOn_cosBenchGen : StrictAntiOn cosBenchGen (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
  simp only [cosBenchGen_apply]
  have hpi := Real.pi_pos
  exact Real.strictAntiOn_cos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ (by nlinarith)

private lemma cosBenchGen_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cosBenchGen u ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_zero_one_of_B1_B2 cosBenchGen_zero cosBenchGen_one strictAntiOn_cosBenchGen hu

/-- `cosBenchGen` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_cosBenchGen : ConcaveOn ℝ (Set.Icc 0 1) cosBenchGen := by
  refine ⟨convex_Icc 0 1, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  simp only [cosBenchGen_apply, smul_eq_mul]
  have hpi := Real.pi_pos
  rw [show Real.pi * (p * x + q * y) / 2 = p * (Real.pi * x / 2) + q * (Real.pi * y / 2) by ring]
  exact strictConcaveOn_cos_Icc.concaveOn.2 ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩ hp hq hpq

private lemma hasDerivAt_cosBenchGen (u : ℝ) :
    HasDerivAt cosBenchGen (-(Real.pi / 2) * Real.sin (Real.pi * u / 2)) u := by
  rw [show -(Real.pi / 2) * Real.sin (Real.pi * u / 2) =
      -Real.sin (Real.pi * u / 2) * (Real.pi * 1 / 2) by ring]
  exact (Real.hasDerivAt_cos (Real.pi * u / 2)).comp u
    (((hasDerivAt_id u).const_mul Real.pi).div_const 2)

/-- `-derivWithin cosBenchGen (Set.Icc 0 1) 1 = Real.pi / 2`. -/
theorem neg_derivWithin_cosBenchGen_one :
    -derivWithin cosBenchGen (Set.Icc 0 1) 1 = Real.pi / 2 := by
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_cosBenchGen 1) (right_mem_Icc.mpr zero_le_one),
    mul_one, Real.sin_pi_div_two]
  ring

private lemma theta_mul_sin_le_two_mul_one_sub_cos {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    θ * Real.sin θ ≤ 2 * (1 - Real.cos θ) := by
  let φ : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (x * Real.sin x) x := fun x ↦ by
    rw [show x * Real.sin x = Real.cos x - (1 * Real.cos x + x * -Real.sin x) by ring]
    exact (Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x))
  have hφ_mono : MonotoneOn φ (Set.Icc 0 (Real.pi / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hφ_deriv x).deriv]
    exact mul_nonneg hx.1.le
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [Real.pi_pos, hx.2]))
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 4) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hhalf_mem : θ / 2 ∈ Set.Icc 0 (Real.pi / 4) := ⟨by linarith, by linarith⟩
  have hle := hφ_mono h0_mem hhalf_mem (by linarith)
  simp only [φ, Real.sin_zero, zero_mul, sub_zero] at hle
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h2θ : θ = 2 * (θ / 2) := by ring
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    nth_rw 1 [h2θ]; exact Real.sin_two_mul (θ / 2)
  have hcos2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      nth_rw 1 [h2θ]; exact Real.cos_two_mul_eq_one_sub (θ / 2)
    linarith
  rw [hsin2, hcos2]
  nlinarith [mul_nonneg hsin_nonneg hle]

private lemma theta_mul_sin_le_pi_div_two_sub_cos {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    θ * Real.sin θ ≤ Real.pi / 2 - Real.cos θ := by
  let ψ : ℝ → ℝ := fun x ↦ x * Real.sin x + Real.cos x
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (x * Real.cos x) x := fun x ↦ by
    rw [show x * Real.cos x = (1 * Real.sin x + x * Real.cos x) + -Real.sin x by ring]
    exact ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_sin x)).fun_add (Real.hasDerivAt_cos x)
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ ↦ (hψ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hψ_deriv x).deriv]
    exact mul_nonneg hx.1.le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩)
  have hle := hψ_mono ⟨hθ₀, hθ₁⟩ ⟨by linarith, le_rfl⟩ hθ₁
  simp only [ψ, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, add_zero] at hle
  linarith

private lemma neg_mul_derivWithin_cosBenchGen_bounds {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -u * derivWithin cosBenchGen (Set.Icc 0 1) u ≤ 2 * (1 - cosBenchGen u) ∧
      -u * derivWithin cosBenchGen (Set.Icc 0 1) u ≤ Real.pi / 2 - cosBenchGen u := by
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_cosBenchGen u) hu, cosBenchGen_apply]
  have hpi := Real.pi_pos
  have hθ₀ : 0 ≤ Real.pi * u / 2 := by nlinarith [hu.1]
  have hθ₁ : Real.pi * u / 2 ≤ Real.pi / 2 := by nlinarith [hu.2]
  rw [show -u * (-(Real.pi / 2) * Real.sin (Real.pi * u / 2)) =
    (Real.pi * u / 2) * Real.sin (Real.pi * u / 2) by ring]
  exact ⟨theta_mul_sin_le_two_mul_one_sub_cos hθ₀ hθ₁,
    theta_mul_sin_le_pi_div_two_sub_cos hθ₀ hθ₁⟩

/-! #### 3.4 Affine generator `affineBenchGen` -/

/-- `affineBenchGen` is $C^1$ on `Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_affineBenchGen : ContDiffOn ℝ 1 affineBenchGen (Set.Icc 0 1) :=
  (contDiff_const.sub contDiff_id).contDiffOn

/-- `affineBenchGen 0 = 1`. -/
theorem affineBenchGen_zero : affineBenchGen 0 = 1 := by simp [affineBenchGen_apply]

/-- `affineBenchGen 1 = 0`. -/
theorem affineBenchGen_one : affineBenchGen 1 = 0 := by simp [affineBenchGen_apply]

/-- `affineBenchGen` is strictly decreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem strictAntiOn_affineBenchGen : StrictAntiOn affineBenchGen (Set.Icc 0 1) :=
  fun _ _ _ _ hxy ↦ by simp only [affineBenchGen_apply]; linarith

private lemma affineBenchGen_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    affineBenchGen u ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_zero_one_of_B1_B2 affineBenchGen_zero affineBenchGen_one strictAntiOn_affineBenchGen hu

/-- `affineBenchGen` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_affineBenchGen : ConcaveOn ℝ (Set.Icc 0 1) affineBenchGen := by
  refine ⟨convex_Icc 0 1, fun _ _ _ _ p q _ _ hpq ↦ ?_⟩
  simp only [affineBenchGen_apply, smul_eq_mul]; linarith

/-- `-derivWithin affineBenchGen (Set.Icc 0 1) 1 = 1`. -/
theorem neg_derivWithin_affineBenchGen_one :
    -derivWithin affineBenchGen (Set.Icc 0 1) 1 = 1 := by
  have hd : HasDerivAt affineBenchGen (-1) 1 := hasDerivAt_one_sub 1
  rw [derivWithin_Icc_of_hasDerivAt hd (right_mem_Icc.mpr zero_le_one), neg_neg]

private lemma neg_mul_derivWithin_affineBenchGen_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -u * derivWithin affineBenchGen (Set.Icc 0 1) u ≤ 1 * (1 - affineBenchGen u) := by
  have hd : HasDerivAt affineBenchGen (-1) u := hasDerivAt_one_sub u
  rw [derivWithin_Icc_of_hasDerivAt hd hu, affineBenchGen_apply]; linarith

/-! #### 3.5 Exponential-product generator `expProdBenchGen c` (`0 ≤ c ≤ 1`) -/

/-- For every `c : ℝ`, `expProdBenchGen c` is $C^1$ on `Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_expProdBenchGen (c : ℝ) :
    ContDiffOn ℝ 1 (expProdBenchGen c) (Set.Icc 0 1) :=
  ((contDiff_const.sub contDiff_id).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn

/-- For every `c : ℝ`, `expProdBenchGen c 0 = 1`. -/
theorem expProdBenchGen_zero (c : ℝ) : expProdBenchGen c 0 = 1 := by simp [expProdBenchGen_apply]

/-- For every `c : ℝ`, `expProdBenchGen c 1 = 0`. -/
theorem expProdBenchGen_one (c : ℝ) : expProdBenchGen c 1 = 0 := by simp [expProdBenchGen_apply]

private lemma hasDerivAt_expProdBenchGen (c u : ℝ) :
    HasDerivAt (expProdBenchGen c) ((-1 + c * (1 - u)) * Real.exp (c * u)) u := by
  rw [show (-1 + c * (1 - u)) * Real.exp (c * u) =
      -1 * Real.exp (c * u) + (1 - u) * (c * Real.exp (c * u)) by ring]
  exact (hasDerivAt_one_sub u).fun_mul (hasDerivAt_exp_const_mul c u)

/-- For `c ≤ 1`, `expProdBenchGen c` is strictly decreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem strictAntiOn_expProdBenchGen {c : ℝ} (hc₁ : c ≤ 1) :
    StrictAntiOn (expProdBenchGen c) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (contDiffOn_expProdBenchGen c).continuousOn
    fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_expProdBenchGen c u).deriv]
  exact mul_neg_of_neg_of_pos (by nlinarith [hu.1, hu.2]) (Real.exp_pos _)

private lemma expProdBenchGen_mem_Icc {c u : ℝ} (hc₁ : c ≤ 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    expProdBenchGen c u ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_zero_one_of_B1_B2 (expProdBenchGen_zero c) (expProdBenchGen_one c)
    (strictAntiOn_expProdBenchGen hc₁) hu

/-- For `0 ≤ c ≤ 1`, `expProdBenchGen c` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_expProdBenchGen {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (expProdBenchGen c) := by
  let g : ℝ → ℝ := fun u ↦ (-1 + c * (1 - u)) * Real.exp (c * u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (-c * (2 - c + c * u) * Real.exp (c * u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -1 + c * (1 - t)) (-c) u := by
      rw [show (-c : ℝ) = 0 + c * -1 by ring]
      exact (hasDerivAt_const u (-1 : ℝ)).fun_add ((hasDerivAt_one_sub u).const_mul c)
    rw [show -c * (2 - c + c * u) * Real.exp (c * u) =
        -c * Real.exp (c * u) + (-1 + c * (1 - u)) * (c * Real.exp (c * u)) by ring]
    exact h1.fun_mul (hasDerivAt_exp_const_mul c u)
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu; rw [(hg_deriv u).deriv]
    have hpos : 0 ≤ c * (2 - c + c * u) := mul_nonneg hc₀ (by nlinarith [hu.1, hc₁])
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) (contDiffOn_expProdBenchGen c).continuousOn
    (fun u _ ↦ (hasDerivAt_expProdBenchGen c u).differentiableAt.differentiableWithinAt) ?_
  rw [show deriv (expProdBenchGen c) = g from funext fun u ↦ (hasDerivAt_expProdBenchGen c u).deriv]
  exact hg_anti.mono interior_subset

/-- For every `c : ℝ`, `-derivWithin (expProdBenchGen c) (Set.Icc 0 1) 1 = Real.exp c`. -/
theorem neg_derivWithin_expProdBenchGen_one (c : ℝ) :
    -derivWithin (expProdBenchGen c) (Set.Icc 0 1) 1 = Real.exp c := by
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_expProdBenchGen c 1)
    (right_mem_Icc.mpr zero_le_one), mul_one]
  ring

private lemma neg_mul_derivWithin_expProdBenchGen_le {c u : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -u * derivWithin (expProdBenchGen c) (Set.Icc 0 1) u ≤
      Real.exp c * (1 - expProdBenchGen c u) := by
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_expProdBenchGen c u) hu, expProdBenchGen_apply]
  suffices hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.exp (c * t) - 1 - (Real.exp c - 1 - c) * t - c * t ^ 2 by
    have hm := mul_nonneg (hψ (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (Real.exp_pos (c * u)).le
    have hexp : Real.exp (c * (1 - u)) * Real.exp (c * u) = Real.exp c := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · simp
  rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt
  · ring_nf; linarith
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (c * t) - 1 - (Real.exp c - 1 - c) * t - c * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ c * Real.exp (c * t) - (Real.exp c - 1 - c) - 2 * c * t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 := ((hasDerivAt_exp_const_mul c t).sub_const 1).fun_sub
      ((hasDerivAt_id t).const_mul (Real.exp c - 1 - c))
    have h2 : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (c * (2 * t)) t := by
      rw [show c * (2 * t) = c * ((2 : ℕ) * t ^ (2 - 1)) by norm_num]
      exact (hasDerivAt_pow 2 t).const_mul c
    rw [show ψ' t = c * Real.exp (c * t) - (Real.exp c - 1 - c) * 1 - c * (2 * t) by
      simp only [ψ']; ring]
    exact h1.fun_sub h2
  by_contra! hneg; change ψ t₀ < 0 at hneg
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_pos
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ_deriv t)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_lt
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hψ_deriv t)
  have hξ₁_neg : ψ' ξ₁ < 0 := by
    rw [hξ₁_eq, show ψ 0 = 0 by simp [ψ], sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hneg ht₀_pos
  have hξ₂_pos : 0 < ψ' ξ₂ := by
    have hψ1 : ψ 1 = 0 := by simp only [ψ, mul_one]; ring
    rw [hξ₂_eq, hψ1, zero_sub]; exact div_pos (neg_pos.mpr hneg) (sub_pos.mpr ht₀_lt)
  have hψ'1_nonpos : ψ' 1 ≤ 0 := by
    have heq : ψ' 1 = -(1 - c) * (Real.exp c - 1) := by simp only [ψ', mul_one]; ring
    rw [heq]; nlinarith [Real.one_le_exp hc₀]
  have hden : 0 < 1 - ξ₁ := by linarith [hξ₁_mem.2, hξ₂_mem.1, hξ₂_mem.2]
  set p := (1 - ξ₂) / (1 - ξ₁); set q := (ξ₂ - ξ₁) / (1 - ξ₁)
  have hp₀ : 0 ≤ p := div_nonneg (by linarith [hξ₂_mem.2]) hden.le
  have hq₀ : 0 ≤ q := div_nonneg (by linarith [hξ₁_mem.2, hξ₂_mem.1]) hden.le
  have hpq : p + q = 1 := by simp only [p, q]; field_simp [hden.ne']; ring
  have hξ₂_comb : p * ξ₁ + q = ξ₂ := by simp only [p, q]; field_simp [hden.ne']; ring
  have h_ineq := (convexOn_exp_const_mul c).2 (Set.mem_univ ξ₁) (Set.mem_univ (1 : ℝ)) hp₀ hq₀ hpq
  simp only [smul_eq_mul, mul_one] at h_ineq
  rw [hξ₂_comb] at h_ineq
  have hc_ineq := mul_le_mul_of_nonneg_left h_ineq hc₀
  have hid : p * ψ' ξ₁ + q * ψ' 1 - ψ' ξ₂ =
      c * (p * Real.exp (c * ξ₁) + q * Real.exp c) - c * Real.exp (c * ξ₂) := by
    simp only [ψ', mul_one]
    have h1 := congrArg ((Real.exp c - 1 - c) * ·) hpq
    have h2 := congrArg (2 * c * ·) hξ₂_comb
    linarith
  have hrhs_nonpos : p * ψ' ξ₁ + q * ψ' 1 ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp₀ hξ₁_neg.le)
      (mul_nonpos_of_nonneg_of_nonpos hq₀ hψ'1_nonpos)
  linarith

/-! #### 3.6 Exponential-ratio generator `expRatioBenchGen a` (`0 < a`) -/

/-- For every `a : ℝ`, `expRatioBenchGen a` is $C^1$ on `Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_expRatioBenchGen (a : ℝ) :
    ContDiffOn ℝ 1 (expRatioBenchGen a) (Set.Icc 0 1) :=
  (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
    contDiff_const).div_const (1 - Real.exp a)).contDiffOn

/-- For `0 < a`, `expRatioBenchGen a 0 = 1`. -/
theorem expRatioBenchGen_zero {a : ℝ} (ha : 0 < a) : expRatioBenchGen a 0 = 1 := by
  simp only [expRatioBenchGen_apply, mul_zero, Real.exp_zero]
  exact div_self (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ha).ne)

/-- For every `a : ℝ`, `expRatioBenchGen a 1 = 0`. -/
theorem expRatioBenchGen_one (a : ℝ) : expRatioBenchGen a 1 = 0 := by simp [expRatioBenchGen_apply]

/-- For `0 < a`, `expRatioBenchGen a` is strictly decreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem strictAntiOn_expRatioBenchGen {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (expRatioBenchGen a) (Set.Icc 0 1) := fun _ _ _ _ hxy ↦ by
  simp only [expRatioBenchGen_apply]
  exact div_lt_div_of_neg_of_lt (sub_neg.mpr (Real.one_lt_exp_iff.mpr ha))
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (by nlinarith)) _)

private lemma expRatioBenchGen_mem_Icc {a u : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    expRatioBenchGen a u ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_zero_one_of_B1_B2 (expRatioBenchGen_zero ha) (expRatioBenchGen_one a)
    (strictAntiOn_expRatioBenchGen ha) hu

/-- For `0 < a`, `expRatioBenchGen a` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_expRatioBenchGen {a : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ (Set.Icc 0 1) (expRatioBenchGen a) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [expRatioBenchGen_apply, smul_eq_mul]
  have hden : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hrew : ∀ z : ℝ, (z - Real.exp a) / (1 - Real.exp a) = (Real.exp a - z) / (Real.exp a - 1) :=
    fun z ↦ by rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hrew, hrew, hrew]
  have hconv := (convexOn_exp_const_mul a).2 (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
  simp only [smul_eq_mul] at hconv
  have hlin : p * ((Real.exp a - Real.exp (a * x)) / (Real.exp a - 1)) +
      q * ((Real.exp a - Real.exp (a * y)) / (Real.exp a - 1)) =
      (Real.exp a - (p * Real.exp (a * x) + q * Real.exp (a * y))) / (Real.exp a - 1) := by
    have := congrArg (Real.exp a * ·) hpq
    field_simp [hden.ne']; linarith
  rw [hlin]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) hden.le

private lemma hasDerivAt_expRatioBenchGen (a u : ℝ) :
    HasDerivAt (expRatioBenchGen a) (a * Real.exp (a * u) / (1 - Real.exp a)) u :=
  ((hasDerivAt_exp_const_mul a u).sub_const (Real.exp a)).div_const (1 - Real.exp a)

/-- For `0 < a`, `-derivWithin (expRatioBenchGen a) (Set.Icc 0 1) 1 =
a * Real.exp a / (Real.exp a - 1)`. -/
theorem neg_derivWithin_expRatioBenchGen_one {a : ℝ} (ha : 0 < a) :
    -derivWithin (expRatioBenchGen a) (Set.Icc 0 1) 1 = a * Real.exp a / (Real.exp a - 1) := by
  have hne : Real.exp a - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ha).ne'
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_expRatioBenchGen a 1)
    (right_mem_Icc.mpr zero_le_one), mul_one]
  have hne' : 1 - Real.exp a ≠ 0 := by intro h; exact hne (by linarith)
  field_simp [hne, hne']; ring

private lemma one_le_neg_derivWithin_expRatioBenchGen_one {a : ℝ} (ha : 0 < a) :
    1 ≤ a * Real.exp a / (Real.exp a - 1) := by
  rw [le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)), one_mul]
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  linarith

private lemma mul_one_sub_exp_neg_le {a u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u * (1 - Real.exp (-a)) ≤ 1 - Real.exp (-a * u) := by
  have hconv := (convexOn_exp_const_mul (-a)).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu.2) hu.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  linarith

private lemma exp_mul_one_sub_exp_neg (x : ℝ) :
    Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma neg_mul_derivWithin_expRatioBenchGen_le {a u : ℝ} (ha : 0 < a)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -u * derivWithin (expRatioBenchGen a) (Set.Icc 0 1) u ≤
      (a * Real.exp a / (Real.exp a - 1)) * (1 - expRatioBenchGen a u) := by
  have hden : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hden' : 1 - Real.exp a ≠ 0 := by linarith
  rw [derivWithin_Icc_of_hasDerivAt (hasDerivAt_expRatioBenchGen a u) hu, expRatioBenchGen_apply]
  have hm := mul_le_mul_of_nonneg_left (mul_one_sub_exp_neg_le (a := a) hu)
    (show 0 ≤ a * Real.exp a * Real.exp (a * u) / (Real.exp a - 1) ^ 2 by positivity)
  have hlhs : a * Real.exp a * Real.exp (a * u) / (Real.exp a - 1) ^ 2 * (u * (1 - Real.exp (-a))) =
      -u * (a * Real.exp (a * u) / (1 - Real.exp a)) := by
    calc
      a * Real.exp a * Real.exp (a * u) / (Real.exp a - 1) ^ 2 * (u * (1 - Real.exp (-a))) =
          a * u * Real.exp (a * u) * (Real.exp a * (1 - Real.exp (-a))) / (Real.exp a - 1) ^ 2 := by
        ring
      _ = -u * (a * Real.exp (a * u) / (1 - Real.exp a)) := by
        rw [exp_mul_one_sub_exp_neg]; field_simp [hden.ne', hden']; ring
  have hrhs : a * Real.exp a * Real.exp (a * u) / (Real.exp a - 1) ^ 2 * (1 - Real.exp (-a * u)) =
      a * Real.exp a / (Real.exp a - 1) *
        (1 - (Real.exp (a * u) - Real.exp a) / (1 - Real.exp a)) := by
    have heau : Real.exp (a * u) * (1 - Real.exp (-a * u)) = Real.exp (a * u) - 1 := by
      simpa only [neg_mul] using exp_mul_one_sub_exp_neg (a * u)
    calc
      a * Real.exp a * Real.exp (a * u) / (Real.exp a - 1) ^ 2 * (1 - Real.exp (-a * u)) =
          a * Real.exp a * (Real.exp (a * u) * (1 - Real.exp (-a * u))) / (Real.exp a - 1) ^ 2 := by
        ring
      _ = a * Real.exp a / (Real.exp a - 1) *
          (1 - (Real.exp (a * u) - Real.exp a) / (1 - Real.exp a)) := by
        rw [heau]; field_simp [hden.ne', hden']; ring
  linarith

/-! ### Section 4: Quarter-Circle Bounds and Exponential-Logarithmic Duality -/

private lemma powerBenchGen_le_sqrt {n u : ℝ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    powerBenchGen n u ≤ Real.sqrt (1 - u ^ 2) := by
  rw [powerBenchGen_apply]
  have hsub : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hle_sqrt : 1 - u ^ 2 ≤ Real.sqrt (1 - u ^ 2) :=
    (Real.le_sqrt hsub hsub).mpr (by nlinarith [sq_nonneg u, hu.2])
  refine (sub_le_sub_left ?_ 1).trans hle_sqrt
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [Real.zero_rpow (by linarith), sq, zero_mul]
  · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu.2 hn₂

private lemma cosBenchGen_le_sqrt {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cosBenchGen u ≤ Real.sqrt (1 - u ^ 2) := by
  rw [cosBenchGen_apply]
  have hpi := Real.pi_pos
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * u / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hjordan : u ≤ Real.sin (Real.pi * u / 2) := by
    have hm := Real.mul_le_sin (x := Real.pi * u / 2) (by nlinarith [hu.1]) (by nlinarith [hu.2])
    rwa [show 2 / Real.pi * (Real.pi * u / 2) = u by field_simp [hpi.ne']] at hm
  rw [Real.le_sqrt hcos_nonneg (by nlinarith [hu.1, hu.2])]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * u / 2), pow_le_pow_left₀ hu.1 hjordan 2]

private lemma expProdBenchGen_le_sqrt {c u : ℝ} (hc₁ : c ≤ 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    expProdBenchGen c u ≤ Real.sqrt (1 - u ^ 2) := by
  rw [expProdBenchGen_apply]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_left hu.1 hc₁))
    (sub_nonneg.mpr hu.2)).trans ?_
  rw [Real.le_sqrt (mul_nonneg (sub_nonneg.mpr hu.2) (Real.exp_pos u).le)
    (by nlinarith [hu.1, hu.2])]
  let ψ : ℝ → ℝ := fun x ↦ (1 + x) * Real.exp (-2 * x) - (1 - x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (1 - (1 + 2 * x) * Real.exp (-2 * x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    rw [show 1 - (1 + 2 * x) * Real.exp (-2 * x) =
        ((0 + 1) * Real.exp (-2 * x) + (1 + x) * (-2 * Real.exp (-2 * x))) - -1 by ring]
    exact (hlin.fun_mul (hasDerivAt_exp_const_mul (-2) x)).fun_sub (hasDerivAt_one_sub x)
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ ↦ (hψ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hψ_deriv x).deriv]
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * x)) (Real.exp_pos (-2 * x)).le
    rw [← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero] at hm
    linarith
  have hle := hψ_mono (left_mem_Icc.mpr zero_le_one) hu hu.1
  simp only [ψ, add_zero, mul_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at hle
  have hm := mul_le_mul_of_nonneg_right (sub_nonneg.mp hle)
    (mul_nonneg (sub_nonneg.mpr hu.2) (Real.exp_pos (2 * u)).le)
  have hlhs : (1 - u) * ((1 - u) * Real.exp (2 * u)) = ((1 - u) * Real.exp u) ^ 2 := by
    rw [mul_pow, sq (Real.exp u), ← Real.exp_add]; ring_nf
  have hrhs : (1 + u) * Real.exp (-2 * u) * ((1 - u) * Real.exp (2 * u)) = 1 - u ^ 2 := by
    calc (1 + u) * Real.exp (-2 * u) * ((1 - u) * Real.exp (2 * u))
        = (1 - u ^ 2) * (Real.exp (-2 * u) * Real.exp (2 * u)) := by ring
      _ = 1 - u ^ 2 := by
        rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero, mul_one]
  linarith

private lemma expRatioBenchGen_mono_param {a₁ a₂ u : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    expRatioBenchGen a₁ u ≤ expRatioBenchGen a₂ u := by
  let F : ℝ → ℝ := fun a ↦ (Real.exp (u * a) - 1) / (Real.exp a - 1)
  have hrew : ∀ a : ℝ, 0 < a → expRatioBenchGen a u = 1 - F a := fun a ha ↦ by
    have hden : Real.exp a - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ha).ne'
    have hden' : 1 - Real.exp a ≠ 0 := by intro h; exact hden (by linarith)
    simp only [expRatioBenchGen_apply, F, mul_comm u]; field_simp [hden, hden']; ring
  rw [hrew a₁ ha₁, hrew a₂ (ha₁.trans_le ha₁₂), sub_le_sub_iff_left]
  have hF_deriv : ∀ a ∈ Set.Icc a₁ a₂,
      HasDerivAt F ((u * Real.exp (a * u) * (Real.exp a - 1) -
        (Real.exp (a * u) - 1) * Real.exp a) / (Real.exp a - 1) ^ 2) a := fun a ha ↦ by
    have hden : Real.exp a - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (ha₁.trans_le ha.1)).ne'
    have h1 := (hasDerivAt_exp_const_mul u a).sub_const 1
    rw [show (u * Real.exp (a * u) * (Real.exp a - 1) -
          (Real.exp (a * u) - 1) * Real.exp a) / (Real.exp a - 1) ^ 2 =
        (u * Real.exp (u * a) * (Real.exp a - 1) -
          (Real.exp (u * a) - 1) * Real.exp a) / (Real.exp a - 1) ^ 2 by rw [mul_comm u a]]
    exact h1.fun_div ((Real.hasDerivAt_exp a).sub_const 1) hden
  have hF_anti : AntitoneOn F (Set.Icc a₁ a₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a₁ a₂)
      (fun a ha ↦ (hF_deriv a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ (hF_deriv a (interior_subset ha)).differentiableAt.differentiableWithinAt)
      fun a ha ↦ ?_
    rw [(hF_deriv a (interior_subset ha)).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right (mul_one_sub_exp_neg_le (a := a) hu)
      (mul_pos (Real.exp_pos a) (Real.exp_pos (a * u))).le
    have hl : u * (1 - Real.exp (-a)) * (Real.exp a * Real.exp (a * u)) =
        u * Real.exp (a * u) * (Real.exp a - 1) := by
      calc
        u * (1 - Real.exp (-a)) * (Real.exp a * Real.exp (a * u)) =
            u * Real.exp (a * u) * (Real.exp a * (1 - Real.exp (-a))) := by ring
        _ = u * Real.exp (a * u) * (Real.exp a - 1) := by rw [exp_mul_one_sub_exp_neg]
    have hr : (1 - Real.exp (-a * u)) * (Real.exp a * Real.exp (a * u)) =
        (Real.exp (a * u) - 1) * Real.exp a := by
      have heau : Real.exp (a * u) * (1 - Real.exp (-a * u)) = Real.exp (a * u) - 1 := by
        simpa only [neg_mul] using exp_mul_one_sub_exp_neg (a * u)
      calc
        (1 - Real.exp (-a * u)) * (Real.exp a * Real.exp (a * u)) =
            (Real.exp (a * u) * (1 - Real.exp (-a * u))) * Real.exp a := by ring
        _ = (Real.exp (a * u) - 1) * Real.exp a := by rw [heau]
    linarith
  exact hF_anti (left_mem_Icc.mpr ha₁₂) (right_mem_Icc.mpr ha₁₂) ha₁₂

private lemma logBenchGen_mono_param {b₁ b₂ u : ℝ} (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    logBenchGen b₁ u ≤ logBenchGen b₂ u := by
  set s₁ := Real.log b₁; set s₂ := Real.log b₂
  have hs₁ : 0 < s₁ := Real.log_pos hb₁
  have hs₁₂ : s₁ ≤ s₂ := Real.log_le_log (zero_lt_one.trans hb₁) hb₁₂
  have hb₂ : 1 < b₂ := hb₁.trans_le hb₁₂
  let Φ : ℝ → ℝ := fun s ↦ Real.log (u + (1 - u) * Real.exp s)
  let Φ' : ℝ → ℝ := fun s ↦ (1 - u) * Real.exp s / (u + (1 - u) * Real.exp s)
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < u + (1 - u) * Real.exp s := fun s hs ↦ by
    nlinarith [Real.one_le_exp hs, hu.1, hu.2]
  have hΦ_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt Φ (Φ' s) s := fun s hs ↦ by
    have hinner : HasDerivAt (fun t : ℝ ↦ u + (1 - u) * Real.exp t) ((1 - u) * Real.exp s) s := by
      rw [show (1 - u) * Real.exp s = 0 + (1 - u) * Real.exp s by ring]
      exact (hasDerivAt_const s u).fun_add ((Real.hasDerivAt_exp s).const_mul (1 - u))
    exact hinner.log (hpos s hs).ne'
  have hΦ'_mono : MonotoneOn Φ' (Set.Ici 0) := fun x hx y hy hxy ↦ by
    simp only [Φ']; rw [div_le_div_iff₀ (hpos x hx) (hpos y hy)]
    have hid : (1 - u) * Real.exp y * (u + (1 - u) * Real.exp x) -
        (1 - u) * Real.exp x * (u + (1 - u) * Real.exp y) =
        u * (1 - u) * (Real.exp y - Real.exp x) := by ring
    have hrhs : 0 ≤ u * (1 - u) * (Real.exp y - Real.exp x) :=
      mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))
    linarith
  have hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
      (fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    exact (hΦ'_mono.mono interior_subset).congr fun s hs ↦
      ((hΦ_deriv s (interior_subset hs)).deriv).symm
  have hs₂_pos : 0 < s₂ := hs₁.trans_le hs₁₂
  have hsec := hΦ_conv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs₂_pos.le
    (sub_nonneg.mpr ((div_le_one hs₂_pos).mpr hs₁₂)) (div_nonneg hs₁.le hs₂_pos.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs₂_pos.ne'] at hsec
  rw [show Φ 0 = 0 by simp [Φ], mul_zero, zero_add] at hsec
  have hl₁ : logBenchGen b₁ u = Φ s₁ / s₁ := by
    simp only [logBenchGen_apply, Φ, s₁, Real.exp_log (zero_lt_one.trans hb₁)]; ring_nf
  have hl₂ : logBenchGen b₂ u = Φ s₂ / s₂ := by
    simp only [logBenchGen_apply, Φ, s₂, Real.exp_log (zero_lt_one.trans hb₂)]; ring_nf
  rw [hl₁, hl₂, div_le_iff₀ hs₁]
  linarith [show s₁ / s₂ * Φ s₂ = Φ s₂ / s₂ * s₁ by ring]

private lemma exp_ninety_three_twenty_fifths_bounds :
    41 < Real.exp (93 / 25) ∧ Real.exp (93 / 25) < 20633 / 500 := by
  have heq4 : Real.exp (93 / 25 : ℝ) = Real.exp (93 / 100) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [heq4]
  refine ⟨?_, ?_⟩
  · have hlb := Real.sum_le_exp_of_nonneg (x := (93 / 100 : ℝ)) (by norm_num) 6
    have hsum : (2533 / 1000 : ℝ) ≤ ∑ i ∈ Finset.range 6, (93 / 100 : ℝ) ^ i / i.factorial := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    have hp4 := pow_le_pow_left₀ (by norm_num) (hsum.trans hlb) 4
    linarith [show (41 : ℝ) < (2533 / 1000) ^ 4 by norm_num]
  · have hub := Real.exp_bound' (x := (93 / 100 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by decide)
    have hsum : (∑ m ∈ Finset.range 6, (93 / 100 : ℝ) ^ m / m.factorial) +
        (93 / 100 : ℝ) ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ)) < 101381 / 40000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    have hp4 := pow_lt_pow_left₀ (hub.trans_lt hsum) (Real.exp_pos _).le (by decide : 4 ≠ 0)
    exact hp4.trans_le (by norm_num)

private lemma expRatioBenchGen_ninety_three_twenty_fifths_le_sqrt {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    expRatioBenchGen (93 / 25) u ≤ Real.sqrt (1 - u ^ 2) := by
  obtain ⟨hea_lb, hea_ub⟩ := exp_ninety_three_twenty_fifths_bounds
  have hden : 0 < Real.exp (93 / 25) - 1 := by linarith
  have hrew : expRatioBenchGen (93 / 25) u =
      (Real.exp (93 / 25) - Real.exp (93 / 25 * u)) / (Real.exp (93 / 25) - 1) := by
    rw [expRatioBenchGen_apply, ← neg_div_neg_eq]; congr 1 <;> ring
  rcases le_total u (7 / 8) with hu78 | hu78
  · rw [hrew, div_le_iff₀ hden]
    have hsqrt_le_one : Real.sqrt (1 - u ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [hu.1]
    suffices hpoly : 1 + (20633 / 500 - 1) * (1 - Real.sqrt (1 - u ^ 2)) ≤
        Real.exp (93 / 25 * u) by
      nlinarith [mul_le_mul_of_nonneg_right hea_ub.le (sub_nonneg.mpr hsqrt_le_one)]
    rcases le_total u (3 / 4) with hu34 | hu34
    · set t := u ^ 2; set P := t / 2 + t ^ 2 / 8 + t ^ 3 / 10
      have ht₀ : 0 ≤ t := sq_nonneg u
      have ht₁ : t ≤ 9 / 16 := by linarith [pow_le_pow_left₀ hu.1 hu34 2]
      have hP_le : 1 - Real.sqrt (1 - u ^ 2) ≤ P := by
        set Q₁ := t ^ 3 * (111 / 409600 + (9 / 16 - t) *
            (3401 / 25600 + 49 / 1600 * t + 1 / 100 * t ^ 2))
        have hid : (1 - t) - (1 - P) ^ 2 = Q₁ := by simp only [P, Q₁]; ring
        have hQ₁ : 0 ≤ Q₁ := by
          have hsub_t : 0 ≤ 9 / 16 - t := by linarith
          simp only [Q₁]; positivity
        linarith [Real.le_sqrt_of_sq_le (show (1 - P) ^ 2 ≤ 1 - u ^ 2 by linarith)]
      have hQ := Real.sum_le_exp_of_nonneg (x := 93 / 25 * u) (by linarith [hu.1]) 8
      set C₁ := (17531 / 10000 : ℝ) - 7871 / 2000 * u - 317 / 2500 * u ^ 2 + 13957 / 10000 * u ^ 3
      set C₂ := (8029 / 10000 : ℝ) + 3593 / 10000 * u - 41107 / 10000 * u ^ 2
      set R := u * (C₁ ^ 2 + C₂ ^ 2 +
          (99599 / 50000000 + 98577 / 12500000 * u + 202487 / 25000000 * u ^ 2 +
            103429 / 12500000 * u ^ 3 + 102034017 / 12500000000 * u ^ 4 +
            312686947 / 39062500000 * u ^ 5 + 438969991693 / 54687500000000 * u ^ 6))
      have hid : (∑ i ∈ Finset.range 8, (93 / 25 * u) ^ i / i.factorial) -
          (1 + (20633 / 500 - 1) * P) = R := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial, P, t, C₁, C₂, R]; ring
      have hR : 0 ≤ R := by have hu₀ : 0 ≤ u := hu.1; simp only [R]; positivity
      linarith [mul_le_mul_of_nonneg_left hP_le (by norm_num : (0 : ℝ) ≤ 20633 / 500 - 1)]
    · set L := (87 / 50 : ℝ) - 36 / 25 * u
      set Q₂ := 1921 / 625 * (u - 3 / 4) * (7 / 8 - u) +
          19 / 1250 * (7 / 8 - u) + 159 / 5000 * (u - 3 / 4)
      have hid : (1 - u ^ 2) - L ^ 2 = Q₂ := by simp only [L, Q₂]; ring
      have hQ₂ : 0 ≤ Q₂ := by
        have h1 : 0 ≤ u - 3 / 4 := by linarith
        have h2 : 0 ≤ 7 / 8 - u := by linarith
        simp only [Q₂]; positivity
      have hL_le : L ≤ Real.sqrt (1 - u ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      have he16 : (16 : ℝ) ≤ Real.exp (93 / 25 * (3 / 4)) := by
        refine (?_ : (16 : ℝ) ≤ _).trans
          (Real.sum_le_exp_of_nonneg (x := (93 / 25 * (3 / 4) : ℝ)) (by norm_num) 8)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      have htan := Real.add_one_le_exp (93 / 25 * (u - 3 / 4))
      have hprod : 16 * (1 + 93 / 25 * (u - 3 / 4)) ≤ Real.exp (93 / 25 * u) := by
        have hm := mul_le_mul he16 htan (by linarith) (Real.exp_pos _).le
        rwa [← Real.exp_add, show 93 / 25 * (3 / 4) + 93 / 25 * (u - 3 / 4) = 93 / 25 * u by ring,
          add_comm (93 / 25 * (u - 3 / 4)) 1] at hm
      have hlin : 1 + (20633 / 500 - 1) * (1 - L) ≤ 16 * (1 + 93 / 25 * (u - 3 / 4)) := by
        simp only [L]; linarith
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hL_le 1)
        (by norm_num : (0 : ℝ) ≤ 20633 / 500 - 1)]
  · rw [hrew]
    have hexp_diff : Real.exp (93 / 25) - Real.exp (93 / 25 * u) ≤
        Real.exp (93 / 25) * (93 / 25 * (1 - u)) := by
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(93 / 25 * (1 - u))))
        (Real.exp_pos (93 / 25)).le
      have heq : Real.exp (93 / 25) * Real.exp (-(93 / 25 * (1 - u))) =
          Real.exp (93 / 25 * u) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hfrac : Real.exp (93 / 25) / (Real.exp (93 / 25) - 1) ≤ 41 / 40 :=
      (div_le_iff₀ hden).mpr (by linarith)
    have hdiv := div_le_div_of_nonneg_right hexp_diff hden.le
    have hstep := mul_le_mul_of_nonneg_right hfrac
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 93 / 25) (sub_nonneg.mpr hu.2))
    have hub_lin : (Real.exp (93 / 25) - Real.exp (93 / 25 * u)) / (Real.exp (93 / 25) - 1) ≤
        3813 / 1000 * (1 - u) := by
      have hr : Real.exp (93 / 25) * (93 / 25 * (1 - u)) / (Real.exp (93 / 25) - 1) =
          Real.exp (93 / 25) / (Real.exp (93 / 25) - 1) * (93 / 25 * (1 - u)) := by ring
      linarith
    refine hub_lin.trans (Real.le_sqrt_of_sq_le ?_)
    nlinarith [mul_le_mul_of_nonneg_left
      (show (3813 / 1000 : ℝ) ^ 2 * (1 - u) ≤ 1 + u by linarith) (sub_nonneg.mpr hu.2)]

private lemma logBenchGen_exp_le_sqrt_of_expRatioBenchGen {a y : ℝ} (ha : 0 < a)
    (hqc : ∀ v ∈ Set.Icc (0 : ℝ) 1, expRatioBenchGen a v ≤ Real.sqrt (1 - v ^ 2))
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    logBenchGen (Real.exp a) y ≤ Real.sqrt (1 - y ^ 2) := by
  have hb : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  set v := logBenchGen (Real.exp a) y
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := logBenchGen_mem_Icc hb hy
  have hinv : expRatioBenchGen a v = y := by
    have hv_eq : a * v = Real.log (y + Real.exp a * (1 - y)) := by
      simp only [v, logBenchGen_apply, Real.log_exp]; exact mul_div_cancel₀ _ ha.ne'
    rw [expRatioBenchGen_apply, hv_eq, Real.exp_log (logBenchGen_arg_pos hb hy)]
    have hden : 1 - Real.exp a ≠ 0 := sub_ne_zero.mpr hb.ne
    field_simp [hden]; ring
  have hv_ineq := hqc v hv_mem
  rw [hinv] at hv_ineq
  have hs := pow_le_pow_left₀ hy.1 hv_ineq 2
  rw [Real.sq_sqrt (by nlinarith [hv_mem.1, hv_mem.2])] at hs
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma logBenchGen_le_sqrt_of_le_forty_one {b u : ℝ} (hb₁ : 1 < b) (hb₂ : b ≤ 41)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    logBenchGen b u ≤ Real.sqrt (1 - u ^ 2) :=
  (logBenchGen_mono_param hb₁ (hb₂.trans exp_ninety_three_twenty_fifths_bounds.1.le) hu).trans
    (logBenchGen_exp_le_sqrt_of_expRatioBenchGen (by norm_num)
      (fun _ hv ↦ expRatioBenchGen_ninety_three_twenty_fifths_le_sqrt hv) hu)

/-! ### Section 5: Pairwise `B4` and `A3` Analysis Across All Nine Benchmark Pairs -/

/-! #### 5.1 Symmetric power pair (`powerBenchGen n`, `powerBenchGen n`) -/

/-- For `1 ≤ n`, the symmetric pair `(powerBenchGen n, powerBenchGen n)` satisfies
condition `B4`. -/
theorem powerBenchGen_B4 {n : ℝ} (hn : 1 ≤ n) (u v : unitInterval) :
    separateRatioH (powerBenchGen n) (powerBenchGen n) u v ≤
      max (-derivWithin (powerBenchGen n) (Set.Icc 0 1) 1)
        (-derivWithin (powerBenchGen n) (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_powerBenchGen_one hn]
  exact separateRatioH_le_of_mul_one_sub hn (powerBenchGen_mem_Icc hn u.2)
    (powerBenchGen_mem_Icc hn v.2) (neg_mul_derivWithin_powerBenchGen_le hn u.2)
    (neg_mul_derivWithin_powerBenchGen_le hn v.2)

/-- For `1 ≤ n ≤ 2`, the symmetric pair `(powerBenchGen n, powerBenchGen n)` satisfies
`powerBenchGen n u * powerBenchGen n v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem powerBenchGen_A3_of_le_two {n : ℝ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2) (u v : unitInterval) :
    powerBenchGen n u * powerBenchGen n v ≤ 1 - (u : ℝ) * v :=
  mul_le_one_sub_mul_of_le_sqrt (powerBenchGen_mem_Icc hn₁ v.2).1
    (powerBenchGen_le_sqrt hn₁ hn₂ u.2) (powerBenchGen_le_sqrt hn₁ hn₂ v.2)

/-- For every `2 < n`, the symmetric pair `(powerBenchGen n, powerBenchGen n)` violates
`powerBenchGen n u * powerBenchGen n v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem not_powerBenchGen_A3_of_two_lt {n : ℝ} (hn : 2 < n) :
    ¬ ∀ u v : unitInterval, powerBenchGen n u * powerBenchGen n v ≤ 1 - (u : ℝ) * v := by
  intro hA3
  set u₀ : ℝ := (1 / 3 : ℝ) ^ (1 / (n - 2))
  have hsub : 0 < n - 2 := by linarith
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hu₀_lt_one : u₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hsub)
  let u : unitInterval := ⟨u₀, hu₀_pos.le, hu₀_lt_one.le⟩
  have hspec := hA3 u u
  simp only [powerBenchGen_apply] at hspec
  have hpow_sub : u₀ ^ (n - 2) = 1 / 3 := by
    simp only [u₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3),
      one_div_mul_cancel hsub.ne', Real.rpow_one]
  have hpow_n : u₀ ^ n = u₀ ^ 2 * (1 / 3) := by
    rw [show n = 2 + (n - 2) by ring, Real.rpow_add hu₀_pos, Real.rpow_two, hpow_sub]
  change (1 - u₀ ^ n) * (1 - u₀ ^ n) ≤ 1 - u₀ * u₀ at hspec
  rw [hpow_n] at hspec
  nlinarith [sq_pos_of_pos hu₀_pos, sq_nonneg (u₀ ^ 2)]

/-! #### 5.2 Symmetric logarithmic pair (`logBenchGen b`, `logBenchGen b`) -/

/-- For `1 < b`, the symmetric pair `(logBenchGen b, logBenchGen b)` satisfies condition `B4`. -/
theorem logBenchGen_B4 {b : ℝ} (hb : 1 < b) (u v : unitInterval) :
    separateRatioH (logBenchGen b) (logBenchGen b) u v ≤
      max (-derivWithin (logBenchGen b) (Set.Icc 0 1) 1)
        (-derivWithin (logBenchGen b) (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_logBenchGen_one hb]
  exact separateRatioH_le_of_mul_one_sub (one_le_neg_derivWithin_logBenchGen_one hb)
    (logBenchGen_mem_Icc hb u.2) (logBenchGen_mem_Icc hb v.2)
    (neg_mul_derivWithin_logBenchGen_le hb u.2) (neg_mul_derivWithin_logBenchGen_le hb v.2)

/-- For `1 < b ≤ 41`, the symmetric pair `(logBenchGen b, logBenchGen b)` satisfies
`logBenchGen b u * logBenchGen b v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem logBenchGen_A3_of_le_forty_one {b : ℝ} (hb₁ : 1 < b) (hb₂ : b ≤ 41) (u v : unitInterval) :
    logBenchGen b u * logBenchGen b v ≤ 1 - (u : ℝ) * v :=
  mul_le_one_sub_mul_of_le_sqrt (logBenchGen_mem_Icc hb₁ v.2).1
    (logBenchGen_le_sqrt_of_le_forty_one hb₁ hb₂ u.2)
    (logBenchGen_le_sqrt_of_le_forty_one hb₁ hb₂ v.2)

/-- At `b = 64 > 1`, the symmetric pair `(logBenchGen 64, logBenchGen 64)` violates
`logBenchGen 64 u * logBenchGen 64 v ≤ 1 - u * v` (evaluated at `u = v = 7 / 8`). -/
theorem not_logBenchGen_A3_sixty_four :
    ¬ ∀ u v : unitInterval, logBenchGen 64 u * logBenchGen 64 v ≤ 1 - (u : ℝ) * v := by
  intro hA3
  let u : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  have hspec := hA3 u u
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlog64 : Real.log 64 = 2 * Real.log 8 := by
    rw [show (64 : ℝ) = 8 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hgt_half : 1 / 2 < logBenchGen 64 u := by
    change 1 / 2 < logBenchGen 64 (7 / 8)
    rw [logBenchGen_apply, show (7 / 8 : ℝ) + 64 * (1 - 7 / 8) = 71 / 8 by norm_num, hlog64,
      div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) < 71 / 8)]
  have hrhs : 1 - (u : ℝ) * u = 15 / 64 := by change 1 - (7 / 8 : ℝ) * (7 / 8) = 15 / 64; norm_num
  rw [hrhs] at hspec; nlinarith

/-! #### 5.3 Symmetric cosine pair (`cosBenchGen`, `cosBenchGen`) -/

/-- The symmetric pair `(cosBenchGen, cosBenchGen)` satisfies condition `B4`. -/
theorem cosBenchGen_B4 (u v : unitInterval) :
    separateRatioH cosBenchGen cosBenchGen u v ≤
      max (-derivWithin cosBenchGen (Set.Icc 0 1) 1)
        (-derivWithin cosBenchGen (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_cosBenchGen_one, max_self]
  obtain ⟨hu₁, hu₂⟩ := neg_mul_derivWithin_cosBenchGen_bounds u.2
  obtain ⟨hv₁, hv₂⟩ := neg_mul_derivWithin_cosBenchGen_bounds v.2
  have hfu := cosBenchGen_mem_Icc u.2; have hgv := cosBenchGen_mem_Icc v.2
  exact separateRatioH_le_of_cos_type (by linarith [Real.pi_gt_three]) hfu hgv
    (hu₁.trans (mul_le_mul_of_nonneg_right (le_max_left 2 _) (sub_nonneg.mpr hfu.2))) hu₂
    (hv₁.trans (mul_le_mul_of_nonneg_right (le_max_left 2 _) (sub_nonneg.mpr hgv.2))) hv₂

/-- The symmetric pair `(cosBenchGen, cosBenchGen)` satisfies
`cosBenchGen u * cosBenchGen v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem cosBenchGen_A3 (u v : unitInterval) :
    cosBenchGen u * cosBenchGen v ≤ 1 - (u : ℝ) * v :=
  mul_le_one_sub_mul_of_le_sqrt (cosBenchGen_mem_Icc v.2).1
    (cosBenchGen_le_sqrt u.2) (cosBenchGen_le_sqrt v.2)

/-! #### 5.4 Mixed affine-logarithmic pair (`affineBenchGen`, `logBenchGen b`) -/

/-- For `1 < b`, the pair `(affineBenchGen, logBenchGen b)` satisfies condition `B4`. -/
theorem affineBenchGen_logBenchGen_B4 {b : ℝ} (hb : 1 < b) (u v : unitInterval) :
    separateRatioH affineBenchGen (logBenchGen b) u v ≤
      max (-derivWithin affineBenchGen (Set.Icc 0 1) 1)
        (-derivWithin (logBenchGen b) (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_affineBenchGen_one, neg_derivWithin_logBenchGen_one hb]
  exact separateRatioH_le_of_mul_one_sub le_rfl (affineBenchGen_mem_Icc u.2)
    (logBenchGen_mem_Icc hb v.2) (neg_mul_derivWithin_affineBenchGen_le u.2)
    (neg_mul_derivWithin_logBenchGen_le hb v.2)

/-- For **every** `1 < b` (without upper bound on `b`), the mixed pair
`(affineBenchGen, logBenchGen b)` satisfies `affineBenchGen u * logBenchGen b v ≤ 1 - u * v` on
`unitInterval × unitInterval`. -/
theorem affineBenchGen_logBenchGen_A3 {b : ℝ} (hb : 1 < b) (u v : unitInterval) :
    affineBenchGen u * logBenchGen b v ≤ 1 - (u : ℝ) * v := by
  rw [affineBenchGen_apply]
  have h1 := mul_le_of_le_one_right (sub_nonneg.mpr u.2.2) (logBenchGen_mem_Icc hb v.2).2
  nlinarith [u.2.1, v.2.2]

/-- Explicit witness at `b = 42 > 41`: `affineBenchGen u * logBenchGen 42 v ≤ 1 - u * v` holds for
all `u, v : unitInterval`. -/
theorem affineBenchGen_logBenchGen_A3_forty_two (u v : unitInterval) :
    affineBenchGen u * logBenchGen 42 v ≤ 1 - (u : ℝ) * v :=
  affineBenchGen_logBenchGen_A3 (by norm_num) u v

/-! #### 5.5 Mixed cosine-affine pair (`cosBenchGen`, `affineBenchGen`) -/

/-- The mixed pair `(cosBenchGen, affineBenchGen)` satisfies condition `B4`. -/
theorem cosBenchGen_affineBenchGen_B4 (u v : unitInterval) :
    separateRatioH cosBenchGen affineBenchGen u v ≤
      max (-derivWithin cosBenchGen (Set.Icc 0 1) 1)
        (-derivWithin affineBenchGen (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_cosBenchGen_one, neg_derivWithin_affineBenchGen_one]
  set M := max (Real.pi / 2) 1
  have hM_eq : M = Real.pi / 2 := max_eq_left (by linarith [Real.pi_gt_three])
  obtain ⟨hu₁, hu₂⟩ := neg_mul_derivWithin_cosBenchGen_bounds u.2
  have hv := neg_mul_derivWithin_affineBenchGen_le v.2
  have hfu := cosBenchGen_mem_Icc u.2; have hgv := affineBenchGen_mem_Icc v.2
  exact separateRatioH_le_of_cos_type (by linarith [Real.pi_gt_three]) hfu hgv
    (hu₁.trans (mul_le_mul_of_nonneg_right (le_max_left 2 M) (sub_nonneg.mpr hfu.2)))
    (by rw [hM_eq]; exact hu₂)
    (hv.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left 2 M]) (sub_nonneg.mpr hgv.2)))
    (by linarith [hv, hgv.1, hM_eq, Real.pi_gt_three])

/-- The mixed pair `(cosBenchGen, affineBenchGen)` satisfies
`cosBenchGen u * affineBenchGen v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem cosBenchGen_affineBenchGen_A3 (u v : unitInterval) :
    cosBenchGen u * affineBenchGen v ≤ 1 - (u : ℝ) * v := by
  rw [affineBenchGen_apply]
  have h1 := mul_le_of_le_one_left (sub_nonneg.mpr v.2.2) (cosBenchGen_mem_Icc u.2).2
  nlinarith [u.2.2, v.2.1]

/-! #### 5.6 Mixed logarithmic-cosine pair (`logBenchGen b`, `cosBenchGen`) -/

/-- For `1 < b`, the mixed pair `(logBenchGen b, cosBenchGen)` satisfies condition `B4`. -/
theorem logBenchGen_cosBenchGen_B4 {b : ℝ} (hb : 1 < b) (u v : unitInterval) :
    separateRatioH (logBenchGen b) cosBenchGen u v ≤
      max (-derivWithin (logBenchGen b) (Set.Icc 0 1) 1)
        (-derivWithin cosBenchGen (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_logBenchGen_one hb, neg_derivWithin_cosBenchGen_one]
  set a := (b - 1) / Real.log b; set M := max a (Real.pi / 2)
  have hM_ge : 3 / 2 ≤ M :=
    (show (3 / 2 : ℝ) ≤ Real.pi / 2 by linarith [Real.pi_gt_three]).trans (le_max_right a _)
  have hpi_le : Real.pi / 2 ≤ M := le_max_right a _
  obtain ⟨hv₁, hv₂⟩ := neg_mul_derivWithin_cosBenchGen_bounds v.2
  have hfu := logBenchGen_mem_Icc hb u.2; have hgv := cosBenchGen_mem_Icc v.2
  have huM : -(u : ℝ) * derivWithin (logBenchGen b) (Set.Icc 0 1) u ≤ M * (1 - logBenchGen b u) :=
    (neg_mul_derivWithin_logBenchGen_le hb u.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left a _) (sub_nonneg.mpr hfu.2))
  exact separateRatioH_le_of_cos_type hM_ge hfu hgv
    (huM.trans (mul_le_mul_of_nonneg_right (le_max_right 2 M) (sub_nonneg.mpr hfu.2)))
    (by nlinarith [hfu.1])
    (hv₁.trans (mul_le_mul_of_nonneg_right (le_max_left 2 M) (sub_nonneg.mpr hgv.2)))
    (by linarith)

/-- For `1 < b ≤ 41`, the mixed pair `(logBenchGen b, cosBenchGen)` satisfies
`logBenchGen b u * cosBenchGen v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem logBenchGen_cosBenchGen_A3_of_le_forty_one {b : ℝ} (hb₁ : 1 < b) (hb₂ : b ≤ 41)
    (u v : unitInterval) :
    logBenchGen b u * cosBenchGen v ≤ 1 - (u : ℝ) * v :=
  mul_le_one_sub_mul_of_le_sqrt (cosBenchGen_mem_Icc v.2).1
    (logBenchGen_le_sqrt_of_le_forty_one hb₁ hb₂ u.2) (cosBenchGen_le_sqrt v.2)

/-- At `b = 2 ^ 20 > 1`, the mixed pair `(logBenchGen (2 ^ 20), cosBenchGen)` violates
`logBenchGen (2 ^ 20) u * cosBenchGen v ≤ 1 - u * v` (evaluated at `u = 3 / 4, v = 1 / 2`). -/
theorem not_logBenchGen_cosBenchGen_A3_large :
    ¬ ∀ u v : unitInterval, logBenchGen ((2 : ℝ) ^ 20) u * cosBenchGen v ≤ 1 - (u : ℝ) * v := by
  intro hA3
  let u : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hspec := hA3 u v
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgt : 9 / 10 < logBenchGen ((2 : ℝ) ^ 20) u := by
    change 9 / 10 < logBenchGen ((2 : ℝ) ^ 20) (3 / 4)
    rw [logBenchGen_apply, Real.log_pow, Nat.cast_ofNat,
      div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hlog_lt := Real.log_lt_log (by positivity)
      (show (2 : ℝ) ^ 18 < 3 / 4 + (2 : ℝ) ^ 20 * (1 - 3 / 4) by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_lt; linarith
  have hcos : cosBenchGen v = Real.sqrt 2 / 2 := by
    change cosBenchGen (1 / 2) = Real.sqrt 2 / 2
    rw [cosBenchGen_apply, show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hsqrt2 : (25 / 18 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hprod : 5 / 8 < logBenchGen ((2 : ℝ) ^ 20) u * cosBenchGen v := by
    rw [hcos]
    linarith [mul_lt_mul_of_pos_right hgt (show 0 < Real.sqrt 2 / 2 by positivity)]
  have hrhs : 1 - (u : ℝ) * v = 5 / 8 := by change 1 - (3 / 4 : ℝ) * (1 / 2) = 5 / 8; norm_num
  rw [hrhs] at hspec; linarith

/-! #### 5.7 Symmetric exponential-product pair (`expProdBenchGen c`, `expProdBenchGen c`) -/

/-- For `0 ≤ c ≤ 1`, the symmetric pair `(expProdBenchGen c, expProdBenchGen c)` satisfies
condition `B4`. -/
theorem expProdBenchGen_B4 {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (u v : unitInterval) :
    separateRatioH (expProdBenchGen c) (expProdBenchGen c) u v ≤
      max (-derivWithin (expProdBenchGen c) (Set.Icc 0 1) 1)
        (-derivWithin (expProdBenchGen c) (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_expProdBenchGen_one]
  exact separateRatioH_le_of_mul_one_sub (Real.one_le_exp hc₀)
    (expProdBenchGen_mem_Icc hc₁ u.2) (expProdBenchGen_mem_Icc hc₁ v.2)
    (neg_mul_derivWithin_expProdBenchGen_le hc₀ hc₁ u.2)
    (neg_mul_derivWithin_expProdBenchGen_le hc₀ hc₁ v.2)

/-- For `c ≤ 1`, the symmetric pair `(expProdBenchGen c, expProdBenchGen c)` satisfies
`expProdBenchGen c u * expProdBenchGen c v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem expProdBenchGen_A3 {c : ℝ} (hc₁ : c ≤ 1) (u v : unitInterval) :
    expProdBenchGen c u * expProdBenchGen c v ≤ 1 - (u : ℝ) * v :=
  mul_le_one_sub_mul_of_le_sqrt (expProdBenchGen_mem_Icc hc₁ v.2).1
    (expProdBenchGen_le_sqrt hc₁ u.2) (expProdBenchGen_le_sqrt hc₁ v.2)

/-! #### 5.8 Symmetric exponential-ratio pair (`expRatioBenchGen a`, `expRatioBenchGen a`) -/

/-- For `0 < a`, the symmetric pair `(expRatioBenchGen a, expRatioBenchGen a)` satisfies
condition `B4`. -/
theorem expRatioBenchGen_B4 {a : ℝ} (ha : 0 < a) (u v : unitInterval) :
    separateRatioH (expRatioBenchGen a) (expRatioBenchGen a) u v ≤
      max (-derivWithin (expRatioBenchGen a) (Set.Icc 0 1) 1)
        (-derivWithin (expRatioBenchGen a) (Set.Icc 0 1) 1) + 1 := by
  rw [neg_derivWithin_expRatioBenchGen_one ha]
  exact separateRatioH_le_of_mul_one_sub (one_le_neg_derivWithin_expRatioBenchGen_one ha)
    (expRatioBenchGen_mem_Icc ha u.2) (expRatioBenchGen_mem_Icc ha v.2)
    (neg_mul_derivWithin_expRatioBenchGen_le ha u.2)
    (neg_mul_derivWithin_expRatioBenchGen_le ha v.2)

/-- At `a = 93 / 25` (`93 / 25 = 3.72 > 37 / 10`), the symmetric pair
`(expRatioBenchGen (93 / 25), expRatioBenchGen (93 / 25))` satisfies
`expRatioBenchGen (93 / 25) u * expRatioBenchGen (93 / 25) v ≤ 1 - u * v` on
`unitInterval × unitInterval`. -/
theorem expRatioBenchGen_A3_ninety_three_twenty_fifths (u v : unitInterval) :
    expRatioBenchGen (93 / 25) u * expRatioBenchGen (93 / 25) v ≤ 1 - (u : ℝ) * v :=
  mul_le_one_sub_mul_of_le_sqrt (expRatioBenchGen_mem_Icc (by norm_num) v.2).1
    (expRatioBenchGen_ninety_three_twenty_fifths_le_sqrt u.2)
    (expRatioBenchGen_ninety_three_twenty_fifths_le_sqrt v.2)

/-- For `0 < a ≤ 37 / 10`, the symmetric pair `(expRatioBenchGen a, expRatioBenchGen a)` satisfies
`expRatioBenchGen a u * expRatioBenchGen a v ≤ 1 - u * v` on `unitInterval × unitInterval`. -/
theorem expRatioBenchGen_A3_of_le {a : ℝ} (ha₁ : 0 < a) (ha₂ : a ≤ 37 / 10) (u v : unitInterval) :
    expRatioBenchGen a u * expRatioBenchGen a v ≤ 1 - (u : ℝ) * v := by
  have hle : a ≤ 93 / 25 := ha₂.trans (by norm_num)
  exact mul_le_one_sub_mul_of_le_sqrt (expRatioBenchGen_mem_Icc ha₁ v.2).1
    ((expRatioBenchGen_mono_param ha₁ hle u.2).trans
      (expRatioBenchGen_ninety_three_twenty_fifths_le_sqrt u.2))
    ((expRatioBenchGen_mono_param ha₁ hle v.2).trans
      (expRatioBenchGen_ninety_three_twenty_fifths_le_sqrt v.2))

/-- At `a = 4 > 37 / 10`, the symmetric pair `(expRatioBenchGen 4, expRatioBenchGen 4)` violates
`expRatioBenchGen 4 u * expRatioBenchGen 4 v ≤ 1 - u * v` (evaluated at `u = v = 1 / 2`). -/
theorem not_expRatioBenchGen_A3_four :
    ¬ ∀ u v : unitInterval, expRatioBenchGen 4 u * expRatioBenchGen 4 v ≤ 1 - (u : ℝ) * v := by
  intro hA3
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hspec := hA3 u u
  have he2_gt : (7 : ℝ) < Real.exp 2 := by
    refine (?_ : (7 : ℝ) < _).trans_le
      (Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 6)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have he4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hval : expRatioBenchGen 4 u = Real.exp 2 / (Real.exp 2 + 1) := by
    change expRatioBenchGen 4 (1 / 2) = Real.exp 2 / (Real.exp 2 + 1)
    rw [expRatioBenchGen_apply, show (4 : ℝ) * (1 / 2) = 2 by norm_num, he4]
    have hne1 : 1 - Real.exp 2 ^ 2 ≠ 0 := by nlinarith
    have hne2 : Real.exp 2 + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  have hgt78 : 7 / 8 < expRatioBenchGen 4 u := by
    rw [hval, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hrhs : 1 - (u : ℝ) * u = 3 / 4 := by change 1 - (1 / 2 : ℝ) * (1 / 2) = 3 / 4; norm_num
  rw [hrhs] at hspec; nlinarith

/-! #### 5.9 Symmetric piecewise-linear cap pair (`piecewiseLinearCap M`, `1 < M < 2`) -/

/-- For `1 ≤ M`, `piecewiseLinearCap M` satisfies the boundary conditions
`piecewiseLinearCap M 0 = 1` and `piecewiseLinearCap M 1 = 0`. -/
theorem piecewiseLinearCap_B1 {M : ℝ} (hM : 1 ≤ M) :
    piecewiseLinearCap M 0 = 1 ∧ piecewiseLinearCap M 1 = 0 := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨piecewiseLinearCap_of_le ?_, ?_⟩
  · linarith [div_le_one_of_le₀ hM hM_pos.le]
  · rw [piecewiseLinearCap_of_gt (by linarith [one_div_pos.mpr hM_pos])]; ring

/-- For `0 < M`, `piecewiseLinearCap M` is antitone on `Set.Icc (0 : ℝ) 1`. -/
theorem antitoneOn_piecewiseLinearCap_Icc {M : ℝ} (hM : 0 < M) :
    AntitoneOn (piecewiseLinearCap M) (Set.Icc 0 1) := fun _ _ _ _ hxy ↦ by
  rw [piecewiseLinearCap_eq_min hM, piecewiseLinearCap_eq_min hM]
  exact min_le_min_left 1 (by nlinarith)

/-- For `0 < M`, `piecewiseLinearCap M` is concave on `Set.Icc (0 : ℝ) 1`. -/
theorem concaveOn_piecewiseLinearCap_Icc {M : ℝ} (hM : 0 < M) :
    ConcaveOn ℝ (Set.Icc 0 1) (piecewiseLinearCap M) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [piecewiseLinearCap_eq_min hM, smul_eq_mul]
  refine le_min ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left (min_le_left 1 (M * (1 - x))) hp,
      mul_le_mul_of_nonneg_left (min_le_left 1 (M * (1 - y))) hq]
  · have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (M * (1 - x))) hp
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 (M * (1 - y))) hq
    have h3 := congrArg (M * ·) hpq
    linarith

private lemma hasDerivAt_piecewiseLinearCap_of_gt {M x : ℝ} (hx : 1 - 1 / M < x) :
    HasDerivAt (piecewiseLinearCap M) (-M) x := by
  have h_aff : HasDerivAt (fun t : ℝ ↦ M * (1 - t)) (-M) x := by
    rw [show (-M : ℝ) = M * -1 by ring]
    exact (hasDerivAt_one_sub x).const_mul M
  exact h_aff.congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds hx] with t ht; exact piecewiseLinearCap_of_gt ht)

/-- For `0 < M`, `-derivWithin (piecewiseLinearCap M) (Set.Icc 0 1) 1 = M`. -/
theorem neg_derivWithin_piecewiseLinearCap_Icc_one {M : ℝ} (hM : 0 < M) :
    -derivWithin (piecewiseLinearCap M) (Set.Icc 0 1) 1 = M := by
  have hd := hasDerivAt_piecewiseLinearCap_of_gt (M := M) (x := 1)
    (by linarith [one_div_pos.mpr hM])
  rw [derivWithin_Icc_of_hasDerivAt hd (right_mem_Icc.mpr zero_le_one), neg_neg]

/-- For `1 < M`, `piecewiseLinearCap M` is **not** strictly decreasing on `Set.Icc (0 : ℝ) 1`
(it is constant equal to `1` on `[0, 1 - 1 / M]`). -/
theorem not_piecewiseLinearCap_B2 {M : ℝ} (hM : 1 < M) :
    ¬ StrictAntiOn (piecewiseLinearCap M) (Set.Icc 0 1) := by
  intro hanti
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hinv_lt : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
  set x := (1 - 1 / M) / 2
  have hx_pos : 0 < x := by simp only [x]; linarith
  have hx_le : x ≤ 1 - 1 / M := by simp only [x]; linarith
  have h0_le : (0 : ℝ) ≤ 1 - 1 / M := by linarith
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx_pos.le, hx_le.trans (by linarith [one_div_pos.mpr hM_pos])⟩
  have hlt := hanti (left_mem_Icc.mpr zero_le_one) hx_mem hx_pos
  rw [piecewiseLinearCap_of_le hx_le, piecewiseLinearCap_of_le h0_le] at hlt
  exact lt_irrefl 1 hlt

/-- For `1 < M`, the symmetric pair `(piecewiseLinearCap M, piecewiseLinearCap M)` violates
`piecewiseLinearCap M u * piecewiseLinearCap M v ≤ 1 - u * v` (evaluated at `u = v = 1 - 1 / M`). -/
theorem not_piecewiseLinearCap_A3 {M : ℝ} (hM : 1 < M) :
    ¬ ∀ u v : unitInterval,
      piecewiseLinearCap M u * piecewiseLinearCap M v ≤ 1 - (u : ℝ) * v := by
  intro hA3
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hinv_pos : 0 < 1 / M := one_div_pos.mpr hM_pos
  have hinv_lt : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
  let u : unitInterval := ⟨1 - 1 / M, by linarith, by linarith⟩
  have hspec := hA3 u u
  rw [piecewiseLinearCap_of_le le_rfl, mul_one] at hspec
  linarith [mul_pos (show 0 < 1 - 1 / M by linarith) (show 0 < 1 - 1 / M by linarith)]

/-- For `1 < M < 2`, the symmetric pair `(piecewiseLinearCap M, piecewiseLinearCap M)` violates
condition `B4`: there exist `u, v : unitInterval` with
`M + 1 < separateRatioH (piecewiseLinearCap M) (piecewiseLinearCap M) u v`. -/
theorem not_piecewiseLinearCap_B4 {M : ℝ} (hM₁ : 1 < M) (hM₂ : M < 2) :
    ¬ ∀ u v : unitInterval,
      separateRatioH (piecewiseLinearCap M) (piecewiseLinearCap M) u v ≤ M + 1 := by
  intro hB4
  have hM_pos : 0 < M := zero_lt_one.trans hM₁
  set u₀ := 5 * (M - 1) / (4 * M)
  have hu₀_gt : 1 - 1 / M < u₀ := by
    simp only [u₀]; rw [show 1 - 1 / M = 4 * (M - 1) / (4 * M) by field_simp [hM_pos.ne']]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  let u : unitInterval := ⟨u₀, (div_pos (by linarith) (by positivity)).le,
    ((div_lt_one (by positivity)).mpr (by linarith)).le⟩
  have hspec := hB4 u u
  have hderiv : derivWithin (piecewiseLinearCap M) (Set.Icc 0 1) u = -M :=
    derivWithin_Icc_of_hasDerivAt (hasDerivAt_piecewiseLinearCap_of_gt hu₀_gt) u.2
  have hval : piecewiseLinearCap M u = (5 - M) / 4 := by
    change piecewiseLinearCap M u₀ = (5 - M) / 4
    rw [piecewiseLinearCap_of_gt hu₀_gt]; simp only [u₀]; field_simp [hM_pos.ne']; ring
  rw [separateRatioH_apply, hderiv, hval] at hspec
  change (5 - M) / 4 * (1 - u₀ * -M) + (5 - M) / 4 * (1 - u₀ * -M) ≤ M + 1 at hspec
  have hmu : u₀ * M = 5 * (M - 1) / 4 := by simp only [u₀]; field_simp [hM_pos.ne']
  have hid : (5 - M) / 4 * (1 + u₀ * M) + (5 - M) / 4 * (1 + u₀ * M) - (M + 1) =
      (M - 1) * (13 - 5 * M) / 8 := by rw [hmu]; ring
  linarith [div_pos (mul_pos (show 0 < M - 1 by linarith) (show 0 < 13 - 5 * M by linarith))
    (by norm_num : (0 : ℝ) < 8)]

end Papers.arxiv_2505_14058
