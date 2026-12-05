module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoyou Wang, Yihua Tan, Shiqi Liu,
   "Discrete Differential Principle for Continuous Smooth Function Representation",
   arXiv:2507.09480 (v1), https://arxiv.org/abs/2507.09480. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.09480/README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BivariateTaylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Bivariate Discrete Differential Operator, Remainder Bounds, and ZigZag Basis

This module formalizes Parts 1 and 2 of Appendix A ("The differential operator for multivariate
functions") of Wang, Tan, and Liu, *Discrete Differential Principle for Continuous Smooth Function
Representation* (`arXiv:2507.09480v1`), anchored on the canonical shared carrier
`PaperLib.NumericalAnalysis.Approximation.BivariateTaylor`. Parts 3 and 4 (bivariate design
matrix, Kronecker-Vandermonde invertibility, partial derivative recovery, and non-vacuity
witnesses) are formalized in `Papers.«arxiv-2507.09480».BivariateGridInversion`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2507.09480».bivariateTaylorCoeff`,
  `Papers.«arxiv-2507.09480».bivariateTruncatedTaylor`, and
  `Papers.«arxiv-2507.09480».bivariateTruncatedTaylor_eq_taylorPoly2D`: genuine bivariate Taylor
  coefficients $a_{i,j} = \binom{i}{j} \frac{\partial^i f(p_0)}{\partial x^j \partial y^{i-j}} /
  i!$, truncated Taylor polynomial $f_N$, and bridge to `NumericalAnalysis.taylorPoly2D`.
* `Papers.«arxiv-2507.09480».bivariateRemainder`,
  `Papers.«arxiv-2507.09480».exists_bivariateRemainder_lagrange`,
  `Papers.«arxiv-2507.09480».abs_bivariateRemainder_polar_le`,
  `Papers.«arxiv-2507.09480».abs_bivariateRemainder_polar_le_sqrt_two`, and
  `Papers.«arxiv-2507.09480».abs_bivariateRemainder_le_sqrt_sq_add_sq`: Lagrange remainder
  representation and polar/Euclidean upper bounds for $|R_N|$.
* `Papers.«arxiv-2507.09480».bivariate_unscaled_taylor_counterexample`: Case-1 counterexample for
  the missing $1 / i!$ factorial factor in the source paper's bivariate Taylor coefficients and
  derivative recovery formulas.
* `Papers.«arxiv-2507.09480».zigzagIndex`, `Papers.«arxiv-2507.09480».triangularCount`,
  `Papers.«arxiv-2507.09480».triangularCount_source_off_by_one`,
  `Papers.«arxiv-2507.09480».triangularEquiv`, `Papers.«arxiv-2507.09480».triangularExps`, and
  `Papers.«arxiv-2507.09480».bivariateTruncatedTaylor_eq_bivariatePolyEval_triangular`: ZigZag
  scanning order, triangular bijection, off-by-one erratum verification for $m = (n^2 + 3n)/2$,
  and matrix inner-product representation $\Phi_m(h, k)^T G_m$.

## Source correspondence

* Appendix A (`sn-article.tex`, lines 1003–1019, Equations (20)–(23)): bivariate Taylor series,
  Lagrange directional remainder, and polar/Euclidean remainder inequality.
* Appendix A (`sn-article.tex`, lines 1033–1055, Figure 2 `figure/zigzag.pdf`, Equation (24)):
  ZigZag scanning order and flattened matrix representation $f_N(x, y) = \Phi_m(h, k)^T G_m$.
-/

@[expose] public section

namespace Papers.arxiv_2507_09480

open scoped BigOperators Matrix

/-! ### Part 1: Bivariate Taylor Expansion, Lagrange Remainder, and Polar Bounds -/

/-- The $(i, j)$-th bivariate Taylor coefficient
$a_{i,j} = \binom{i}{j} \frac{\partial^i f}{\partial x^j \partial y^{i-j}}(p_0) / i!$ of
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ centered at $p_0$. -/
noncomputable def bivariateTaylorCoeff (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (i j : ℕ) : ℝ :=
  (Nat.choose i j : ℝ) * NumericalAnalysis.partialDeriv2D j (i - j) f p₀ / (i.factorial : ℝ)

theorem bivariateTaylorCoeff_def (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (i j : ℕ) :
    bivariateTaylorCoeff f p₀ i j =
      (Nat.choose i j : ℝ) * NumericalAnalysis.partialDeriv2D j (i - j) f p₀ /
        (i.factorial : ℝ) := rfl

@[simp, grind =]
theorem bivariateTaylorCoeff_zero_zero (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) :
    bivariateTaylorCoeff f p₀ 0 0 = f p₀ := by
  rw [bivariateTaylorCoeff_def]
  simp

/-- Factorial simplification for `bivariateTaylorCoeff`: for $j \le i$,
$a_{i,j} = \frac{1}{j! \, (i - j)!} \frac{\partial^i f}{\partial x^j \partial y^{i-j}}(p_0)$. -/
theorem bivariateTaylorCoeff_eq_inv_factorial_mul (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ)
    {i j : ℕ} (hij : j ≤ i) :
    bivariateTaylorCoeff f p₀ i j =
      ((j.factorial : ℝ) * ((i - j).factorial : ℝ))⁻¹ *
        NumericalAnalysis.partialDeriv2D j (i - j) f p₀ := by
  rw [bivariateTaylorCoeff_def]
  have hcomb : (Nat.choose i j : ℝ) * (j.factorial : ℝ) * ((i - j).factorial : ℝ) =
      (i.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  have hi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hijf : ((i - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  linear_combination (NumericalAnalysis.partialDeriv2D j (i - j) f p₀) * hcomb

/-- Reindexed form of `NumericalAnalysis.dirDiff2D` summing over the horizontal power $j$:
$(h \partial_x + k \partial_y)^i f(p) =
\sum_{j=0}^i \binom{i}{j} h^j k^{i-j} \frac{\partial^i f}{\partial x^j \partial y^{i-j}}(p)$. -/
theorem dirDiff2D_eq_sum_pow_fst_snd (i : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (h k : ℝ) :
    NumericalAnalysis.dirDiff2D i f p (h, k) =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.choose i j : ℝ) * h ^ j * k ^ (i - j) *
          NumericalAnalysis.partialDeriv2D j (i - j) f p := by
  rw [NumericalAnalysis.dirDiff2D_def,
    ← Finset.sum_range_reflect (fun j ↦ (Nat.choose i j : ℝ) * h ^ (i - j) * k ^ j *
      NumericalAnalysis.partialDeriv2D (i - j) j f p) (i + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : i + 1 - 1 - j = i - j := by omega
  have hsub2 : i - (i - j) = j := Nat.sub_sub_self hj_le
  rw [hsub, hsub2, Nat.choose_symm hj_le]

/-- The degree-$N$ bivariate truncated Taylor polynomial
$f_N(x_0 + h, y_0 + k) = \sum_{i=0}^N \sum_{j=0}^i a_{i,j} h^j k^{i-j}$ centered at $p_0$. -/
noncomputable def bivariateTruncatedTaylor (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (N : ℕ)
    (h k : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (i + 1),
    bivariateTaylorCoeff f p₀ i j * h ^ j * k ^ (i - j)

theorem bivariateTruncatedTaylor_def (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (N : ℕ) (h k : ℝ) :
    bivariateTruncatedTaylor f p₀ N h k =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (i + 1),
        bivariateTaylorCoeff f p₀ i j * h ^ j * k ^ (i - j) := rfl

@[simp, grind =]
theorem bivariateTruncatedTaylor_zero_order (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (h k : ℝ) :
    bivariateTruncatedTaylor f p₀ 0 h k = f p₀ := by
  rw [bivariateTruncatedTaylor_def]
  simp

/-- Canonical bridge: `bivariateTruncatedTaylor f (x₀, y₀) N h k` agrees identically with
`NumericalAnalysis.taylorPoly2D N f (x₀, y₀) (x₀ + h, y₀ + k)`. -/
theorem bivariateTruncatedTaylor_eq_taylorPoly2D (f : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) (N : ℕ)
    (h k : ℝ) :
    bivariateTruncatedTaylor f (x₀, y₀) N h k =
      NumericalAnalysis.taylorPoly2D N f (x₀, y₀) (x₀ + h, y₀ + k) := by
  rw [bivariateTruncatedTaylor_def, NumericalAnalysis.taylorPoly2D_def]
  have hdisp : (x₀ + h, y₀ + k) - (x₀, y₀) = (h, k) := by
    ext <;> simp
  rw [hdisp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dirDiff2D_eq_sum_pow_fst_snd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bivariateTaylorCoeff_def]
  ring

/-- The degree-$N$ bivariate Taylor remainder
$R_N(p_0, h, k) = f(p_0.1 + h, p_0.2 + k) - f_N(p_0, h, k)$. -/
noncomputable def bivariateRemainder (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (N : ℕ) (h k : ℝ) : ℝ :=
  f (p₀.1 + h, p₀.2 + k) - bivariateTruncatedTaylor f p₀ N h k

theorem bivariateRemainder_def (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (N : ℕ) (h k : ℝ) :
    bivariateRemainder f p₀ N h k =
      f (p₀.1 + h, p₀.2 + k) - bivariateTruncatedTaylor f p₀ N h k := rfl

/-- Decomposition $f(p_0.1 + h, p_0.2 + k) = f_N(p_0, h, k) + R_N(p_0, h, k)$. -/
theorem eq_bivariateTruncatedTaylor_add_bivariateRemainder (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ)
    (N : ℕ) (h k : ℝ) :
    f (p₀.1 + h, p₀.2 + k) =
      bivariateTruncatedTaylor f p₀ N h k + bivariateRemainder f p₀ N h k := by
  rw [bivariateRemainder_def]
  ring

@[simp, grind =]
theorem bivariateRemainder_zero_disp (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (N : ℕ) :
    bivariateRemainder f p₀ N 0 0 = 0 := by
  rw [bivariateRemainder_def, add_zero, add_zero]
  have h1 : bivariateTruncatedTaylor f (p₀.1, p₀.2) N 0 0 =
      NumericalAnalysis.taylorPoly2D N f (p₀.1, p₀.2) (p₀.1 + 0, p₀.2 + 0) :=
    bivariateTruncatedTaylor_eq_taylorPoly2D f p₀.1 p₀.2 N 0 0
  have h2 : p₀ = (p₀.1, p₀.2) := rfl
  rw [← h2, add_zero, add_zero] at h1
  rw [h1, NumericalAnalysis.taylorPoly2D_self, sub_self]

/-- Bivariate Lagrange remainder formula: for $f \in C^{N+1}(\mathbb{R}^2)$, there exists
$\theta \in (0, 1)$ such that
$R_N = \frac{1}{(N+1)!} (h \partial_x + k \partial_y)^{N+1}
  f(x + (\theta - 1) h, y + (\theta - 1) k)$
with $(x, y) = (x_0 + h, y_0 + k)$. -/
theorem exists_bivariateRemainder_lagrange {f : ℝ × ℝ → ℝ} {x₀ y₀ h k : ℝ} {N : ℕ}
    (hf : ContDiff ℝ (N + 1 : ℕ) f) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      bivariateRemainder f (x₀, y₀) N h k =
        (∑ j ∈ Finset.range (N + 2),
          (Nat.choose (N + 1) j : ℝ) * h ^ j * k ^ (N + 1 - j) *
            NumericalAnalysis.partialDeriv2D j (N + 1 - j) f
              ((x₀ + h) + (θ - 1) * h, (y₀ + k) + (θ - 1) * k)) /
          ((N + 1).factorial : ℝ) := by
  obtain ⟨θ, hθ, hlag⟩ := NumericalAnalysis.exists_bivariate_taylor_lagrange_remainder
    (n := N) isOpen_univ convex_univ (Set.Subset.refl _) hf.contDiffOn
    (Set.mem_univ (x₀, y₀)) (Set.mem_univ (x₀ + h, y₀ + k))
  refine ⟨θ, hθ, ?_⟩
  have hdisp : (x₀ + h, y₀ + k) - (x₀, y₀) = (h, k) := by ext <;> simp
  have hpt : (x₀, y₀) + θ • (h, k) =
      ((x₀ + h) + (θ - 1) * h, (y₀ + k) + (θ - 1) * k) := by
    ext <;> simp <;> ring
  rw [hdisp, hpt, ← bivariateTruncatedTaylor_eq_taylorPoly2D,
    dirDiff2D_eq_sum_pow_fst_snd] at hlag
  rw [bivariateRemainder_def]
  dsimp only
  rw [hlag, add_sub_cancel_left, inv_mul_eq_div]

/-- For any angle $\alpha \in \mathbb{R}$, $|\cos \alpha| + |\sin \alpha| \le \sqrt{2}$. -/
theorem abs_cos_add_abs_sin_le_sqrt_two (α : ℝ) :
    |Real.cos α| + |Real.sin α| ≤ Real.sqrt 2 := by
  have hsq : (|Real.cos α| + |Real.sin α|) ^ 2 ≤ 2 := by
    have h1 : (|Real.cos α| + |Real.sin α|) ^ 2 + (|Real.cos α| - |Real.sin α|) ^ 2 =
        2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
      calc (|Real.cos α| + |Real.sin α|) ^ 2 + (|Real.cos α| - |Real.sin α|) ^ 2
          = 2 * (|Real.cos α| ^ 2 + |Real.sin α| ^ 2) := by ring
        _ = 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [sq_abs, sq_abs]
    have h2 : 0 ≤ (|Real.cos α| - |Real.sin α|) ^ 2 := sq_nonneg _
    have h3 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ |Real.cos α| + |Real.sin α|)]
  exact Real.sqrt_le_sqrt hsq

/-- Power bound $(|\cos \alpha| + |\sin \alpha|)^{N + 1} \le 2^{(N + 1) / 2}$. -/
theorem abs_cos_add_abs_sin_pow_le (α : ℝ) (N : ℕ) :
    (|Real.cos α| + |Real.sin α|) ^ (N + 1) ≤ (2 : ℝ) ^ (((N : ℝ) + 1) / 2) := by
  calc (|Real.cos α| + |Real.sin α|) ^ (N + 1)
      ≤ (Real.sqrt 2) ^ (N + 1) :=
        pow_le_pow_left₀ (by positivity) (abs_cos_add_abs_sin_le_sqrt_two α) (N + 1)
    _ = ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ ((N + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
    _ = (2 : ℝ) ^ (((N : ℝ) + 1) / 2) := by
        rw [← Real.rpow_mul (by positivity)]
        push_cast
        ring_nf

/-- Polar radius identity $\sqrt{(\rho \cos \alpha)^2 + (\rho \sin \alpha)^2} = \rho$ for
$\rho \ge 0$. -/
theorem sqrt_sq_add_sq_polar {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ) :
    Real.sqrt ((ρ * Real.cos α) ^ 2 + (ρ * Real.sin α) ^ 2) = ρ := by
  have h1 : (ρ * Real.cos α) ^ 2 + (ρ * Real.sin α) ^ 2 = ρ ^ 2 := by
    calc (ρ * Real.cos α) ^ 2 + (ρ * Real.sin α) ^ 2
        = ρ ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [h1, Real.sqrt_sq hρ]

/-- Triangle-inequality bound on the genuine bivariate remainder: if $f \in C^{N+1}(\mathbb{R}^2)$
and every $(N + 1)$-st order partial derivative along the open segment from $(x_0, y_0)$ to
$(x_0 + h, y_0 + k)$ is bounded by $M$, then
$|R_N| \le \frac{M (|h| + |k|)^{N + 1}}{(N + 1)!}$. -/
theorem abs_bivariateRemainder_le_add_pow {f : ℝ × ℝ → ℝ} {x₀ y₀ h k M : ℝ} {N : ℕ}
    (hf : ContDiff ℝ (N + 1 : ℕ) f)
    (hd : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ j ≤ N + 1,
      |NumericalAnalysis.partialDeriv2D j (N + 1 - j) f (x₀ + θ * h, y₀ + θ * k)| ≤ M) :
    |bivariateRemainder f (x₀, y₀) N h k| ≤
      M * (|h| + |k|) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  obtain ⟨θ, hθ, hrem⟩ := exists_bivariateRemainder_lagrange (x₀ := x₀) (y₀ := y₀)
    (h := h) (k := k) hf
  have hptx : (x₀ + h) + (θ - 1) * h = x₀ + θ * h := by ring
  have hpty : (y₀ + k) + (θ - 1) * k = y₀ + θ * k := by ring
  have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
  rw [hrem, hptx, hpty, abs_div, abs_of_pos hfac_pos]
  refine div_le_div_of_nonneg_right ?_ hfac_pos.le
  calc |∑ j ∈ Finset.range (N + 2),
          (Nat.choose (N + 1) j : ℝ) * h ^ j * k ^ (N + 1 - j) *
            NumericalAnalysis.partialDeriv2D j (N + 1 - j) f (x₀ + θ * h, y₀ + θ * k)|
      ≤ ∑ j ∈ Finset.range (N + 2),
          |(Nat.choose (N + 1) j : ℝ) * h ^ j * k ^ (N + 1 - j) *
            NumericalAnalysis.partialDeriv2D j (N + 1 - j) f (x₀ + θ * h, y₀ + θ * k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (N + 2),
          (Nat.choose (N + 1) j : ℝ) * |h| ^ j * |k| ^ (N + 1 - j) * M := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
        exact mul_le_mul_of_nonneg_left (hd θ hθ j hj_le) (by positivity)
    _ = M * (|h| + |k|) ^ (N + 1) := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- Polar remainder bound for the bivariate Taylor series: for $h = \rho \cos \alpha$,
$k = \rho \sin \alpha$ with $\rho \ge 0$, $f \in C^{N+1}(\mathbb{R}^2)$, and segment partial
derivative bound $M$,
$$|R_N| \le \frac{M \rho^{N+1}}{(N+1)!} (|\cos\alpha| + |\sin\alpha|)^{N+1}
  \le \frac{2^{(N+1)/2}}{(N+1)!} M \rho^{N+1}.$$ -/
theorem abs_bivariateRemainder_polar_le {f : ℝ × ℝ → ℝ} {x₀ y₀ ρ M : ℝ} (α : ℝ) {N : ℕ}
    (hf : ContDiff ℝ (N + 1 : ℕ) f) (hρ : 0 ≤ ρ)
    (hd : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ j ≤ N + 1,
      |NumericalAnalysis.partialDeriv2D j (N + 1 - j) f
        (x₀ + θ * (ρ * Real.cos α), y₀ + θ * (ρ * Real.sin α))| ≤ M) :
    |bivariateRemainder f (x₀, y₀) N (ρ * Real.cos α) (ρ * Real.sin α)| ≤
        M * ρ ^ (N + 1) / ((N + 1).factorial : ℝ) * (|Real.cos α| + |Real.sin α|) ^ (N + 1) ∧
      M * ρ ^ (N + 1) / ((N + 1).factorial : ℝ) * (|Real.cos α| + |Real.sin α|) ^ (N + 1) ≤
        (2 : ℝ) ^ (((N : ℝ) + 1) / 2) / ((N + 1).factorial : ℝ) * M * ρ ^ (N + 1) := by
  have hθ0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hM : 0 ≤ M :=
    (abs_nonneg _).trans (hd (1 / 2) hθ0 0 (Nat.zero_le (N + 1)))
  constructor
  · refine (abs_bivariateRemainder_le_add_pow hf hd).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hρ, ← mul_add, mul_pow]
    ring
  · have hpow := abs_cos_add_abs_sin_pow_le α N
    have hcoeff : 0 ≤ M * ρ ^ (N + 1) / ((N + 1).factorial : ℝ) := by positivity
    calc M * ρ ^ (N + 1) / ((N + 1).factorial : ℝ) * (|Real.cos α| + |Real.sin α|) ^ (N + 1)
        ≤ M * ρ ^ (N + 1) / ((N + 1).factorial : ℝ) * (2 : ℝ) ^ (((N : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left hpow hcoeff
      _ = (2 : ℝ) ^ (((N : ℝ) + 1) / 2) / ((N + 1).factorial : ℝ) * M * ρ ^ (N + 1) := by ring

/-- Direct transitive polar bound
$|R_N| \le \frac{2^{(N+1)/2}}{(N+1)!} M \rho^{N+1}$ for $(h, k) = (\rho \cos \alpha, \rho \sin
\alpha)$
with $\rho \ge 0$. -/
theorem abs_bivariateRemainder_polar_le_sqrt_two {f : ℝ × ℝ → ℝ} {x₀ y₀ ρ M : ℝ}
    (α : ℝ) {N : ℕ} (hf : ContDiff ℝ (N + 1 : ℕ) f) (hρ : 0 ≤ ρ)
    (hd : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ j ≤ N + 1,
      |NumericalAnalysis.partialDeriv2D j (N + 1 - j) f
        (x₀ + θ * (ρ * Real.cos α), y₀ + θ * (ρ * Real.sin α))| ≤ M) :
    |bivariateRemainder f (x₀, y₀) N (ρ * Real.cos α) (ρ * Real.sin α)| ≤
      (2 : ℝ) ^ (((N : ℝ) + 1) / 2) / ((N + 1).factorial : ℝ) * M * ρ ^ (N + 1) :=
  (abs_bivariateRemainder_polar_le α hf hρ hd).1.trans
    (abs_bivariateRemainder_polar_le α hf hρ hd).2

/-- Euclidean remainder bound for the bivariate Taylor series in Cartesian displacements $(h, k)$
with $\rho = \sqrt{h^2 + k^2}$:
$|R_N| \le \frac{2^{(N+1)/2}}{(N+1)!} M (h^2 + k^2)^{(N+1)/2}$. -/
theorem abs_bivariateRemainder_le_sqrt_sq_add_sq {f : ℝ × ℝ → ℝ} {x₀ y₀ h k M : ℝ} {N : ℕ}
    (hf : ContDiff ℝ (N + 1 : ℕ) f)
    (hd : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ j ≤ N + 1,
      |NumericalAnalysis.partialDeriv2D j (N + 1 - j) f (x₀ + θ * h, y₀ + θ * k)| ≤ M) :
    |bivariateRemainder f (x₀, y₀) N h k| ≤
      (2 : ℝ) ^ (((N : ℝ) + 1) / 2) / ((N + 1).factorial : ℝ) *
        M * (Real.sqrt (h ^ 2 + k ^ 2)) ^ (N + 1) := by
  have hθ0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hM : 0 ≤ M :=
    (abs_nonneg _).trans (hd (1 / 2) hθ0 0 (Nat.zero_le (N + 1)))
  have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
  have hcs : |h| + |k| ≤ Real.sqrt 2 * Real.sqrt (h ^ 2 + k ^ 2) := by
    have hsq : (|h| + |k|) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (h ^ 2 + k ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hdiff : 0 ≤ (|h| - |k|) ^ 2 := sq_nonneg _
      have hid : (|h| + |k|) ^ 2 + (|h| - |k|) ^ 2 = 2 * (h ^ 2 + k ^ 2) := by
        calc (|h| + |k|) ^ 2 + (|h| - |k|) ^ 2
            = 2 * (|h| ^ 2 + |k| ^ 2) := by ring
          _ = 2 * (h ^ 2 + k ^ 2) := by rw [sq_abs, sq_abs]
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |h| + |k|),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * Real.sqrt (h ^ 2 + k ^ 2))]
    exact Real.sqrt_le_sqrt hsq
  have hpow : (|h| + |k|) ^ (N + 1) ≤
      (2 : ℝ) ^ (((N : ℝ) + 1) / 2) * (Real.sqrt (h ^ 2 + k ^ 2)) ^ (N + 1) := by
    calc (|h| + |k|) ^ (N + 1)
        ≤ (Real.sqrt 2 * Real.sqrt (h ^ 2 + k ^ 2)) ^ (N + 1) :=
          pow_le_pow_left₀ (by positivity) hcs (N + 1)
      _ = (Real.sqrt 2) ^ (N + 1) * (Real.sqrt (h ^ 2 + k ^ 2)) ^ (N + 1) := by rw [mul_pow]
      _ = (2 : ℝ) ^ (((N : ℝ) + 1) / 2) * (Real.sqrt (h ^ 2 + k ^ 2)) ^ (N + 1) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          push_cast
          ring_nf
  calc |bivariateRemainder f (x₀, y₀) N h k|
      ≤ M * (|h| + |k|) ^ (N + 1) / ((N + 1).factorial : ℝ) :=
        abs_bivariateRemainder_le_add_pow hf hd
    _ ≤ M * ((2 : ℝ) ^ (((N : ℝ) + 1) / 2) * (Real.sqrt (h ^ 2 + k ^ 2)) ^ (N + 1)) /
          ((N + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) hfac_pos.le
    _ = (2 : ℝ) ^ (((N : ℝ) + 1) / 2) / ((N + 1).factorial : ℝ) *
          M * (Real.sqrt (h ^ 2 + k ^ 2)) ^ (N + 1) := by ring

private lemma iteratedDeriv_sub_const_pow_at (m n : ℕ) (c : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ (x - c) ^ m) c =
      if n = m then (m.factorial : ℝ) else 0 := by
  rw [congrFun (iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ y ^ m) c) c,
    sub_self, iteratedDeriv_pow]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have hne : m - n ≠ 0 := by omega
    rw [zero_pow hne, mul_zero]; simp [hlt.ne]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]; simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]; simp [hgt.ne']

/-- Counterexample showing that omitting $1 / i!$ in the bivariate Taylor coefficient formula
breaks exact quadratic Taylor reproduction and partial derivative recovery: for $f(x, y) = x^2$
at $(0, 0)$ with $(h, k) = (1, 0)$ and $N = 2$, the genuine `bivariateTruncatedTaylor` equals
$f(1, 0) = 1$, whereas the unscaled formula without $1 / i!$ evaluates to $2 \ne 1$, and
$a_{2,2} / \binom{2}{2} = 1 \ne 2 = \frac{\partial^2 f}{\partial x^2}(0, 0)$. -/
theorem bivariate_unscaled_taylor_counterexample :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
    ContDiff ℝ ⊤ f ∧
      bivariateTruncatedTaylor f (0, 0) 2 1 0 = f (1, 0) ∧
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range (i + 1),
        (Nat.choose i j : ℝ) * NumericalAnalysis.partialDeriv2D j (i - j) f (0, 0) *
          (1 : ℝ) ^ j * (0 : ℝ) ^ (i - j)) ≠ f (1, 0) ∧
      bivariateTaylorCoeff f (0, 0) 2 2 / (Nat.choose 2 2 : ℝ) ≠
        NumericalAnalysis.partialDeriv2D 2 0 f (0, 0) := by
  intro f
  have hf_eq : f = fun p : ℝ × ℝ ↦ (p.1 - 0) ^ 2 * (p.2 - 0) ^ 0 := by
    ext p
    simp [f]
  have hpd : ∀ a b : ℕ, NumericalAnalysis.partialDeriv2D a b f (0, 0) =
      (if a = 2 then (2 : ℝ) else 0) * (if b = 0 then (1 : ℝ) else 0) := by
    intro a b
    rw [hf_eq, NumericalAnalysis.partialDeriv2D_mul_sep a b
      (fun x : ℝ ↦ (x - 0) ^ 2) (fun y : ℝ ↦ (y - 0) ^ 0) (0, 0),
      iteratedDeriv_sub_const_pow_at 2 a 0, iteratedDeriv_sub_const_pow_at 0 b 0]
    norm_num
  refine ⟨contDiff_fst.pow 2, ?_, ?_, ?_⟩
  · rw [bivariateTruncatedTaylor_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bivariateTaylorCoeff_def, hpd]
    norm_num [f]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hpd]
    norm_num [f]
  · rw [bivariateTaylorCoeff_def, hpd 2 0]
    norm_num

/-! ### Part 2: ZigZag Scanning Order, Triangular Bijection, and Matrix Representation -/

/-- The triangular ZigZag linear index $l(i, j) = \frac{i(i + 1)}{2} + j$ mapping the degree-$i$
monomial $h^j k^{i-j}$ ($0 \le j \le i$) to its position in the flattened Taylor basis vector. -/
def zigzagIndex (i j : ℕ) : ℕ :=
  i * (i + 1) / 2 + j

theorem zigzagIndex_def (i j : ℕ) :
    zigzagIndex i j = i * (i + 1) / 2 + j := rfl

@[simp, grind =]
theorem zigzagIndex_zero_zero : zigzagIndex 0 0 = 0 := rfl

@[simp, grind =]
theorem zigzagIndex_one_zero : zigzagIndex 1 0 = 1 := rfl

@[simp, grind =]
theorem zigzagIndex_one_one : zigzagIndex 1 1 = 2 := rfl

@[simp, grind =]
theorem zigzagIndex_two_zero : zigzagIndex 2 0 = 3 := rfl

@[simp, grind =]
theorem zigzagIndex_two_one : zigzagIndex 2 1 = 4 := rfl

@[simp, grind =]
theorem zigzagIndex_two_two : zigzagIndex 2 2 = 5 := rfl

private theorem tri_succ_eq (i : ℕ) :
    (i + 1) * (i + 2) / 2 = i * (i + 1) / 2 + (i + 1) := by
  have h : (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by omega)]

private theorem tri_monotone : Monotone (fun i : ℕ ↦ i * (i + 1) / 2) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [tri_succ_eq]
  omega

/-- For $j \le i$, the ZigZag index $l(i, j)$ is strictly bounded by the cumulative triangular
count $\frac{(i + 1)(i + 2)}{2}$ of all monomials of total degree at most $i$. -/
theorem zigzagIndex_lt_of_le {i j : ℕ} (hij : j ≤ i) :
    zigzagIndex i j < (i + 1) * (i + 2) / 2 := by
  rw [zigzagIndex_def, tri_succ_eq]
  omega

/-- If $i_1 < i_2$ and $j_1 \le i_1$, then $l(i_1, j_1) < l(i_2, j_2)$. -/
theorem zigzagIndex_lt_of_lt {i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ ≤ i₁) (hi : i₁ < i₂) :
    zigzagIndex i₁ j₁ < zigzagIndex i₂ j₂ := by
  calc zigzagIndex i₁ j₁
      < (i₁ + 1) * (i₁ + 2) / 2 := zigzagIndex_lt_of_le hj₁
    _ ≤ i₂ * (i₂ + 1) / 2 := tri_monotone hi
    _ ≤ zigzagIndex i₂ j₂ := Nat.le_add_right _ _

/-- The ZigZag index $l(i, j) = \frac{i(i + 1)}{2} + j$ is injective on the lower triangle
$\{(i, j) \in \mathbb{N}^2 \mid j \le i\}$. -/
theorem zigzagIndex_injective_of_le {i₁ j₁ i₂ j₂ : ℕ}
    (hj₁ : j₁ ≤ i₁) (hj₂ : j₂ ≤ i₂) (heq : zigzagIndex i₁ j₁ = zigzagIndex i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact False.elim ((zigzagIndex_lt_of_lt hj₁ hlt).ne heq)
  · refine ⟨rfl, ?_⟩
    rw [zigzagIndex_def, zigzagIndex_def] at heq
    omega
  · exact False.elim ((zigzagIndex_lt_of_lt hj₂ hgt).ne heq.symm)

/-- Total number $\frac{(N + 1)(N + 2)}{2}$ of bivariate monomials $h^p k^q$ of total degree
$p + q \le N$. -/
def triangularCount (N : ℕ) : ℕ :=
  (N + 1) * (N + 2) / 2

theorem triangularCount_def (N : ℕ) :
    triangularCount N = (N + 1) * (N + 2) / 2 := rfl

@[simp, grind =]
theorem triangularCount_zero : triangularCount 0 = 1 := rfl

/-- Equivalent form `triangularCount N = (N ^ 2 + 3 * N) / 2 + 1`. -/
theorem triangularCount_eq (N : ℕ) :
    triangularCount N = (N ^ 2 + 3 * N) / 2 + 1 := by
  rw [triangularCount_def]
  have h : (N + 1) * (N + 2) = (N ^ 2 + 3 * N) + 2 * 1 := by ring
  rw [h, Nat.add_mul_div_left _ _ (by omega)]

/-- Off-by-one erratum verification: the maximum ZigZag index of a degree-$\le N$ monomial is
$l(N, N) = (N^2 + 3N) / 2$, which is strictly less than `triangularCount N`. -/
theorem triangularCount_source_off_by_one (N : ℕ) :
    zigzagIndex N N = (N ^ 2 + 3 * N) / 2 ∧ (N ^ 2 + 3 * N) / 2 < triangularCount N := by
  have hz : zigzagIndex N N = (N ^ 2 + 3 * N) / 2 := by
    rw [zigzagIndex_def]
    have h : N * (N + 1) + 2 * N = N ^ 2 + 3 * N := by ring
    rw [← Nat.add_mul_div_left _ _ (by omega), h]
  refine ⟨hz, ?_⟩
  rw [triangularCount_eq]
  omega

/-- Inverse ZigZag decoder mapping linear index `l : Fin (triangularCount N)` to the exponent
pair `(p, q)` with `p + q ≤ N`. -/
def triangularDecode :
    (N : ℕ) → Fin (triangularCount N) → {p : ℕ × ℕ // p.1 + p.2 ≤ N}
  | 0, _ => ⟨(0, 0), by simp⟩
  | N + 1, l =>
    if h : l.1 < triangularCount N then
      let r := triangularDecode N ⟨l.1, h⟩
      ⟨r.1, Nat.le_succ_of_le r.2⟩
    else
      let j := l.1 - triangularCount N
      ⟨(j, N + 1 - j), by
        have hl : l.1 < triangularCount (N + 1) := l.2
        have hsucc : triangularCount (N + 1) = triangularCount N + (N + 2) := by
          rw [triangularCount_def, triangularCount_def]
          exact tri_succ_eq (N + 1)
        omega⟩

/-- Forward ZigZag encoder mapping an exponent pair `(p, q)` with `p + q ≤ N` to its linear
ZigZag index `Fin (triangularCount N)`. -/
def triangularEncode (N : ℕ) (p : {p : ℕ × ℕ // p.1 + p.2 ≤ N}) :
    Fin (triangularCount N) :=
  ⟨zigzagIndex (p.1.1 + p.1.2) p.1.1, by
    have hp : p.1.1 + p.1.2 ≤ N := p.2
    have hlt := zigzagIndex_lt_of_le (i := p.1.1 + p.1.2) (j := p.1.1) (by omega)
    have hmono : (p.1.1 + p.1.2 + 1) * (p.1.1 + p.1.2 + 2) / 2 ≤ triangularCount N := by
      rw [triangularCount_def]
      exact tri_monotone (Nat.succ_le_succ hp)
    omega⟩

theorem triangularDecode_left_inv :
    ∀ (N : ℕ) (l : Fin (triangularCount N)),
      triangularEncode N (triangularDecode N l) = l
  | 0, l => by
    ext
    have hl : l.1 < 1 := l.2
    simp [triangularEncode, triangularDecode]
    omega
  | N + 1, l => by
    ext
    by_cases h : l.1 < triangularCount N
    · have ih := congrArg Fin.val (triangularDecode_left_inv N ⟨l.1, h⟩)
      simpa [triangularEncode, triangularDecode, h] using ih
    · dsimp only [triangularEncode, triangularDecode]
      split_ifs
      dsimp only
      have hl : l.1 < triangularCount (N + 1) := l.2
      have hsucc : triangularCount (N + 1) = triangularCount N + (N + 2) := by
        rw [triangularCount_def, triangularCount_def]
        exact tri_succ_eq (N + 1)
      have hadd : l.1 - triangularCount N + (N + 1 - (l.1 - triangularCount N)) = N + 1 := by
        omega
      rw [hadd, zigzagIndex_def, ← triangularCount_def]
      omega

theorem triangularDecode_right_inv :
    ∀ (N : ℕ) (p : {p : ℕ × ℕ // p.1 + p.2 ≤ N}),
      triangularDecode N (triangularEncode N p) = p
  | 0, p => by
    ext
    · have hp := p.2; simp [triangularDecode]; omega
    · have hp := p.2; simp [triangularDecode]; omega
  | N + 1, p => by
    rcases Nat.lt_or_ge (p.1.1 + p.1.2) (N + 1) with hlt | hge
    · have hltT : (triangularEncode (N + 1) p).1 < triangularCount N := by
        simp only [triangularEncode]
        have hltz := zigzagIndex_lt_of_le (i := p.1.1 + p.1.2) (j := p.1.1) (by omega)
        have hmono : (p.1.1 + p.1.2 + 1) * (p.1.1 + p.1.2 + 2) / 2 ≤ triangularCount N := by
          rw [triangularCount_def]
          exact tri_monotone hlt
        omega
      have ih := triangularDecode_right_inv N ⟨p.1, Nat.lt_succ_iff.mp hlt⟩
      have henc : (⟨(triangularEncode (N + 1) p).1, hltT⟩ : Fin (triangularCount N)) =
          triangularEncode N ⟨p.1, Nat.lt_succ_iff.mp hlt⟩ := rfl
      ext <;> simp [triangularDecode, hltT, henc, ih]
    · have heq : p.1.1 + p.1.2 = N + 1 := by have := p.2; omega
      have hgeT : ¬ (triangularEncode (N + 1) p).1 < triangularCount N := by
        simp only [triangularEncode, heq, zigzagIndex_def, ← triangularCount_def]
        omega
      ext
      · dsimp only [triangularDecode]
        split_ifs
        simp only [triangularEncode, heq, zigzagIndex_def, ← triangularCount_def]
        omega
      · dsimp only [triangularDecode]
        split_ifs
        simp only [triangularEncode, heq, zigzagIndex_def, ← triangularCount_def]
        omega

/-- Explicit equivalence between linear ZigZag positions `Fin (triangularCount N)` and exponent
pairs `(p, q)` with total degree `p + q ≤ N`. -/
def triangularEquiv (N : ℕ) : Fin (triangularCount N) ≃ {p : ℕ × ℕ // p.1 + p.2 ≤ N} where
  toFun := triangularDecode N
  invFun := triangularEncode N
  left_inv := triangularDecode_left_inv N
  right_inv := triangularDecode_right_inv N

theorem triangularEquiv_symm_apply (N : ℕ) (p : {p : ℕ × ℕ // p.1 + p.2 ≤ N}) :
    ((triangularEquiv N).symm p).1 = zigzagIndex (p.1.1 + p.1.2) p.1.1 := rfl

/-- Evaluation of `triangularEquiv` on `zigzagIndex i j` recovers `(j, i - j)`. -/
theorem triangularEquiv_zigzagIndex {N i j : ℕ} (hij : j ≤ i) (hiN : i ≤ N)
    (hlt : zigzagIndex i j < triangularCount N) :
    (triangularEquiv N ⟨zigzagIndex i j, hlt⟩).1 = (j, i - j) := by
  have hs : (triangularEquiv N).symm ⟨(j, i - j), by omega⟩ = ⟨zigzagIndex i j, hlt⟩ := by
    ext
    rw [triangularEquiv_symm_apply]
    simp [Nat.add_sub_cancel' hij]
  rw [← hs, Equiv.apply_symm_apply]

/-- The ZigZag exponent sequence `Fin (triangularCount N) → ℕ × ℕ` mapping linear index
`l = zigzagIndex i j` to `(j, i - j)` (the exponents `(p, q)` of $h^p k^q$). -/
def triangularExps (N : ℕ) : Fin (triangularCount N) → ℕ × ℕ :=
  fun l ↦ (triangularEquiv N l).1

theorem triangularExps_def (N : ℕ) :
    triangularExps N = fun l ↦ (triangularEquiv N l).1 := rfl

theorem triangularExps_apply (N : ℕ) (l : Fin (triangularCount N)) :
    triangularExps N l = (triangularEquiv N l).1 := rfl

theorem triangularExps_zigzagIndex {N i j : ℕ} (hij : j ≤ i) (hiN : i ≤ N)
    (hlt : zigzagIndex i j < triangularCount N) :
    triangularExps N ⟨zigzagIndex i j, hlt⟩ = (j, i - j) :=
  triangularEquiv_zigzagIndex hij hiN hlt

theorem triangularExps_sum_le (N : ℕ) (l : Fin (triangularCount N)) :
    (triangularExps N l).1 + (triangularExps N l).2 ≤ N :=
  (triangularEquiv N l).2

theorem triangularExps_injective (N : ℕ) : Function.Injective (triangularExps N) := by
  intro l₁ l₂ h
  apply (triangularEquiv N).injective
  exact Subtype.ext h

/-- The $m$-dimensional bivariate monomial basis vector
$\Phi_m(h, k) = (h^{p_0} k^{q_0}, \dots, h^{p_{m-1}} k^{q_{m-1}})^T$ indexed by an exponent list
`exps : Fin m → ℕ × ℕ`. -/
def bivariateBasisVec {m : ℕ} (exps : Fin m → ℕ × ℕ) (h k : ℝ) : Fin m → ℝ :=
  fun l ↦ h ^ (exps l).1 * k ^ (exps l).2

theorem bivariateBasisVec_def {m : ℕ} (exps : Fin m → ℕ × ℕ) (h k : ℝ) :
    bivariateBasisVec exps h k = fun l ↦ h ^ (exps l).1 * k ^ (exps l).2 := rfl

@[simp, grind =]
theorem bivariateBasisVec_apply {m : ℕ} (exps : Fin m → ℕ × ℕ) (h k : ℝ) (l : Fin m) :
    bivariateBasisVec exps h k l = h ^ (exps l).1 * k ^ (exps l).2 := rfl

/-- Bivariate polynomial evaluation $\Phi_m(h, k)^T G_m$ represented as the inner product of the
monomial basis vector $\Phi_m(h, k)$ and coefficient vector $G_m$. -/
def bivariatePolyEval {m : ℕ} (exps : Fin m → ℕ × ℕ) (G : Fin m → ℝ) (h k : ℝ) : ℝ :=
  bivariateBasisVec exps h k ⬝ᵥ G

theorem bivariatePolyEval_def {m : ℕ} (exps : Fin m → ℕ × ℕ) (G : Fin m → ℝ) (h k : ℝ) :
    bivariatePolyEval exps G h k = bivariateBasisVec exps h k ⬝ᵥ G := rfl

theorem bivariatePolyEval_eq_sum {m : ℕ} (exps : Fin m → ℕ × ℕ) (G : Fin m → ℝ) (h k : ℝ) :
    bivariatePolyEval exps G h k =
      ∑ l : Fin m, (h ^ (exps l).1 * k ^ (exps l).2) * G l := by
  simp [bivariatePolyEval_def, dotProduct]

/-- Matrix inner-product representation of the bivariate truncated Taylor series in ZigZag order:
$f_N(p_0 + (h, k)) = \Phi_m(h, k)^T G_m(p_0)$ with $m = \frac{(N + 1)(N + 2)}{2}$. -/
theorem bivariateTruncatedTaylor_eq_bivariatePolyEval_triangular (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ)
    (N : ℕ) (h k : ℝ) :
    bivariateTruncatedTaylor f p₀ N h k =
      bivariatePolyEval (triangularExps N)
        (fun l ↦ bivariateTaylorCoeff f p₀
          ((triangularExps N l).1 + (triangularExps N l).2) (triangularExps N l).1)
        h k := by
  have hsig :=
    (Finset.sum_sigma' (Finset.range (N + 1)) (fun i ↦ Finset.range (i + 1))
      (fun i j ↦ bivariateTaylorCoeff f p₀ i j * h ^ j * k ^ (i - j))).symm
  rw [bivariateTruncatedTaylor_def, bivariatePolyEval_eq_sum, ← hsig]
  refine (Finset.sum_bij'
    (fun (l : Fin (triangularCount N)) _ ↦
      (⟨(triangularExps N l).1 + (triangularExps N l).2, (triangularExps N l).1⟩ :
        Σ _ : ℕ, ℕ))
    (fun (x : Σ _ : ℕ, ℕ) hx ↦ (triangularEquiv N).symm ⟨(x.2, x.1 - x.2), by
      have hx' := Finset.mem_sigma.mp hx
      have hi : x.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.1)
      have hj : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.2)
      omega⟩)
    ?_ ?_ ?_ ?_ ?_).symm
  · intro l _
    have hsum := triangularExps_sum_le N l
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    dsimp only
    omega
  · intro x _
    exact Finset.mem_univ _
  · intro l _
    apply (triangularEquiv N).symm_apply_eq.mpr
    ext <;> simp [triangularExps_apply]
  · intro x hx
    have hx' := Finset.mem_sigma.mp hx
    have hi : x.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.1)
    have hj : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.2)
    have hte : triangularExps N ((triangularEquiv N).symm ⟨(x.2, x.1 - x.2), by
        omega⟩) = (x.2, x.1 - x.2) := by
      rw [triangularExps_apply, Equiv.apply_symm_apply]
    rw [hte]
    ext
    · exact Nat.add_sub_cancel' hj
    · rfl
  · intro l _
    simp only [Nat.add_sub_cancel_left]
    ring

end Papers.arxiv_2507_09480
