module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "A Continuous Analogue for
   Young Diagrams", arXiv:2507.14460 (v1), https://arxiv.org/abs/2507.14460v1. Original paper
   copyright (c) 2025 Rafael Díaz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2507_14460.LatticeAndDirectedPaths
public import Papers.arxiv_2507_14460.SimplexIntegrals
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume of the Space of Continuous Diagrams

This module formalizes Section 6 (Theorems 14–16) of Rafael Díaz, *A Continuous Analogue for
Young Diagrams* (`arXiv:2507.14460v1`, `cafd.tex`, lines 573–696) in Lean 4 with standard Lean
axioms:

- Slice volumes $\mathrm{vol}(\mathrm{D}_n(x, y)) = \frac{x^{n-1}}{(n-1)!}\frac{y^{n-1}}{(n-1)!}$
  matching the Euclidean volume of `diagramCoordPolytope n x y`, monotonicity
  $\mathrm{vol}(\mathrm{D}_{n+1}(x, y)) < \mathrm{vol}(\mathrm{D}_n(x, y))$ for $n > \sqrt{x y}$,
  and total volume $\mathrm{vol}(\mathrm{D}(x, y))$.
- Theorem 14: power-series expansion, symmetry in $(x, y)$, scaling invariance
  under $(x, y) \mapsto (a x, a^{-1} y)$, the first-order PDE
  $(x \partial_x - y \partial_y)\mathrm{vol}(\mathrm{D}(x, y)) = 0$, the hyperbolic wave PDE
  $(\partial_x \partial_y - 1)\mathrm{vol}(\mathrm{D}(x, y)) = 0$, and the Bessel identity
  $\mathrm{vol}(\mathrm{D}(x, y)) = I_0(2\sqrt{x y})$.
- Theorem 15: iterated simplex integrals (including the ordered-simplex integral
  over $\Delta^k_x$ and $\Delta^k_y$) and higher partial derivatives of
  $\mathrm{vol}(\mathrm{D}(x, y))$ in terms of $I_k(2\sqrt{x y})$.
- Boundary-relaxed diagram spaces $\mathrm{D}^1(x, y), \mathrm{D}^2(x, y), \mathrm{D}^3(x, y)$,
  the Euclidean volumes of their coordinate polytopes $\mathrm{P}^i_n(x, y)$, and Theorem 16.

The companion module `Papers.arxiv_2507_14460.DiagramVolumeAnalysis` formalizes Theorems 17–18,
Corollary 19, and the Theorem 17(d) divergence counterexample.

## Formalization Notes

- None in Theorems 14–16.
-/

public section

namespace Papers.arxiv_2507_14460

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Volumes of $\mathrm{D}_n(x, y)$ and $\mathrm{D}(x, y)$ -/

/-- Volume of the $n$-block continuous diagram stratum $\mathrm{D}_n(x, y) \simeq
\Delta^{n-1}_x \times \Delta^{n-1}_y$ for $n \ge 1$ (and $0$ for $n = 0$). -/
noncomputable def diagramSliceVolume (n : ℕ) (x y : ℝ) : ℝ :=
  if n = 0 then 0
  else (x ^ (n - 1) / ((n - 1).factorial : ℝ)) * (y ^ (n - 1) / ((n - 1).factorial : ℝ))

theorem diagramSliceVolume_def (n : ℕ) (x y : ℝ) :
    diagramSliceVolume n x y =
      if n = 0 then 0
      else (x ^ (n - 1) / ((n - 1).factorial : ℝ)) * (y ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
  rfl

@[simp]
theorem diagramSliceVolume_zero (x y : ℝ) : diagramSliceVolume 0 x y = 0 := by rfl

@[simp]
theorem diagramSliceVolume_succ (n : ℕ) (x y : ℝ) :
    diagramSliceVolume (n + 1) x y =
      (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by rfl

/-- For $n \ge 1$ and $x, y \ge 0$, the slice volume $\mathrm{vol}(\mathrm{D}_n(x, y))$ equals
the Euclidean volume of the coordinate polytope $\mathrm{P}_n(x, y) \simeq
\Delta^{n-1}_x \times \Delta^{n-1}_y$. -/
theorem diagramSliceVolume_eq_volume_real {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diagramSliceVolume n x y = MeasureTheory.volume.real (diagramCoordPolytope n x y) := by
  rw [diagramSliceVolume_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    volume_real_diagramCoordPolytope n hx hy]

/-- For $x, y > 0$ and $n > \sqrt{x y}$, the slice volumes strictly decrease:
$\mathrm{vol}(\mathrm{D}_{n+1}(x, y)) < \mathrm{vol}(\mathrm{D}_n(x, y))$. -/
theorem diagramSliceVolume_succ_lt {n : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hn : Real.sqrt (x * y) < n) :
    diagramSliceVolume (n + 1) x y < diagramSliceVolume n x y := by
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (Real.sqrt_nonneg _) hn
  have hn_nat : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsq : x * y < ((m + 1 : ℕ) : ℝ) ^ 2 := by
    calc x * y = (Real.sqrt (x * y)) ^ 2 := (Real.sq_sqrt (mul_nonneg hx.le hy.le)).symm
      _ < ((m + 1 : ℕ) : ℝ) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hn_pos]
          exact hn)
  have hbase : 0 < diagramSliceVolume (m + 1) x y := by
    rw [diagramSliceVolume_succ]
    positivity
  have hratio :
      diagramSliceVolume (m + 2) x y =
        (x * y / ((m + 1 : ℕ) : ℝ) ^ 2) * diagramSliceVolume (m + 1) x y := by
    rw [diagramSliceVolume_succ, diagramSliceVolume_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hm1 : ((m + 1 : ℝ)) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hm1, hmf]
  rw [hratio]
  have hlt1 : x * y / ((m + 1 : ℕ) : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  nlinarith

/-- Total volume $\mathrm{vol}(\mathrm{D}(x, y)) = \sum_{n=1}^{\infty}
\mathrm{vol}(\mathrm{D}_n(x, y))$ of the space of continuous diagrams of width $x$ and
height $y$. -/
noncomputable def diagramTotalVolume (x y : ℝ) : ℝ :=
  ∑' n : ℕ, diagramSliceVolume (n + 1) x y

theorem diagramTotalVolume_def (x y : ℝ) :
    diagramTotalVolume x y = ∑' n : ℕ, diagramSliceVolume (n + 1) x y := by rfl

/-- Summability of the shifted factorial series $\sum_{n=0}^{\infty}
\frac{x^n y^{n+k}}{n!(n+k)!}$ for all $k \in \mathbb{N}$ and $x, y \in \mathbb{R}$. -/
theorem summable_diagram_term (k : ℕ) (x y : ℝ) :
    Summable fun n : ℕ ↦ x ^ n * y ^ (n + k) / ((n.factorial : ℝ) * (n + k).factorial) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial |x|).mul_right (Real.exp |y|)) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_natCast, Real.norm_natCast]
  have h1 : |y| ^ (n + k) / ((n + k).factorial : ℝ) ≤ Real.exp |y| :=
    Real.pow_div_factorial_le_exp |y| (abs_nonneg y) (n + k)
  have h2 :
      |x| ^ n * |y| ^ (n + k) / ((n.factorial : ℝ) * (n + k).factorial) =
        (|x| ^ n / (n.factorial : ℝ)) * (|y| ^ (n + k) / ((n + k).factorial : ℝ)) := by
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Summability of the defining series for $\mathrm{vol}(\mathrm{D}(x, y))$. -/
theorem hasSum_diagramTotalVolume (x y : ℝ) :
    HasSum (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)))
      (diagramTotalVolume x y) := by
  have hs : Summable fun n : ℕ ↦
      (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by
    simpa only [div_mul_div_comm, add_zero] using summable_diagram_term 0 x y
  simpa only [diagramTotalVolume, diagramSliceVolume_succ] using hs.hasSum

/-- For $x, y \ge 0$, the total diagram volume equals the sum of the Euclidean volumes of the
coordinate polytopes $\mathrm{P}_{n+1}(x, y)$ over $n \in \mathbb{N}$. -/
theorem diagramTotalVolume_eq_tsum_volume_real {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diagramTotalVolume x y =
      ∑' n : ℕ, MeasureTheory.volume.real (diagramCoordPolytope (n + 1) x y) := by
  rw [diagramTotalVolume_def]
  refine tsum_congr fun n ↦ ?_
  exact diagramSliceVolume_eq_volume_real (Nat.succ_pos n) hx hy

/-! ### Power Series, Symmetries, PDEs, and $I_0$ Identity -/

/-- Power-series expansion $\mathrm{vol}(\mathrm{D}(x, y)) = \sum_{n=0}^{\infty}
\frac{x^n y^n}{n!\, n!}$. -/
theorem diagramTotalVolume_eq_tsum (x y : ℝ) :
    diagramTotalVolume x y =
      ∑' n : ℕ, x ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial) := by
  simpa only [div_mul_div_comm] using (hasSum_diagramTotalVolume x y).tsum_eq.symm

/-- Symmetry $\mathrm{vol}(\mathrm{D}(x, y)) = \mathrm{vol}(\mathrm{D}(y, x))$. -/
theorem diagramTotalVolume_symm (x y : ℝ) :
    diagramTotalVolume x y = diagramTotalVolume y x := by
  rw [diagramTotalVolume_eq_tsum, diagramTotalVolume_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Hyperbolic scaling invariance $\mathrm{vol}(\mathrm{D}(a x, a^{-1} y)) =
\mathrm{vol}(\mathrm{D}(x, y))$ for $a \ne 0$. -/
theorem diagramTotalVolume_scale {a : ℝ} (ha : a ≠ 0) (x y : ℝ) :
    diagramTotalVolume (a * x) (a⁻¹ * y) = diagramTotalVolume x y := by
  rw [diagramTotalVolume_eq_tsum, diagramTotalVolume_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have ha_pow : a ^ n * (a⁻¹) ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
  calc (a * x) ^ n * (a⁻¹ * y) ^ n / ((n.factorial : ℝ) * n.factorial)
      = (a ^ n * (a⁻¹) ^ n) * (x ^ n * y ^ n) / ((n.factorial : ℝ) * n.factorial) := by ring
    _ = x ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial) := by rw [ha_pow, one_mul]

/-- Auxiliary shifted factorial series $\sum_{n=0}^{\infty} \frac{x^n y^{n+k}}{n!(n+k)!}$. -/
noncomputable def diagramSeriesX (k : ℕ) (x y : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n * y ^ (n + k) / ((n.factorial : ℝ) * (n + k).factorial)

theorem diagramSeriesX_def (k : ℕ) (x y : ℝ) :
    diagramSeriesX k x y =
      ∑' n : ℕ, x ^ n * y ^ (n + k) / ((n.factorial : ℝ) * (n + k).factorial) := by rfl

/-- At order $k = 0$, `diagramSeriesX 0 x y` agrees with $\mathrm{vol}(\mathrm{D}(x, y))$. -/
theorem diagramSeriesX_zero (x y : ℝ) : diagramSeriesX 0 x y = diagramTotalVolume x y := by
  rw [diagramSeriesX_def, diagramTotalVolume_eq_tsum]
  simp

/-- Derivative of `diagramSeriesX k · y` with respect to $x$ is `diagramSeriesX (k + 1) x y`. -/
theorem hasDerivAt_diagramSeriesX (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun s ↦ diagramSeriesX k s y) (diagramSeriesX (k + 1) x y) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun n s ↦ s ^ n * y ^ (n + k) / ((n.factorial : ℝ) * (n + k).factorial)
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    if n = 0 then 0
    else s ^ (n - 1) * y ^ (n + k) / (((n - 1).factorial : ℝ) * (n + k).factorial)
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else R ^ (n - 1) * |y| ^ (n + k) / (((n - 1).factorial : ℝ) * (n + k).factorial)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u, show ∀ m : ℕ, m + 1 + k = m + (k + 1) by intro m; omega] using
      summable_diagram_term (k + 1) R |y|
  have hg : ∀ n s, s ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    rcases n with _ | m
    · simpa [g, g'] using hasDerivAt_const s (y ^ k / (k.factorial : ℝ))
    · have hd : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ m) s := by
        simpa using hasDerivAt_pow (m + 1) s
      convert hd.mul_const
        (y ^ (m + 1 + k) / (((m + 1).factorial : ℝ) * (m + 1 + k).factorial)) using 1
      · ext t; dsimp [g]; ring
      · dsimp [g']
        rw [Nat.factorial_succ]
        push_cast
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        have hmkf : ((m + 1 + k).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hm1, hmf, hmkf]
  have hg' : ∀ n s, s ∈ Metric.ball (0 : ℝ) R → ‖g' n s‖ ≤ u n := by
    intro n s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rcases n with _ | m
    · simp [g', u]
    · simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_div, norm_mul,
        norm_pow, Real.norm_natCast]
      have hs_le : |s| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg s) hs.le m
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs_le (pow_nonneg (abs_nonneg y) _)) (by positivity)
  have hsum_g' : HasSum (fun n ↦ g' n x) (diagramSeriesX (k + 1) x y) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, g', ↓reduceIte, Nat.succ_ne_zero, sub_zero,
      Nat.add_sub_cancel]
    have heq :
        (fun n : ℕ ↦ x ^ n * y ^ (n + 1 + k) / ((n.factorial : ℝ) * (n + 1 + k).factorial)) =
          fun n : ℕ ↦
            x ^ n * y ^ (n + (k + 1)) / ((n.factorial : ℝ) * (n + (k + 1)).factorial) := by
      ext n
      rw [show n + 1 + k = n + (k + 1) by omega]
    rw [heq, diagramSeriesX_def]
    exact (summable_diagram_term (k + 1) x y).hasSum
  have hg0 : Summable fun n ↦ g n 0 := summable_diagram_term k 0 y
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hR) hg0
    (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero]; linarith))
  exact hd.congr_deriv hsum_g'.tsum_eq

/-- Continuity of $\mathrm{vol}(\mathrm{D}(s, y))$ in the width variable $s$. -/
theorem continuous_diagramTotalVolume_left (y : ℝ) :
    Continuous fun s ↦ diagramTotalVolume s y := by
  rw [continuous_iff_continuousAt]
  intro s
  have hfun : (fun r ↦ diagramTotalVolume r y) = fun r ↦ diagramSeriesX 0 r y :=
    funext fun r ↦ (diagramSeriesX_zero r y).symm
  rw [hfun]
  exact (hasDerivAt_diagramSeriesX 0 s y).continuousAt

/-- Continuity of $\mathrm{vol}(\mathrm{D}(x, t))$ in the height variable $t$. -/
theorem continuous_diagramTotalVolume_right (x : ℝ) :
    Continuous fun t ↦ diagramTotalVolume x t := by
  have hfun : (fun t ↦ diagramTotalVolume x t) = fun t ↦ diagramTotalVolume t x :=
    funext fun t ↦ diagramTotalVolume_symm x t
  rw [hfun]
  exact continuous_diagramTotalVolume_left x

private lemma iteratedDeriv_x_diagramSeriesX (k m : ℕ) (x y : ℝ) :
    iteratedDeriv k (fun s ↦ diagramSeriesX m s y) x = diagramSeriesX (m + k) x y := by
  induction k generalizing m x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun s ↦ diagramSeriesX m s y) = fun s ↦ diagramSeriesX (m + 1) s y :=
      funext fun s ↦ (hasDerivAt_diagramSeriesX m s y).deriv
    rw [hfun, ih (m + 1) x, show m + 1 + k = m + (k + 1) by omega]

/-- Higher $x$-derivative formula
$\frac{\partial^k}{\partial x^k}\mathrm{vol}(\mathrm{D}(x, y)) =
\sum_{n=0}^{\infty} \frac{x^n y^{n+k}}{n!(n+k)!}$. -/
theorem iteratedDeriv_x_diagramTotalVolume_eq_tsum (k : ℕ) (x y : ℝ) :
    iteratedDeriv k (fun s ↦ diagramTotalVolume s y) x =
      ∑' n : ℕ, x ^ n * y ^ (n + k) / ((n.factorial : ℝ) * (n + k).factorial) := by
  have hfun : (fun s ↦ diagramTotalVolume s y) = fun s ↦ diagramSeriesX 0 s y :=
    funext fun s ↦ (diagramSeriesX_zero s y).symm
  rw [hfun, iteratedDeriv_x_diagramSeriesX k 0 x y, zero_add, diagramSeriesX_def]

/-- Higher $y$-derivative formula
$\frac{\partial^k}{\partial y^k}\mathrm{vol}(\mathrm{D}(x, y)) =
\sum_{n=0}^{\infty} \frac{x^{n+k} y^n}{(n+k)!\, n!}$. -/
theorem iteratedDeriv_y_diagramTotalVolume_eq_tsum (k : ℕ) (x y : ℝ) :
    iteratedDeriv k (fun t ↦ diagramTotalVolume x t) y =
      ∑' n : ℕ, x ^ (n + k) * y ^ n / (((n + k).factorial : ℝ) * n.factorial) := by
  have hfun : (fun t ↦ diagramTotalVolume x t) = fun t ↦ diagramTotalVolume t x :=
    funext fun t ↦ diagramTotalVolume_symm x t
  rw [hfun, iteratedDeriv_x_diagramTotalVolume_eq_tsum k y x]
  refine tsum_congr fun n ↦ ?_
  ring

/-- First-order linear PDE
$(x \frac{\partial}{\partial x} - y \frac{\partial}{\partial y})
\mathrm{vol}(\mathrm{D}(x, y)) = 0$. -/
theorem diagramTotalVolume_first_order_pde (x y : ℝ) :
    x * deriv (fun s ↦ diagramTotalVolume s y) x -
      y * deriv (fun t ↦ diagramTotalVolume x t) y = 0 := by
  rw [← iteratedDeriv_one, ← iteratedDeriv_one,
    iteratedDeriv_x_diagramTotalVolume_eq_tsum 1 x y,
    iteratedDeriv_y_diagramTotalVolume_eq_tsum 1 x y, ← tsum_mul_left, ← tsum_mul_left]
  have heq :
      (∑' n : ℕ, x * (x ^ n * y ^ (n + 1) / ((n.factorial : ℝ) * (n + 1).factorial))) =
        ∑' n : ℕ, y * (x ^ (n + 1) * y ^ n / (((n + 1).factorial : ℝ) * n.factorial)) := by
    refine tsum_congr fun n ↦ ?_
    ring
  rw [heq, sub_self]

/-- Hyperbolic second-order PDE
$(\frac{\partial}{\partial x}\frac{\partial}{\partial y} - 1)\mathrm{vol}(\mathrm{D}(x, y)) = 0$. -/
theorem diagramTotalVolume_wave_pde (x y : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ diagramTotalVolume s t) y) x = diagramTotalVolume x y := by
  have hinner : (fun s ↦ deriv (fun t ↦ diagramTotalVolume s t) y) =
      fun s ↦ ∑' n : ℕ, s ^ (n + 1) * y ^ n / (((n + 1).factorial : ℝ) * n.factorial) := by
    ext s
    rw [← iteratedDeriv_one, iteratedDeriv_y_diagramTotalVolume_eq_tsum 1 s y]
  rw [hinner]
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun n s ↦
    s ^ (n + 1) * y ^ n / (((n + 1).factorial : ℝ) * n.factorial)
  let g' : ℕ → ℝ → ℝ := fun n s ↦ s ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial)
  let u : ℕ → ℝ := fun n ↦ R ^ n * |y| ^ n / ((n.factorial : ℝ) * n.factorial)
  have hu : Summable u := by simpa only [u, add_zero] using summable_diagram_term 0 R |y|
  have hg : ∀ n s, s ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * s ^ n) s := by
      simpa using hasDerivAt_pow (n + 1) s
    convert hd.mul_const (y ^ n / (((n + 1).factorial : ℝ) * n.factorial)) using 1
    · ext t; dsimp [g]; ring
    · dsimp [g']
      rw [Nat.factorial_succ]
      push_cast
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hn1, hnf]
  have hg' : ∀ n s, s ∈ Metric.ball (0 : ℝ) R → ‖g' n s‖ ≤ u n := by
    intro n s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    simp only [g', u, norm_div, norm_mul, norm_pow, Real.norm_natCast]
    have hs_le : |s| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg s) hs.le n
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs_le (pow_nonneg (abs_nonneg y) _)) (by positivity)
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hR)
    (by
      have hs1 : Summable fun n : ℕ ↦
          0 ^ (n + 1) * y ^ n / (((n + 1).factorial : ℝ) * n.factorial) := by
        simp
      exact hs1)
    (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero]; linarith))
  rw [hd.deriv, diagramTotalVolume_eq_tsum]

/-- Representation of $I_0(z)$ as $\mathrm{vol}(\mathrm{D}(z / 2, z / 2))$ for all
$z \in \mathbb{R}$. -/
theorem besselI_zero_eq_diagramTotalVolume (z : ℝ) :
    Real.besselI 0 z = diagramTotalVolume (z / 2) (z / 2) := by
  have hb := Real.hasSum_besselI_natCast 0 z
  have hv := hasSum_diagramTotalVolume (z / 2) (z / 2)
  rw [← Nat.cast_zero (R := ℝ)]
  refine hb.unique (hv.congr_fun fun j ↦ ?_)
  simp only [add_zero, div_mul_div_comm, ← pow_add]
  congr 1
  ring

/-- Modified Bessel formula $\mathrm{vol}(\mathrm{D}(x, y)) = I_0(2\sqrt{x y})$ for
$x \ge 0$ and $y \ge 0$. -/
theorem diagramTotalVolume_eq_besselI_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diagramTotalVolume x y = Real.besselI 0 (2 * Real.sqrt (x * y)) := by
  rw [besselI_zero_eq_diagramTotalVolume, diagramTotalVolume_eq_tsum, diagramTotalVolume_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hhalf : 2 * Real.sqrt (x * y) / 2 = Real.sqrt (x * y) := by ring
  rw [hhalf, ← mul_pow, ← mul_pow, Real.mul_self_sqrt (mul_nonneg hx hy)]

/-! ### Iterated Simplex Integrals and Higher Derivatives -/

/-- $k$-fold iterated integral over the $k$-simplex $\Delta^k_x$, given by $f(x)$ for $k = 0$ and
$\int_0^x \frac{(x - s)^{k-1}}{(k-1)!} f(s)\, ds$ for $k \ge 1$. -/
noncomputable def iteratedSimplexIntegralX (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  match k with
  | 0 => f x
  | m + 1 => ∫ s in (0 : ℝ)..x, ((x - s) ^ m / (m.factorial : ℝ)) * f s

@[simp]
theorem iteratedSimplexIntegralX_zero (f : ℝ → ℝ) (x : ℝ) :
    iteratedSimplexIntegralX 0 f x = f x := by rfl

@[simp]
theorem iteratedSimplexIntegralX_succ (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedSimplexIntegralX (m + 1) f x =
      ∫ s in (0 : ℝ)..x, ((x - s) ^ m / (m.factorial : ℝ)) * f s := by rfl

/-- $k$-fold iterated integral over the $k$-simplex $\Delta^k_y$. -/
noncomputable def iteratedSimplexIntegralY (k : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  iteratedSimplexIntegralX k f y

theorem iteratedSimplexIntegralY_def (k : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    iteratedSimplexIntegralY k f y = iteratedSimplexIntegralX k f y := by rfl

/-- Equivalence between `iteratedSimplexIntegralX k f x` and the ordered-simplex integral
$\int_{\Delta^k_x} f(u_0)\, du$ for $k \ge 1$, $x \ge 0$, and continuous $f$. -/
theorem iteratedSimplexIntegralX_eq_integral_orderedSimplex {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : 0 ≤ x) :
    iteratedSimplexIntegralX k f x = ∫ u in orderedSimplex k x, f (u ⟨0, hk⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedSimplexIntegralX_succ]
  exact (integral_orderedSimplex_firstCoord_eq_intervalIntegral m hx hf).symm

/-- Equivalence between `iteratedSimplexIntegralY k f y` and the ordered-simplex integral
$\int_{\Delta^k_y} f(u_0)\, du$ for $k \ge 1$, $y \ge 0$, and continuous $f$. -/
theorem iteratedSimplexIntegralY_eq_integral_orderedSimplex {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → ℝ} (hf : Continuous f) {y : ℝ} (hy : 0 ≤ y) :
    iteratedSimplexIntegralY k f y = ∫ u in orderedSimplex k y, f (u ⟨0, hk⟩) := by
  rw [iteratedSimplexIntegralY_def]
  exact iteratedSimplexIntegralX_eq_integral_orderedSimplex hk hf hy

private lemma intervalIntegral_sub_pow_mul_pow (m n : ℕ) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, ((x - s) ^ m / (m.factorial : ℝ)) * s ^ n =
      (n.factorial : ℝ) * x ^ (n + m + 1) / ((n + m + 1).factorial : ℝ) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, integral_pow,
      ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero,
      add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hnf]
  | succ m ih =>
    let u : ℝ → ℝ := fun s ↦ (x - s) ^ (m + 1) / ((m + 1).factorial : ℝ)
    let u' : ℝ → ℝ := fun s ↦ -((x - s) ^ m / (m.factorial : ℝ))
    let v : ℝ → ℝ := fun s ↦ s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun s ↦ s ^ n
    have hu : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt u (u' s) s := by
      intro s _
      have hd1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) s := (hasDerivAt_id' s).const_sub x
      have hd2 : HasDerivAt (fun t : ℝ ↦ (x - t) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (x - s) ^ m * (-1)) s :=
        (hasDerivAt_pow (m + 1) (x - s)).comp s hd1
      convert hd2.div_const (((m + 1).factorial : ℝ)) using 1
      dsimp [u']
      rw [Nat.factorial_succ]
      push_cast
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hmf]
    have hv : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt v (v' s) s := by
      intro s _
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * s ^ n) s := by
        simpa using hasDerivAt_pow (n + 1) s
      convert hd.div_const (((n + 1 : ℕ) : ℝ)) using 1
      dsimp [v']
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous u').intervalIntegrable 0 x)
      ((by fun_prop : Continuous v').intervalIntegrable 0 x)
    have hux : u x = 0 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v]
    rw [hux, hv0, zero_mul, mul_zero, sub_zero] at hparts
    have hcongr : ∫ s in (0 : ℝ)..x, u' s * v s =
        -(1 / ((n + 1 : ℕ) : ℝ)) *
          ∫ s in (0 : ℝ)..x, ((x - s) ^ m / (m.factorial : ℝ)) * s ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [u', v]
      ring
    rw [hparts, hcongr, ih (n + 1)]
    have hrew : n + 1 + m + 1 = n + (m + 1) + 1 := by omega
    rw [hrew, Nat.factorial_succ n]
    push_cast
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    have htotf : ((n + (m + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hnf, htotf]
    ring

private lemma abs_le_abs_of_mem_uIcc {s x : ℝ} (hs : s ∈ uIcc 0 x) : |s| ≤ |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [uIcc_of_le hx] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg hx]; exact hs.2
  · rw [uIcc_of_ge hx.le] at hs; rw [abs_of_nonpos hs.2, abs_of_neg hx]; linarith [hs.1]

private lemma intervalIntegral_sub_pow_mul_diagramTotalVolume (m : ℕ) (x y : ℝ) :
    ∫ s in (0 : ℝ)..x, ((x - s) ^ m / (m.factorial : ℝ)) * diagramTotalVolume s y =
      ∑' n : ℕ, x ^ (n + (m + 1)) * y ^ n / (((n + (m + 1)).factorial : ℝ) * n.factorial) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    ((x - s) ^ m / (m.factorial : ℝ)) * (s ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial))
  let bound : ℕ → ℝ → ℝ := fun n _ ↦
    (|x| ^ m / (m.factorial : ℝ)) * (|x| ^ n * |y| ^ n / ((n.factorial : ℝ) * n.factorial))
  have hF_meas (n : ℕ) :
      AEStronglyMeasurable (F n) (volume.restrict (uIoc 0 x)) :=
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hF_le (n : ℕ) :
      ∀ᵐ s ∂volume.restrict (uIoc 0 x), ‖F n s‖ ≤ bound n s := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hs_icc : s ∈ uIcc 0 x := uIoc_subset_uIcc hs
    have hs_abs : |s| ≤ |x| := abs_le_abs_of_mem_uIcc hs_icc
    have hxs_abs : |x - s| ≤ |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [uIcc_of_le hx] at hs_icc
        rw [abs_of_nonneg (sub_nonneg.mpr hs_icc.2), abs_of_nonneg hx]; linarith [hs_icc.1]
      · rw [uIcc_of_ge hx.le] at hs_icc
        rw [abs_of_nonpos (sub_nonpos.mpr hs_icc.1), abs_of_neg hx]; linarith [hs_icc.2]
    simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hp1 : |x - s| ^ m ≤ |x| ^ m := pow_le_pow_left₀ (abs_nonneg _) hxs_abs m
    have hp2 : |s| ^ n ≤ |x| ^ n := pow_le_pow_left₀ (abs_nonneg _) hs_abs n
    exact mul_le_mul (div_le_div_of_nonneg_right hp1 (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp2 (pow_nonneg (abs_nonneg _) _))
        (by positivity))
      (by positivity) (by positivity)
  have hsum_bound : ∀ s, Summable (fun n ↦ bound n s) := fun _ ↦
    Summable.mul_left _ (by simpa only [add_zero] using summable_diagram_term 0 |x| |y|)
  have hint_bound : Integrable (fun s ↦ ∑' n, bound n s) (volume.restrict (uIoc 0 x)) :=
    integrableOn_const (C := ∑' n, bound n 0) (hs := by rw [uIoc]; exact measure_Ioc_lt_top.ne)
  have hlim : ∀ᵐ s ∂volume.restrict (uIoc 0 x),
      HasSum (fun n ↦ F n s)
        (((x - s) ^ m / (m.factorial : ℝ)) * diagramTotalVolume s y) :=
    Eventually.of_forall fun s ↦ by
      have hs : HasSum (fun n : ℕ ↦ s ^ n * y ^ n / ((n.factorial : ℝ) * n.factorial))
          (diagramTotalVolume s y) :=
        (hasSum_diagramTotalVolume s y).congr_fun fun n ↦
          (div_mul_div_comm (s ^ n) (n.factorial : ℝ) (y ^ n) (n.factorial : ℝ)).symm
      exact hs.mul_left _
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall hsum_bound) hint_bound hlim
  have hdom_interval :
      HasSum (fun n ↦ ∫ s in (0 : ℝ)..x, F n s)
        (∫ s in (0 : ℝ)..x, ((x - s) ^ m / (m.factorial : ℝ)) * diagramTotalVolume s y) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [uIoc_of_le hx] at hdom
      simpa only [intervalIntegral.integral_of_le hx] using hdom
    · rw [uIoc_of_ge hx.le] at hdom
      simpa only [intervalIntegral.integral_of_ge hx.le] using hdom.neg
  refine (hdom_interval.congr_fun fun n ↦ ?_).tsum_eq.symm
  have hrew : F n = fun s : ℝ ↦
      (y ^ n / ((n.factorial : ℝ) * n.factorial)) *
        (((x - s) ^ m / (m.factorial : ℝ)) * s ^ n) := by
    ext s; dsimp [F]; ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral_sub_pow_mul_pow m n x]
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have htotf : ((n + m + 1).factorial : ℝ) ≠ 0 := by positivity
  have hadd : n + (m + 1) = n + m + 1 := by omega
  rw [hadd]
  field_simp [hnf, htotf]

/-- Iterated $x$-simplex integral of $\mathrm{vol}(\mathrm{D}(x, y))$ equals its $k$-th
$y$-derivative and the shifted power series $\sum_{n=0}^{\infty} \frac{x^{n+k} y^n}{(n+k)!\, n!}$.
-/
theorem iteratedSimplexIntegralX_diagramTotalVolume (k : ℕ) (x y : ℝ) :
    iteratedSimplexIntegralX k (fun s ↦ diagramTotalVolume s y) x =
      iteratedDeriv k (fun t ↦ diagramTotalVolume x t) y ∧
      iteratedDeriv k (fun t ↦ diagramTotalVolume x t) y =
        ∑' n : ℕ, x ^ (n + k) * y ^ n / (((n + k).factorial : ℝ) * n.factorial) := by
  rw [iteratedDeriv_y_diagramTotalVolume_eq_tsum k x y]
  refine ⟨?_, rfl⟩
  rcases k with _ | m
  · simp [diagramTotalVolume_eq_tsum]
  · simp only [iteratedSimplexIntegralX_succ]
    exact intervalIntegral_sub_pow_mul_diagramTotalVolume m x y

/-- Iterated $y$-simplex integral of $\mathrm{vol}(\mathrm{D}(x, y))$ equals its $k$-th
$x$-derivative and the shifted power series $\sum_{n=0}^{\infty} \frac{x^n y^{n+k}}{n!(n+k)!}$.
-/
theorem iteratedSimplexIntegralY_diagramTotalVolume (k : ℕ) (x y : ℝ) :
    iteratedSimplexIntegralY k (fun t ↦ diagramTotalVolume x t) y =
      iteratedDeriv k (fun s ↦ diagramTotalVolume s y) x ∧
      iteratedDeriv k (fun s ↦ diagramTotalVolume s y) x =
        ∑' n : ℕ, x ^ n * y ^ (n + k) / ((n.factorial : ℝ) * (n + k).factorial) := by
  rw [iteratedDeriv_x_diagramTotalVolume_eq_tsum k x y]
  refine ⟨?_, rfl⟩
  have hsym : (fun t ↦ diagramTotalVolume x t) = fun t ↦ diagramTotalVolume t x :=
    funext fun t ↦ diagramTotalVolume_symm x t
  rw [iteratedSimplexIntegralY_def, hsym, (iteratedSimplexIntegralX_diagramTotalVolume k y x).1,
    iteratedDeriv_y_diagramTotalVolume_eq_tsum k y x]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Ordered-simplex integral $\int_{\Delta^k_x} \mathrm{vol}(\mathrm{D}(u_0, y))\, du$ equals
$\frac{\partial^k}{\partial y^k}\mathrm{vol}(\mathrm{D}(x, y))$ for $k \ge 1$ and $x \ge 0$. -/
theorem integral_orderedSimplex_diagramTotalVolume_left {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 0 ≤ x) (y : ℝ) :
    (∫ u in orderedSimplex k x, diagramTotalVolume (u ⟨0, hk⟩) y) =
      iteratedDeriv k (fun t ↦ diagramTotalVolume x t) y := by
  rw [← iteratedSimplexIntegralX_eq_integral_orderedSimplex hk
    (continuous_diagramTotalVolume_left y) hx]
  exact (iteratedSimplexIntegralX_diagramTotalVolume k x y).1

/-- Ordered-simplex integral $\int_{\Delta^k_y} \mathrm{vol}(\mathrm{D}(x, u_0))\, du$ equals
$\frac{\partial^k}{\partial x^k}\mathrm{vol}(\mathrm{D}(x, y))$ for $k \ge 1$ and $y \ge 0$. -/
theorem integral_orderedSimplex_diagramTotalVolume_right {k : ℕ} (hk : 1 ≤ k) (x : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ u in orderedSimplex k y, diagramTotalVolume x (u ⟨0, hk⟩)) =
      iteratedDeriv k (fun s ↦ diagramTotalVolume s y) x := by
  rw [← iteratedSimplexIntegralY_eq_integral_orderedSimplex hk
    (continuous_diagramTotalVolume_right x) hy]
  exact (iteratedSimplexIntegralY_diagramTotalVolume k x y).1

/-- Higher $x$-derivative in Bessel form: for $x > 0$ and $y > 0$,
$\frac{\partial^k}{\partial x^k}\mathrm{vol}(\mathrm{D}(x, y)) =
(y / x)^{k / 2} I_k(2\sqrt{x y})$. -/
theorem iteratedDeriv_x_diagramTotalVolume_eq_besselI (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    iteratedDeriv k (fun s ↦ diagramTotalVolume s y) x =
      (y / x) ^ ((k : ℝ) / 2) * Real.besselI k (2 * Real.sqrt (x * y)) := by
  rw [iteratedDeriv_x_diagramTotalVolume_eq_tsum k x y]
  have hb := (Real.hasSum_besselI_natCast k (2 * Real.sqrt (x * y))).mul_left
    ((y / x) ^ ((k : ℝ) / 2))
  refine (hb.congr_fun fun n ↦ ?_).tsum_eq
  have hhalf : 2 * Real.sqrt (x * y) / 2 = Real.sqrt (x * y) := by ring
  rw [hhalf, Real.sqrt_mul hx.le, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)), ← Real.rpow_natCast (y ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, Real.div_rpow hy.le hx.le]
  have hx_pow : x ^ (-((k : ℝ) / 2)) * x ^ ((1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ)) = x ^ n := by
    rw [← Real.rpow_add hx,
      show -((k : ℝ) / 2) + (1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ) = (n : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hy_pow : y ^ ((k : ℝ) / 2) * y ^ ((1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ)) = y ^ (n + k) := by
    rw [← Real.rpow_add hy,
      show (k : ℝ) / 2 + (1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ) = ((n + k : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_natCast]
  have hrew : y ^ ((k : ℝ) / 2) / x ^ ((k : ℝ) / 2) *
        (x ^ ((1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ)) *
          y ^ ((1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ)) /
            ((n.factorial : ℝ) * (n + k).factorial)) =
      (x ^ (-((k : ℝ) / 2)) * x ^ ((1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ))) *
        (y ^ ((k : ℝ) / 2) * y ^ ((1 / 2 : ℝ) * ((2 * n + k : ℕ) : ℝ))) /
          ((n.factorial : ℝ) * (n + k).factorial) := by
    rw [div_eq_mul_inv, Real.rpow_neg hx.le]
    ring
  rw [hrew, hx_pow, hy_pow]

/-- Higher $y$-derivative in Bessel form: for $x > 0$ and $y > 0$,
$\frac{\partial^k}{\partial y^k}\mathrm{vol}(\mathrm{D}(x, y)) =
(x / y)^{k / 2} I_k(2\sqrt{x y})$. -/
theorem iteratedDeriv_y_diagramTotalVolume_eq_besselI (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    iteratedDeriv k (fun t ↦ diagramTotalVolume x t) y =
      (x / y) ^ ((k : ℝ) / 2) * Real.besselI k (2 * Real.sqrt (x * y)) := by
  have hfun : (fun t ↦ diagramTotalVolume x t) = fun t ↦ diagramTotalVolume t x :=
    funext fun t ↦ diagramTotalVolume_symm x t
  rw [hfun, iteratedDeriv_x_diagramTotalVolume_eq_besselI k hy hx, mul_comm y x]

/-- Diagonal $x$-derivative identity $I_k(z) =
\frac{\partial^k \rho}{\partial x^k}(z/2, z/2)$ for every $z \in \mathbb{R}$. -/
theorem besselI_natCast_eq_iteratedDeriv_x (k : ℕ) (z : ℝ) :
    Real.besselI k z = iteratedDeriv k (fun s ↦ diagramTotalVolume s (z / 2)) (z / 2) := by
  rw [iteratedDeriv_x_diagramTotalVolume_eq_tsum k (z / 2) (z / 2)]
  refine (Real.hasSum_besselI_natCast k z).unique
    ((summable_diagram_term k (z / 2) (z / 2)).hasSum.congr_fun fun n ↦ ?_)
  rw [← pow_add, show n + (n + k) = 2 * n + k by omega]

/-- Diagonal $y$-derivative identity $I_k(z) =
\frac{\partial^k \rho}{\partial y^k}(z/2, z/2)$ for every $z \in \mathbb{R}$. -/
theorem besselI_natCast_eq_iteratedDeriv_y (k : ℕ) (z : ℝ) :
    Real.besselI k z = iteratedDeriv k (fun t ↦ diagramTotalVolume (z / 2) t) (z / 2) := by
  have hfun : (fun t ↦ diagramTotalVolume (z / 2) t) = fun t ↦ diagramTotalVolume t (z / 2) :=
    funext fun t ↦ diagramTotalVolume_symm (z / 2) t
  rw [hfun, ← besselI_natCast_eq_iteratedDeriv_x k z]

/-! ### Boundary-Relaxed Spaces $\mathrm{D}^1(x, y), \mathrm{D}^2(x, y), \mathrm{D}^3(x, y)$ -/

/-- Coordinate polytope $\Delta^n_x \times \Delta^{n-1}_y$ for $\mathrm{P}_n^1(x, y)$. -/
def diagramType1CoordPolytope (n : ℕ) (x y : ℝ) :
    Set ((Fin n → ℝ) × (Fin (n - 1) → ℝ)) :=
  {c | ((∀ i, 0 ≤ c.1 i) ∧ Monotone c.1 ∧ ∀ i, c.1 i ≤ x) ∧
    ((∀ i, 0 ≤ c.2 i) ∧ Monotone c.2 ∧ ∀ i, c.2 i ≤ y)}

theorem diagramType1CoordPolytope_def (n : ℕ) (x y : ℝ) :
    diagramType1CoordPolytope n x y =
      {c | ((∀ i, 0 ≤ c.1 i) ∧ Monotone c.1 ∧ ∀ i, c.1 i ≤ x) ∧
        ((∀ i, 0 ≤ c.2 i) ∧ Monotone c.2 ∧ ∀ i, c.2 i ≤ y)} := by rfl

@[simp]
theorem mem_diagramType1CoordPolytope {n : ℕ} {x y : ℝ}
    {c : (Fin n → ℝ) × (Fin (n - 1) → ℝ)} :
    c ∈ diagramType1CoordPolytope n x y ↔
      c.1 ∈ orderedSimplex n x ∧ c.2 ∈ orderedSimplex (n - 1) y := by
  simp [diagramType1CoordPolytope, mem_orderedSimplex]

theorem diagramType1CoordPolytope_eq_prod (n : ℕ) (x y : ℝ) :
    diagramType1CoordPolytope n x y = orderedSimplex n x ×ˢ orderedSimplex (n - 1) y := by
  ext c
  simp [Set.mem_prod]

/-- Euclidean volume of the coordinate polytope $\Delta^n_x \times \Delta^{n-1}_y$ for
$x, y \ge 0$. -/
theorem volume_real_diagramType1CoordPolytope (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    MeasureTheory.volume.real (diagramType1CoordPolytope n x y) =
      (x ^ n / (n.factorial : ℝ)) * (y ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
  rw [diagramType1CoordPolytope_eq_prod, Measure.volume_eq_prod, MeasureTheory.Measure.real,
    Measure.prod_prod, ENNReal.toReal_mul, ← MeasureTheory.Measure.real,
    ← MeasureTheory.Measure.real, volume_real_orderedSimplex n hx,
    volume_real_orderedSimplex (n - 1) hy]

/-- Coordinate polytope $\Delta^{n-1}_x \times \Delta^n_y$ for $\mathrm{P}_n^2(x, y)$. -/
def diagramType2CoordPolytope (n : ℕ) (x y : ℝ) :
    Set ((Fin (n - 1) → ℝ) × (Fin n → ℝ)) :=
  {c | ((∀ i, 0 ≤ c.1 i) ∧ Monotone c.1 ∧ ∀ i, c.1 i ≤ x) ∧
    ((∀ i, 0 ≤ c.2 i) ∧ Monotone c.2 ∧ ∀ i, c.2 i ≤ y)}

theorem diagramType2CoordPolytope_def (n : ℕ) (x y : ℝ) :
    diagramType2CoordPolytope n x y =
      {c | ((∀ i, 0 ≤ c.1 i) ∧ Monotone c.1 ∧ ∀ i, c.1 i ≤ x) ∧
        ((∀ i, 0 ≤ c.2 i) ∧ Monotone c.2 ∧ ∀ i, c.2 i ≤ y)} := by rfl

@[simp]
theorem mem_diagramType2CoordPolytope {n : ℕ} {x y : ℝ}
    {c : (Fin (n - 1) → ℝ) × (Fin n → ℝ)} :
    c ∈ diagramType2CoordPolytope n x y ↔
      c.1 ∈ orderedSimplex (n - 1) x ∧ c.2 ∈ orderedSimplex n y := by
  simp [diagramType2CoordPolytope, mem_orderedSimplex]

theorem diagramType2CoordPolytope_eq_prod (n : ℕ) (x y : ℝ) :
    diagramType2CoordPolytope n x y = orderedSimplex (n - 1) x ×ˢ orderedSimplex n y := by
  ext c
  simp [Set.mem_prod]

/-- Euclidean volume of the coordinate polytope $\Delta^{n-1}_x \times \Delta^n_y$ for
$x, y \ge 0$. -/
theorem volume_real_diagramType2CoordPolytope (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    MeasureTheory.volume.real (diagramType2CoordPolytope n x y) =
      (x ^ (n - 1) / ((n - 1).factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by
  rw [diagramType2CoordPolytope_eq_prod, Measure.volume_eq_prod, MeasureTheory.Measure.real,
    Measure.prod_prod, ENNReal.toReal_mul, ← MeasureTheory.Measure.real,
    ← MeasureTheory.Measure.real, volume_real_orderedSimplex (n - 1) hx,
    volume_real_orderedSimplex n hy]

/-- Coordinate polytope $\Delta^n_x \times \Delta^n_y$ for $\mathrm{P}_n^3(x, y)$. -/
def diagramType3CoordPolytope (n : ℕ) (x y : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {c | ((∀ i, 0 ≤ c.1 i) ∧ Monotone c.1 ∧ ∀ i, c.1 i ≤ x) ∧
    ((∀ i, 0 ≤ c.2 i) ∧ Monotone c.2 ∧ ∀ i, c.2 i ≤ y)}

theorem diagramType3CoordPolytope_def (n : ℕ) (x y : ℝ) :
    diagramType3CoordPolytope n x y =
      {c | ((∀ i, 0 ≤ c.1 i) ∧ Monotone c.1 ∧ ∀ i, c.1 i ≤ x) ∧
        ((∀ i, 0 ≤ c.2 i) ∧ Monotone c.2 ∧ ∀ i, c.2 i ≤ y)} := by rfl

@[simp]
theorem mem_diagramType3CoordPolytope {n : ℕ} {x y : ℝ}
    {c : (Fin n → ℝ) × (Fin n → ℝ)} :
    c ∈ diagramType3CoordPolytope n x y ↔
      c.1 ∈ orderedSimplex n x ∧ c.2 ∈ orderedSimplex n y := by
  simp [diagramType3CoordPolytope, mem_orderedSimplex]

theorem diagramType3CoordPolytope_eq_prod (n : ℕ) (x y : ℝ) :
    diagramType3CoordPolytope n x y = orderedSimplex n x ×ˢ orderedSimplex n y := by
  ext c
  simp [Set.mem_prod]

/-- Euclidean volume of the coordinate polytope $\Delta^n_x \times \Delta^n_y$ for
$x, y \ge 0$. -/
theorem volume_real_diagramType3CoordPolytope (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    MeasureTheory.volume.real (diagramType3CoordPolytope n x y) =
      (x ^ n / (n.factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by
  rw [diagramType3CoordPolytope_eq_prod, Measure.volume_eq_prod, MeasureTheory.Measure.real,
    Measure.prod_prod, ENNReal.toReal_mul, ← MeasureTheory.Measure.real,
    ← MeasureTheory.Measure.real, volume_real_orderedSimplex n hx,
    volume_real_orderedSimplex n hy]

/-- Volume $\mathrm{vol}(\mathrm{D}^1(x, y)) = \sum_{n=0}^{\infty} \frac{x^{n+1}}{(n+1)!}
\frac{y^n}{n!}$ of diagrams with width $\le x$ and height $y$. -/
noncomputable def diagramVolumeType1 (x y : ℝ) : ℝ :=
  ∑' n : ℕ, (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * (y ^ n / (n.factorial : ℝ))

theorem diagramVolumeType1_def (x y : ℝ) :
    diagramVolumeType1 x y =
      ∑' n : ℕ, (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * (y ^ n / (n.factorial : ℝ)) := by rfl

/-- Volume $\mathrm{vol}(\mathrm{D}^2(x, y)) = \sum_{n=0}^{\infty} \frac{x^n}{n!}
\frac{y^{n+1}}{(n+1)!}$ of diagrams with width $x$ and height $\le y$. -/
noncomputable def diagramVolumeType2 (x y : ℝ) : ℝ :=
  ∑' n : ℕ, (x ^ n / (n.factorial : ℝ)) * (y ^ (n + 1) / ((n + 1).factorial : ℝ))

theorem diagramVolumeType2_def (x y : ℝ) :
    diagramVolumeType2 x y =
      ∑' n : ℕ, (x ^ n / (n.factorial : ℝ)) * (y ^ (n + 1) / ((n + 1).factorial : ℝ)) := by rfl

/-- Volume $\mathrm{vol}(\mathrm{D}^3(x, y)) = \sum_{n=0}^{\infty} \frac{x^{n+1}}{(n+1)!}
\frac{y^{n+1}}{(n+1)!}$ of diagrams with width $\le x$ and height $\le y$. -/
noncomputable def diagramVolumeType3 (x y : ℝ) : ℝ :=
  ∑' n : ℕ, (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * (y ^ (n + 1) / ((n + 1).factorial : ℝ))

theorem diagramVolumeType3_def (x y : ℝ) :
    diagramVolumeType3 x y =
      ∑' n : ℕ,
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * (y ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  rfl

/-- For $x, y \ge 0$, $\mathrm{vol}(\mathrm{D}^1(x, y))$ equals the sum of Euclidean volumes
$\sum_{n=0}^{\infty} \mathrm{vol}(\mathrm{P}^1_{n+1}(x, y))$. -/
theorem diagramVolumeType1_eq_tsum_volume_real {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diagramVolumeType1 x y =
      ∑' n : ℕ, MeasureTheory.volume.real (diagramType1CoordPolytope (n + 1) x y) := by
  rw [diagramVolumeType1_def]
  refine tsum_congr fun n ↦ ?_
  simpa only [Nat.add_sub_cancel] using (volume_real_diagramType1CoordPolytope (n + 1) hx hy).symm

/-- For $x, y \ge 0$, $\mathrm{vol}(\mathrm{D}^2(x, y))$ equals the sum of Euclidean volumes
$\sum_{n=0}^{\infty} \mathrm{vol}(\mathrm{P}^2_{n+1}(x, y))$. -/
theorem diagramVolumeType2_eq_tsum_volume_real {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diagramVolumeType2 x y =
      ∑' n : ℕ, MeasureTheory.volume.real (diagramType2CoordPolytope (n + 1) x y) := by
  rw [diagramVolumeType2_def]
  refine tsum_congr fun n ↦ ?_
  simpa only [Nat.add_sub_cancel] using (volume_real_diagramType2CoordPolytope (n + 1) hx hy).symm

/-- For $x, y \ge 0$, $\mathrm{vol}(\mathrm{D}^3(x, y))$ equals the sum of Euclidean volumes
$\sum_{n=0}^{\infty} \mathrm{vol}(\mathrm{P}^3_{n+1}(x, y))$. -/
theorem diagramVolumeType3_eq_tsum_volume_real {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diagramVolumeType3 x y =
      ∑' n : ℕ, MeasureTheory.volume.real (diagramType3CoordPolytope (n + 1) x y) := by
  rw [diagramVolumeType3_def]
  refine tsum_congr fun n ↦ ?_
  exact (volume_real_diagramType3CoordPolytope (n + 1) hx hy).symm

/-- Integral form $\mathrm{vol}(\mathrm{D}^1(x, y)) =
\int_0^x \mathrm{vol}(\mathrm{D}(s, y))\, ds$. -/
theorem diagramVolumeType1_eq_integral (x y : ℝ) :
    diagramVolumeType1 x y = ∫ s in (0 : ℝ)..x, diagramTotalVolume s y := by
  have h1 := (iteratedSimplexIntegralX_diagramTotalVolume 1 x y).1
  have h2 := (iteratedSimplexIntegralX_diagramTotalVolume 1 x y).2
  have hint : iteratedSimplexIntegralX 1 (fun s ↦ diagramTotalVolume s y) x =
      ∫ s in (0 : ℝ)..x, diagramTotalVolume s y := by
    simp
  rw [← hint, h1, h2, diagramVolumeType1_def]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Modified Bessel form: for $x > 0$ and $y > 0$,
$\mathrm{vol}(\mathrm{D}^1(x, y)) = \sqrt{x / y}\, I_1(2\sqrt{x y})$. -/
theorem diagramVolumeType1_eq_sqrt_mul_besselI {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    diagramVolumeType1 x y = Real.sqrt (x / y) * Real.besselI 1 (2 * Real.sqrt (x * y)) := by
  rw [diagramVolumeType1_eq_integral,
    show (∫ s in (0 : ℝ)..x, diagramTotalVolume s y) =
      iteratedSimplexIntegralX 1 (fun s ↦ diagramTotalVolume s y) x by simp,
    (iteratedSimplexIntegralX_diagramTotalVolume 1 x y).1,
    iteratedDeriv_y_diagramTotalVolume_eq_besselI 1 hx hy, Real.sqrt_eq_rpow (x / y)]
  norm_num

/-- Integral form $\mathrm{vol}(\mathrm{D}^2(x, y)) =
\int_0^y \mathrm{vol}(\mathrm{D}(x, t))\, dt$. -/
theorem diagramVolumeType2_eq_integral (x y : ℝ) :
    diagramVolumeType2 x y = ∫ t in (0 : ℝ)..y, diagramTotalVolume x t := by
  have hsym : diagramVolumeType2 x y = diagramVolumeType1 y x := by
    rw [diagramVolumeType2_def, diagramVolumeType1_def]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [hsym, diagramVolumeType1_eq_integral]
  refine intervalIntegral.integral_congr fun t _ ↦ diagramTotalVolume_symm t x

/-- Modified Bessel form: for $x > 0$ and $y > 0$,
$\mathrm{vol}(\mathrm{D}^2(x, y)) = \sqrt{y / x}\, I_1(2\sqrt{x y})$. -/
theorem diagramVolumeType2_eq_sqrt_mul_besselI {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    diagramVolumeType2 x y = Real.sqrt (y / x) * Real.besselI 1 (2 * Real.sqrt (x * y)) := by
  have hsym : diagramVolumeType2 x y = diagramVolumeType1 y x := by
    rw [diagramVolumeType2_def, diagramVolumeType1_def]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [hsym, diagramVolumeType1_eq_sqrt_mul_besselI hy hx, mul_comm y x]

/-- Double-integral form $\mathrm{vol}(\mathrm{D}^3(x, y)) =
\int_0^x \int_0^y \mathrm{vol}(\mathrm{D}(s, t))\, dt\, ds$. -/
theorem diagramVolumeType3_eq_integral (x y : ℝ) :
    diagramVolumeType3 x y = ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, diagramTotalVolume s t := by
  have hinner : (fun s ↦ ∫ t in (0 : ℝ)..y, diagramTotalVolume s t) =
      fun s ↦ diagramVolumeType2 s y := funext fun s ↦ (diagramVolumeType2_eq_integral s y).symm
  rw [hinner]
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (s ^ n / (n.factorial : ℝ)) * (y ^ (n + 1) / ((n + 1).factorial : ℝ))
  let bound : ℕ → ℝ → ℝ := fun n _ ↦
    (|x| ^ n / (n.factorial : ℝ)) * (|y| ^ (n + 1) / ((n + 1).factorial : ℝ))
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (uIoc 0 x)) :=
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hF_le (n : ℕ) : ∀ᵐ s ∂volume.restrict (uIoc 0 x), ‖F n s‖ ≤ bound n s := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hs_abs : |s| ≤ |x| := abs_le_abs_of_mem_uIcc (uIoc_subset_uIcc hs)
    simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs_abs n) (by positivity))
      (by positivity)
  have hsum_bound : ∀ s, Summable (fun n ↦ bound n s) := fun _ ↦ by
    simpa only [bound, div_mul_div_comm] using summable_diagram_term 1 |x| |y|
  have hint_bound : Integrable (fun s ↦ ∑' n, bound n s) (volume.restrict (uIoc 0 x)) :=
    integrableOn_const (C := ∑' n, bound n 0) (hs := by rw [uIoc]; exact measure_Ioc_lt_top.ne)
  have hlim : ∀ᵐ s ∂volume.restrict (uIoc 0 x),
      HasSum (fun n ↦ F n s) (diagramVolumeType2 s y) :=
    Eventually.of_forall fun s ↦ by
      have hs : Summable fun n ↦ F n s := by
        simpa only [F, div_mul_div_comm] using summable_diagram_term 1 s y
      simpa only [diagramVolumeType2_def] using hs.hasSum
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall hsum_bound) hint_bound hlim
  have hdom_interval :
      HasSum (fun n ↦ ∫ s in (0 : ℝ)..x, F n s) (∫ s in (0 : ℝ)..x, diagramVolumeType2 s y) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [uIoc_of_le hx] at hdom; simpa only [intervalIntegral.integral_of_le hx] using hdom
    · rw [uIoc_of_ge hx.le] at hdom
      simpa only [intervalIntegral.integral_of_ge hx.le] using hdom.neg
  rw [diagramVolumeType3_def]
  refine (hdom_interval.congr_fun fun n ↦ ?_).tsum_eq
  have hrew : F n = fun s : ℝ ↦
      (y ^ (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) * s ^ n := by
    ext s; dsimp [F]; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]; push_cast
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn1, hnf]

/-- Closed form $\mathrm{vol}(\mathrm{D}^3(x, y)) = \mathrm{vol}(\mathrm{D}(x, y)) - 1$. -/
theorem diagramVolumeType3_eq_sub_one (x y : ℝ) :
    diagramVolumeType3 x y = diagramTotalVolume x y - 1 := by
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_diagramTotalVolume x y)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one] at hs
  rw [diagramVolumeType3_def, ← hs.tsum_eq]

end Papers.arxiv_2507_14460
