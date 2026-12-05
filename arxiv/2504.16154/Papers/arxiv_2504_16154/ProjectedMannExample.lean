module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of a
   perturbed one dimensional Mann's process", arXiv:2504.16154 (v2),
   https://arxiv.org/abs/2504.16154v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16154.DiscreteMann
public import Papers.arxiv_2504_16154.ContinuousMann
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.PeanoLinearGrowth
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Projected Perturbed Mann Process and Piecewise-Linear Benchmark Map

This module formalizes the explicit interval projection $\Pi : \mathbb{R} \to [0, 1]$, the
piecewise-linear three-fixed-point map $f : [0, 1] \to [0, 1]$ with fixed-point set
$\{\frac{1}{6}, \frac{1}{3}, \frac{3}{5}\}$, the discrete projected perturbed Mann iteration
$$x_{n+1} = \Pi\!\left((1 - \theta_n) x_n + \theta_n f(x_n) + A \frac{M_n}{1 + n^2}\right)$$
with error bound $|r_n| \le \frac{A}{1 + n^2}$, and the continuous projected differential system
$$x'(t) + x(t) = \Pi\!\left((1 - \theta(t)) x(t) + \theta(t) f(x(t)) + e(t)\right), \quad
x(0) = x_0$$
with $\theta(t) = (1 + t)^{-\alpha}$ and $e(t) = A \frac{\sin t}{1 + t^2}$ (Proposition 4.1,
convergence, and Lipschitz uniqueness for the Section 4 benchmark map).

## Main declarations

- `unitIntervalProj`, `continuous_unitIntervalProj`, `lipschitzWith_unitIntervalProj`: metric
  projection $\Pi : \mathbb{R} \to [0, 1]$ onto $[0, 1]$ and its nonexpansiveness.
- `sec4PiecewiseMap`, `lipschitzWith_sec4PiecewiseMap`, `fixedPointsOn_sec4PiecewiseMap`:
  piecewise-linear map on $[0, 1]$ with Lipschitz constant $4$ and exact fixed-point set
  $\{\frac{1}{6}, \frac{1}{3}, \frac{3}{5}\}$.
- `projectedMannPerturbedSeq`, `projectedMannPerturbedError`, `abs_projectedMannPerturbedError_le`:
  discrete projected perturbed Mann iteration and perturbation bound $|r_n| \le \frac{A}{1 + n^2}$.
- `projectedMannPerturbed_tendsto_fixedPoint`, `sec4ProjectedMann_tendsto_fixedPoint`:
  convergence of the discrete projected perturbed iteration to a fixed point in $[0, 1]$.
- `exists_continuousProjectedMann_solution`: Proposition 4.1 — global $C^1([0, \infty))$ existence,
  $[0, 1]$-invariance, reformulation as the continuous Mann equation, and perturbation bound
  $|r(t)| \le \frac{A}{1 + t^2}$.
- `continuousProjectedMann_tendsto_fixedPoint`,
  `continuousProjectedMann_eqOn_Ici_of_lipschitzOnWith`,
  `sec4ContinuousProjectedMann_existsUnique_tendsto_fixedPoint`: convergence of every solution of
  the continuous projected system, uniqueness for Lipschitz $f$, and unique convergent trajectory
  for `sec4PiecewiseMap`.

## Source correspondence

- `GJM_2026.tex` (`arXiv:2504.16154v2`), Section 4: equations
  (4.1)–(4.4), Proposition 4.1, and
  uniqueness and convergence for the Lipschitz benchmark map.
-/

public section

namespace Papers.arxiv_2504_16154

open Filter Set
open scoped Topology BigOperators

section UnitIntervalProjection

/-- The metric projection $\Pi : \mathbb{R} \to [0, 1]$ onto the unit interval $[0, 1]$,
defined by $\Pi(x) = \max(0, \min(x, 1))$. -/
def unitIntervalProj (x : ℝ) : ℝ :=
  max 0 (min x 1)

/-- Definitional equality for `unitIntervalProj`. -/
theorem unitIntervalProj_def (x : ℝ) : unitIntervalProj x = max 0 (min x 1) := by rfl

/-- For $x \le 0$, $\Pi(x) = 0$. -/
@[simp]
theorem unitIntervalProj_of_le_zero {x : ℝ} (hx : x ≤ 0) : unitIntervalProj x = 0 := by
  rw [unitIntervalProj_def, min_eq_left (hx.trans zero_le_one), max_eq_left hx]

/-- For $x \in [0, 1]$, $\Pi(x) = x$. -/
@[simp]
theorem unitIntervalProj_of_mem_Icc {x : ℝ} (hx : x ∈ Icc 0 1) : unitIntervalProj x = x := by
  rw [unitIntervalProj_def, min_eq_left hx.2, max_eq_right hx.1]

/-- For $x \ge 1$, $\Pi(x) = 1$. -/
@[simp]
theorem unitIntervalProj_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitIntervalProj x = 1 := by
  rw [unitIntervalProj_def, min_eq_right hx, max_eq_right zero_le_one]

/-- The projection $\Pi(x)$ is always nonnegative: $0 \le \Pi(x)$. -/
@[simp]
theorem unitIntervalProj_nonneg (x : ℝ) : 0 ≤ unitIntervalProj x := by
  rw [unitIntervalProj_def]
  exact le_max_left 0 _

/-- The projection $\Pi(x)$ is always at most $1$: $\Pi(x) \le 1$. -/
@[simp]
theorem unitIntervalProj_le_one (x : ℝ) : unitIntervalProj x ≤ 1 := by
  rw [unitIntervalProj_def]
  exact max_le zero_le_one (min_le_right x 1)

/-- The projection $\Pi(x)$ always lies in $[0, 1]$. -/
theorem unitIntervalProj_mem_Icc (x : ℝ) : unitIntervalProj x ∈ Icc 0 1 :=
  ⟨unitIntervalProj_nonneg x, unitIntervalProj_le_one x⟩

/-- For $y \in [0, 1]$ and $z \in \mathbb{R}$, projecting $y + z$ onto $[0, 1]$ displaces $y$ by at
most $|z|$: $|\Pi(y + z) - y| \le |z|$. -/
theorem abs_unitIntervalProj_sub_le_of_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 1) (z : ℝ) :
    |unitIntervalProj (y + z) - y| ≤ |z| := by
  rcases le_total (y + z) 0 with hle0 | hge0
  · rw [unitIntervalProj_of_le_zero hle0, zero_sub, abs_neg, abs_of_nonneg hy.1]
    have hz_nonpos : z ≤ 0 := by linarith [hy.1]
    rw [abs_of_nonpos hz_nonpos]
    linarith
  · rcases le_total (y + z) 1 with hle1 | hge1
    · rw [unitIntervalProj_of_mem_Icc ⟨hge0, hle1⟩, add_sub_cancel_left]
    · rw [unitIntervalProj_of_one_le hge1, abs_of_nonneg (sub_nonneg.mpr hy.2)]
      have hz_nonneg : 0 ≤ z := by linarith [hy.2]
      rw [abs_of_nonneg hz_nonneg]
      linarith

/-- The metric projection `unitIntervalProj` is continuous on $\mathbb{R}$. -/
theorem continuous_unitIntervalProj : Continuous unitIntervalProj := by
  have hfun : unitIntervalProj = fun x : ℝ ↦ max 0 (min x 1) := funext unitIntervalProj_def
  rw [hfun]
  exact continuous_const.max (continuous_id.min continuous_const)

/-- The metric projection $\Pi$ is nonexpansive: $|\Pi(x) - \Pi(y)| \le |x - y|$. -/
theorem abs_unitIntervalProj_sub_le (x y : ℝ) :
    |unitIntervalProj x - unitIntervalProj y| ≤ |x - y| := by
  have hle : ∀ a b : ℝ, unitIntervalProj a - unitIntervalProj b ≤ |a - b| := fun a b ↦ by
    rw [unitIntervalProj_def, unitIntervalProj_def]
    have hsub : min a 1 ≤ min b 1 + |a - b| := by
      rcases le_total b 1 with hb | hb
      · rw [min_eq_left hb]
        exact (min_le_left a 1).trans (by linarith [le_abs_self (a - b)])
      · rw [min_eq_right hb]
        exact (min_le_right a 1).trans (by linarith [abs_nonneg (a - b)])
    have hmax : max 0 (min a 1) ≤ max 0 (min b 1) + |a - b| :=
      max_le (by linarith [le_max_left (0 : ℝ) (min b 1), abs_nonneg (a - b)])
        (hsub.trans (by linarith [le_max_right (0 : ℝ) (min b 1)]))
    linarith
  exact abs_le.mpr ⟨by linarith [hle y x, abs_sub_comm x y], hle x y⟩

/-- The metric projection `unitIntervalProj` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_unitIntervalProj : LipschitzWith 1 unitIntervalProj :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_unitIntervalProj_sub_le x y

end UnitIntervalProjection

section Section4BenchmarkMap

/-- The piecewise-linear continuous self-map $f : [0, 1] \to [0, 1]$ having exact fixed points
$\frac{1}{6}$, $\frac{1}{3}$, and $\frac{3}{5}$. -/
noncomputable def sec4PiecewiseMap (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then 2 * (1 / 4 - x)
  else if x ≤ 1 / 2 then 4 * (x - 1 / 4)
  else if x ≤ 3 / 4 then 4 * (3 / 4 - x)
  else 2 * (x - 3 / 4)

/-- Definitional equality for `sec4PiecewiseMap`. -/
theorem sec4PiecewiseMap_def (x : ℝ) :
    sec4PiecewiseMap x =
      if x ≤ 1 / 4 then 2 * (1 / 4 - x)
      else if x ≤ 1 / 2 then 4 * (x - 1 / 4)
      else if x ≤ 3 / 4 then 4 * (3 / 4 - x)
      else 2 * (x - 3 / 4) := by rfl

/-- Evaluation of `sec4PiecewiseMap` on $x \le \frac{1}{4}$. -/
theorem sec4PiecewiseMap_of_le_quarter {x : ℝ} (hx : x ≤ 1 / 4) :
    sec4PiecewiseMap x = 2 * (1 / 4 - x) := by
  rw [sec4PiecewiseMap_def]
  split_ifs
  rfl

/-- Evaluation of `sec4PiecewiseMap` on $\frac{1}{4} \le x \le \frac{1}{2}$. -/
theorem sec4PiecewiseMap_of_quarter_le_half {x : ℝ} (hx1 : 1 / 4 ≤ x) (hx2 : x ≤ 1 / 2) :
    sec4PiecewiseMap x = 4 * (x - 1 / 4) := by
  rw [sec4PiecewiseMap_def]
  split_ifs
  · linarith
  · rfl

/-- Evaluation of `sec4PiecewiseMap` on $\frac{1}{2} \le x \le \frac{3}{4}$. -/
theorem sec4PiecewiseMap_of_half_le_three_quarters {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 4) :
    sec4PiecewiseMap x = 4 * (3 / 4 - x) := by
  rw [sec4PiecewiseMap_def]
  split_ifs
  · linarith
  · linarith
  · rfl

/-- Evaluation of `sec4PiecewiseMap` on $\frac{3}{4} \le x$. -/
theorem sec4PiecewiseMap_of_three_quarters_le {x : ℝ} (hx : 3 / 4 ≤ x) :
    sec4PiecewiseMap x = 2 * (x - 3 / 4) := by
  rw [sec4PiecewiseMap_def]
  split_ifs
  · linarith
  · linarith
  · linarith
  · rfl

/-- The benchmark map `sec4PiecewiseMap` is continuous on $\mathbb{R}$. -/
theorem continuous_sec4PiecewiseMap : Continuous sec4PiecewiseMap := by
  have h12 :
      Continuous (fun x : ℝ ↦ if x ≤ 1 / 2 then 4 * (x - 1 / 4)
        else if x ≤ 3 / 4 then 4 * (3 / 4 - x)
        else 2 * (x - 3 / 4)) := by
    refine Continuous.if (fun x hx ↦ ?_) (by fun_prop)
      (Continuous.if (fun x hx ↦ ?_) (by fun_prop) (by fun_prop))
    · have hxeq : x = 1 / 2 := by
        simpa only [Set.Iic_def, frontier_Iic, mem_singleton_iff] using hx
      rw [hxeq]
      split_ifs <;> linarith
    · have hxeq : x = 3 / 4 := by
        simpa only [Set.Iic_def, frontier_Iic, mem_singleton_iff] using hx
      rw [hxeq]
      norm_num
  have h01 : Continuous (fun x : ℝ ↦ if x ≤ 1 / 4 then 2 * (1 / 4 - x)
      else if x ≤ 1 / 2 then 4 * (x - 1 / 4)
      else if x ≤ 3 / 4 then 4 * (3 / 4 - x)
      else 2 * (x - 3 / 4)) := by
    refine Continuous.if (fun x hx ↦ ?_) (by fun_prop) h12
    have hxeq : x = 1 / 4 := by
      simpa only [Set.Iic_def, frontier_Iic, mem_singleton_iff] using hx
    rw [hxeq]
    split_ifs <;> linarith
  have hfun : sec4PiecewiseMap = fun x : ℝ ↦ if x ≤ 1 / 4 then 2 * (1 / 4 - x)
      else if x ≤ 1 / 2 then 4 * (x - 1 / 4)
      else if x ≤ 3 / 4 then 4 * (3 / 4 - x)
      else 2 * (x - 3 / 4) := funext sec4PiecewiseMap_def
  rwa [hfun]

/-- The benchmark map `sec4PiecewiseMap` is continuous on $[0, 1]$. -/
theorem continuousOn_sec4PiecewiseMap : ContinuousOn sec4PiecewiseMap (Icc 0 1) :=
  continuous_sec4PiecewiseMap.continuousOn

/-- The benchmark map `sec4PiecewiseMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_sec4PiecewiseMap : MapsTo sec4PiecewiseMap (Icc 0 1) (Icc 0 1) := by
  intro x hx
  rcases le_total x (1 / 4) with h1 | h1
  · rw [sec4PiecewiseMap_of_le_quarter h1]
    exact ⟨by linarith, by linarith [hx.1]⟩
  · rcases le_total x (1 / 2) with h2 | h2
    · rw [sec4PiecewiseMap_of_quarter_le_half h1 h2]
      exact ⟨by linarith, by linarith⟩
    · rcases le_total x (3 / 4) with h3 | h3
      · rw [sec4PiecewiseMap_of_half_le_three_quarters h2 h3]
        exact ⟨by linarith, by linarith⟩
      · rw [sec4PiecewiseMap_of_three_quarters_le h3]
        exact ⟨by linarith, by linarith [hx.2]⟩

/-- The benchmark map `sec4PiecewiseMap` has exact fixed-point set
$\{\frac{1}{6}, \frac{1}{3}, \frac{3}{5}\}$ in $[0, 1]$. -/
theorem fixedPointsOn_sec4PiecewiseMap :
    fixedPointsOn (Icc 0 1) sec4PiecewiseMap = {1 / 6, 1 / 3, 3 / 5} := by
  ext x
  simp only [mem_fixedPointsOn_iff, mem_Icc, Function.IsFixedPt, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨hx, hfx⟩
    rcases le_total x (1 / 4) with h1 | h1
    · rw [sec4PiecewiseMap_of_le_quarter h1] at hfx
      left; linarith
    · rcases le_total x (1 / 2) with h2 | h2
      · rw [sec4PiecewiseMap_of_quarter_le_half h1 h2] at hfx
        right; left; linarith
      · rcases le_total x (3 / 4) with h3 | h3
        · rw [sec4PiecewiseMap_of_half_le_three_quarters h2 h3] at hfx
          right; right; linarith
        · rw [sec4PiecewiseMap_of_three_quarters_le h3] at hfx
          linarith [hx.2]
  · rintro (rfl | rfl | rfl)
    · refine ⟨by norm_num, ?_⟩
      rw [sec4PiecewiseMap_of_le_quarter (by norm_num)]
      norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [sec4PiecewiseMap_of_quarter_le_half (by norm_num) (by norm_num)]
      norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [sec4PiecewiseMap_of_half_le_three_quarters (by norm_num) (by norm_num)]
      norm_num

/-- The piecewise-linear benchmark map `sec4PiecewiseMap` is $4$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_sec4PiecewiseMap : LipschitzWith 4 sec4PiecewiseMap := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (sec4PiecewiseMap x)]
    exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_le]
  rcases le_total y (1 / 4) with hy1 | hy1
  · rw [sec4PiecewiseMap_of_le_quarter (hxy.trans hy1), sec4PiecewiseMap_of_le_quarter hy1]
    constructor <;> linarith
  · rcases le_total y (1 / 2) with hy2 | hy2
    · rcases le_total x (1 / 4) with hx1 | hx1
      · rw [sec4PiecewiseMap_of_le_quarter hx1, sec4PiecewiseMap_of_quarter_le_half hy1 hy2]
        constructor <;> linarith
      · rw [sec4PiecewiseMap_of_quarter_le_half hx1 (hxy.trans hy2),
          sec4PiecewiseMap_of_quarter_le_half hy1 hy2]
        constructor <;> linarith
    · rcases le_total y (3 / 4) with hy3 | hy3
      · rcases le_total x (1 / 4) with hx1 | hx1
        · rw [sec4PiecewiseMap_of_le_quarter hx1,
            sec4PiecewiseMap_of_half_le_three_quarters hy2 hy3]
          constructor <;> linarith
        · rcases le_total x (1 / 2) with hx2 | hx2
          · rw [sec4PiecewiseMap_of_quarter_le_half hx1 hx2,
              sec4PiecewiseMap_of_half_le_three_quarters hy2 hy3]
            constructor <;> linarith
          · rw [sec4PiecewiseMap_of_half_le_three_quarters hx2 (hxy.trans hy3),
              sec4PiecewiseMap_of_half_le_three_quarters hy2 hy3]
            constructor <;> linarith
      · rcases le_total x (1 / 4) with hx1 | hx1
        · rw [sec4PiecewiseMap_of_le_quarter hx1, sec4PiecewiseMap_of_three_quarters_le hy3]
          constructor <;> linarith
        · rcases le_total x (1 / 2) with hx2 | hx2
          · rw [sec4PiecewiseMap_of_quarter_le_half hx1 hx2,
              sec4PiecewiseMap_of_three_quarters_le hy3]
            constructor <;> linarith
          · rcases le_total x (3 / 4) with hx3 | hx3
            · rw [sec4PiecewiseMap_of_half_le_three_quarters hx2 hx3,
                sec4PiecewiseMap_of_three_quarters_le hy3]
              constructor <;> linarith
            · rw [sec4PiecewiseMap_of_three_quarters_le hx3,
                sec4PiecewiseMap_of_three_quarters_le hy3]
              constructor <;> linarith

end Section4BenchmarkMap

section ProjectedPerturbedIteration

/-- The projected perturbed Mann sequence
$x_{n+1} = \Pi((1 - \theta_n) x_n + \theta_n f(x_n) + A \frac{M_n}{1 + n^2})$ starting at $x_0$. -/
noncomputable def projectedMannPerturbedSeq (f : ℝ → ℝ) (θ M : ℕ → ℝ) (A x₀ : ℝ) : ℕ → ℝ :=
  Nat.rec x₀ fun n prev ↦
    unitIntervalProj ((1 - θ n) * prev + θ n * f prev + A * (M n / (1 + (n : ℝ) ^ 2)))

/-- Initial value of `projectedMannPerturbedSeq`. -/
@[simp]
theorem projectedMannPerturbedSeq_zero (f : ℝ → ℝ) (θ M : ℕ → ℝ) (A x₀ : ℝ) :
    projectedMannPerturbedSeq f θ M A x₀ 0 = x₀ := by rfl

/-- Step recurrence of `projectedMannPerturbedSeq`. -/
@[simp]
theorem projectedMannPerturbedSeq_succ (f : ℝ → ℝ) (θ M : ℕ → ℝ) (A x₀ : ℝ) (n : ℕ) :
    projectedMannPerturbedSeq f θ M A x₀ (n + 1) =
      unitIntervalProj ((1 - θ n) * projectedMannPerturbedSeq f θ M A x₀ n +
        θ n * f (projectedMannPerturbedSeq f θ M A x₀ n) +
        A * (M n / (1 + (n : ℝ) ^ 2))) := by rfl

/-- If $x_0 \in [0, 1]$, then every iterate of `projectedMannPerturbedSeq` lies in $[0, 1]$. -/
theorem projectedMannPerturbedSeq_mem_Icc (f : ℝ → ℝ) (θ M : ℕ → ℝ) (A : ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    ∀ n, projectedMannPerturbedSeq f θ M A x₀ n ∈ Icc 0 1
  | 0 => hx₀
  | _ + 1 => unitIntervalProj_mem_Icc _

/-- The effective additive perturbation $r_n = x_{n+1} - ((1 - \theta_n) x_n + \theta_n f(x_n))$
induced by the interval projection in `projectedMannPerturbedSeq`. -/
noncomputable def projectedMannPerturbedError
    (f : ℝ → ℝ) (θ M : ℕ → ℝ) (A x₀ : ℝ) (n : ℕ) : ℝ :=
  let x := projectedMannPerturbedSeq f θ M A x₀
  let y := (1 - θ n) * x n + θ n * f (x n)
  unitIntervalProj (y + A * (M n / (1 + (n : ℝ) ^ 2))) - y

/-- `projectedMannPerturbedSeq` satisfies the perturbed Mann recurrence
$x_{n+1} = (1 - \theta_n) x_n + \theta_n f(x_n) + r_n$ with
$r_n = \mathrm{projectedMannPerturbedError}$. -/
theorem projectedMannPerturbedSeq_rec (f : ℝ → ℝ) (θ M : ℕ → ℝ) (A x₀ : ℝ) (n : ℕ) :
    projectedMannPerturbedSeq f θ M A x₀ (n + 1) =
      (1 - θ n) * projectedMannPerturbedSeq f θ M A x₀ n +
        θ n * f (projectedMannPerturbedSeq f θ M A x₀ n) +
        projectedMannPerturbedError f θ M A x₀ n := by
  dsimp [projectedMannPerturbedError]
  rw [projectedMannPerturbedSeq_succ]
  ring

/-- Error bound for the projected perturbation: when $f : [0, 1] \to [0, 1]$,
$\theta_n \in [0, 1]$, $x_0 \in [0, 1]$, $0 \le A$, and $|M_n| \le 1$, the effective perturbation
satisfies $|r_n| \le \frac{A}{1 + n^2}$. -/
theorem abs_projectedMannPerturbedError_le {f : ℝ → ℝ} (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {θ M : ℕ → ℝ} (hθ_mem : ∀ n, θ n ∈ Icc 0 1) (hM_bound : ∀ n, |M n| ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) (n : ℕ) :
    |projectedMannPerturbedError f θ M A x₀ n| ≤ A / (1 + (n : ℝ) ^ 2) := by
  let x := projectedMannPerturbedSeq f θ M A x₀
  have hxn : x n ∈ Icc 0 1 := projectedMannPerturbedSeq_mem_Icc f θ M A hx₀ n
  have hyn : (1 - θ n) * x n + θ n * f (x n) ∈ Icc 0 1 := by
    have havg := mapsTo_krasnoselskiiAvg (convex_Icc (0 : ℝ) 1) hf_maps (hθ_mem n) hxn
    simpa [krasnoselskiiAvg_real_apply] using havg
  have hproj := abs_unitIntervalProj_sub_le_of_mem_Icc hyn (A * (M n / (1 + (n : ℝ) ^ 2)))
  dsimp [projectedMannPerturbedError]
  refine hproj.trans ?_
  have hden : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  rw [abs_mul, abs_of_nonneg hA, abs_div, abs_of_pos hden]
  calc
    A * (|M n| / (1 + (n : ℝ) ^ 2))
        ≤ A * (1 / (1 + (n : ℝ) ^ 2)) := by
          gcongr
          exact hM_bound n
    _ = A / (1 + (n : ℝ) ^ 2) := by ring

private lemma powerStepSize_mem_Icc {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (1 / ((n : ℝ) + 1) ^ α) ∈ Icc (0 : ℝ) 1 := by
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ α := Real.one_le_rpow hbase hα.le
  exact ⟨by positivity, div_le_one_of_le₀ hpow (by positivity)⟩

private lemma powerStepSize_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ α) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp hbase
  exact tendsto_const_nhds.div_atTop hpow

private lemma powerStepSize_not_conv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ α) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ^ α := fun n ↦
    (powerStepSize_mem_Icc hα0 n).1
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ α) :=
    ((hasSum_iff_tendsto_nat_of_nonneg hnonneg L).mpr hL).summable
  have hsum_nat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ α) := by
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun n ↦ ?_
    push_cast
    rfl
  have hgt : 1 < α := Real.summable_one_div_nat_rpow.mp hsum_nat
  linarith

private lemma projectedError_partial_sums_conv {f : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {θ M : ℕ → ℝ} (hθ_mem : ∀ n, θ n ∈ Icc 0 1) (hM_bound : ∀ n, |M n| ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      projectedMannPerturbedError f θ M A x₀ n) atTop (𝓝 L) := by
  have hp2 : Summable (fun n : ℕ ↦ (2 * A) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))).mul_left (2 * A)
  have hsummable : Summable (projectedMannPerturbedError f θ M A x₀) := by
    refine Summable.of_norm_bounded hp2 fun n ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_projectedMannPerturbedError_le hf_maps hθ_mem hM_bound hA hx₀ n).trans ?_
    have hcast : ((n + 1 : ℕ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [hcast, mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  exact ⟨∑' n, projectedMannPerturbedError f θ M A x₀ n, hsummable.hasSum.tendsto_sum_nat⟩

/-- Convergence of the projected perturbed Mann process: for any continuous self-map
$f : [0, 1] \to [0, 1]$, step-size exponent $\alpha \in (0, 1]$ with
$\theta_n = (n + 1)^{-\alpha}$, noise amplitude $A \ge 0$, bounded perturbation sequence
$|M_n| \le 1$, and initial value $x_0 \in [0, 1]$, the sequence
`projectedMannPerturbedSeq f θ M A x₀` converges to a fixed point of $f$ in $[0, 1]$. -/
theorem projectedMannPerturbed_tendsto_fixedPoint {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M : ℕ → ℝ} (hM_bound : ∀ n, |M n| ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ α
    ∃ p ∈ Icc (0 : ℝ) 1, Function.IsFixedPt f p ∧
      Tendsto (projectedMannPerturbedSeq f θ M A x₀) atTop (𝓝 p) := by
  let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ α
  exact mannPerturbed_tendsto_fixedPoint (θ := θ) hf_cont hf_maps
    (powerStepSize_mem_Icc hα0)
    (projectedMannPerturbedSeq_mem_Icc f θ M A hx₀)
    (projectedMannPerturbedSeq_rec f θ M A x₀)
    (powerStepSize_tendsto_zero hα0)
    (powerStepSize_not_conv hα0 hα1)
    (projectedError_partial_sums_conv hf_maps (powerStepSize_mem_Icc hα0) hM_bound hA hx₀)

/-- Application to the benchmark function `sec4PiecewiseMap`: for every $\alpha \in (0, 1]$,
$A \ge 0$, $|M_n| \le 1$, and $x_0 \in [0, 1]$, the projected perturbed Mann iteration converges
to one of the three fixed points $\{\frac{1}{6}, \frac{1}{3}, \frac{3}{5}\}$. -/
theorem sec4ProjectedMann_tendsto_fixedPoint {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M : ℕ → ℝ} (hM_bound : ∀ n, |M n| ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ α
    ∃ p ∈ ({1 / 6, 1 / 3, 3 / 5} : Set ℝ),
      Tendsto (projectedMannPerturbedSeq sec4PiecewiseMap θ M A x₀) atTop (𝓝 p) := by
  let θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ α
  obtain ⟨p, hp_mem, hfp, hlim⟩ := projectedMannPerturbed_tendsto_fixedPoint
    continuousOn_sec4PiecewiseMap mapsTo_sec4PiecewiseMap hα0 hα1 hM_bound hA hx₀
  have hp_set : p ∈ fixedPointsOn (Icc 0 1) sec4PiecewiseMap := ⟨hp_mem, hfp⟩
  rw [fixedPointsOn_sec4PiecewiseMap] at hp_set
  exact ⟨p, hp_set, hlim⟩

end ProjectedPerturbedIteration

section ContinuousProjectedSystem

open MeasureTheory

private lemma continuousOn_inv_one_add_rpow (α : ℝ) :
    ContinuousOn (fun t : ℝ ↦ 1 / (1 + t) ^ α) (Ici 0) :=
  continuousOn_const.div
    ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [mem_Ici.mp ht]))
    fun t ht ↦ (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp ht]) α).ne'

private lemma inv_one_add_rpow_mem_Icc {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    1 / (1 + t) ^ α ∈ Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ 1 + t := by linarith [mem_Ici.mp ht]
  have hpow : (1 : ℝ) ≤ (1 + t) ^ α := Real.one_le_rpow h1 hα
  exact ⟨by positivity, div_le_one_of_le₀ hpow (by positivity)⟩

private lemma continuous_sinError (A : ℝ) :
    Continuous (fun t : ℝ ↦ A * (Real.sin t / (1 + t ^ 2))) :=
  continuous_const.mul
    (Real.continuous_sin.div (continuous_const.add (continuous_id.pow 2)) fun t ↦ by positivity)

private lemma exists_global_Ici_of_linearGrowth_unit {g : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Ici (0 : ℝ) ×ˢ univ))
    (hg_bound : ∀ t ∈ Ici (0 : ℝ), ∀ z : ℝ, ‖g t z‖ ≤ 1 * (1 + ‖z‖)) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (g t (x t)) (Ici 0) t := by
  have hstep : ∀ (n : ℕ) (ξ : ℝ), ∃ z : ℝ → ℝ, z (n : ℝ) = ξ ∧
      ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivWithinAt z (g t (z t)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
    intro n ξ
    have hab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hsub : Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
      fun p hp ↦ ⟨(Nat.cast_nonneg n).trans hp.1.1, mem_univ _⟩
    obtain ⟨z, _, hz_init, hz_deriv, _⟩ := ODE.exists_global_hasDerivWithinAt_of_linearGrowth
      hab zero_le_one (hg_cont.mono hsub)
      (fun t ht x ↦ hg_bound t ((Nat.cast_nonneg n).trans ht.1) x) ξ
    exact ⟨z, hz_init, hz_deriv⟩
  classical
  let nextSeg : ℕ → ℝ → (ℝ → ℝ) := fun n ξ ↦ Classical.choose (hstep n ξ)
  have hnext_init : ∀ n ξ, nextSeg n ξ (n : ℝ) = ξ := fun n ξ ↦
    (Classical.choose_spec (hstep n ξ)).1
  have hnext_deriv : ∀ (n : ℕ) (ξ t : ℝ), t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) →
      HasDerivWithinAt (nextSeg n ξ) (g t (nextSeg n ξ t))
        (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t :=
    fun n ξ ↦ (Classical.choose_spec (hstep n ξ)).2
  let seg : ℕ → (ℝ → ℝ) :=
    Nat.rec (nextSeg 0 x₀) fun n prev ↦ nextSeg (n + 1) (prev ((n + 1 : ℕ) : ℝ))
  have hseg_zero : seg 0 0 = x₀ := by simpa [seg] using hnext_init 0 x₀
  have hseg_glue : ∀ n : ℕ, seg (n + 1) ((n + 1 : ℕ) : ℝ) = seg n ((n + 1 : ℕ) : ℝ) := fun n ↦
    hnext_init (n + 1) (seg n ((n + 1 : ℕ) : ℝ))
  have hseg_deriv : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) →
      HasDerivWithinAt (seg n) (g t (seg n t)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := fun n ↦ by
    cases n with
    | zero => exact hnext_deriv 0 x₀
    | succ k => exact hnext_deriv (k + 1) (seg k ((k + 1 : ℕ) : ℝ))
  let x : ℝ → ℝ := fun t ↦ seg ⌊max t 0⌋₊ t
  have hx_eqOn : ∀ n : ℕ, EqOn x (seg n) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro n t ht
    have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1
    have hmax : max t 0 = t := max_eq_left ht0
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · dsimp [x]
      rw [hmax, Nat.floor_natCast, hseg_glue n]
    · have hfl : ⌊t⌋₊ = n := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, by simpa using hlt⟩
      dsimp [x]
      rw [hmax, hfl]
  have hx0 : x 0 = x₀ := by
    have h0mem : (0 : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) := by norm_num
    exact (hx_eqOn 0 h0mem).trans hseg_zero
  refine ⟨x, hx0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hn_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one t
  generalize ⌊t⌋₊ = n at hn_le ht_lt
  rcases eq_or_lt_of_le hn_le with hnt | hnt_lt
  · cases n with
    | zero =>
      have ht_eq0 : t = 0 := by simpa using hnt.symm
      subst ht_eq0
      have h0mem : (0 : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) := by norm_num
      have hd0 : HasDerivWithinAt x (g 0 (x 0)) (Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ)) 0 := by
        rw [hx_eqOn 0 h0mem]
        exact (hseg_deriv 0 0 h0mem).congr (fun u hu ↦ hx_eqOn 0 hu) (hx_eqOn 0 h0mem)
      have hnhds : Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ) := by
        refine mem_nhdsWithin.mpr ⟨Iio (1 : ℝ), isOpen_Iio, by norm_num, fun u hu ↦ ?_⟩
        exact ⟨by simpa using hu.2, by simpa using hu.1.le⟩
      exact hd0.mono_of_mem_nhdsWithin hnhds
    | succ k =>
      have ht_eq : t = ((k + 1 : ℕ) : ℝ) := hnt.symm
      subst ht_eq
      have hmemL : ((k + 1 : ℕ) : ℝ) ∈ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ⟨by exact_mod_cast Nat.le_succ k, le_rfl⟩
      have hmemR : ((k + 1 : ℕ) : ℝ) ∈ Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
        ⟨le_rfl, by exact_mod_cast Nat.le_succ (k + 1)⟩
      have hd_left : HasDerivWithinAt x (g ((k + 1 : ℕ) : ℝ) (x ((k + 1 : ℕ) : ℝ)))
          (Iic ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
        have hdk : HasDerivWithinAt x (g ((k + 1 : ℕ) : ℝ) (x ((k + 1 : ℕ) : ℝ)))
            (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
          rw [hx_eqOn k hmemL]
          exact (hseg_deriv k _ hmemL).congr (fun u hu ↦ hx_eqOn k hu) (hx_eqOn k hmemL)
        have hnhds : Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ∈
            𝓝[Iic ((k + 1 : ℕ) : ℝ)] ((k + 1 : ℕ) : ℝ) := by
          refine mem_nhdsWithin.mpr
            ⟨Ioi (k : ℝ), isOpen_Ioi, show (k : ℝ) < ((k + 1 : ℕ) : ℝ) by
              exact_mod_cast Nat.lt_succ_self k, fun u hu ↦ ⟨hu.1.le, hu.2⟩⟩
        exact hdk.mono_of_mem_nhdsWithin hnhds
      have hd_right : HasDerivWithinAt x (g ((k + 1 : ℕ) : ℝ) (x ((k + 1 : ℕ) : ℝ)))
          (Ici ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
        have hdk1 : HasDerivWithinAt x (g ((k + 1 : ℕ) : ℝ) (x ((k + 1 : ℕ) : ℝ)))
            (Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
          rw [hx_eqOn (k + 1) hmemR]
          exact (hseg_deriv (k + 1) _ hmemR).congr
            (fun u hu ↦ hx_eqOn (k + 1) hu) (hx_eqOn (k + 1) hmemR)
        have hnhds : Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) ∈
            𝓝[Ici ((k + 1 : ℕ) : ℝ)] ((k + 1 : ℕ) : ℝ) := by
          refine mem_nhdsWithin.mpr
            ⟨Iio ((k + 2 : ℕ) : ℝ), isOpen_Iio,
              show ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) by
                exact_mod_cast Nat.lt_succ_self (k + 1), fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
        exact hdk1.mono_of_mem_nhdsWithin hnhds
      have hunion : Iic ((k + 1 : ℕ) : ℝ) ∪ Ici ((k + 1 : ℕ) : ℝ) = univ := Iic_union_Ici
      have hd_all : HasDerivWithinAt x (g ((k + 1 : ℕ) : ℝ) (x ((k + 1 : ℕ) : ℝ)))
          univ ((k + 1 : ℕ) : ℝ) := hunion ▸ hd_left.union hd_right
      exact hd_all.mono (subset_univ _)
  · have hdn : HasDerivWithinAt x (g t (x t)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
      rw [hx_eqOn n ⟨hn_le, ht_lt.le⟩]
      exact (hseg_deriv n t ⟨hn_le, ht_lt.le⟩).congr
        (fun u hu ↦ hx_eqOn n hu) (hx_eqOn n ⟨hn_le, ht_lt.le⟩)
    exact (hdn.hasDerivAt (Icc_mem_nhds hnt_lt ht_lt)).hasDerivWithinAt

/-- **Proposition 4.1 (`GJM_2026.tex`, Section 4)**: For every continuous self-map
$f : [0, 1] \to [0, 1]$, exponent $\alpha \ge 0$, amplitude $A \ge 0$, and initial datum
$x_0 \in [0, 1]$, the projected differential system
$x'(t) + x(t) = \Pi((1 - \theta(t)) x(t) + \theta(t) f(x(t)) + e(t))$, $x(0) = x_0$
with $\theta(t) = (1 + t)^{-\alpha}$ and $e(t) = A \frac{\sin t}{1 + t^2}$ admits a global
$C^1([0, \infty))$ solution $x : [0, \infty) \to [0, 1]$ satisfying the perturbed continuous Mann
equation $x'(t) + \theta(t) x(t) = \theta(t) f(x(t)) + r(t)$ for a continuous perturbation
$r : [0, \infty) \to \mathbb{R}$ with $|r(t)| \le \frac{A}{1 + t^2}$ for all $t \ge 0$. -/
theorem exists_continuousProjectedMann_solution {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {α A x₀ : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A) (hx₀ : x₀ ∈ Icc 0 1) :
    ∃ x r : ℝ → ℝ,
      x 0 = x₀ ∧
      MapsTo x (Ici 0) (Icc 0 1) ∧
      ContDiffOn ℝ 1 x (Ici 0) ∧
      ContinuousOn r (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        derivWithin x (Ici 0) t + x t =
          unitIntervalProj ((1 - 1 / (1 + t) ^ α) * x t +
            (1 / (1 + t) ^ α) * f (x t) + A * (Real.sin t / (1 + t ^ 2)))) ∧
      (∀ t ∈ Ici (0 : ℝ),
        derivWithin x (Ici 0) t + (1 / (1 + t) ^ α) * x t =
          (1 / (1 + t) ^ α) * f (x t) + r t) ∧
      (∀ t ∈ Ici (0 : ℝ), |r t| ≤ A / (1 + t ^ 2)) := by
  let θ : ℝ → ℝ := fun t ↦ 1 / (1 + t) ^ α
  let e : ℝ → ℝ := fun t ↦ A * (Real.sin t / (1 + t ^ 2))
  let F : ℝ → ℝ := fun z ↦ f (unitIntervalProj z)
  let H : ℝ → ℝ → ℝ := fun t z ↦ unitIntervalProj ((1 - θ t) * z + θ t * F z + e t)
  let g : ℝ → ℝ → ℝ := fun t z ↦ -z + H t z
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_inv_one_add_rpow α
  have he_cont : Continuous e := continuous_sinError A
  have hF_cont : Continuous F :=
    hf_cont.comp_continuous continuous_unitIntervalProj unitIntervalProj_mem_Icc
  have hH_cont : ContinuousOn (Function.uncurry H) (Ici (0 : ℝ) ×ˢ univ) := by
    have hθ_fst : ContinuousOn (fun p : ℝ × ℝ ↦ θ p.1) (Ici (0 : ℝ) ×ˢ univ) :=
      hθ_cont.comp continuousOn_fst fun p hp ↦ hp.1
    have hinner : ContinuousOn (fun p : ℝ × ℝ ↦
        (1 - θ p.1) * p.2 + θ p.1 * F p.2 + e p.1) (Ici (0 : ℝ) ×ˢ univ) :=
      (((continuousOn_const.sub hθ_fst).mul continuousOn_snd).add
        (hθ_fst.mul (hF_cont.comp continuous_snd).continuousOn)).add
        (he_cont.comp continuous_fst).continuousOn
    exact continuous_unitIntervalProj.comp_continuousOn hinner
  have hg_cont : ContinuousOn (Function.uncurry g) (Ici (0 : ℝ) ×ˢ univ) :=
    continuousOn_snd.neg.add hH_cont
  have hg_bound : ∀ t ∈ Ici (0 : ℝ), ∀ z : ℝ, ‖g t z‖ ≤ 1 * (1 + ‖z‖) := fun t _ z ↦ by
    have hH_mem : H t z ∈ Icc (0 : ℝ) 1 := unitIntervalProj_mem_Icc _
    have hH_abs : |H t z| ≤ 1 := abs_le.mpr ⟨by linarith [hH_mem.1], hH_mem.2⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |-z + H t z| ≤ |-z| + |H t z| := abs_add_le _ _
      _ = |z| + |H t z| := by rw [abs_neg]
      _ ≤ 1 + |z| := by linarith
  -- Step 1: Global solution of `x'(t) + x(t) = H(t, x(t))` on `[0, ∞)` via Peano existence.
  obtain ⟨x, hx0, hx_deriv⟩ := exists_global_Ici_of_linearGrowth_unit hg_cont hg_bound x₀
  have hx_diff : DifferentiableOn ℝ x (Ici 0) := fun t ht ↦ (hx_deriv t ht).differentiableWithinAt
  have hx_cont : ContinuousOn x (Ici 0) := hx_diff.continuousOn
  -- Step 2: Variation-of-constants invariance `x([0, ∞)) ⊆ [0, 1]`.
  have hh_cont : ContinuousOn (fun s ↦ H s (x s)) (Ici 0) :=
    continuous_unitIntervalProj.comp_continuousOn
      ((((continuousOn_const.sub hθ_cont).mul hx_cont).add
        (hθ_cont.mul (hF_cont.comp_continuousOn hx_cont))).add he_cont.continuousOn)
  have hx_maps : MapsTo x (Ici 0) (Icc 0 1) := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa [hx0] using hx₀
    have hexp_h_cont : ContinuousOn (fun s ↦ Real.exp s * H s (x s)) (Icc 0 t) :=
      (Real.continuous_exp.continuousOn.mul hh_cont).mono fun s hs ↦ hs.1
    have hprod_cont : ContinuousOn (fun s ↦ Real.exp s * x s) (Icc 0 t) :=
      (Real.continuous_exp.continuousOn.mul hx_cont).mono fun s hs ↦ hs.1
    have hprod_deriv : ∀ s ∈ Ioo 0 t,
        HasDerivAt (fun u ↦ Real.exp u * x u) (Real.exp s * H s (x s)) s := by
      intro s hs
      have hxs : HasDerivAt x (g s (x s)) s := (hx_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      have hmul := (Real.hasDerivAt_exp s).mul hxs
      have hval : Real.exp s * x s + Real.exp s * g s (x s) = Real.exp s * H s (x s) := by
        dsimp [g]; ring
      rwa [hval] at hmul
    have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp s * H s (x s) = Real.exp t * x t - x₀ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hprod_cont hprod_deriv
        (hexp_h_cont.intervalIntegrable_of_Icc ht0)
      simpa [hx0] using hftc
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp s * H s (x s) :=
      intervalIntegral.integral_nonneg ht0 fun s _ ↦
        mul_nonneg (Real.exp_pos s).le (unitIntervalProj_mem_Icc _).1
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp s * H s (x s) ≤ Real.exp t - 1 := by
      have hmono : ∫ s in (0 : ℝ)..t, Real.exp s * H s (x s) ≤ ∫ s in (0 : ℝ)..t, Real.exp s :=
        intervalIntegral.integral_mono_on ht0 (hexp_h_cont.intervalIntegrable_of_Icc ht0)
          (Real.continuous_exp.intervalIntegrable 0 t) fun s _ ↦
          mul_le_of_le_one_right (Real.exp_pos s).le (unitIntervalProj_mem_Icc _).2
      simpa [integral_exp] using hmono
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ Real.exp t * x t := by linarith [hx₀.1]
      exact nonneg_of_mul_nonneg_right h0 hexp_pos
    · have h1 : Real.exp t * x t ≤ Real.exp t * 1 := by linarith [hx₀.2]
      exact le_of_mul_le_mul_left h1 hexp_pos
  -- Step 3: Upgrade to `C¹([0, ∞))` and construct the continuous error term `r`.
  have hderiv_eq : ∀ t ∈ Ici (0 : ℝ), derivWithin x (Ici 0) t = g t (x t) := fun t ht ↦
    (hx_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hderiv_cont : ContinuousOn (derivWithin x (Ici 0)) (Ici 0) :=
    (hx_cont.neg.add hh_cont).congr hderiv_eq
  have hx_c1 : ContDiffOn ℝ 1 x (Ici 0) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr ⟨hx_diff, hderiv_cont⟩
  let y : ℝ → ℝ := fun t ↦ (1 - θ t) * x t + θ t * f (x t)
  let r : ℝ → ℝ := fun t ↦ unitIntervalProj (y t + e t) - y t
  have hy_cont : ContinuousOn y (Ici 0) :=
    ((continuousOn_const.sub hθ_cont).mul hx_cont).add
      (hθ_cont.mul (hf_cont.comp hx_cont hx_maps))
  have hr_cont : ContinuousOn r (Ici 0) :=
    (continuous_unitIntervalProj.comp_continuousOn (hy_cont.add he_cont.continuousOn)).sub hy_cont
  have hN1 : ∀ t ∈ Ici (0 : ℝ), derivWithin x (Ici 0) t + x t = unitIntervalProj (y t + e t) := by
    intro t ht
    rw [hderiv_eq t ht]
    dsimp [g, H, F, y]
    rw [unitIntervalProj_of_mem_Icc (hx_maps ht)]
    ring
  have hCMp : ∀ t ∈ Ici (0 : ℝ), derivWithin x (Ici 0) t + θ t * x t = θ t * f (x t) + r t := by
    intro t ht
    have h1 := hN1 t ht
    dsimp [r, y] at h1 ⊢
    linarith
  have hr_bound : ∀ t ∈ Ici (0 : ℝ), |r t| ≤ A / (1 + t ^ 2) := by
    intro t ht
    have hyt : y t ∈ Icc (0 : ℝ) 1 := by
      have havg := mapsTo_krasnoselskiiAvg (convex_Icc (0 : ℝ) 1) hf_maps
        (inv_one_add_rpow_mem_Icc hα ht) (hx_maps ht)
      simpa only [krasnoselskiiAvg_real_apply, y, θ] using havg
    have hproj : |r t| ≤ |e t| := abs_unitIntervalProj_sub_le_of_mem_Icc hyt (e t)
    refine hproj.trans ?_
    have hden : 0 < 1 + t ^ 2 := by positivity
    dsimp [e]
    rw [abs_mul, abs_of_nonneg hA, abs_div, abs_of_pos hden]
    calc
      A * (|Real.sin t| / (1 + t ^ 2)) ≤ A * (1 / (1 + t ^ 2)) := by
        gcongr
        exact Real.abs_sin_le_one t
      _ = A / (1 + t ^ 2) := by ring
  exact ⟨x, r, hx0, hx_maps, hx_c1, hr_cont, hN1, hCMp, hr_bound⟩

private lemma not_exists_tendsto_integral_inv_one_add_rpow {α : ℝ} (hα1 : α ≤ 1) :
    ¬ ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, 1 / (1 + t) ^ α) atTop (𝓝 L) := by
  have hθ_cont : ContinuousOn (fun t : ℝ ↦ 1 / (1 + t) ^ α) (Ici 0) :=
    continuousOn_inv_one_add_rpow α
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ 1 / (1 + t)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht ↦ by
      linarith [mem_Ici.mp ht]
  have hlog_le : ∀ T ≥ (0 : ℝ), Real.log (T + 1) ≤ ∫ t in (0 : ℝ)..T, 1 / (1 + t) ^ α := by
    intro T hT
    have hlog_eq : ∫ t in (0 : ℝ)..T, 1 / (1 + t) = Real.log (T + 1) := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun s ↦ Real.log (s + 1)) (1 / (1 + t)) t := by
        intro t ht
        rw [uIcc_of_le hT] at ht
        have hpos : 0 < t + 1 := by linarith [ht.1]
        have hu : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
        convert (hu.log hpos.ne') using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hinv_cont.mono fun t ht ↦ by rw [uIcc_of_le hT] at ht; exact ht.1).intervalIntegrable)
      simpa using hftc
    rw [← hlog_eq]
    refine intervalIntegral.integral_mono_on hT
      ((hinv_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
      ((hθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT) fun t ht ↦ ?_
    have h1t : (1 : ℝ) ≤ 1 + t := by linarith [ht.1]
    have hpow_le : (1 + t) ^ α ≤ 1 + t := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1t hα1
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) α) hpow_le
  have htop : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, 1 / (1 + t) ^ α) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hlog_le)
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
  rintro ⟨L, hL⟩
  exact not_tendsto_atTop_of_tendsto_nhds hL htop

private lemma exists_tendsto_integral_of_abs_le_div_one_add_sq {r : ℝ → ℝ} {A : ℝ}
    (hr_cont : ContinuousOn r (Ici 0)) (hr_bound : ∀ t ∈ Ici (0 : ℝ), |r t| ≤ A / (1 + t ^ 2)) :
    ∃ L : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, r t) atTop (𝓝 L) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ A / (1 + t ^ 2)) (Ioi 0) := by
    have hbase : Integrable (fun t : ℝ ↦ A * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul A
    exact (hbase.integrableOn (s := Ioi 0)).congr_fun (fun t _ ↦ by rw [div_eq_mul_inv])
      measurableSet_Ioi
  have hr_int : IntegrableOn r (Ioi 0) := by
    refine hdom.mono' ((hr_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [Real.norm_eq_abs] using hr_bound t ht.le
  exact ⟨∫ t in Ioi (0 : ℝ), r t, intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hr_int tendsto_id⟩

/-- Convergence of any $[0, 1]$-valued solution of the Section 4 continuous projected system:
for any continuous self-map $f : [0, 1] \to [0, 1]$, $0 < \alpha \le 1$, and $A \ge 0$, every
differentiable trajectory $x : [0, \infty) \to [0, 1]$ solving `(N1)` converges as $t \to \infty$
to a fixed point of $f$ in $[0, 1]$. -/
theorem continuousProjectedMann_tendsto_fixedPoint {f x : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {α A : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hA : 0 ≤ A)
    (hx_maps : MapsTo x (Ici 0) (Icc 0 1)) (hx_diff : DifferentiableOn ℝ x (Ici 0))
    (hx_ode : ∀ t ∈ Ici (0 : ℝ),
      derivWithin x (Ici 0) t + x t =
        unitIntervalProj ((1 - 1 / (1 + t) ^ α) * x t +
          (1 / (1 + t) ^ α) * f (x t) + A * (Real.sin t / (1 + t ^ 2)))) :
    ∃ p ∈ Icc (0 : ℝ) 1, Function.IsFixedPt f p ∧ Tendsto x atTop (𝓝 p) := by
  let θ : ℝ → ℝ := fun t ↦ 1 / (1 + t) ^ α
  let e : ℝ → ℝ := fun t ↦ A * (Real.sin t / (1 + t ^ 2))
  let y : ℝ → ℝ := fun t ↦ (1 - θ t) * x t + θ t * f (x t)
  let r : ℝ → ℝ := fun t ↦ unitIntervalProj (y t + e t) - y t
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_inv_one_add_rpow α
  have hθ_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ θ t := fun t ht ↦ (inv_one_add_rpow_mem_Icc hα0.le ht).1
  have hx_cont : ContinuousOn x (Ici 0) := hx_diff.continuousOn
  have hy_cont : ContinuousOn y (Ici 0) :=
    ((continuousOn_const.sub hθ_cont).mul hx_cont).add
      (hθ_cont.mul (hf_cont.comp hx_cont hx_maps))
  have hr_cont : ContinuousOn r (Ici 0) :=
    (continuous_unitIntervalProj.comp_continuousOn
      (hy_cont.add (continuous_sinError A).continuousOn)).sub hy_cont
  have hx_cmp : ∀ t ∈ Ici (0 : ℝ), derivWithin x (Ici 0) t + θ t * x t = θ t * f (x t) + r t := by
    intro t ht
    have h1 := hx_ode t ht
    dsimp [r, y, θ, e] at h1 ⊢
    linarith
  have hr_bound : ∀ t ∈ Ici (0 : ℝ), |r t| ≤ A / (1 + t ^ 2) := by
    intro t ht
    have hyt : y t ∈ Icc (0 : ℝ) 1 := by
      have havg := mapsTo_krasnoselskiiAvg (convex_Icc (0 : ℝ) 1) hf_maps
        (inv_one_add_rpow_mem_Icc hα0.le ht) (hx_maps ht)
      simpa only [krasnoselskiiAvg_real_apply, y, θ] using havg
    refine (abs_unitIntervalProj_sub_le_of_mem_Icc hyt (e t)).trans ?_
    have hden : 0 < 1 + t ^ 2 := by positivity
    dsimp [e]
    rw [abs_mul, abs_of_nonneg hA, abs_div, abs_of_pos hden]
    calc
      A * (|Real.sin t| / (1 + t ^ 2)) ≤ A * (1 / (1 + t ^ 2)) := by
        gcongr
        exact Real.abs_sin_le_one t
      _ = A / (1 + t ^ 2) := by ring
  exact continuousMann_tendsto_fixedPoint hf_cont hθ_cont hθ_nonneg hr_cont hx_maps hx_diff hx_cmp
    (not_exists_tendsto_integral_inv_one_add_rpow hα1)
    (exists_tendsto_integral_of_abs_le_div_one_add_sq hr_cont hr_bound)

/-- Uniqueness of solutions to the continuous projected system `(N1)` when $f$ is Lipschitz on
$[0, 1]$: any two $[0, 1]$-valued differentiable solutions sharing the same initial datum coincide
on $[0, \infty)$. -/
theorem continuousProjectedMann_eqOn_Ici_of_lipschitzOnWith {f x₁ x₂ : ℝ → ℝ} {K : NNReal}
    (hf_lip : LipschitzOnWith K f (Icc 0 1)) {α A : ℝ} (hα : 0 ≤ α)
    (hx₁_maps : MapsTo x₁ (Ici 0) (Icc 0 1)) (hx₂_maps : MapsTo x₂ (Ici 0) (Icc 0 1))
    (hx₁_diff : DifferentiableOn ℝ x₁ (Ici 0)) (hx₂_diff : DifferentiableOn ℝ x₂ (Ici 0))
    (hx₁_ode : ∀ t ∈ Ici (0 : ℝ),
      derivWithin x₁ (Ici 0) t + x₁ t =
        unitIntervalProj ((1 - 1 / (1 + t) ^ α) * x₁ t +
          (1 / (1 + t) ^ α) * f (x₁ t) + A * (Real.sin t / (1 + t ^ 2))))
    (hx₂_ode : ∀ t ∈ Ici (0 : ℝ),
      derivWithin x₂ (Ici 0) t + x₂ t =
        unitIntervalProj ((1 - 1 / (1 + t) ^ α) * x₂ t +
          (1 / (1 + t) ^ α) * f (x₂ t) + A * (Real.sin t / (1 + t ^ 2))))
    (hinit : x₁ 0 = x₂ 0) :
    EqOn x₁ x₂ (Ici 0) := by
  let θ : ℝ → ℝ := fun t ↦ 1 / (1 + t) ^ α
  let e : ℝ → ℝ := fun t ↦ A * (Real.sin t / (1 + t ^ 2))
  let g : ℝ → ℝ → ℝ := fun t z ↦
    -z + unitIntervalProj ((1 - θ t) * z + θ t * f (unitIntervalProj z) + e t)
  have hg_lip : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ, |g t u - g t v| ≤ (2 + (K : ℝ)) * |u - v| := by
    intro t ht u v
    have hθ := inv_one_add_rpow_mem_Icc hα ht
    have hproj := abs_unitIntervalProj_sub_le
      ((1 - θ t) * u + θ t * f (unitIntervalProj u) + e t)
      ((1 - θ t) * v + θ t * f (unitIntervalProj v) + e t)
    have hf_sub : |f (unitIntervalProj u) - f (unitIntervalProj v)| ≤ (K : ℝ) * |u - v| := by
      have h1 := hf_lip.dist_le_mul (unitIntervalProj u) (unitIntervalProj_mem_Icc u)
        (unitIntervalProj v) (unitIntervalProj_mem_Icc v)
      simp only [Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (abs_unitIntervalProj_sub_le u v) K.coe_nonneg)
    have hdiff : ((1 - θ t) * u + θ t * f (unitIntervalProj u) + e t) -
        ((1 - θ t) * v + θ t * f (unitIntervalProj v) + e t) =
        (1 - θ t) * (u - v) + θ t * (f (unitIntervalProj u) - f (unitIntervalProj v)) := by ring
    have hinner : |(1 - θ t) * (u - v) + θ t * (f (unitIntervalProj u) - f (unitIntervalProj v))| ≤
        (1 + (K : ℝ)) * |u - v| := by
      calc
        |(1 - θ t) * (u - v) + θ t * (f (unitIntervalProj u) - f (unitIntervalProj v))|
            ≤ |(1 - θ t) * (u - v)| + |θ t * (f (unitIntervalProj u) - f (unitIntervalProj v))| :=
              abs_add_le _ _
        _ = (1 - θ t) * |u - v| + θ t * |f (unitIntervalProj u) - f (unitIntervalProj v)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
        _ ≤ 1 * |u - v| + 1 * ((K : ℝ) * |u - v|) := by
              have h1 : (1 - θ t) * |u - v| ≤ 1 * |u - v| :=
                mul_le_mul_of_nonneg_right (by linarith [hθ.1]) (abs_nonneg _)
              have h2 : θ t * |f (unitIntervalProj u) - f (unitIntervalProj v)| ≤
                  1 * ((K : ℝ) * |u - v|) :=
                mul_le_mul hθ.2 hf_sub (abs_nonneg _) zero_le_one
              linarith
        _ = (1 + (K : ℝ)) * |u - v| := by ring
    have hg_eq : g t u - g t v = -(u - v) +
        (unitIntervalProj ((1 - θ t) * u + θ t * f (unitIntervalProj u) + e t) -
         unitIntervalProj ((1 - θ t) * v + θ t * f (unitIntervalProj v) + e t)) := by
      dsimp [g]; ring
    rw [hg_eq]
    calc
      |-(u - v) +
          (unitIntervalProj ((1 - θ t) * u + θ t * f (unitIntervalProj u) + e t) -
           unitIntervalProj ((1 - θ t) * v + θ t * f (unitIntervalProj v) + e t))|
          ≤ |-(u - v)| +
            |unitIntervalProj ((1 - θ t) * u + θ t * f (unitIntervalProj u) + e t) -
             unitIntervalProj ((1 - θ t) * v + θ t * f (unitIntervalProj v) + e t)| :=
            abs_add_le _ _
      _ ≤ |u - v| + (1 + (K : ℝ)) * |u - v| := by
            rw [abs_neg]; linarith [hproj, hdiff ▸ hinner]
      _ = (2 + (K : ℝ)) * |u - v| := by ring
  intro t ht
  set T : ℝ := max t 1
  have hT_ge : t ≤ T := le_max_left t 1
  have hlosl : ODE.IsLocallyOneSidedLipschitzOn g 0 T := by
    rw [ODE.isLocallyOneSidedLipschitzOn_iff]
    intro U _
    refine ⟨2 + (K : ℝ), fun s hs ↦ ?_⟩
    rw [ODE.isOneSidedLipschitzOn_iff_inner_sub_left]
    intro u _ v _
    have hprod : inner ℝ (u - v) (g s u - g s v) ≤ ‖u - v‖ * ‖g s u - g s v‖ :=
      real_inner_le_norm (u - v) (g s u - g s v)
    simp only [Real.norm_eq_abs] at hprod ⊢
    have hlip := hg_lip s hs.1 u v
    nlinarith [abs_nonneg (u - v)]
  have hderiv : ∀ (x : ℝ → ℝ), MapsTo x (Ici 0) (Icc 0 1) → DifferentiableOn ℝ x (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), derivWithin x (Ici 0) s + x s =
        unitIntervalProj ((1 - θ s) * x s + θ s * f (x s) + e s)) →
      ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt x (g s (x s)) (Ici s) s := by
    intro x hxm hxd hxo s hs
    have hhd : HasDerivWithinAt x (derivWithin x (Ici 0) s) (Ici 0) s :=
      (hxd s hs.1).hasDerivWithinAt
    have hval : derivWithin x (Ici 0) s = g s (x s) := by
      have h1 := hxo s hs.1
      dsimp [g]
      rw [unitIntervalProj_of_mem_Icc (hxm hs.1)]
      linarith
    rw [hval] at hhd
    exact hhd.mono (Ici_subset_Ici.mpr hs.1)
  have heq := ODE.solution_unique_of_isLocallyOneSidedLipschitzOn hlosl
    (hx₁_diff.continuousOn.mono fun s hs ↦ hs.1)
    (hx₂_diff.continuousOn.mono fun s hs ↦ hs.1)
    (hderiv x₁ hx₁_maps hx₁_diff hx₁_ode)
    (hderiv x₂ hx₂_maps hx₂_diff hx₂_ode) hinit
  exact heq ⟨ht, hT_ge⟩

/-- Section 4 continuous projected benchmark (`GJM_2026.tex`, Section 4): for `sec4PiecewiseMap`,
every $\alpha \in (0, 1]$, $A \ge 0$, and $x_0 \in [0, 1]$ (in particular $x_0 = \frac{1}{2}$),
the projected differential system `(N1)` admits a unique $[0, 1]$-valued differentiable solution
$x : [0, \infty) \to [0, 1]$ (which is $C^1([0, \infty))$), and $x(t)$ converges as $t \to \infty$
to one of the three fixed points $\{\frac{1}{6}, \frac{1}{3}, \frac{3}{5}\}$. -/
theorem sec4ContinuousProjectedMann_existsUnique_tendsto_fixedPoint
    {α A x₀ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hA : 0 ≤ A) (hx₀ : x₀ ∈ Icc 0 1) :
    ∃ x : ℝ → ℝ,
      x 0 = x₀ ∧
      MapsTo x (Ici 0) (Icc 0 1) ∧
      ContDiffOn ℝ 1 x (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        derivWithin x (Ici 0) t + x t =
          unitIntervalProj ((1 - 1 / (1 + t) ^ α) * x t +
            (1 / (1 + t) ^ α) * sec4PiecewiseMap (x t) + A * (Real.sin t / (1 + t ^ 2)))) ∧
      (∀ y : ℝ → ℝ, y 0 = x₀ → MapsTo y (Ici 0) (Icc 0 1) → DifferentiableOn ℝ y (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          derivWithin y (Ici 0) t + y t =
            unitIntervalProj ((1 - 1 / (1 + t) ^ α) * y t +
              (1 / (1 + t) ^ α) * sec4PiecewiseMap (y t) + A * (Real.sin t / (1 + t ^ 2)))) →
        EqOn y x (Ici 0)) ∧
      (∃ p ∈ ({1 / 6, 1 / 3, 3 / 5} : Set ℝ), Tendsto x atTop (𝓝 p)) := by
  obtain ⟨x, _, hx0, hx_maps, hx_c1, _, hx_ode, _, _⟩ := exists_continuousProjectedMann_solution
    continuousOn_sec4PiecewiseMap mapsTo_sec4PiecewiseMap hα0.le hA hx₀
  have hx_diff : DifferentiableOn ℝ x (Ici 0) := hx_c1.differentiableOn (by norm_num)
  obtain ⟨p, hp_mem, hfp, hlim⟩ := continuousProjectedMann_tendsto_fixedPoint
    continuousOn_sec4PiecewiseMap mapsTo_sec4PiecewiseMap hα0 hα1 hA hx_maps hx_diff hx_ode
  have hp_set : p ∈ fixedPointsOn (Icc 0 1) sec4PiecewiseMap := ⟨hp_mem, hfp⟩
  rw [fixedPointsOn_sec4PiecewiseMap] at hp_set
  refine ⟨x, hx0, hx_maps, hx_c1, hx_ode, ?_, ⟨p, hp_set, hlim⟩⟩
  intro y hy0 hy_maps hy_diff hy_ode
  exact continuousProjectedMann_eqOn_Ici_of_lipschitzOnWith
    (lipschitzWith_sec4PiecewiseMap.lipschitzOnWith (s := Icc 0 1))
    hα0.le hy_maps hx_maps hy_diff hx_diff hy_ode hx_ode (hy0.trans hx0.symm)

end ContinuousProjectedSystem

end Papers.arxiv_2504_16154
