module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Schadt, "Stable Spectral-Volume
   Methods", arXiv:2502.07055, https://arxiv.org/abs/2502.07055. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytical Benchmarks, Entropy Pairs, and Exact Reference Solutions

Formalization of Section 1.6 and Section 3 of Lena Schadt, *Stable Spectral-Volume Methods*
(`arXiv:2502.07055`):

1. **Linear advection benchmark** (`main.tex:440-452`, `966-985`): flux $f(u) = v u$, quadratic
   entropy $U(u) = \frac{1}{2} u^2$, entropy flux $F(u) = \frac{1}{2} v u^2$, proof of
   `MeasureTheory.IsLaxConvexEntropyPairOn`, classical PDE satisfaction
   $\partial_t u + v \partial_x u = 0$ for $u(x, t) = u_0(x - v t)$, rectangular initial profile
   on $[0, 1]$, and exact periodic return at $t = 1$ for $v = 1$.
2. **Inviscid Burgers' equation benchmark** (`main.tex:1010-1053`): flux $f(u) = \frac{1}{2} u^2$,
   quadratic entropy $U(u) = \frac{1}{2} u^2$, cubic entropy flux $F(u) = \frac{1}{3} u^3$, proof
   of `MeasureTheory.IsLaxConvexEntropyPairOn`, sinusoidal shock initial data
   $u_0(x) = \sin(\pi x)$, Riemann rarefaction initial data, time-dependent rarefaction fan
   $u(x, t)$, and piecewise-linear profile at $t = 1/2$ (Eq. (3.9)), proving classical
   Burgers PDE satisfaction inside the rarefaction fan.
3. **1D Compressible Euler equations, shock-tube data, and smooth density-wave benchmark**
   (`main.tex:1074-1128`, `1180-1204`, Eq. (3.10) and Sections 3.3–3.4):
   conservative state $u = (\rho, \rho v, E)^\top \in \mathrm{Fin}\; 3 \to \mathbb{R}$, ideal-gas
   pressure $p$, Euler flux $f_\gamma(u)$, physical entropy pair $(U, F)$, Sod and Lax shock-tube
   initial states (Section 3.3), exact traveling density wave (Section 3.4), classical PDE
   satisfaction for any $C^1$ nonvanishing profile $\psi$ and $\gamma \ne 1$, and specialization to
   the Gaussian density bump $\psi(x) = 1 + e^{-(x - 5)^2 / 2}$ with $v_c = 1, p_c = 1$
   (Section 3.4).

## Main declarations

- `Papers.arxiv_2502_07055`: `advectionFlux`, `advectionEntropy`, `advectionEntropyFlux`,
  `advectionRectInit`, `isLaxConvexEntropyPairOn_advection`, `advectionTravelingWave`,
  `advectionTravelingWave_isClassicalSolution`, `advectionPeriodicRect`,
  `advectionPeriodicRect_at_one`, `burgersFlux`, `burgersEntropy`, `burgersEntropyFlux`,
  `isLaxConvexEntropyPairOn_burgers`, `burgersSinInit`, `burgersRarefactionInit`,
  `burgersRarefactionWave`, `burgersRarefactionProfile`, `burgersRarefactionWave_half_eq_profile`,
  `burgersRarefactionWave_isClassicalSolution`, `eulerPressure`, `eulerFlux`,
  `eulerPhysicalEntropy`, `eulerPhysicalEntropyFlux`, `sodShockTubeInit`, `laxShockTubeInit`,
  `eulerDensityWaveState`, `eulerDensityWave_isClassicalSolution`, `gaussianDensityBump`,
  `gaussianDensityProfile`, `eulerGaussianBumpWave`, `eulerGaussianBumpWave_isClassicalSolution`.

## Source correspondence

- `main.tex` (`arXiv:2502.07055`, Sections 1.6 and 3):
  - Section 1.6 (`main.tex:440-452`) & Section 3.1 (`main.tex:966-985`): linear advection
    definitions, entropy pair, traveling-wave PDE, and periodic return at $t = 1$.
  - Section 3.2 (`main.tex:1010-1053`, Eq. (3.9)): Burgers' flux, entropy pair, and
    rarefaction wave solution.
  - Section 3.3 (`main.tex:1074-1128`, Eq. (3.10)): 1D Euler flux, physical entropy pair, and
    Sod/Lax shock-tube initial conditions.
  - Section 3.4 (`main.tex:1180-1204`): traveling density wave and Gaussian density-bump
    convergence reference solution.
-/

public section

namespace Papers.arxiv_2502_07055

private lemma hasDerivAt_halfSq (u : ℝ) : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) u u :=
  ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

private lemma contDiffOn_halfSq : ContDiffOn ℝ 2 (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) Set.univ :=
  (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn

private lemma hessian_nonneg_halfSq (u w : ℝ) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2)) u w w := by
  have hdf : fderiv ℝ (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) =
      fun z : ℝ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) z := by
    ext z
    rw [(hasDerivAt_halfSq z).hasFDerivAt.fderiv]
    rfl
  have h2 : HasFDerivAt (fderiv ℝ (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2))
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)) u := by
    rw [hdf]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
  rw [h2.fderiv]
  exact mul_self_nonneg w

/-! ### 1. Linear Advection Benchmark -/

section LinearAdvection

/-- Linear advection flux $f(u) = v u$ (`main.tex:440`). -/
@[expose] def advectionFlux (v u : ℝ) : ℝ := v * u

theorem advectionFlux_def (v : ℝ) : advectionFlux v = fun u ↦ v * u := rfl
@[simp, grind =] theorem advectionFlux_apply (v u : ℝ) : advectionFlux v u = v * u := rfl

/-- Quadratic entropy $U(u) = \frac{1}{2} u^2$ for linear advection (`main.tex:979`). -/
@[expose] noncomputable def advectionEntropy (u : ℝ) : ℝ := (1 / 2 : ℝ) * u ^ 2

theorem advectionEntropy_def : advectionEntropy = fun u ↦ (1 / 2 : ℝ) * u ^ 2 := rfl
@[simp, grind =] theorem advectionEntropy_apply (u : ℝ) :
    advectionEntropy u = (1 / 2 : ℝ) * u ^ 2 := rfl

/-- Quadratic entropy flux $F(u) = \frac{1}{2} v u^2$ for linear advection (`main.tex:984`). -/
@[expose] noncomputable def advectionEntropyFlux (v u : ℝ) : ℝ := (1 / 2 : ℝ) * v * u ^ 2

theorem advectionEntropyFlux_def (v : ℝ) :
    advectionEntropyFlux v = fun u ↦ (1 / 2 : ℝ) * v * u ^ 2 := rfl
@[simp, grind =] theorem advectionEntropyFlux_apply (v u : ℝ) :
    advectionEntropyFlux v u = (1 / 2 : ℝ) * v * u ^ 2 := rfl

/-- Rectangular initial profile $u_0(x) = 1$ on $[1/4, 3/4]$ and $0$ otherwise
(`main.tex:446`, `970`). -/
@[expose] noncomputable def advectionRectInit (x : ℝ) : ℝ :=
  if 1 / 4 ≤ x ∧ x ≤ 3 / 4 then 1 else 0

theorem advectionRectInit_def :
    advectionRectInit = fun x ↦ if 1 / 4 ≤ x ∧ x ≤ 3 / 4 then 1 else 0 := rfl
@[simp, grind =] theorem advectionRectInit_apply (x : ℝ) :
    advectionRectInit x = if 1 / 4 ≤ x ∧ x ≤ 3 / 4 then 1 else 0 := rfl

/-- `(advectionEntropy, advectionEntropyFlux v)` is a convex Lax entropy--entropy flux pair for
linear advection `advectionFlux v` on $\mathbb{R}$. -/
theorem isLaxConvexEntropyPairOn_advection (v : ℝ) :
    MeasureTheory.IsLaxConvexEntropyPairOn Set.univ
      (advectionFlux v) advectionEntropy (advectionEntropyFlux v) := by
  refine ⟨isOpen_univ, contDiffOn_halfSq,
    (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn, fun u _ ↦ ?_,
    fun u _ ↦ hessian_nonneg_halfSq u⟩
  have hf : HasDerivAt (advectionFlux v) v u :=
    ((hasDerivAt_id u).const_mul v).congr_deriv (by simp)
  have hη : HasDerivAt advectionEntropy u u := hasDerivAt_halfSq u
  have hq : HasDerivAt (advectionEntropyFlux v) (v * u) u :=
    ((hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * v)).congr_deriv (by simp; ring)
  refine ⟨hf.differentiableAt, hη.differentiableAt, hq.differentiableAt, fun w ↦ ?_⟩
  rw [hq.hasFDerivAt.fderiv, hf.hasFDerivAt.fderiv, hη.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- Exact traveling-wave solution $u(x, t) = u_0(x - v t)$ of the linear advection equation. -/
@[expose] def advectionTravelingWave (u₀ : ℝ → ℝ) (v x t : ℝ) : ℝ := u₀ (x - v * t)

theorem advectionTravelingWave_def (u₀ : ℝ → ℝ) (v : ℝ) :
    advectionTravelingWave u₀ v = fun x t ↦ u₀ (x - v * t) := rfl
@[simp, grind =] theorem advectionTravelingWave_apply (u₀ : ℝ → ℝ) (v x t : ℝ) :
    advectionTravelingWave u₀ v x t = u₀ (x - v * t) := rfl

/-- Classical PDE satisfaction $\partial_t u(x, t) + v \partial_x u(x, t) = 0$ for the linear
advection traveling wave $u(x, t) = u_0(x - v t)$. -/
theorem advectionTravelingWave_isClassicalSolution {u₀ : ℝ → ℝ} {v x t : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (x - v * t)) :
    deriv (fun s ↦ advectionTravelingWave u₀ v x s) t +
      v * deriv (fun y ↦ advectionTravelingWave u₀ v y t) x = 0 := by
  have ht : HasDerivAt (fun s ↦ advectionTravelingWave u₀ v x s)
      (deriv u₀ (x - v * t) * (-v)) t := by
    have harg : HasDerivAt (fun s ↦ x - v * s) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub x
    simpa [advectionTravelingWave, Function.comp_def] using hu₀.hasDerivAt.comp t harg
  have hx : HasDerivAt (fun y ↦ advectionTravelingWave u₀ v y t)
      (deriv u₀ (x - v * t)) x := by
    have harg : HasDerivAt (fun y ↦ y - v * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (v * t)
    simpa [advectionTravelingWave, Function.comp_def] using hu₀.hasDerivAt.comp x harg
  rw [ht.deriv, hx.deriv]
  ring

/-- Period-1 traveling-wave solution for the rectangular initial profile at unit speed $v = 1$. -/
@[expose] noncomputable def advectionPeriodicRect (x t : ℝ) : ℝ :=
  advectionRectInit (Int.fract (x - t))

theorem advectionPeriodicRect_def :
    advectionPeriodicRect = fun x t ↦ advectionRectInit (Int.fract (x - t)) := rfl
@[simp, grind =] theorem advectionPeriodicRect_apply (x t : ℝ) :
    advectionPeriodicRect x t = advectionRectInit (Int.fract (x - t)) := rfl

/-- Periodic invariance `advectionPeriodicRect x 1 = advectionPeriodicRect x 0` after one full
period (`main.tex:452`, `986`). -/
theorem advectionPeriodicRect_one_eq_zero (x : ℝ) :
    advectionPeriodicRect x 1 = advectionPeriodicRect x 0 := by
  have hfract : Int.fract (x - 1) = Int.fract (x - 0) := by simp
  simp [advectionPeriodicRect, hfract]

/-- Exact return to the initial profile `advectionRectInit x` on $[0, 1]$ at $t = 1$ for $v = 1$
(`main.tex:452`, `986`). -/
theorem advectionPeriodicRect_at_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    advectionPeriodicRect x 1 = advectionRectInit x := by
  rw [advectionPeriodicRect_one_eq_zero, advectionPeriodicRect_apply, sub_zero]
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · rw [Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]
  · simp [advectionRectInit]; norm_num

end LinearAdvection

/-! ### 2. Inviscid Burgers' Equation Benchmark -/

section BurgersBenchmark

/-- Inviscid Burgers flux $f(u) = \frac{1}{2} u^2$ (`main.tex:1019`). -/
@[expose] noncomputable def burgersFlux (u : ℝ) : ℝ := (1 / 2 : ℝ) * u ^ 2

theorem burgersFlux_def : burgersFlux = fun u ↦ (1 / 2 : ℝ) * u ^ 2 := rfl
@[simp, grind =] theorem burgersFlux_apply (u : ℝ) : burgersFlux u = (1 / 2 : ℝ) * u ^ 2 := rfl

/-- Quadratic entropy $U(u) = \frac{1}{2} u^2$ for Burgers' equation (`main.tex:1017`). -/
@[expose] noncomputable def burgersEntropy (u : ℝ) : ℝ := (1 / 2 : ℝ) * u ^ 2

theorem burgersEntropy_def : burgersEntropy = fun u ↦ (1 / 2 : ℝ) * u ^ 2 := rfl
@[simp, grind =] theorem burgersEntropy_apply (u : ℝ) :
    burgersEntropy u = (1 / 2 : ℝ) * u ^ 2 := rfl

/-- Cubic entropy flux $F(u) = \frac{1}{3} u^3$ for Burgers' equation (`main.tex:1021`). -/
@[expose] noncomputable def burgersEntropyFlux (u : ℝ) : ℝ := (1 / 3 : ℝ) * u ^ 3

theorem burgersEntropyFlux_def : burgersEntropyFlux = fun u ↦ (1 / 3 : ℝ) * u ^ 3 := rfl
@[simp, grind =] theorem burgersEntropyFlux_apply (u : ℝ) :
    burgersEntropyFlux u = (1 / 3 : ℝ) * u ^ 3 := rfl

/-- `(burgersEntropy, burgersEntropyFlux)` is a convex Lax entropy--entropy flux pair for
inviscid Burgers' equation on $\mathbb{R}$. -/
theorem isLaxConvexEntropyPairOn_burgers :
    MeasureTheory.IsLaxConvexEntropyPairOn Set.univ
      burgersFlux burgersEntropy burgersEntropyFlux := by
  refine ⟨isOpen_univ, contDiffOn_halfSq,
    (contDiff_const.mul (contDiff_id.pow 3)).contDiffOn, fun u _ ↦ ?_,
    fun u _ ↦ hessian_nonneg_halfSq u⟩
  have hf : HasDerivAt burgersFlux u u := hasDerivAt_halfSq u
  have hη : HasDerivAt burgersEntropy u u := hasDerivAt_halfSq u
  have hq : HasDerivAt burgersEntropyFlux (u ^ 2) u :=
    ((hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ)).congr_deriv (by simp)
  refine ⟨hf.differentiableAt, hη.differentiableAt, hq.differentiableAt, fun w ↦ ?_⟩
  rw [hq.hasFDerivAt.fderiv, hf.hasFDerivAt.fderiv, hη.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- Sinusoidal shock-formation initial condition $u_0(x) = \sin(\pi x)$ on $[0, 2]$
(`main.tex:1026`). -/
@[expose] noncomputable def burgersSinInit (x : ℝ) : ℝ := Real.sin (Real.pi * x)

/-- Riemann rarefaction initial condition $u_0(x) = -1$ for $x \le 1$ and $1$ otherwise
(`main.tex:1038`). -/
@[expose] noncomputable def burgersRarefactionInit (x : ℝ) : ℝ := if x ≤ 1 then -1 else 1

theorem burgersRarefactionInit_def :
    burgersRarefactionInit = fun x ↦ if x ≤ 1 then -1 else 1 := rfl
@[simp, grind =] theorem burgersRarefactionInit_apply (x : ℝ) :
    burgersRarefactionInit x = if x ≤ 1 then -1 else 1 := rfl

/-- Time-dependent rarefaction fan solution $u(x, t)$ of Burgers' equation emanating from $x = 1$:
$-1$ for $x \le 1 - t$, $(x - 1) / t$ for $1 - t < x \le 1 + t$, and $1$ for $1 + t < x$. -/
@[expose] noncomputable def burgersRarefactionWave (x t : ℝ) : ℝ :=
  if x ≤ 1 - t then -1 else if x ≤ 1 + t then (x - 1) / t else 1

theorem burgersRarefactionWave_def :
    burgersRarefactionWave = fun x t ↦
      if x ≤ 1 - t then -1 else if x ≤ 1 + t then (x - 1) / t else 1 := rfl
@[simp, grind =] theorem burgersRarefactionWave_apply (x t : ℝ) :
    burgersRarefactionWave x t =
      if x ≤ 1 - t then -1 else if x ≤ 1 + t then (x - 1) / t else 1 := rfl

/-- Piecewise-linear rarefaction profile at $t = 1/2$ (Eq. (3.9), `main.tex:1047-1053`):
$-1$ for $x \le 1/2$, $2x - 2$ for $1/2 < x \le 3/2$, and $1$ otherwise. -/
@[expose] noncomputable def burgersRarefactionProfile (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then -1 else if x ≤ 3 / 2 then 2 * x - 2 else 1

theorem burgersRarefactionProfile_def :
    burgersRarefactionProfile = fun x ↦
      if x ≤ 1 / 2 then -1 else if x ≤ 3 / 2 then 2 * x - 2 else 1 := rfl
@[simp, grind =] theorem burgersRarefactionProfile_apply (x : ℝ) :
    burgersRarefactionProfile x =
      if x ≤ 1 / 2 then -1 else if x ≤ 3 / 2 then 2 * x - 2 else 1 := rfl

/-- At $t = 0$, `burgersRarefactionWave` coincides with `burgersRarefactionInit`. -/
theorem burgersRarefactionWave_zero (x : ℝ) :
    burgersRarefactionWave x 0 = burgersRarefactionInit x := by
  simp only [burgersRarefactionWave, burgersRarefactionInit, sub_zero, add_zero]
  split_ifs <;> rfl

/-- At $t = 1/2$, `burgersRarefactionWave` equals `burgersRarefactionProfile` (Eq. (3.9)). -/
theorem burgersRarefactionWave_half_eq_profile (x : ℝ) :
    burgersRarefactionWave x (1 / 2) = burgersRarefactionProfile x := by
  simp only [burgersRarefactionWave, burgersRarefactionProfile]
  norm_num [div_eq_mul_inv]
  split_ifs <;> ring

private lemma burgersRarefactionWave_eventuallyEq_fan {x t : ℝ} (h1 : 1 - t < x) (h2 : x < 1 + t) :
    (∀ᶠ s in nhds t, burgersRarefactionWave x s = (x - 1) / s) ∧
      (∀ᶠ y in nhds x, burgersRarefactionWave y t = (y - 1) / t) := by
  refine ⟨?_, ?_⟩
  · have ht1 : ∀ᶠ s in nhds t, 1 - s < x :=
      ContinuousAt.eventually_lt (continuous_const.sub continuous_id).continuousAt
        continuousAt_const h1
    have ht2 : ∀ᶠ s in nhds t, x < 1 + s :=
      ContinuousAt.eventually_lt continuousAt_const
        (continuous_const.add continuous_id).continuousAt h2
    filter_upwards [ht1, ht2] with s hs1 hs2
    simp [burgersRarefactionWave, not_le.mpr hs1, le_of_lt hs2]
  · filter_upwards [lt_mem_nhds h1, gt_mem_nhds h2] with y hy1 hy2
    simp [burgersRarefactionWave, not_le.mpr hy1, le_of_lt hy2]

/-- Inside the open rarefaction fan $1 - t < x < 1 + t$ ($t > 0$), `burgersRarefactionWave`
satisfies the classical inviscid Burgers equation
$\partial_t u + \partial_x(\frac{1}{2} u^2) = 0$. -/
theorem burgersRarefactionWave_isClassicalSolution {x t : ℝ} (ht : 0 < t)
    (h1 : 1 - t < x) (h2 : x < 1 + t) :
    deriv (fun s ↦ burgersRarefactionWave x s) t +
      deriv (fun y ↦ burgersFlux (burgersRarefactionWave y t)) x = 0 := by
  obtain ⟨hev_t, hev_x⟩ := burgersRarefactionWave_eventuallyEq_fan h1 h2
  have hdt : HasDerivAt (fun s ↦ (x - 1) / s) (-(x - 1) / t ^ 2) t :=
    ((hasDerivAt_inv (ne_of_gt ht)).const_mul (x - 1)).congr_deriv (by ring)
  have hdx : HasDerivAt (fun y ↦ burgersFlux ((y - 1) / t)) ((x - 1) / t ^ 2) x := by
    have hlin : HasDerivAt (fun y ↦ (y - 1) / t) (1 / t) x :=
      (((hasDerivAt_id x).sub_const 1).div_const t).congr_deriv (by ring)
    refine ((hasDerivAt_halfSq ((x - 1) / t)).comp x hlin).congr_deriv ?_
    ring
  have hev_fx : ∀ᶠ y in nhds x,
      burgersFlux (burgersRarefactionWave y t) = burgersFlux ((y - 1) / t) := by
    filter_upwards [hev_x] with y hy; rw [hy]
  rw [Filter.EventuallyEq.deriv_eq hev_t, hdt.deriv,
    Filter.EventuallyEq.deriv_eq hev_fx, hdx.deriv]
  ring

end BurgersBenchmark

/-! ### 3. Compressible Euler Equations, Shock Tubes, and Density-Wave Convergence -/

section CompressibleEulerBenchmark

/-- Ideal-gas pressure $p(u) = (\gamma - 1)\bigl(E - \frac{1}{2} \frac{(\rho v)^2}{\rho}\bigr)$
in conservative variables $u = (\rho, \rho v, E)^\top$ (Eq. (3.10)). -/
@[expose] noncomputable def eulerPressure (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (u 2 - (1 / 2 : ℝ) * (u 1) ^ 2 / u 0)

theorem eulerPressure_def (γ : ℝ) :
    eulerPressure γ = fun u ↦ (γ - 1) * (u 2 - (1 / 2 : ℝ) * (u 1) ^ 2 / u 0) := rfl
@[simp, grind =] theorem eulerPressure_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPressure γ u = (γ - 1) * (u 2 - (1 / 2 : ℝ) * (u 1) ^ 2 / u 0) := rfl

/-- 1D compressible Euler flux $f_\gamma(u) = (\rho v, \rho v^2 + p, v(E + p))^\top$ in
conservative variables $u = (\rho, \rho v, E)^\top$ (Eq. (3.10)). -/
@[expose] noncomputable def eulerFlux (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, (u 1) ^ 2 / u 0 + eulerPressure γ u, (u 1 / u 0) * (u 2 + eulerPressure γ u)]

theorem eulerFlux_def (γ : ℝ) :
    eulerFlux γ = fun u ↦
      ![u 1, (u 1) ^ 2 / u 0 + eulerPressure γ u, (u 1 / u 0) * (u 2 + eulerPressure γ u)] := rfl
@[simp, grind =] theorem eulerFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u =
      ![u 1, (u 1) ^ 2 / u 0 + eulerPressure γ u, (u 1 / u 0) * (u 2 + eulerPressure γ u)] := rfl

/-- Physical mathematical entropy $U(u) = -\rho \ln(p \rho^{-\gamma})$ (`main.tex:1084`). -/
@[expose] noncomputable def eulerPhysicalEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -u 0 * Real.log (eulerPressure γ u * (u 0) ^ (-γ))

theorem eulerPhysicalEntropy_def (γ : ℝ) :
    eulerPhysicalEntropy γ = fun u ↦ -u 0 * Real.log (eulerPressure γ u * (u 0) ^ (-γ)) := rfl
@[simp, grind =] theorem eulerPhysicalEntropy_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPhysicalEntropy γ u = -u 0 * Real.log (eulerPressure γ u * (u 0) ^ (-γ)) := rfl

/-- Physical entropy flux $F(u) = -\rho v \ln(p \rho^{-\gamma})$ (`main.tex:1084`). -/
@[expose] noncomputable def eulerPhysicalEntropyFlux (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -u 1 * Real.log (eulerPressure γ u * (u 0) ^ (-γ))

theorem eulerPhysicalEntropyFlux_def (γ : ℝ) :
    eulerPhysicalEntropyFlux γ = fun u ↦ -u 1 * Real.log (eulerPressure γ u * (u 0) ^ (-γ)) := rfl
@[simp, grind =] theorem eulerPhysicalEntropyFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPhysicalEntropyFlux γ u = -u 1 * Real.log (eulerPressure γ u * (u 0) ^ (-γ)) := rfl

/-- Conservative state vector $(\rho, \rho v, p / (\gamma - 1) + \frac{1}{2} \rho v^2)^\top$
associated with primitive variables $(\rho, v, p)$ (Eq. (3.10)). -/
@[expose] noncomputable def eulerStateOfPrimitive (γ ρ v p : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2]

theorem eulerStateOfPrimitive_def (γ : ℝ) :
    eulerStateOfPrimitive γ = fun ρ v p ↦
      ![ρ, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2] := rfl
@[simp, grind =] theorem eulerStateOfPrimitive_apply (γ ρ v p : ℝ) :
    eulerStateOfPrimitive γ ρ v p =
      ![ρ, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * v ^ 2] := rfl

/-- Recovering the pressure $p$ from `eulerStateOfPrimitive γ ρ v p` when $\gamma \ne 1$ and
$\rho \ne 0$. -/
theorem eulerPressure_eulerStateOfPrimitive {γ ρ v p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerPressure γ (eulerStateOfPrimitive γ ρ v p) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  suffices (γ - 1) * (p / (γ - 1) + 2⁻¹ * ρ * v ^ 2 - 2⁻¹ * (ρ * v) ^ 2 / ρ) = p by
    simpa [eulerPressure, eulerStateOfPrimitive] using this
  have hkin : (2⁻¹ : ℝ) * (ρ * v) ^ 2 / ρ = (2⁻¹ : ℝ) * ρ * v ^ 2 := by field_simp [hρ]
  rw [hkin]
  field_simp [hγ1]; ring

/-- Evaluating `eulerFlux γ` on `eulerStateOfPrimitive γ ρ v p` when $\gamma \ne 1$ and
$\rho \ne 0$. -/
theorem eulerFlux_eulerStateOfPrimitive {γ ρ v p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFlux γ (eulerStateOfPrimitive γ ρ v p) =
      ![v * ρ, v ^ 2 * ρ + p, (1 / 2 : ℝ) * v ^ 3 * ρ + v * (p / (γ - 1) + p)] := by
  ext r
  fin_cases r <;> simp [eulerFlux, eulerStateOfPrimitive]
  · ring
  · field_simp [hρ]; ring
  · field_simp [hγ, hρ]; ring

/-- Sod shock-tube primitive initial density (Section 3.3, `main.tex:1089`). -/
@[expose] noncomputable def sodShockTubeRho (x : ℝ) : ℝ := if x < 5 then 1 else 0.125

/-- Sod shock-tube primitive initial velocity (Section 3.3, `main.tex:1095`). -/
@[expose] def sodShockTubeVel (_ : ℝ) : ℝ := 0

/-- Sod shock-tube primitive initial pressure (Section 3.3, `main.tex:1101`). -/
@[expose] noncomputable def sodShockTubePressure (x : ℝ) : ℝ := if x < 5 then 1 else 0.1

/-- Sod shock-tube conservative initial condition (Section 3.3, `main.tex:1088-1107`). -/
@[expose] noncomputable def sodShockTubeInit (γ x : ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrimitive γ (sodShockTubeRho x) (sodShockTubeVel x) (sodShockTubePressure x)

/-- Lax shock-tube primitive initial density (Section 3.3, `main.tex:1111`). -/
@[expose] noncomputable def laxShockTubeRho (x : ℝ) : ℝ := if x < 5 then 0.445 else 0.5

/-- Lax shock-tube primitive initial velocity (Section 3.3, `main.tex:1117`). -/
@[expose] noncomputable def laxShockTubeVel (x : ℝ) : ℝ := if x < 5 then 0.698 else 0

/-- Lax shock-tube primitive initial pressure (Section 3.3, `main.tex:1123`). -/
@[expose] noncomputable def laxShockTubePressure (x : ℝ) : ℝ := if x < 5 then 3.528 else 0.571

/-- Lax shock-tube conservative initial condition (Section 3.3, `main.tex:1110-1128`). -/
@[expose] noncomputable def laxShockTubeInit (γ x : ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrimitive γ (laxShockTubeRho x) (laxShockTubeVel x) (laxShockTubePressure x)

/-- Exact traveling density-wave state $(\psi(x - v_c t), \psi(x - v_c t) v_c,
p_c / (\gamma - 1) + \frac{1}{2} \psi(x - v_c t) v_c^2)^\top$ (Section 3.4,
`main.tex:1194-1198`). -/
@[expose] noncomputable def eulerDensityWaveState (γ : ℝ) (ψ : ℝ → ℝ) (vc pc x t : ℝ) :
    Fin 3 → ℝ :=
  ![ψ (x - vc * t), ψ (x - vc * t) * vc,
    pc / (γ - 1) + (1 / 2 : ℝ) * ψ (x - vc * t) * vc ^ 2]

theorem eulerDensityWaveState_def (γ : ℝ) (ψ : ℝ → ℝ) (vc pc : ℝ) :
    eulerDensityWaveState γ ψ vc pc = fun x t ↦
      ![ψ (x - vc * t), ψ (x - vc * t) * vc,
        pc / (γ - 1) + (1 / 2 : ℝ) * ψ (x - vc * t) * vc ^ 2] := rfl

@[simp, grind =] theorem eulerDensityWaveState_apply (γ : ℝ) (ψ : ℝ → ℝ) (vc pc x t : ℝ) :
    eulerDensityWaveState γ ψ vc pc x t =
      ![ψ (x - vc * t), ψ (x - vc * t) * vc,
        pc / (γ - 1) + (1 / 2 : ℝ) * ψ (x - vc * t) * vc ^ 2] := rfl

private lemma eulerDensityWaveState_eq_primitive (γ : ℝ) (ψ : ℝ → ℝ) (vc pc x t : ℝ) :
    eulerDensityWaveState γ ψ vc pc x t =
      eulerStateOfPrimitive γ (ψ (x - vc * t)) vc pc := rfl

/-- Physical entropy evaluation along the traveling density wave when $\gamma \ne 1$ and
$\psi(x - v_c t) \ne 0$. -/
theorem eulerPhysicalEntropy_eulerDensityWaveState {γ : ℝ} (hγ : γ ≠ 1) {ψ : ℝ → ℝ}
    {vc pc x t : ℝ} (hρ : ψ (x - vc * t) ≠ 0) :
    eulerPhysicalEntropy γ (eulerDensityWaveState γ ψ vc pc x t) =
      -ψ (x - vc * t) * Real.log (pc * (ψ (x - vc * t)) ^ (-γ)) := by
  have hp := eulerPressure_eulerStateOfPrimitive (v := vc) (p := pc) hγ hρ
  rw [eulerPhysicalEntropy_apply, eulerDensityWaveState_eq_primitive, hp]
  simp [eulerStateOfPrimitive]

/-- For every $C^1$ profile $\psi : \mathbb{R} \to \mathbb{R}$ with $\psi(x - v_c t) \ne 0$ and
$\gamma \ne 1$, `eulerDensityWaveState γ ψ vc pc` satisfies the exact 1D compressible Euler
conservation law $\partial_t u_r(x, t) + \partial_x (f_\gamma(u(x, t)))_r = 0$ for every
component $r \in \mathrm{Fin}\; 3$ (Section 3.4). -/
theorem eulerDensityWave_isClassicalSolution {γ : ℝ} (hγ : γ ≠ 1) {ψ : ℝ → ℝ}
    {vc pc x t : ℝ} (hψ : DifferentiableAt ℝ ψ (x - vc * t)) (hρ : ψ (x - vc * t) ≠ 0)
    (r : Fin 3) :
    deriv (fun s ↦ eulerDensityWaveState γ ψ vc pc x s r) t +
      deriv (fun y ↦ eulerFlux γ (eulerDensityWaveState γ ψ vc pc y t) r) x = 0 := by
  have hcont : ContinuousAt (fun y ↦ ψ (y - vc * t)) x :=
    hψ.continuousAt.comp (f := fun y ↦ y - vc * t)
      (continuous_id.sub continuous_const).continuousAt
  have hev_ne : ∀ᶠ y in nhds x, ψ (y - vc * t) ≠ 0 := hcont.eventually_ne hρ
  have hdt_base : HasDerivAt (fun s ↦ ψ (x - vc * s)) (deriv ψ (x - vc * t) * (-vc)) t :=
    hψ.hasDerivAt.comp t (by simpa using ((hasDerivAt_id t).const_mul vc).const_sub x)
  have hdx_base : HasDerivAt (fun y ↦ ψ (y - vc * t)) (deriv ψ (x - vc * t)) x := by
    have harg : HasDerivAt (fun y ↦ y - vc * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (vc * t)
    simpa [Function.comp_def] using hψ.hasDerivAt.comp x harg
  fin_cases r
  · change deriv (fun s ↦ eulerDensityWaveState γ ψ vc pc x s 0) t +
      deriv (fun y ↦ eulerFlux γ (eulerDensityWaveState γ ψ vc pc y t) 0) x = 0
    have hdt : HasDerivAt (fun s ↦ eulerDensityWaveState γ ψ vc pc x s 0)
        (deriv ψ (x - vc * t) * (-vc)) t := by simpa [eulerDensityWaveState] using hdt_base
    have hev_f : ∀ᶠ y in nhds x,
        eulerFlux γ (eulerDensityWaveState γ ψ vc pc y t) 0 = vc * ψ (y - vc * t) := by
      filter_upwards [hev_ne] with y hy
      rw [eulerDensityWaveState_eq_primitive, eulerFlux_eulerStateOfPrimitive hγ hy]; simp
    rw [hdt.deriv, Filter.EventuallyEq.deriv_eq hev_f, (hdx_base.const_mul vc).deriv]; ring
  · change deriv (fun s ↦ eulerDensityWaveState γ ψ vc pc x s 1) t +
      deriv (fun y ↦ eulerFlux γ (eulerDensityWaveState γ ψ vc pc y t) 1) x = 0
    have hdt : HasDerivAt (fun s ↦ eulerDensityWaveState γ ψ vc pc x s 1)
        (deriv ψ (x - vc * t) * (-vc) * vc) t := by
      simpa [eulerDensityWaveState] using hdt_base.mul_const vc
    have hev_f : ∀ᶠ y in nhds x,
        eulerFlux γ (eulerDensityWaveState γ ψ vc pc y t) 1 = vc ^ 2 * ψ (y - vc * t) + pc := by
      filter_upwards [hev_ne] with y hy
      rw [eulerDensityWaveState_eq_primitive, eulerFlux_eulerStateOfPrimitive hγ hy]; simp
    rw [hdt.deriv, Filter.EventuallyEq.deriv_eq hev_f,
      ((hdx_base.const_mul (vc ^ 2)).add_const pc).deriv]; ring
  · change deriv (fun s ↦ eulerDensityWaveState γ ψ vc pc x s 2) t +
      deriv (fun y ↦ eulerFlux γ (eulerDensityWaveState γ ψ vc pc y t) 2) x = 0
    have hdt : HasDerivAt (fun s ↦ eulerDensityWaveState γ ψ vc pc x s 2)
        ((1 / 2 : ℝ) * (deriv ψ (x - vc * t) * (-vc)) * vc ^ 2) t := by
      simpa [eulerDensityWaveState] using
        ((hdt_base.const_mul (1 / 2 : ℝ)).mul_const (vc ^ 2)).const_add (pc / (γ - 1))
    have hev_f : ∀ᶠ y in nhds x,
        eulerFlux γ (eulerDensityWaveState γ ψ vc pc y t) 2 =
          (1 / 2 : ℝ) * vc ^ 3 * ψ (y - vc * t) + vc * (pc / (γ - 1) + pc) := by
      filter_upwards [hev_ne] with y hy
      rw [eulerDensityWaveState_eq_primitive, eulerFlux_eulerStateOfPrimitive hγ hy]; simp
    have hdx : HasDerivAt
        (fun y ↦ (1 / 2 : ℝ) * vc ^ 3 * ψ (y - vc * t) + vc * (pc / (γ - 1) + pc))
        ((1 / 2 : ℝ) * vc ^ 3 * deriv ψ (x - vc * t)) x :=
      (hdx_base.const_mul ((1 / 2 : ℝ) * vc ^ 3)).add_const (vc * (pc / (γ - 1) + pc))
    rw [hdt.deriv, Filter.EventuallyEq.deriv_eq hev_f, hdx.deriv]; ring

/-- Gaussian bump perturbation $\varepsilon(x) = e^{-(x - 5)^2 / 2}$ (Section 3.4,
`main.tex:1185`). -/
@[expose] noncomputable def gaussianDensityBump (x : ℝ) : ℝ := Real.exp (-((x - 5) ^ 2 / 2))

theorem gaussianDensityBump_def :
    gaussianDensityBump = fun x ↦ Real.exp (-((x - 5) ^ 2 / 2)) := rfl

@[simp, grind =] theorem gaussianDensityBump_apply (x : ℝ) :
    gaussianDensityBump x = Real.exp (-((x - 5) ^ 2 / 2)) := rfl

/-- Initial Gaussian density profile $\rho_0(x) = 1 + e^{-(x - 5)^2 / 2}$
(Section 3.4, `main.tex:1182`). -/
@[expose] noncomputable def gaussianDensityProfile (x : ℝ) : ℝ := 1 + gaussianDensityBump x

theorem gaussianDensityProfile_def :
    gaussianDensityProfile = fun x ↦ 1 + gaussianDensityBump x := rfl

@[simp, grind =] theorem gaussianDensityProfile_apply (x : ℝ) :
    gaussianDensityProfile x = 1 + gaussianDensityBump x := rfl

/-- Strict positivity of `gaussianDensityProfile` everywhere on $\mathbb{R}$. -/
theorem gaussianDensityProfile_pos (x : ℝ) : 0 < gaussianDensityProfile x := by
  linarith [gaussianDensityProfile_apply x, gaussianDensityBump_apply x,
    Real.exp_pos (-((x - 5) ^ 2 / 2))]

/-- Global differentiability of `gaussianDensityProfile` on $\mathbb{R}$. -/
theorem differentiable_gaussianDensityProfile : Differentiable ℝ gaussianDensityProfile := by
  intro x
  have hpoly : DifferentiableAt ℝ (fun y : ℝ ↦ -((y - 5) ^ 2 / 2)) x :=
    (((differentiableAt_id.sub (differentiableAt_const 5)).pow 2).div_const 2).neg
  exact (differentiableAt_const 1).add (Real.differentiable_exp.differentiableAt.comp x hpoly)

/-- Exact Gaussian density-bump solution of the 1D compressible Euler equations with $v_c = 1$ and
$p_c = 1$ (Section 3.4, `main.tex:1182-1200`). -/
@[expose] noncomputable def eulerGaussianBumpWave (γ x t : ℝ) : Fin 3 → ℝ :=
  eulerDensityWaveState γ gaussianDensityProfile 1 1 x t

theorem eulerGaussianBumpWave_def (γ : ℝ) :
    eulerGaussianBumpWave γ = eulerDensityWaveState γ gaussianDensityProfile 1 1 := rfl

@[simp, grind =] theorem eulerGaussianBumpWave_apply (γ x t : ℝ) :
    eulerGaussianBumpWave γ x t =
      ![1 + Real.exp (-((x - t - 5) ^ 2 / 2)), 1 + Real.exp (-((x - t - 5) ^ 2 / 2)),
        1 / (γ - 1) + (1 / 2 : ℝ) * (1 + Real.exp (-((x - t - 5) ^ 2 / 2)))] := by
  simp [eulerGaussianBumpWave, eulerDensityWaveState, gaussianDensityProfile, gaussianDensityBump]

/-- Specialization of `eulerDensityWave_isClassicalSolution` to the Gaussian density-bump
convergence benchmark (Section 3.4, `main.tex:1181-1204`). -/
theorem eulerGaussianBumpWave_isClassicalSolution {γ : ℝ} (hγ : γ ≠ 1) (x t : ℝ) (r : Fin 3) :
    deriv (fun s ↦ eulerGaussianBumpWave γ x s r) t +
      deriv (fun y ↦ eulerFlux γ (eulerGaussianBumpWave γ y t) r) x = 0 :=
  eulerDensityWave_isClassicalSolution hγ
    (differentiable_gaussianDensityProfile _)
    (ne_of_gt (gaussianDensityProfile_pos _)) r

end CompressibleEulerBenchmark

end Papers.arxiv_2502_07055
