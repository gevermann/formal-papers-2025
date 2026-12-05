module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen M. McGovern, "Adaptive Step
   Selection for a Filtered Implicit Method", arXiv:2504.00405,
   https://arxiv.org/abs/2504.00405, DOI: https://doi.org/10.1007/s10915-025-02861-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Numerical Benchmark ODE Problems for Filtered Implicit Euler (`arxiv-2504.00405`)

Formalization of all four benchmark initial-value and oscillatory differential equation problems
from Section 5 (`\label{sec:numerics}`, lines 346–535) of S. M. McGovern, *Adaptive Step
Selection for a Filtered Implicit Method* (`ex_article.tex`,
`arXiv:2504.00405`), modeled directly on Mathlib's canonical carriers `ℝ`,
`EuclideanSpace ℝ (Fin 2)`, and `EuclideanSpace ℝ (Fin 4)`:

1. **Section 5.1 — Canonical Scalar Model Problem** (`ex_article.tex` lines 350–356):
   Linear autonomous IVP $y' = \lambda y$, $y(0) = 1$, exact exponential solution
   $y(t) = e^{\lambda t}$, specialization $\lambda = 1$, and global IVP uniqueness via the
   integrating factor $y(t) e^{-\lambda t}$.
2. **Section 5.2 — Quasi-Periodic Oscillation Fourth-Order IVP** (`ex_article.tex` lines 413–420):
   Fourth-order linear ODE $x'''' + (\pi^2 + 1) x'' + \pi^2 x = 0$ with initial data
   $(2, 0, -(1 + \pi^2), 0)$, smooth exact solution $x(t) = \cos t + \cos(\pi t)$, equivalent
   first-order vector field and trajectory on `EuclideanSpace ℝ (Fin 4)`, component periods $2\pi$
   and $2$ with irrational period ratio $(2\pi)/2 = \pi$, and proof of non-periodicity for every
   nonzero $T \in \mathbb{R}$.
3. **Section 5.3 — Nonautonomous Stiff Model Problem Analog** (`ex_article.tex` lines 459–466):
   Linear nonautonomous IVP $y' = (\gamma - 2t) y$, $y(0) = 1$, exact solution
   $y(t) = e^{\gamma t - t^2}$, and global IVP uniqueness via the integrating factor
   $y(t) e^{t^2 - \gamma t}$.
4. **Section 5.4 — van der Pol Oscillator and Liénard Hypotheses** (`ex_article.tex`
   lines 496–502): Second-order van der Pol ODE $x'' - \mu(1 - x^2) x' + x = 0$, Liénard damping
   primitive $F(x) = \mu(x^3 / 3 - x)$ and restoring force $g(x) = x$, planar Liénard system on
   `EuclideanSpace ℝ (Fin 2)` with bidirectional trajectory equivalence, unique equilibrium at the
   origin, and complete verification of all classical Liénard theorem hypotheses for every $\mu > 0$
   with threshold $a = \sqrt{3}$.

## Main declarations

All declarations live in the namespace `Papers.arxiv_2504_00405`:

- **Section 5.1 (Model Problem)**: `modelProblemRHS`, `modelProblemRHS_def`,
  `modelProblemRHS_apply`, `modelProblemSol`, `modelProblemSol_def`, `modelProblemSol_apply`,
  `modelProblemSol_zero`, `modelProblemSol_one`, `contDiff_modelProblemSol`,
  `hasDerivAt_modelProblemSol`, `eq_modelProblemSol_iff`.
- **Section 5.2 (Quasi-Periodic Oscillation ODE)**: `quasiPeriodicSol`, `quasiPeriodicSol_def`,
  `quasiPeriodicSol_apply`, `contDiff_quasiPeriodicSol`, `quasiPeriodicSol_zero`,
  `deriv_quasiPeriodicSol`, `deriv_quasiPeriodicSol_zero`, `iteratedDeriv_two_quasiPeriodicSol`,
  `iteratedDeriv_two_quasiPeriodicSol_zero`, `iteratedDeriv_three_quasiPeriodicSol`,
  `iteratedDeriv_three_quasiPeriodicSol_zero`, `iteratedDeriv_four_quasiPeriodicSol`,
  `quasiPeriodicSol_ode`, `quasiPeriodicVecField`, `quasiPeriodicVecField_def`,
  `quasiPeriodicVecField_apply`, `quasiPeriodicCurve`, `quasiPeriodicCurve_def`,
  `quasiPeriodicCurve_apply`, `quasiPeriodicCurve_zero`, `hasDerivAt_quasiPeriodicCurve`,
  `periodic_cos_two_pi`, `periodic_cos_pi_mul_two`, `irrational_quasiPeriodicSol_period_ratio`,
  `not_periodic_quasiPeriodicSol`.
- **Section 5.3 (Nonautonomous Model Problem Analog)**: `nonautoModelRHS`, `nonautoModelRHS_def`,
  `nonautoModelRHS_apply`, `nonautoModelSol`, `nonautoModelSol_def`, `nonautoModelSol_apply`,
  `nonautoModelSol_zero`, `contDiff_nonautoModelSol`, `hasDerivAt_nonautoModelSol`,
  `eq_nonautoModelSol_iff`.
- **Section 5.4 (van der Pol Oscillator & Liénard Hypotheses)**: `vanDerPolPrimitive`,
  `vanDerPolPrimitive_def`, `vanDerPolPrimitive_apply`, `vanDerPolPrimitive_zero`,
  `contDiff_vanDerPolPrimitive`, `hasDerivAt_vanDerPolPrimitive`, `vanDerPolRestoring`,
  `vanDerPolRestoring_def`, `vanDerPolRestoring_apply`, `contDiff_vanDerPolRestoring`,
  `IsVanDerPolSolution`, `isVanDerPolSolution_def`, `isVanDerPolSolution_iff`,
  `vanDerPolLienardField`, `vanDerPolLienardField_def`, `vanDerPolLienardField_apply`,
  `hasDerivAt_lienard_of_isVanDerPolSolution`, `lienard_second_coord_eq_of_hasDerivAt`,
  `isVanDerPolSolution_of_hasDerivAt_lienard`, `isVanDerPolSolution_iff_exists_lienard`,
  `SatisfiesLienardHypotheses`, `satisfiesLienardHypotheses_def`,
  `satisfiesLienardHypotheses_iff`, `satisfiesLienardHypotheses_vanDerPol`,
  `vanDerPolLienardField_eq_zero_iff`.

## Source correspondence

Anchored to `ex_article.tex`, Section 5:

- Section 5.1 (`Model Problem`, lines 350–356): `modelProblemRHS`, `modelProblemSol`,
  `hasDerivAt_modelProblemSol`, `modelProblemSol_zero`, `modelProblemSol_one`,
  `eq_modelProblemSol_iff`.
- Section 5.2 (`Quasi-Periodic Oscillation ODE`, lines 413–420): `quasiPeriodicSol`,
  `contDiff_quasiPeriodicSol`, `quasiPeriodicSol_zero`, `deriv_quasiPeriodicSol_zero`,
  `iteratedDeriv_two_quasiPeriodicSol_zero`, `iteratedDeriv_three_quasiPeriodicSol_zero`,
  `quasiPeriodicSol_ode`, `quasiPeriodicVecField`, `quasiPeriodicCurve`,
  `hasDerivAt_quasiPeriodicCurve`, `periodic_cos_two_pi`, `periodic_cos_pi_mul_two`,
  `irrational_quasiPeriodicSol_period_ratio`, `not_periodic_quasiPeriodicSol`.
- Section 5.3 (`Model Problem Analog`, lines 459–466): `nonautoModelRHS`, `nonautoModelSol`,
  `hasDerivAt_nonautoModelSol`, `nonautoModelSol_zero`, `eq_nonautoModelSol_iff`.
- Section 5.4 (`van der Pol Oscillator`, lines 496–502): `vanDerPolPrimitive`,
  `vanDerPolRestoring`, `IsVanDerPolSolution`, `vanDerPolLienardField`,
  `hasDerivAt_lienard_of_isVanDerPolSolution`, `isVanDerPolSolution_of_hasDerivAt_lienard`,
  `isVanDerPolSolution_iff_exists_lienard`, `SatisfiesLienardHypotheses`,
  `satisfiesLienardHypotheses_vanDerPol`, `vanDerPolLienardField_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_00405

private lemma hasDerivAt_toLp {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t := by
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hf)

private lemma hasDerivAt_proj {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : HasDerivAt u v t) (i : Fin n) :
    HasDerivAt (fun s ↦ u s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu

/-! ### Section 5.1: Canonical Scalar Model Problem -/

section ModelProblem

/-- Right-hand side $f(t, y) = \lambda y$ of the scalar linear test problem $y' = \lambda y$. -/
def modelProblemRHS (lam : ℝ) (_t y : ℝ) : ℝ :=
  lam * y

/-- Definitional unfolding of `modelProblemRHS`. -/
theorem modelProblemRHS_def (lam : ℝ) :
    modelProblemRHS lam = fun _t y ↦ lam * y :=
  rfl

/-- Evaluation of `modelProblemRHS` at any time and state. -/
@[simp, grind =]
theorem modelProblemRHS_apply (lam t y : ℝ) :
    modelProblemRHS lam t y = lam * y :=
  rfl

/-- Exact analytic solution $y(t) = e^{\lambda t}$ to the scalar model problem IVP. -/
noncomputable def modelProblemSol (lam t : ℝ) : ℝ :=
  Real.exp (lam * t)

/-- Definitional unfolding of `modelProblemSol`. -/
theorem modelProblemSol_def (lam : ℝ) :
    modelProblemSol lam = fun t ↦ Real.exp (lam * t) :=
  rfl

/-- Pointwise evaluation of `modelProblemSol`. -/
@[grind =]
theorem modelProblemSol_apply (lam t : ℝ) :
    modelProblemSol lam t = Real.exp (lam * t) :=
  rfl

/-- Initial condition $y(0) = 1$ for `modelProblemSol`. -/
@[simp, grind =]
theorem modelProblemSol_zero (lam : ℝ) :
    modelProblemSol lam 0 = 1 := by
  simp [modelProblemSol_apply]

/-- Specialization of `modelProblemSol` at $\lambda = 1$: $y(t) = e^t$. -/
theorem modelProblemSol_one (t : ℝ) :
    modelProblemSol 1 t = Real.exp t := by
  simp [modelProblemSol_apply]

/-- Smoothness (`C^∞`/`ω`) of `modelProblemSol lam` on `ℝ`. -/
theorem contDiff_modelProblemSol (lam : ℝ) :
    ContDiff ℝ ⊤ (modelProblemSol lam) := by
  rw [modelProblemSol_def]
  exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- The exact solution `modelProblemSol lam` satisfies $y'(t) = \lambda y(t)$ for all $t$. -/
theorem hasDerivAt_modelProblemSol (lam t : ℝ) :
    HasDerivAt (modelProblemSol lam) (modelProblemRHS lam t (modelProblemSol lam t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  simpa [modelProblemSol_def, modelProblemRHS_apply, mul_comm] using hd.exp

/-- Global IVP uniqueness for the scalar model problem: a globally differentiable function
`y : ℝ → ℝ` satisfies $y'(t) = \lambda y(t)$ everywhere and $y(0) = 1$ if and only if
$y = \mathrm{modelProblemSol}\,\lambda$. -/
theorem eq_modelProblemSol_iff {lam : ℝ} {y : ℝ → ℝ} (hy : Differentiable ℝ y) :
    ((∀ t : ℝ, deriv y t = lam * y t) ∧ y 0 = 1) ↔ y = modelProblemSol lam := by
  constructor
  · rintro ⟨hode, hy0⟩
    let g : ℝ → ℝ := fun t ↦ y t * Real.exp (-lam * t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
          (Real.exp (-lam * t) * (-lam)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-lam)).exp
      have hmul := (hy t).hasDerivAt.mul hexp
      convert hmul using 1
      rw [hode t]
      ring
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
    have hg_zero : ∀ t : ℝ, deriv g t = 0 := fun t ↦ (hg_deriv t).deriv
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ is_const_of_deriv_eq_zero hg_diff hg_zero t 0
    ext t
    have hgt : y t * Real.exp (-lam * t) = 1 := by
      simpa [g, hy0] using hg_const t
    calc
      y t = (y t * Real.exp (-lam * t)) * Real.exp (lam * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      _ = modelProblemSol lam t := by
        rw [hgt, one_mul, modelProblemSol_apply]
  · rintro rfl
    refine ⟨fun t ↦ ?_, modelProblemSol_zero lam⟩
    simpa [modelProblemRHS_apply] using (hasDerivAt_modelProblemSol lam t).deriv

end ModelProblem

/-! ### Section 5.2: Quasi-Periodic Oscillation Fourth-Order IVP -/

section QuasiPeriodic

/-- Exact solution $x(t) = \cos t + \cos(\pi t)$ to the fourth-order quasi-periodic
oscillation initial-value problem. -/
noncomputable def quasiPeriodicSol (t : ℝ) : ℝ :=
  Real.cos t + Real.cos (Real.pi * t)

/-- Definitional unfolding of `quasiPeriodicSol`. -/
theorem quasiPeriodicSol_def :
    quasiPeriodicSol = fun t ↦ Real.cos t + Real.cos (Real.pi * t) :=
  rfl

/-- Pointwise evaluation of `quasiPeriodicSol`. -/
@[grind =]
theorem quasiPeriodicSol_apply (t : ℝ) :
    quasiPeriodicSol t = Real.cos t + Real.cos (Real.pi * t) :=
  rfl

/-- Smoothness (`C^∞`/`ω`) of `quasiPeriodicSol` on `ℝ`. -/
theorem contDiff_quasiPeriodicSol :
    ContDiff ℝ ⊤ quasiPeriodicSol := by
  rw [quasiPeriodicSol_def]
  exact Real.contDiff_cos.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Initial position $x(0) = 2$ for `quasiPeriodicSol`. -/
@[simp, grind =]
theorem quasiPeriodicSol_zero :
    quasiPeriodicSol 0 = 2 := by
  simp [quasiPeriodicSol_apply]
  norm_num

private lemma hasDerivAt_quasiPeriodicSol (t : ℝ) :
    HasDerivAt quasiPeriodicSol (-Real.sin t - Real.pi * Real.sin (Real.pi * t)) t := by
  have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t hpi
  rw [quasiPeriodicSol_def]
  convert h1.fun_add h2 using 1
  ring

/-- Closed-form first derivative $x'(t) = -\sin t - \pi \sin(\pi t)$ of `quasiPeriodicSol`. -/
theorem deriv_quasiPeriodicSol :
    deriv quasiPeriodicSol = fun t ↦ -Real.sin t - Real.pi * Real.sin (Real.pi * t) :=
  funext fun t ↦ (hasDerivAt_quasiPeriodicSol t).deriv

/-- Initial velocity $x'(0) = 0$ for `quasiPeriodicSol`. -/
theorem deriv_quasiPeriodicSol_zero :
    deriv quasiPeriodicSol 0 = 0 := by
  simp [deriv_quasiPeriodicSol]

private lemma hasDerivAt_deriv_quasiPeriodicSol (t : ℝ) :
    HasDerivAt (deriv quasiPeriodicSol)
      (-Real.cos t - Real.pi ^ 2 * Real.cos (Real.pi * t)) t := by
  rw [deriv_quasiPeriodicSol]
  have h1 : HasDerivAt (fun s : ℝ ↦ -Real.sin s) (-Real.cos t) t :=
    (Real.hasDerivAt_sin t).neg
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.pi * Real.sin (Real.pi * s))
      (Real.pi * (Real.cos (Real.pi * t) * Real.pi)) t :=
    ((Real.hasDerivAt_sin (Real.pi * t)).comp t hpi).const_mul Real.pi
  convert h1.sub h2 using 1
  ring

/-- Closed-form second derivative $x''(t) = -\cos t - \pi^2 \cos(\pi t)$ of
`quasiPeriodicSol`. -/
theorem iteratedDeriv_two_quasiPeriodicSol :
    iteratedDeriv 2 quasiPeriodicSol =
      fun t ↦ -Real.cos t - Real.pi ^ 2 * Real.cos (Real.pi * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact funext fun t ↦ (hasDerivAt_deriv_quasiPeriodicSol t).deriv

/-- Initial acceleration $x''(0) = -(1 + \pi^2)$ for `quasiPeriodicSol`. -/
theorem iteratedDeriv_two_quasiPeriodicSol_zero :
    iteratedDeriv 2 quasiPeriodicSol 0 = -(1 + Real.pi ^ 2) := by
  simp [iteratedDeriv_two_quasiPeriodicSol]
  ring

private lemma hasDerivAt_iteratedDeriv_two_quasiPeriodicSol (t : ℝ) :
    HasDerivAt (iteratedDeriv 2 quasiPeriodicSol)
      (Real.sin t + Real.pi ^ 3 * Real.sin (Real.pi * t)) t := by
  rw [iteratedDeriv_two_quasiPeriodicSol]
  have h1 : HasDerivAt (fun s : ℝ ↦ -Real.cos s) (-(-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).neg
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.pi ^ 2 * Real.cos (Real.pi * s))
      (Real.pi ^ 2 * (-Real.sin (Real.pi * t) * Real.pi)) t :=
    ((Real.hasDerivAt_cos (Real.pi * t)).comp t hpi).const_mul (Real.pi ^ 2)
  convert h1.sub h2 using 1
  ring

/-- Closed-form third derivative $x'''(t) = \sin t + \pi^3 \sin(\pi t)$ of `quasiPeriodicSol`. -/
theorem iteratedDeriv_three_quasiPeriodicSol :
    iteratedDeriv 3 quasiPeriodicSol =
      fun t ↦ Real.sin t + Real.pi ^ 3 * Real.sin (Real.pi * t) := by
  rw [iteratedDeriv_succ]
  exact funext fun t ↦ (hasDerivAt_iteratedDeriv_two_quasiPeriodicSol t).deriv

/-- Initial jerk $x'''(0) = 0$ for `quasiPeriodicSol`. -/
theorem iteratedDeriv_three_quasiPeriodicSol_zero :
    iteratedDeriv 3 quasiPeriodicSol 0 = 0 := by
  simp [iteratedDeriv_three_quasiPeriodicSol]

private lemma hasDerivAt_iteratedDeriv_three_quasiPeriodicSol (t : ℝ) :
    HasDerivAt (iteratedDeriv 3 quasiPeriodicSol)
      (Real.cos t + Real.pi ^ 4 * Real.cos (Real.pi * t)) t := by
  rw [iteratedDeriv_three_quasiPeriodicSol]
  have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hpi : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.pi ^ 3 * Real.sin (Real.pi * s))
      (Real.pi ^ 3 * (Real.cos (Real.pi * t) * Real.pi)) t :=
    ((Real.hasDerivAt_sin (Real.pi * t)).comp t hpi).const_mul (Real.pi ^ 3)
  convert h1.add h2 using 1
  ring

/-- Closed-form fourth derivative $x''''(t) = \cos t + \pi^4 \cos(\pi t)$ of
`quasiPeriodicSol`. -/
theorem iteratedDeriv_four_quasiPeriodicSol :
    iteratedDeriv 4 quasiPeriodicSol =
      fun t ↦ Real.cos t + Real.pi ^ 4 * Real.cos (Real.pi * t) := by
  rw [iteratedDeriv_succ]
  exact funext fun t ↦ (hasDerivAt_iteratedDeriv_three_quasiPeriodicSol t).deriv

/-- Exact satisfaction of the fourth-order linear ODE
$x''''(t) + (\pi^2 + 1) x''(t) + \pi^2 x(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem quasiPeriodicSol_ode (t : ℝ) :
    iteratedDeriv 4 quasiPeriodicSol t +
        (Real.pi ^ 2 + 1) * iteratedDeriv 2 quasiPeriodicSol t +
        Real.pi ^ 2 * quasiPeriodicSol t =
      0 := by
  rw [iteratedDeriv_four_quasiPeriodicSol, iteratedDeriv_two_quasiPeriodicSol,
    quasiPeriodicSol_apply]
  ring

/-- Equivalent first-order vector field on `EuclideanSpace ℝ (Fin 4)` for the fourth-order
quasi-periodic oscillation ODE $x'''' + (\pi^2 + 1) x'' + \pi^2 x = 0$. -/
noncomputable def quasiPeriodicVecField (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![u 1, u 2, u 3, -((Real.pi ^ 2 + 1) * u 2 + Real.pi ^ 2 * u 0)]

/-- Definitional unfolding of `quasiPeriodicVecField`. -/
theorem quasiPeriodicVecField_def :
    quasiPeriodicVecField = fun u : EuclideanSpace ℝ (Fin 4) ↦
      WithLp.toLp 2 ![u 1, u 2, u 3, -((Real.pi ^ 2 + 1) * u 2 + Real.pi ^ 2 * u 0)] :=
  rfl

/-- Evaluation of `quasiPeriodicVecField` on `u : EuclideanSpace ℝ (Fin 4)`. -/
@[simp, grind =]
theorem quasiPeriodicVecField_apply (u : EuclideanSpace ℝ (Fin 4)) :
    quasiPeriodicVecField u =
      WithLp.toLp 2 ![u 1, u 2, u 3, -((Real.pi ^ 2 + 1) * u 2 + Real.pi ^ 2 * u 0)] :=
  rfl

/-- Phase-space trajectory $t \mapsto (x(t), x'(t), x''(t), x'''(t))$ in
`EuclideanSpace ℝ (Fin 4)` associated with `quasiPeriodicSol`. -/
noncomputable def quasiPeriodicCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![quasiPeriodicSol t, deriv quasiPeriodicSol t,
    iteratedDeriv 2 quasiPeriodicSol t, iteratedDeriv 3 quasiPeriodicSol t]

/-- Definitional unfolding of `quasiPeriodicCurve`. -/
theorem quasiPeriodicCurve_def :
    quasiPeriodicCurve = fun t ↦
      WithLp.toLp 2 ![quasiPeriodicSol t, deriv quasiPeriodicSol t,
        iteratedDeriv 2 quasiPeriodicSol t, iteratedDeriv 3 quasiPeriodicSol t] :=
  rfl

/-- Evaluation of `quasiPeriodicCurve` at `t : ℝ`. -/
@[simp, grind =]
theorem quasiPeriodicCurve_apply (t : ℝ) :
    quasiPeriodicCurve t =
      WithLp.toLp 2 ![quasiPeriodicSol t, deriv quasiPeriodicSol t,
        iteratedDeriv 2 quasiPeriodicSol t, iteratedDeriv 3 quasiPeriodicSol t] :=
  rfl

/-- Initial vector $(2, 0, -(1 + \pi^2), 0)$ of `quasiPeriodicCurve` at $t = 0$. -/
theorem quasiPeriodicCurve_zero :
    quasiPeriodicCurve 0 = WithLp.toLp 2 ![2, 0, -(1 + Real.pi ^ 2), 0] := by
  rw [quasiPeriodicCurve_apply, quasiPeriodicSol_zero, deriv_quasiPeriodicSol_zero,
    iteratedDeriv_two_quasiPeriodicSol_zero, iteratedDeriv_three_quasiPeriodicSol_zero]

/-- The lifted trajectory `quasiPeriodicCurve` is an exact solution of the first-order system
$u'(t) = \mathrm{quasiPeriodicVecField}(u(t))$ on `EuclideanSpace ℝ (Fin 4)`. -/
theorem hasDerivAt_quasiPeriodicCurve (t : ℝ) :
    HasDerivAt quasiPeriodicCurve (quasiPeriodicVecField (quasiPeriodicCurve t)) t := by
  rw [quasiPeriodicCurve_def, quasiPeriodicVecField_apply]
  apply hasDerivAt_toLp
  intro i
  fin_cases i
  · dsimp only [Matrix.cons_val_zero]
    exact (contDiff_quasiPeriodicSol.differentiable (by simp) t).hasDerivAt
  · have hd := hasDerivAt_deriv_quasiPeriodicSol t
    have hval : iteratedDeriv 2 quasiPeriodicSol t =
        -Real.cos t - Real.pi ^ 2 * Real.cos (Real.pi * t) :=
      congrFun iteratedDeriv_two_quasiPeriodicSol t
    simpa [hval] using hd
  · have hd := hasDerivAt_iteratedDeriv_two_quasiPeriodicSol t
    have hval : iteratedDeriv 3 quasiPeriodicSol t =
        Real.sin t + Real.pi ^ 3 * Real.sin (Real.pi * t) :=
      congrFun iteratedDeriv_three_quasiPeriodicSol t
    simpa [hval] using hd
  · have hd := hasDerivAt_iteratedDeriv_three_quasiPeriodicSol t
    have hode : Real.cos t + Real.pi ^ 4 * Real.cos (Real.pi * t) =
        -((Real.pi ^ 2 + 1) * iteratedDeriv 2 quasiPeriodicSol t +
          Real.pi ^ 2 * quasiPeriodicSol t) := by
      have h0 := quasiPeriodicSol_ode t
      have h4 : iteratedDeriv 4 quasiPeriodicSol t =
          Real.cos t + Real.pi ^ 4 * Real.cos (Real.pi * t) :=
        congrFun iteratedDeriv_four_quasiPeriodicSol t
      linarith
    simpa [hode] using hd

/-- Fundamental period $2\pi$ of the first summand `Real.cos` in `quasiPeriodicSol`. -/
theorem periodic_cos_two_pi :
    Function.Periodic Real.cos (2 * Real.pi) :=
  Real.cos_periodic

/-- Fundamental period $2$ of the second summand $t \mapsto \cos(\pi t)$ in
`quasiPeriodicSol`. -/
theorem periodic_cos_pi_mul_two :
    Function.Periodic (fun t : ℝ ↦ Real.cos (Real.pi * t)) 2 := fun t ↦ by
  simp only [mul_add, mul_comm Real.pi 2, Real.cos_add_two_pi]

/-- Irrationality of the period ratio $(2\pi) / 2 = \pi$ between the two oscillatory components
of `quasiPeriodicSol`. -/
theorem irrational_quasiPeriodicSol_period_ratio :
    Irrational ((2 * Real.pi) / 2) := by
  simp

/-- Incommensurable periods make `quasiPeriodicSol` strictly non-periodic: no nonzero
$T \in \mathbb{R}$ is a period of $t \mapsto \cos t + \cos(\pi t)$. -/
theorem not_periodic_quasiPeriodicSol {T : ℝ} (hT : T ≠ 0) :
    ¬ Function.Periodic quasiPeriodicSol T := by
  intro hP
  have h0 : quasiPeriodicSol T = 2 := by
    simpa [zero_add, quasiPeriodicSol_zero] using hP 0
  rw [quasiPeriodicSol_apply] at h0
  have hcos1 : Real.cos T = 1 := by linarith [Real.cos_le_one T, Real.cos_le_one (Real.pi * T)]
  have hcos2 : Real.cos (Real.pi * T) = 1 := by
    linarith [Real.cos_le_one T, Real.cos_le_one (Real.pi * T)]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff T).mp hcos1
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (Real.pi * T)).mp hcos2
  have hT_eq : T = 2 * (n : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := by
    intro hm0
    rw [hm0, zero_mul] at hm
    exact hT hm.symm
  have hpi_rat : Real.pi = (n : ℝ) / (m : ℝ) := by
    apply (eq_div_iff hm_ne).mpr
    have hmul : (m : ℝ) * (2 * Real.pi) = 2 * (Real.pi * (m : ℝ)) := by ring
    linarith
  exact irrational_pi.ne_rational n m hpi_rat

end QuasiPeriodic

/-! ### Section 5.3: Nonautonomous Stiff Model Problem Analog -/

section NonautoModelProblem

/-- Right-hand side $f(t, y) = (\gamma - 2t) y$ of the nonautonomous test problem
$y' = (\gamma - 2t) y$. -/
def nonautoModelRHS (γ t y : ℝ) : ℝ :=
  (γ - 2 * t) * y

/-- Definitional unfolding of `nonautoModelRHS`. -/
theorem nonautoModelRHS_def (γ : ℝ) :
    nonautoModelRHS γ = fun t y ↦ (γ - 2 * t) * y :=
  rfl

/-- Evaluation of `nonautoModelRHS` at any parameter, time, and state. -/
@[simp, grind =]
theorem nonautoModelRHS_apply (γ t y : ℝ) :
    nonautoModelRHS γ t y = (γ - 2 * t) * y :=
  rfl

/-- Exact analytic solution $y(t) = e^{\gamma t - t^2}$ to the nonautonomous model problem
analog IVP. -/
noncomputable def nonautoModelSol (γ t : ℝ) : ℝ :=
  Real.exp (γ * t - t ^ 2)

/-- Definitional unfolding of `nonautoModelSol`. -/
theorem nonautoModelSol_def (γ : ℝ) :
    nonautoModelSol γ = fun t ↦ Real.exp (γ * t - t ^ 2) :=
  rfl

/-- Pointwise evaluation of `nonautoModelSol`. -/
@[grind =]
theorem nonautoModelSol_apply (γ t : ℝ) :
    nonautoModelSol γ t = Real.exp (γ * t - t ^ 2) :=
  rfl

/-- Initial condition $y(0) = 1$ for `nonautoModelSol`. -/
@[simp, grind =]
theorem nonautoModelSol_zero (γ : ℝ) :
    nonautoModelSol γ 0 = 1 := by
  simp [nonautoModelSol_apply]

/-- Smoothness (`C^∞`/`ω`) of `nonautoModelSol γ` on `ℝ`. -/
theorem contDiff_nonautoModelSol (γ : ℝ) :
    ContDiff ℝ ⊤ (nonautoModelSol γ) := by
  rw [nonautoModelSol_def]
  exact Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2))

/-- The exact solution `nonautoModelSol γ` satisfies $y'(t) = (\gamma - 2t) y(t)$ for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_nonautoModelSol (γ t : ℝ) :
    HasDerivAt (nonautoModelSol γ) (nonautoModelRHS γ t (nonautoModelSol γ t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ γ * s - s ^ 2) (γ - 2 * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact h1.sub h2
  rw [nonautoModelSol_def, nonautoModelRHS_apply]
  convert hexp.exp using 1
  dsimp
  ring

/-- Global IVP uniqueness for the nonautonomous model problem analog: a globally
differentiable function `y : ℝ → ℝ` satisfies $y'(t) = (\gamma - 2t) y(t)$ everywhere and
$y(0) = 1$ if and only if $y = \mathrm{nonautoModelSol}\,\gamma$. -/
theorem eq_nonautoModelSol_iff {γ : ℝ} {y : ℝ → ℝ} (hy : Differentiable ℝ y) :
    ((∀ t : ℝ, deriv y t = (γ - 2 * t) * y t) ∧ y 0 = 1) ↔ y = nonautoModelSol γ := by
  constructor
  · rintro ⟨hode, hy0⟩
    let g : ℝ → ℝ := fun t ↦ y t * Real.exp (t ^ 2 - γ * t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have harg : HasDerivAt (fun s : ℝ ↦ s ^ 2 - γ * s) (2 * t - γ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have h2 : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
          simpa using (hasDerivAt_id t).const_mul γ
        exact h1.sub h2
      have hmul := (hy t).hasDerivAt.mul harg.exp
      convert hmul using 1
      rw [hode t]
      ring
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
    have hg_zero : ∀ t : ℝ, deriv g t = 0 := fun t ↦ (hg_deriv t).deriv
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ is_const_of_deriv_eq_zero hg_diff hg_zero t 0
    ext t
    have hgt : y t * Real.exp (t ^ 2 - γ * t) = 1 := by
      simpa [g, hy0] using hg_const t
    calc
      y t = (y t * Real.exp (t ^ 2 - γ * t)) * Real.exp (γ * t - t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        simp [show t ^ 2 - γ * t + (γ * t - t ^ 2) = 0 by ring]
      _ = nonautoModelSol γ t := by
        rw [hgt, one_mul, nonautoModelSol_apply]
  · rintro rfl
    refine ⟨fun t ↦ ?_, nonautoModelSol_zero γ⟩
    simpa [nonautoModelRHS_apply] using (hasDerivAt_nonautoModelSol γ t).deriv

end NonautoModelProblem

/-! ### Section 5.4: van der Pol Oscillator and Liénard Hypotheses -/

section VanDerPol

/-- Liénard damping primitive $F(x) = \mu (x^3 / 3 - x)$ of the van der Pol oscillator,
whose derivative is $F'(x) = -\mu(1 - x^2)$. -/
noncomputable def vanDerPolPrimitive (μ x : ℝ) : ℝ :=
  μ * (x ^ 3 / 3 - x)

/-- Definitional unfolding of `vanDerPolPrimitive`. -/
theorem vanDerPolPrimitive_def (μ : ℝ) :
    vanDerPolPrimitive μ = fun x ↦ μ * (x ^ 3 / 3 - x) :=
  rfl

/-- Evaluation of `vanDerPolPrimitive`. -/
@[simp, grind =]
theorem vanDerPolPrimitive_apply (μ x : ℝ) :
    vanDerPolPrimitive μ x = μ * (x ^ 3 / 3 - x) :=
  rfl

/-- Zero value $F(0) = 0$ of the van der Pol Liénard primitive. -/
theorem vanDerPolPrimitive_zero (μ : ℝ) :
    vanDerPolPrimitive μ 0 = 0 := by
  simp

/-- Smoothness (`C^∞`/`ω`) of `vanDerPolPrimitive μ`. -/
theorem contDiff_vanDerPolPrimitive (μ : ℝ) :
    ContDiff ℝ ⊤ (vanDerPolPrimitive μ) := by
  rw [vanDerPolPrimitive_def]
  exact contDiff_const.mul (((contDiff_id.pow 3).div_const 3).sub contDiff_id)

/-- Derivative $F'(x) = \mu (x^2 - 1)$ of the van der Pol Liénard primitive. -/
theorem hasDerivAt_vanDerPolPrimitive (μ x : ℝ) :
    HasDerivAt (vanDerPolPrimitive μ) (μ * (x ^ 2 - 1)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3) (x ^ 2) x := by
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    convert hpow.div_const 3 using 1
    ring
  have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3 - z) (x ^ 2 - 1) x :=
    h1.sub (hasDerivAt_id x)
  rw [vanDerPolPrimitive_def]
  convert h2.const_mul μ using 1

/-- Linear restoring force $g(x) = x$ of the van der Pol oscillator. -/
def vanDerPolRestoring (x : ℝ) : ℝ :=
  x

/-- Definitional unfolding of `vanDerPolRestoring`. -/
theorem vanDerPolRestoring_def :
    vanDerPolRestoring = fun x ↦ x :=
  rfl

/-- Evaluation of `vanDerPolRestoring`. -/
@[simp, grind =]
theorem vanDerPolRestoring_apply (x : ℝ) :
    vanDerPolRestoring x = x :=
  rfl

/-- Smoothness (`C^∞`/`ω`) of `vanDerPolRestoring`. -/
theorem contDiff_vanDerPolRestoring :
    ContDiff ℝ ⊤ vanDerPolRestoring :=
  contDiff_id

/-- Predicate asserting that $x : \mathbb{R} \to \mathbb{R}$ is a global $C^2$ solution of
the van der Pol oscillator $x'' - \mu(1 - x^2) x' + x = 0$. -/
def IsVanDerPolSolution (μ : ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ (2 : ℕ) x ∧
    ∀ t : ℝ, iteratedDeriv 2 x t - μ * (1 - x t ^ 2) * deriv x t + x t = 0

/-- Definitional unfolding of `IsVanDerPolSolution`. -/
theorem isVanDerPolSolution_def (μ : ℝ) (x : ℝ → ℝ) :
    IsVanDerPolSolution μ x =
      (ContDiff ℝ (2 : ℕ) x ∧
        ∀ t : ℝ, iteratedDeriv 2 x t - μ * (1 - x t ^ 2) * deriv x t + x t = 0) :=
  rfl

/-- Equivalence characterization of `IsVanDerPolSolution`. -/
@[simp, grind =]
theorem isVanDerPolSolution_iff (μ : ℝ) (x : ℝ → ℝ) :
    IsVanDerPolSolution μ x ↔
      ContDiff ℝ (2 : ℕ) x ∧
        ∀ t : ℝ, iteratedDeriv 2 x t - μ * (1 - x t ^ 2) * deriv x t + x t = 0 :=
  Iff.rfl

/-- Planar Liénard vector field on `EuclideanSpace ℝ (Fin 2)` associated with the van der Pol
oscillator: $(u_0, u_1) \mapsto (u_1 - F(u_0), -g(u_0))$. -/
noncomputable def vanDerPolLienardField (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 1 - vanDerPolPrimitive μ (u 0), -vanDerPolRestoring (u 0)]

/-- Definitional unfolding of `vanDerPolLienardField`. -/
theorem vanDerPolLienardField_def (μ : ℝ) :
    vanDerPolLienardField μ = fun u : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![u 1 - vanDerPolPrimitive μ (u 0), -vanDerPolRestoring (u 0)] :=
  rfl

/-- Evaluation of `vanDerPolLienardField` on `u : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem vanDerPolLienardField_apply (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolLienardField μ u =
      WithLp.toLp 2 ![u 1 - vanDerPolPrimitive μ (u 0), -vanDerPolRestoring (u 0)] :=
  rfl

/-- Forward Liénard planar trajectory equivalence: every global $C^2$ solution $x$ of the
van der Pol equation induces a planar trajectory
$u(t) = (x(t), x'(t) + F(x(t)))$ solving $u'(t) = \mathrm{vanDerPolLienardField}\,\mu\,(u(t))$. -/
theorem hasDerivAt_lienard_of_isVanDerPolSolution {μ : ℝ} {x : ℝ → ℝ}
    (hx : IsVanDerPolSolution μ x) (t : ℝ) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![x s, deriv x s + vanDerPolPrimitive μ (x s)])
      (vanDerPolLienardField μ
        (WithLp.toLp 2 ![x t, deriv x t + vanDerPolPrimitive μ (x t)])) t := by
  have hx_diff : Differentiable ℝ x := hx.1.differentiable (by simp)
  have hdx_diff : Differentiable ℝ (deriv x) := by
    simpa [iteratedDeriv_one] using hx.1.differentiable_iteratedDeriv 1 (by simp)
  rw [vanDerPolLienardField_apply]
  refine hasDerivAt_toLp (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · dsimp
    convert (hx_diff t).hasDerivAt using 1
    ring
  · have hdx : HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdx_diff t).hasDerivAt
    have hF : HasDerivAt (fun s ↦ vanDerPolPrimitive μ (x s))
        (μ * (x t ^ 2 - 1) * deriv x t) t :=
      (hasDerivAt_vanDerPolPrimitive μ (x t)).comp t (hx_diff t).hasDerivAt
    have hval : iteratedDeriv 2 x t + μ * (x t ^ 2 - 1) * deriv x t = -x t := by
      have hode := hx.2 t
      linarith
    dsimp
    have hsum := hdx.fun_add hF
    rw [vanDerPolPrimitive_def] at hsum
    rw [← hval]
    exact hsum

/-- On any planar Liénard trajectory $u'(t) = \mathrm{vanDerPolLienardField}\,\mu\,(u(t))$,
the second coordinate satisfies $u_1(t) = x'(t) + F(x(t))$ where $x(t) = u_0(t)$. -/
theorem lienard_second_coord_eq_of_hasDerivAt {μ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ t : ℝ, HasDerivAt u (vanDerPolLienardField μ (u t)) t) (t : ℝ) :
    u t 1 = deriv (fun s ↦ u s 0) t + vanDerPolPrimitive μ (u t 0) := by
  have hx := hasDerivAt_proj (hu t) 0
  rw [vanDerPolLienardField_apply] at hx
  dsimp at hx
  linarith [hx.deriv, vanDerPolPrimitive_apply μ (u t 0)]

/-- Converse Liénard planar trajectory equivalence: the first coordinate $x(t) = u_0(t)$ of any
global solution of $u'(t) = \mathrm{vanDerPolLienardField}\,\mu\,(u(t))$ on
`EuclideanSpace ℝ (Fin 2)` is automatically $C^2$ and satisfies the scalar van der Pol
equation. -/
theorem isVanDerPolSolution_of_hasDerivAt_lienard {μ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ t : ℝ, HasDerivAt u (vanDerPolLienardField μ (u t)) t) :
    IsVanDerPolSolution μ (fun t ↦ u t 0) := by
  let x : ℝ → ℝ := fun t ↦ u t 0
  let y : ℝ → ℝ := fun t ↦ u t 1
  have hx_has : ∀ t : ℝ, HasDerivAt x (y t - vanDerPolPrimitive μ (x t)) t := fun t ↦ by
    have h := hasDerivAt_proj (hu t) 0
    rw [vanDerPolLienardField_apply] at h
    exact h
  have hy_has : ∀ t : ℝ, HasDerivAt y (-x t) t := fun t ↦ by
    have h := hasDerivAt_proj (hu t) 1
    rw [vanDerPolLienardField_apply] at h
    exact h
  have hx_diff : Differentiable ℝ x := fun t ↦ (hx_has t).differentiableAt
  have hy_diff : Differentiable ℝ y := fun t ↦ (hy_has t).differentiableAt
  have hdx_eq : deriv x = fun t ↦ y t - vanDerPolPrimitive μ (x t) :=
    funext fun t ↦ (hx_has t).deriv
  have hdy_eq : deriv y = fun t ↦ -x t :=
    funext fun t ↦ (hy_has t).deriv
  have hx_c1 : ContDiff ℝ 1 x := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hx_diff, ?_⟩
    rw [hdx_eq]
    exact hy_diff.continuous.sub
      ((contDiff_vanDerPolPrimitive μ).continuous.comp hx_diff.continuous)
  have hy_c1 : ContDiff ℝ 1 y := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hy_diff, ?_⟩
    rw [hdy_eq]
    exact hx_diff.continuous.neg
  have hdx_c1 : ContDiff ℝ 1 (deriv x) := by
    rw [hdx_eq]
    exact hy_c1.sub (((contDiff_vanDerPolPrimitive μ).of_le (by simp)).comp hx_c1)
  have hx_c2 : ContDiff ℝ (2 : ℕ) x := by
    rw [show ((2 : ℕ) : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hx_diff, by simp, hdx_c1⟩
  refine ⟨hx_c2, fun t ↦ ?_⟩
  have hddx : HasDerivAt (deriv x) (-x t - μ * (x t ^ 2 - 1) * deriv x t) t := by
    have hF : HasDerivAt (fun s ↦ vanDerPolPrimitive μ (x s))
        (μ * (x t ^ 2 - 1) * deriv x t) t :=
      (hasDerivAt_vanDerPolPrimitive μ (x t)).comp t (hx_diff t).hasDerivAt
    have hsub := (hy_has t).fun_sub hF
    rwa [← hdx_eq] at hsub
  have hid2 : iteratedDeriv 2 x t = -x t - μ * (x t ^ 2 - 1) * deriv x t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hddx.deriv
  rw [hid2]
  ring

/-- Full bidirectional equivalence between global scalar van der Pol solutions and lifted
planar trajectories of `vanDerPolLienardField μ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isVanDerPolSolution_iff_exists_lienard (μ : ℝ) (x : ℝ → ℝ) :
    IsVanDerPolSolution μ x ↔
      ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t : ℝ, u t 0 = x t) ∧
          (∀ t : ℝ, HasDerivAt u (vanDerPolLienardField μ (u t)) t) := by
  constructor
  · intro hx
    refine ⟨fun t ↦ WithLp.toLp 2 ![x t, deriv x t + vanDerPolPrimitive μ (x t)],
      fun _ ↦ rfl, hasDerivAt_lienard_of_isVanDerPolSolution hx⟩
  · rintro ⟨u, hu0, hu⟩
    have hsol := isVanDerPolSolution_of_hasDerivAt_lienard hu
    have hfun : (fun t ↦ u t 0) = x := funext hu0
    rwa [hfun] at hsol

/-- Classical structural hypotheses of Liénard's limit-cycle theorem for a Liénard system
$x'' + F'(x) x' + g(x) = 0$: smoothness and oddness of $(F, g)$, strict positivity of $x g(x)$
away from the origin, $F(0) = 0$, negativity of $F$ on $(0, a)$ for some $a > 0$ with
$F(a) = 0$, strict monotonicity of $F$ on $[a, \infty)$, and $F(x) \to +\infty$ as
$x \to +\infty$. -/
def SatisfiesLienardHypotheses (F g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ g ∧ Function.Odd F ∧ Function.Odd g ∧
    (∀ x ≠ 0, 0 < x * g x) ∧ F 0 = 0 ∧
    ∃ a > 0, (∀ x ∈ Set.Ioo 0 a, F x < 0) ∧ F a = 0 ∧
      StrictMonoOn F (Set.Ici a) ∧ Filter.Tendsto F Filter.atTop Filter.atTop

/-- Definitional unfolding of `SatisfiesLienardHypotheses`. -/
theorem satisfiesLienardHypotheses_def (F g : ℝ → ℝ) :
    SatisfiesLienardHypotheses F g =
      (ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ g ∧ Function.Odd F ∧ Function.Odd g ∧
        (∀ x ≠ 0, 0 < x * g x) ∧ F 0 = 0 ∧
        ∃ a > 0, (∀ x ∈ Set.Ioo 0 a, F x < 0) ∧ F a = 0 ∧
          StrictMonoOn F (Set.Ici a) ∧ Filter.Tendsto F Filter.atTop Filter.atTop) :=
  rfl

/-- Equivalence characterization of `SatisfiesLienardHypotheses`. -/
@[simp, grind =]
theorem satisfiesLienardHypotheses_iff (F g : ℝ → ℝ) :
    SatisfiesLienardHypotheses F g ↔
      ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ g ∧ Function.Odd F ∧ Function.Odd g ∧
        (∀ x ≠ 0, 0 < x * g x) ∧ F 0 = 0 ∧
        ∃ a > 0, (∀ x ∈ Set.Ioo 0 a, F x < 0) ∧ F a = 0 ∧
          StrictMonoOn F (Set.Ici a) ∧ Filter.Tendsto F Filter.atTop Filter.atTop :=
  Iff.rfl

/-- For every damping parameter $\mu > 0$, the van der Pol oscillator pair
$(\mathrm{vanDerPolPrimitive}\,\mu, \mathrm{vanDerPolRestoring})$ satisfies all hypotheses of
Liénard's theorem, witnessed by the threshold $a = \sqrt{3}$. -/
theorem satisfiesLienardHypotheses_vanDerPol {μ : ℝ} (hμ : 0 < μ) :
    SatisfiesLienardHypotheses (vanDerPolPrimitive μ) vanDerPolRestoring := by
  refine ⟨contDiff_vanDerPolPrimitive μ, contDiff_vanDerPolRestoring, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [vanDerPolPrimitive_apply]
    ring
  · intro x
    simp only [vanDerPolRestoring_apply]
  · intro x hx
    simp only [vanDerPolRestoring_apply]
    exact mul_self_pos.mpr hx
  · exact vanDerPolPrimitive_zero μ
  · refine ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), ?_, ?_, ?_, ?_⟩
    · have ha2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      intro x hx
      have hx2 : x ^ 2 < 3 := by
        rw [← ha2]
        exact sq_lt_sq' (by linarith [hx.1, Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]) hx.2
      have hx_neg : x ^ 3 / 3 - x < 0 := by nlinarith [hx.1]
      rw [vanDerPolPrimitive_apply]
      exact mul_neg_of_pos_of_neg hμ hx_neg
    · have ha2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [vanDerPolPrimitive_apply]
      have hzero : Real.sqrt 3 ^ 3 / 3 - Real.sqrt 3 =
          Real.sqrt 3 * (Real.sqrt 3 ^ 2 - 3) / 3 := by ring
      rw [hzero, ha2]
      ring
    · have ha2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have ha_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      intro x hx y hy hxy
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx
      have hy_pos : 0 < y := lt_trans hx_pos hxy
      have hx2 : 3 ≤ x ^ 2 := by
        rw [← ha2]
        exact (sq_le_sq₀ ha_pos.le hx_pos.le).mpr hx
      have hy2 : 3 ≤ y ^ 2 := by
        rw [← ha2]
        exact (sq_le_sq₀ ha_pos.le hy_pos.le).mpr hy
      have hxy_gt : 3 < x * y := by nlinarith
      rw [vanDerPolPrimitive_apply, vanDerPolPrimitive_apply]
      have hdiff : μ * (y ^ 3 / 3 - y) - μ * (x ^ 3 / 3 - x) =
          μ * (y - x) * (y ^ 2 + x * y + x ^ 2 - 3) / 3 := by ring
      have hpos : 0 < μ * (y - x) * (y ^ 2 + x * y + x ^ 2 - 3) / 3 := by
        have hsub : 0 < y - x := sub_pos.mpr hxy
        have hquad : 0 < y ^ 2 + x * y + x ^ 2 - 3 := by linarith
        positivity
      linarith
    · have hlin : Filter.Tendsto (fun x : ℝ ↦ (μ / 3) * x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      rw [vanDerPolPrimitive_apply]
      have hge : 0 ≤ x * (x ^ 2 - 4) := by nlinarith
      nlinarith

/-- The origin $u = 0$ is the unique equilibrium point of the planar van der Pol Liénard
vector field `vanDerPolLienardField μ` for every $\mu \in \mathbb{R}$. -/
theorem vanDerPolLienardField_eq_zero_iff (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolLienardField μ u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    have h1 : vanDerPolLienardField μ u 1 = 0 := by rw [hu]; rfl
    have h0 : vanDerPolLienardField μ u 0 = 0 := by rw [hu]; rfl
    simp only [vanDerPolLienardField_apply, vanDerPolRestoring_apply] at h1 h0
    have hu0 : u 0 = 0 := by
      change -u 0 = 0 at h1
      linarith
    have hu1 : u 1 = 0 := by
      change u 1 - vanDerPolPrimitive μ (u 0) = 0 at h0
      rw [hu0, vanDerPolPrimitive_zero, sub_zero] at h0
      exact h0
    ext i
    fin_cases i <;> simp [hu0, hu1]
  · rintro rfl
    ext i
    fin_cases i <;> simp

end VanDerPol

end Papers.arxiv_2504_00405
