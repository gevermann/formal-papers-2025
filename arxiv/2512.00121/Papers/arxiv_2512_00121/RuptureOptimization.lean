module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Rupture in Aperiodic
   Nonlinear Oscillators: Theory and Simulation", arXiv:2512.00121,
   https://arxiv.org/abs/2512.00121v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2512_00121.SampledInvariant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed-Form Rupture Optimization and Quadrant Branch Selection

Formalization of the closed-form extremum condition, global minimization of the analytic rupture
index function, closed-form critical rupture index $n_{\mathrm{crit}}$ and rupture time
$\tau_{\mathrm{rupt}}$, four-branch quadrant classification on $(0, 2\pi)$, and negative-$z$
rupture direction from Subsection 2.1 of Johannes Hagel, *Tube Rupture in Aperiodic Nonlinear
Oscillators: Theory and Simulation* (`arXiv:2512.00121`).

## Main declarations

* `hasDerivAt_reducedRuptureFn` and `deriv_reducedRuptureFn_eq_zero_iff`: derivative of the reduced
  rupture function $\tilde n(\varphi) = (y_0 - C^{1/3}\cos^2\varphi)/\sin(2\varphi)$ and
  equivalence $\tilde n'(\varphi) = 0 \iff (C^{1/3} - 2 y_0)\cos^2\varphi + y_0 = 0$.
* `critCosSq`, `critCosSq_mem_Ioo`, and `cos_sq_eq_critCosSq_iff`: critical cosine-squared value
  $\cos^2\varphi_{\mathrm{crit}} = y_0 / (2 y_0 - C^{1/3}) \in (1/2, 1)$ in the sub-separatrix
  regime $0 < C < y_0^3$.
* `reducedRuptureFn_sq_sub_eq`, `reducedRuptureFn_pos_of_sin_two_mul_pos`,
  `reducedRuptureFn_ge_sqrt`, and `reducedRuptureFn_eq_sqrt_iff`: exact sum-of-squares algebraic
  identity establishing that $\sqrt{y_0(y_0 - C^{1/3})}$ is the global minimum of
  $\tilde n(\varphi)$ on $\{\varphi \mid \sin(2\varphi) > 0\}$, attained if and only if
  $\cos^2\varphi = y_0 / (2 y_0 - C^{1/3})$.
* `criticalRuptureIndex`, `ruptureTime`, `ruptureTime_eq_pi_mul_criticalRuptureIndex`,
  `ruptureIndexFn_ge_criticalRuptureIndex`, and `ruptureIndexFn_eq_criticalRuptureIndex_iff`:
  closed-form critical rupture index $n_{\mathrm{crit}}$ and rupture time $\tau_{\mathrm{rupt}}$.
* `critBaseAngle`, `critAngleQ1`, `critAngleQ2`, `critAngleQ3`, `critAngleQ4`, and
  `critAngleQ1_branch_signs`..`critAngleQ4_branch_signs`: four angular branches in $(0, 2\pi)$,
  uniquely selecting the third-quadrant branch $\varphi_{\mathrm{crit}} \in (\pi, 3\pi/2)$ with
  both $n(\varphi) > 0$ and $r^*(\varphi) > 0$.
* `ruptureCartesianZ`, `ruptureCartesianP`, `ruptureCartesianZ_eq_of_cos_ne_zero`,
  `ruptureCartesianZ_critAngleQ3_neg`, and `ruptureCartesianP_critAngleQ3_neg`: Cartesian rupture
  coordinates proving $z < 0$ and $p < 0$ at the physically realized third-quadrant rupture.
* `critHalfAngleCos`, `cos_two_mul_critBaseAngle`, `critBaseAngle_eq_half_arccos`,
  `one_lt_critCosSq_of_lt_signedCbrt_lt_two_mul`, and `existsUnique_physical_rupture_angle`:
  half-angle representation $\varphi_1 = \frac{1}{2}\arccos A(C, y_0)$, sharp sub-separatrix
  domain boundary, and uniqueness of the physical third-quadrant rupture angle on $(0, 2\pi)$.

## Source correspondence

* Subsection 2.1 (`paper3.tex`, lines 384–422): derivative of $\tilde n(\varphi)$, critical angle
  condition `\label{eq:cos2phi-crit}`, principal arccos branch, and half-angle representation.
* Subsection 2.1 (`paper3.tex`, lines 423–460): closed-form critical rupture index
  `\label{eq:ncrit-closed}` and rupture time `\label{eq:taur-closed}`.
* Subsection 2.1 (`paper3.tex`, lines 463–609): four-branch quadrant selection on $(0, 2\pi)$,
  uniqueness of the physical Q3 branch, and negative-$z$ rupture direction.

## Formalization Notes

* None for the definitions and theorems formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### Derivative and Critical Condition for the Reduced Rupture Function -/

private lemma hasDerivAt_reducedRuptureFn_num (y₀ z₀ φ : ℝ) :
    HasDerivAt (fun ψ : ℝ => y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos ψ ^ 2)
      (2 * Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ * Real.sin φ) φ := by
  have hcos : HasDerivAt Real.cos (-Real.sin φ) φ := Real.hasDerivAt_cos φ
  have hsq : HasDerivAt (fun ψ : ℝ => Real.cos ψ ^ 2)
      (2 * Real.cos φ ^ 1 * (-Real.sin φ)) φ := hcos.pow 2
  have hmul : HasDerivAt (fun ψ : ℝ => Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos ψ ^ 2)
      (Real.signedCbrt (ruptureParamC y₀ z₀) * (2 * Real.cos φ ^ 1 * (-Real.sin φ))) φ :=
    hsq.const_mul _
  have hsub : HasDerivAt
      (fun ψ : ℝ => y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos ψ ^ 2)
      (0 - Real.signedCbrt (ruptureParamC y₀ z₀) * (2 * Real.cos φ ^ 1 * (-Real.sin φ))) φ :=
    (hasDerivAt_const φ y₀).sub hmul
  convert hsub using 1
  ring

private lemma hasDerivAt_sin_two_mul (φ : ℝ) :
    HasDerivAt (fun ψ : ℝ => Real.sin (2 * ψ)) (2 * Real.cos (2 * φ)) φ := by
  have hlin : HasDerivAt (fun ψ : ℝ => 2 * ψ) 2 φ := by
    simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
  have hcomp : HasDerivAt (fun ψ : ℝ => Real.sin (2 * ψ)) (Real.cos (2 * φ) * 2) φ :=
    (Real.hasDerivAt_sin (2 * φ)).comp φ hlin
  convert hcomp using 1
  ring

/-- Derivative of the reduced rupture function
$\tilde n(\varphi) = (y_0 - C^{1/3}\cos^2\varphi)/\sin(2\varphi)$ wherever $\sin(2\varphi) \ne 0$:
$$\tilde n'(\varphi)
  = \frac{2\bigl((C^{1/3} - 2 y_0)\cos^2\varphi + y_0\bigr)}{\sin^2(2\varphi)}.$$ -/
theorem hasDerivAt_reducedRuptureFn {y₀ z₀ φ : ℝ} (hsin2 : Real.sin (2 * φ) ≠ 0) :
    HasDerivAt (reducedRuptureFn y₀ z₀)
      (2 * ((Real.signedCbrt (ruptureParamC y₀ z₀) - 2 * y₀) * Real.cos φ ^ 2 + y₀) /
        Real.sin (2 * φ) ^ 2) φ := by
  have hquot := (hasDerivAt_reducedRuptureFn_num y₀ z₀ φ).div (hasDerivAt_sin_two_mul φ) hsin2
  have hfn : reducedRuptureFn y₀ z₀ =
      (fun ψ : ℝ => y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos ψ ^ 2) /
        (fun ψ : ℝ => Real.sin (2 * ψ)) :=
    rfl
  rw [hfn]
  convert hquot using 1
  congr 1
  rw [Real.sin_two_mul, Real.cos_two_mul]
  calc
    2 * ((Real.signedCbrt (ruptureParamC y₀ z₀) - 2 * y₀) * Real.cos φ ^ 2 + y₀)
        = 4 * Real.signedCbrt (ruptureParamC y₀ z₀) * (1 - Real.cos φ ^ 2) * Real.cos φ ^ 2 -
            (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) *
              (2 * (2 * Real.cos φ ^ 2 - 1)) := by ring
    _ = 4 * Real.signedCbrt (ruptureParamC y₀ z₀) * Real.sin φ ^ 2 * Real.cos φ ^ 2 -
          (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) *
            (2 * (2 * Real.cos φ ^ 2 - 1)) := by rw [← Real.sin_sq]
    _ = 2 * Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ * Real.sin φ *
          (2 * Real.sin φ * Real.cos φ) -
          (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) *
            (2 * (2 * Real.cos φ ^ 2 - 1)) := by ring

/-- Stationarity equivalence $\tilde n'(\varphi) = 0 \iff (C^{1/3} - 2 y_0)\cos^2\varphi + y_0 = 0$
whenever $\sin(2\varphi) \ne 0$. -/
theorem deriv_reducedRuptureFn_eq_zero_iff {y₀ z₀ φ : ℝ} (hsin2 : Real.sin (2 * φ) ≠ 0) :
    deriv (reducedRuptureFn y₀ z₀) φ = 0 ↔
      (Real.signedCbrt (ruptureParamC y₀ z₀) - 2 * y₀) * Real.cos φ ^ 2 + y₀ = 0 := by
  rw [(hasDerivAt_reducedRuptureFn hsin2).deriv, div_eq_zero_iff, mul_eq_zero]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hs2 : Real.sin (2 * φ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin2
  simp [h2, hs2]

/-- Critical squared cosine
$$\cos^2\varphi_{\mathrm{crit}} = \frac{y_0}{2 y_0 - C^{1/3}}$$
determining the stationary angles of the analytic rupture index function. -/
noncomputable def critCosSq (y₀ z₀ : ℝ) : ℝ :=
  y₀ / (2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))

/-- Definitional unfolding of `critCosSq`. -/
theorem critCosSq_def (y₀ z₀ : ℝ) :
    critCosSq y₀ z₀ = y₀ / (2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) :=
  rfl

private lemma signedCbrt_ruptureParamC_lt {y₀ z₀ : ℝ} (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := by
  calc
    Real.signedCbrt (ruptureParamC y₀ z₀) < Real.signedCbrt (y₀ ^ 3) :=
      Real.strictMono_signedCbrt hCy
    _ = y₀ := Real.signedCbrt_cube y₀

/-- In the sub-separatrix parameter regime $y_0 > 0$ and $0 < C < y_0^3$, the critical squared
cosine satisfies $\frac{1}{2} < \cos^2\varphi_{\mathrm{crit}} < 1$. -/
theorem critCosSq_mem_Ioo {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critCosSq y₀ z₀ ∈ Set.Ioo (1 / 2) 1 := by
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
  have hden : 0 < 2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) := by linarith
  rw [critCosSq_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hhalf : (1 : ℝ) / 2 = y₀ / (2 * y₀) := by
      have hy0 : y₀ ≠ 0 := hy₀.ne'
      field_simp
    rw [hhalf]
    exact div_lt_div_of_pos_left hy₀ hden (by linarith)
  · exact (div_lt_one hden).mpr (by linarith)

/-- Equivalence between the stationarity equation $(C^{1/3} - 2 y_0)\cos^2\varphi + y_0 = 0$ and
$\cos^2\varphi = \cos^2\varphi_{\mathrm{crit}}$ for $y_0 > 0$ and $C < y_0^3$. -/
theorem cos_sq_eq_critCosSq_iff {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    (Real.signedCbrt (ruptureParamC y₀ z₀) - 2 * y₀) * Real.cos φ ^ 2 + y₀ = 0 ↔
      Real.cos φ ^ 2 = critCosSq y₀ z₀ := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
  have hden : 2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) ≠ 0 := by linarith
  rw [critCosSq_def, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-! ### Sum-of-Squares Algebraic Identity and Global Minimization -/

/-- Exact sum-of-squares algebraic identity for the reduced rupture function wherever
$\sin(2\varphi) \ne 0$:
$$\tilde n(\varphi)^2 - y_0(y_0 - C^{1/3})
  = \frac{\bigl((2 y_0 - C^{1/3})\cos^2\varphi - y_0\bigr)^2}{\sin^2(2\varphi)}.$$ -/
theorem reducedRuptureFn_sq_sub_eq {y₀ z₀ φ : ℝ} (hsin2 : Real.sin (2 * φ) ≠ 0) :
    reducedRuptureFn y₀ z₀ φ ^ 2 - y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) =
      ((2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) * Real.cos φ ^ 2 - y₀) ^ 2 /
        Real.sin (2 * φ) ^ 2 := by
  rw [reducedRuptureFn_def]
  have hs2 : Real.sin (2 * φ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin2
  field_simp
  rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_sq]
  ring

/-- Strict positivity $\tilde n(\varphi) > 0$ whenever $y_0 > 0$, $C < y_0^3$, and
$\sin(2\varphi) > 0$ (first and third quadrants). -/
theorem reducedRuptureFn_pos_of_sin_two_mul_pos {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) (hsin2 : 0 < Real.sin (2 * φ)) :
    0 < reducedRuptureFn y₀ z₀ φ := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
  have hnum : 0 < y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 := by
    by_cases hc : 0 ≤ Real.signedCbrt (ruptureParamC y₀ z₀)
    · have hle : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤
          Real.signedCbrt (ruptureParamC y₀ z₀) := by
        nlinarith [Real.cos_sq_le_one φ]
      linarith
    · push Not at hc
      have hnonpos : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
      linarith
  rw [reducedRuptureFn_def]
  exact div_pos hnum hsin2

/-- Global lower bound $\sqrt{y_0(y_0 - C^{1/3})} \le \tilde n(\varphi)$ on the positive-index
angular region $\sin(2\varphi) > 0$ for $y_0 > 0$ and $C < y_0^3$. -/
theorem reducedRuptureFn_ge_sqrt {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) (hsin2 : 0 < Real.sin (2 * φ)) :
    Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) ≤
      reducedRuptureFn y₀ z₀ φ := by
  have hpos := reducedRuptureFn_pos_of_sin_two_mul_pos hy₀ hCy hsin2
  have hdiff := reducedRuptureFn_sq_sub_eq (y₀ := y₀) (z₀ := z₀) hsin2.ne'
  have hnonneg :
      0 ≤ ((2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) * Real.cos φ ^ 2 - y₀) ^ 2 /
        Real.sin (2 * φ) ^ 2 := by
    positivity
  have hle :
      y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) ≤ reducedRuptureFn y₀ z₀ φ ^ 2 := by
    linarith
  calc
    Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)))
        ≤ Real.sqrt (reducedRuptureFn y₀ z₀ φ ^ 2) := Real.sqrt_le_sqrt hle
    _ = reducedRuptureFn y₀ z₀ φ := Real.sqrt_sq hpos.le

/-- Global minimum attainment equivalence on $\sin(2\varphi) > 0$:
$\tilde n(\varphi) = \sqrt{y_0(y_0 - C^{1/3})} \iff \cos^2\varphi = \cos^2\varphi_{\mathrm{crit}}$.
-/
theorem reducedRuptureFn_eq_sqrt_iff {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) (hsin2 : 0 < Real.sin (2 * φ)) :
    reducedRuptureFn y₀ z₀ φ =
        Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) ↔
      Real.cos φ ^ 2 = critCosSq y₀ z₀ := by
  have hpos := reducedRuptureFn_pos_of_sin_two_mul_pos hy₀ hCy hsin2
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
  have hm : 0 ≤ y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) :=
    mul_nonneg hy₀.le (by linarith)
  have hsq_iff :
      reducedRuptureFn y₀ z₀ φ =
          Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) ↔
        reducedRuptureFn y₀ z₀ φ ^ 2 - y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) = 0 := by
    constructor
    · intro h
      rw [h, Real.sq_sqrt hm, sub_self]
    · intro h
      have heq :
          reducedRuptureFn y₀ z₀ φ ^ 2 = y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) :=
        sub_eq_zero.mp h
      rw [← Real.sqrt_sq hpos.le, heq]
  rw [hsq_iff, reducedRuptureFn_sq_sub_eq hsin2.ne', div_eq_zero_iff, sq_eq_zero_iff,
    sq_eq_zero_iff]
  have hs0 : Real.sin (2 * φ) ≠ 0 := hsin2.ne'
  simp only [hs0, or_false]
  rw [← cos_sq_eq_critCosSq_iff hy₀ hCy]
  constructor <;> intro h <;> linarith

/-! ### Closed-Form Critical Rupture Index and Rupture Time -/

/-- Closed-form critical rupture index
$$n_{\mathrm{crit}} = \frac{96 y_0^6}{5\pi\varepsilon^2}\sqrt{y_0\bigl(y_0 - C^{1/3}\bigr)}.$$
-/
noncomputable def criticalRuptureIndex (y₀ ε z₀ : ℝ) : ℝ :=
  96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) *
    Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)))

/-- Definitional unfolding of `criticalRuptureIndex`. -/
theorem criticalRuptureIndex_def (y₀ ε z₀ : ℝ) :
    criticalRuptureIndex y₀ ε z₀ =
      96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) *
        Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) :=
  rfl

/-- Closed-form analytical tube rupture time
$$\tau_{\mathrm{rupt}} = \frac{96 y_0^6}{5\varepsilon^2}\sqrt{y_0\bigl(y_0 - C^{1/3}\bigr)}.$$
-/
noncomputable def ruptureTime (y₀ ε z₀ : ℝ) : ℝ :=
  96 * y₀ ^ 6 / (5 * ε ^ 2) * Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)))

/-- Definitional unfolding of `ruptureTime`. -/
theorem ruptureTime_def (y₀ ε z₀ : ℝ) :
    ruptureTime y₀ ε z₀ =
      96 * y₀ ^ 6 / (5 * ε ^ 2) *
        Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) :=
  rfl

/-- Exact stroboscopic relation $\tau_{\mathrm{rupt}} = \pi n_{\mathrm{crit}}$. -/
theorem ruptureTime_eq_pi_mul_criticalRuptureIndex (y₀ ε z₀ : ℝ) :
    ruptureTime y₀ ε z₀ = Real.pi * criticalRuptureIndex y₀ ε z₀ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [ruptureTime_def, criticalRuptureIndex_def]
  field_simp

/-- Strict positivity $n_{\mathrm{crit}} > 0$ for $y_0 > 0$, $\varepsilon \ne 0$, and
$C < y_0^3$. -/
theorem criticalRuptureIndex_pos {y₀ ε z₀ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    0 < criticalRuptureIndex y₀ ε z₀ := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
  have hpi : 0 < Real.pi := Real.pi_pos
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hm : 0 < y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) := mul_pos hy₀ (by linarith)
  rw [criticalRuptureIndex_def]
  positivity

/-- Strict positivity $\tau_{\mathrm{rupt}} > 0$ for $y_0 > 0$, $\varepsilon \ne 0$, and
$C < y_0^3$. -/
theorem ruptureTime_pos {y₀ ε z₀ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    0 < ruptureTime y₀ ε z₀ := by
  rw [ruptureTime_eq_pi_mul_criticalRuptureIndex]
  exact mul_pos Real.pi_pos (criticalRuptureIndex_pos hy₀ hε hCy)

/-- Global optimality of $n_{\mathrm{crit}}$: for $y_0 > 0$, $\varepsilon \ne 0$, $C < y_0^3$, and
$\sin(2\varphi) > 0$, $n_{\mathrm{crit}} \le n(\varphi)$. -/
theorem ruptureIndexFn_ge_criticalRuptureIndex {y₀ ε z₀ φ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) (hsin2 : 0 < Real.sin (2 * φ)) :
    criticalRuptureIndex y₀ ε z₀ ≤ ruptureIndexFn y₀ ε z₀ φ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hpref : 0 ≤ 96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) := by positivity
  rw [criticalRuptureIndex_def, ruptureIndexFn_def]
  exact mul_le_mul_of_nonneg_left (reducedRuptureFn_ge_sqrt hy₀ hCy hsin2) hpref

/-- Characterization of global minimizers of $n(\varphi)$ on $\sin(2\varphi) > 0$:
$n(\varphi) = n_{\mathrm{crit}} \iff \cos^2\varphi = \cos^2\varphi_{\mathrm{crit}}$. -/
theorem ruptureIndexFn_eq_criticalRuptureIndex_iff {y₀ ε z₀ φ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) (hsin2 : 0 < Real.sin (2 * φ)) :
    ruptureIndexFn y₀ ε z₀ φ = criticalRuptureIndex y₀ ε z₀ ↔
      Real.cos φ ^ 2 = critCosSq y₀ z₀ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hpref : 96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) ≠ 0 := by positivity
  rw [ruptureIndexFn_def, criticalRuptureIndex_def, mul_right_inj' hpref]
  exact reducedRuptureFn_eq_sqrt_iff hy₀ hCy hsin2

/-! ### Four-Branch Quadrant Classification and Negative-z Rupture Direction -/

/-- Principal base critical angle
$$\varphi_1 = \arccos\!\left(\sqrt{\frac{y_0}{2 y_0 - C^{1/3}}}\right)$$
in the first quadrant. -/
noncomputable def critBaseAngle (y₀ z₀ : ℝ) : ℝ :=
  Real.arccos (Real.sqrt (critCosSq y₀ z₀))

/-- Definitional unfolding of `critBaseAngle`. -/
theorem critBaseAngle_def (y₀ z₀ : ℝ) :
    critBaseAngle y₀ z₀ = Real.arccos (Real.sqrt (critCosSq y₀ z₀)) :=
  rfl

/-- First-quadrant critical angle branch $\varphi_1 \in (0, \pi/4)$. -/
noncomputable def critAngleQ1 (y₀ z₀ : ℝ) : ℝ :=
  critBaseAngle y₀ z₀

/-- Definitional unfolding of `critAngleQ1`. -/
theorem critAngleQ1_def (y₀ z₀ : ℝ) :
    critAngleQ1 y₀ z₀ = critBaseAngle y₀ z₀ :=
  rfl

/-- Second-quadrant critical angle branch $\pi - \varphi_1 \in (3\pi/4, \pi)$. -/
noncomputable def critAngleQ2 (y₀ z₀ : ℝ) : ℝ :=
  Real.pi - critBaseAngle y₀ z₀

/-- Definitional unfolding of `critAngleQ2`. -/
theorem critAngleQ2_def (y₀ z₀ : ℝ) :
    critAngleQ2 y₀ z₀ = Real.pi - critBaseAngle y₀ z₀ :=
  rfl

/-- Third-quadrant critical angle branch $\pi + \varphi_1 \in (\pi, 5\pi/4) \subset (\pi, 3\pi/2)$.
-/
noncomputable def critAngleQ3 (y₀ z₀ : ℝ) : ℝ :=
  Real.pi + critBaseAngle y₀ z₀

/-- Definitional unfolding of `critAngleQ3`. -/
theorem critAngleQ3_def (y₀ z₀ : ℝ) :
    critAngleQ3 y₀ z₀ = Real.pi + critBaseAngle y₀ z₀ :=
  rfl

/-- Fourth-quadrant critical angle branch $2\pi - \varphi_1 \in (7\pi/4, 2\pi)$. -/
noncomputable def critAngleQ4 (y₀ z₀ : ℝ) : ℝ :=
  2 * Real.pi - critBaseAngle y₀ z₀

/-- Definitional unfolding of `critAngleQ4`. -/
theorem critAngleQ4_def (y₀ z₀ : ℝ) :
    critAngleQ4 y₀ z₀ = 2 * Real.pi - critBaseAngle y₀ z₀ :=
  rfl

/-- For $y_0 > 0$ and $0 < C < y_0^3$, the principal base critical angle lies strictly in
$(0, \pi/4)$. -/
theorem critBaseAngle_mem_Ioo {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critBaseAngle y₀ z₀ ∈ Set.Ioo 0 (Real.pi / 4) := by
  obtain ⟨hlo, hhi⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  rw [critBaseAngle_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [Real.arccos_pos]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  · have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hlt_sqrt : Real.cos (Real.pi / 4) < Real.sqrt (critCosSq y₀ z₀) := by
      rw [hcos_pi4]
      refine Real.lt_sqrt_of_sq_lt ?_
      have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      linarith
    have hpi4 : Real.pi / 4 = Real.arccos (Real.cos (Real.pi / 4)) :=
      (Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
    have hle1 : Real.sqrt (critCosSq y₀ z₀) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    rw [hpi4]
    exact Real.arccos_lt_arccos (by linarith [Real.neg_one_le_cos (Real.pi / 4)]) hlt_sqrt hle1

/-- First-quadrant critical angle membership $\varphi_1 \in (0, \pi/2)$. -/
theorem critAngleQ1_mem_Ioo {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critAngleQ1 y₀ z₀ ∈ Set.Ioo 0 (Real.pi / 2) := by
  obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  rw [critAngleQ1_def]
  exact ⟨h0, by linarith [Real.pi_pos]⟩

/-- Second-quadrant critical angle membership $\pi - \varphi_1 \in (\pi/2, \pi)$. -/
theorem critAngleQ2_mem_Ioo {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critAngleQ2 y₀ z₀ ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  rw [critAngleQ2_def]
  exact ⟨by linarith, by linarith⟩

/-- Third-quadrant critical angle membership $\pi + \varphi_1 \in (\pi, 3\pi/2)$. -/
theorem critAngleQ3_mem_Ioo {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critAngleQ3 y₀ z₀ ∈ Set.Ioo Real.pi (3 * Real.pi / 2) := by
  obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  rw [critAngleQ3_def]
  exact ⟨by linarith, by linarith [Real.pi_pos]⟩

/-- Fourth-quadrant critical angle membership $2\pi - \varphi_1 \in (3\pi/2, 2\pi)$. -/
theorem critAngleQ4_mem_Ioo {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critAngleQ4 y₀ z₀ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
  obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  rw [critAngleQ4_def]
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

private lemma cos_critBaseAngle {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.cos (critBaseAngle y₀ z₀) = Real.sqrt (critCosSq y₀ z₀) := by
  obtain ⟨hlo, hhi⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  have hnonneg : 0 ≤ Real.sqrt (critCosSq y₀ z₀) := Real.sqrt_nonneg _
  have hle1 : Real.sqrt (critCosSq y₀ z₀) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rw [critBaseAngle_def]
  exact Real.cos_arccos (by linarith) hle1

/-- Squared cosine on the first-quadrant critical branch equals `critCosSq`. -/
theorem cos_sq_critAngleQ1 {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.cos (critAngleQ1 y₀ z₀) ^ 2 = critCosSq y₀ z₀ := by
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  rw [critAngleQ1_def, cos_critBaseAngle hy₀ hC0 hCy, Real.sq_sqrt (by linarith)]

/-- Squared cosine on the second-quadrant critical branch equals `critCosSq`. -/
theorem cos_sq_critAngleQ2 {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.cos (critAngleQ2 y₀ z₀) ^ 2 = critCosSq y₀ z₀ := by
  rw [critAngleQ2_def, Real.cos_pi_sub, neg_sq, ← critAngleQ1_def]
  exact cos_sq_critAngleQ1 hy₀ hC0 hCy

/-- Squared cosine on the third-quadrant critical branch equals `critCosSq`. -/
theorem cos_sq_critAngleQ3 {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.cos (critAngleQ3 y₀ z₀) ^ 2 = critCosSq y₀ z₀ := by
  rw [critAngleQ3_def, add_comm, Real.cos_add_pi, neg_sq, ← critAngleQ1_def]
  exact cos_sq_critAngleQ1 hy₀ hC0 hCy

/-- Squared cosine on the fourth-quadrant critical branch equals `critCosSq`. -/
theorem cos_sq_critAngleQ4 {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.cos (critAngleQ4 y₀ z₀) ^ 2 = critCosSq y₀ z₀ := by
  rw [critAngleQ4_def, Real.cos_two_pi_sub, ← critAngleQ1_def]
  exact cos_sq_critAngleQ1 hy₀ hC0 hCy

private lemma sin_two_mul_critBaseAngle_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    0 < Real.sin (2 * critBaseAngle y₀ z₀) := by
  obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private lemma radialRuptureRadius_neg_of_pos_C {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hcos : 0 < Real.cos φ) :
    radialRuptureRadius y₀ z₀ φ < 0 := by
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  rw [radialRuptureRadius_def, neg_div, neg_lt_zero]
  positivity

private lemma radialRuptureRadius_pos_of_pos_C {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hcos : Real.cos φ < 0) :
    0 < radialRuptureRadius y₀ z₀ φ := by
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  rw [radialRuptureRadius_def]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos hc0 hy32)) hcos

/-- First-quadrant branch signs: $n(\varphi_1) = n_{\mathrm{crit}} > 0$, but the critical radius
is unphysical ($r^*(\varphi_1) < 0$). -/
theorem critAngleQ1_branch_signs {y₀ ε z₀ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ruptureIndexFn y₀ ε z₀ (critAngleQ1 y₀ z₀) = criticalRuptureIndex y₀ ε z₀ ∧
      0 < ruptureIndexFn y₀ ε z₀ (critAngleQ1 y₀ z₀) ∧
      radialRuptureRadius y₀ z₀ (critAngleQ1 y₀ z₀) < 0 := by
  have hsin2 : 0 < Real.sin (2 * critAngleQ1 y₀ z₀) :=
    sin_two_mul_critBaseAngle_pos hy₀ hC0 hCy
  have hidx : ruptureIndexFn y₀ ε z₀ (critAngleQ1 y₀ z₀) = criticalRuptureIndex y₀ ε z₀ :=
    (ruptureIndexFn_eq_criticalRuptureIndex_iff hy₀ hε hCy hsin2).mpr
      (cos_sq_critAngleQ1 hy₀ hC0 hCy)
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  have hcos : 0 < Real.cos (critAngleQ1 y₀ z₀) := by
    rw [critAngleQ1_def, cos_critBaseAngle hy₀ hC0 hCy]
    exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨hidx, ?_, radialRuptureRadius_neg_of_pos_C hy₀ hC0 hcos⟩
  rw [hidx]
  exact criticalRuptureIndex_pos hy₀ hε hCy

/-- Second-quadrant branch signs: $r^*(\pi - \varphi_1) > 0$, but the rupture index is negative
($n(\pi - \varphi_1) = -n_{\mathrm{crit}} < 0$). -/
theorem critAngleQ2_branch_signs {y₀ ε z₀ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ruptureIndexFn y₀ ε z₀ (critAngleQ2 y₀ z₀) = -criticalRuptureIndex y₀ ε z₀ ∧
      ruptureIndexFn y₀ ε z₀ (critAngleQ2 y₀ z₀) < 0 ∧
      0 < radialRuptureRadius y₀ z₀ (critAngleQ2 y₀ z₀) := by
  obtain ⟨hidx1, _, _⟩ := critAngleQ1_branch_signs hy₀ hε hC0 hCy
  have hidx2 : ruptureIndexFn y₀ ε z₀ (critAngleQ2 y₀ z₀) = -criticalRuptureIndex y₀ ε z₀ := by
    have hrel : ruptureIndexFn y₀ ε z₀ (critAngleQ2 y₀ z₀) =
        -ruptureIndexFn y₀ ε z₀ (critAngleQ1 y₀ z₀) := by
      rw [ruptureIndexFn_def, ruptureIndexFn_def, reducedRuptureFn_def, reducedRuptureFn_def,
        critAngleQ2_def, critAngleQ1_def]
      have harg : 2 * (Real.pi - critBaseAngle y₀ z₀) =
          2 * Real.pi - 2 * critBaseAngle y₀ z₀ := by ring
      rw [Real.cos_pi_sub, neg_sq, harg, Real.sin_two_pi_sub]
      ring
    rw [hrel, hidx1]
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  have hcos : Real.cos (critAngleQ2 y₀ z₀) < 0 := by
    rw [critAngleQ2_def, Real.cos_pi_sub, cos_critBaseAngle hy₀ hC0 hCy, neg_lt_zero]
    exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨hidx2, ?_, radialRuptureRadius_pos_of_pos_C hy₀ hC0 hcos⟩
  rw [hidx2, neg_lt_zero]
  exact criticalRuptureIndex_pos hy₀ hε hCy

/-- Third-quadrant branch signs: $\pi + \varphi_1 \in (\pi, 3\pi/2)$ is the unique physical branch
satisfying both $n(\pi + \varphi_1) = n_{\mathrm{crit}} > 0$ and $r^*(\pi + \varphi_1) > 0$. -/
theorem critAngleQ3_branch_signs {y₀ ε z₀ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ruptureIndexFn y₀ ε z₀ (critAngleQ3 y₀ z₀) = criticalRuptureIndex y₀ ε z₀ ∧
      0 < ruptureIndexFn y₀ ε z₀ (critAngleQ3 y₀ z₀) ∧
      0 < radialRuptureRadius y₀ z₀ (critAngleQ3 y₀ z₀) := by
  obtain ⟨hidx1, _, _⟩ := critAngleQ1_branch_signs hy₀ hε hC0 hCy
  have hidx3 : ruptureIndexFn y₀ ε z₀ (critAngleQ3 y₀ z₀) = criticalRuptureIndex y₀ ε z₀ := by
    rw [critAngleQ3_def, add_comm, ruptureIndexFn_add_pi, ← critAngleQ1_def, hidx1]
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  have hcos : Real.cos (critAngleQ3 y₀ z₀) < 0 := by
    rw [critAngleQ3_def, add_comm, Real.cos_add_pi, cos_critBaseAngle hy₀ hC0 hCy, neg_lt_zero]
    exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨hidx3, ?_, radialRuptureRadius_pos_of_pos_C hy₀ hC0 hcos⟩
  rw [hidx3]
  exact criticalRuptureIndex_pos hy₀ hε hCy

/-- Fourth-quadrant branch signs: both $n(2\pi - \varphi_1) = -n_{\mathrm{crit}} < 0$ and
$r^*(2\pi - \varphi_1) < 0$ are negative. -/
theorem critAngleQ4_branch_signs {y₀ ε z₀ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ruptureIndexFn y₀ ε z₀ (critAngleQ4 y₀ z₀) = -criticalRuptureIndex y₀ ε z₀ ∧
      ruptureIndexFn y₀ ε z₀ (critAngleQ4 y₀ z₀) < 0 ∧
      radialRuptureRadius y₀ z₀ (critAngleQ4 y₀ z₀) < 0 := by
  obtain ⟨hidx1, _, _⟩ := critAngleQ1_branch_signs hy₀ hε hC0 hCy
  have hidx4 : ruptureIndexFn y₀ ε z₀ (critAngleQ4 y₀ z₀) = -criticalRuptureIndex y₀ ε z₀ := by
    have hrel : ruptureIndexFn y₀ ε z₀ (critAngleQ4 y₀ z₀) =
        -ruptureIndexFn y₀ ε z₀ (critAngleQ1 y₀ z₀) := by
      rw [ruptureIndexFn_def, ruptureIndexFn_def, reducedRuptureFn_def, reducedRuptureFn_def,
        critAngleQ4_def, critAngleQ1_def]
      have harg : 2 * (2 * Real.pi - critBaseAngle y₀ z₀) =
          (2 * Real.pi - 2 * critBaseAngle y₀ z₀) + 2 * Real.pi := by ring
      rw [Real.cos_two_pi_sub, harg, Real.sin_add_two_pi, Real.sin_two_pi_sub]
      ring
    rw [hrel, hidx1]
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  have hcos : 0 < Real.cos (critAngleQ4 y₀ z₀) := by
    rw [critAngleQ4_def, Real.cos_two_pi_sub, cos_critBaseAngle hy₀ hC0 hCy]
    exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨hidx4, ?_, radialRuptureRadius_neg_of_pos_C hy₀ hC0 hcos⟩
  rw [hidx4, neg_lt_zero]
  exact criticalRuptureIndex_pos hy₀ hε hCy

/-- Cartesian displacement coordinate $z(\varphi) = r^*(\varphi)\cos\varphi$ at the polar
double root. -/
noncomputable def ruptureCartesianZ (y₀ z₀ φ : ℝ) : ℝ :=
  radialRuptureRadius y₀ z₀ φ * Real.cos φ

/-- Definitional unfolding of `ruptureCartesianZ`. -/
theorem ruptureCartesianZ_def (y₀ z₀ φ : ℝ) :
    ruptureCartesianZ y₀ z₀ φ = radialRuptureRadius y₀ z₀ φ * Real.cos φ :=
  rfl

/-- Cartesian momentum coordinate $p(\varphi) = r^*(\varphi)\sin\varphi$ at the polar
double root. -/
noncomputable def ruptureCartesianP (y₀ z₀ φ : ℝ) : ℝ :=
  radialRuptureRadius y₀ z₀ φ * Real.sin φ

/-- Definitional unfolding of `ruptureCartesianP`. -/
theorem ruptureCartesianP_def (y₀ z₀ φ : ℝ) :
    ruptureCartesianP y₀ z₀ φ = radialRuptureRadius y₀ z₀ φ * Real.sin φ :=
  rfl

/-- Cancellation of $\cos\varphi$ in $z(\varphi) = r^*(\varphi)\cos\varphi$ whenever
$\cos\varphi \ne 0$:
$$z(\varphi) = -C^{1/3} y_0^{3/2}.$$ -/
theorem ruptureCartesianZ_eq_of_cos_ne_zero {y₀ z₀ φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    ruptureCartesianZ y₀ z₀ φ = -Real.signedCbrt (ruptureParamC y₀ z₀) * y₀ ^ ((3 : ℝ) / 2) := by
  rw [ruptureCartesianZ_def, radialRuptureRadius_def, div_mul_cancel₀ _ hcos]
  ring

/-- Negative-$z$ rupture direction at the physical third-quadrant critical angle
$\varphi_{\mathrm{crit}} = \pi + \varphi_1$: $z(\varphi_{\mathrm{crit}}) < 0$ whenever
$y_0 > 0$ and $0 < C < y_0^3$. -/
theorem ruptureCartesianZ_critAngleQ3_neg {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ruptureCartesianZ y₀ z₀ (critAngleQ3 y₀ z₀) < 0 := by
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  have hcos : Real.cos (critAngleQ3 y₀ z₀) ≠ 0 := by
    rw [critAngleQ3_def, add_comm, Real.cos_add_pi, cos_critBaseAngle hy₀ hC0 hCy]
    exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  rw [ruptureCartesianZ_eq_of_cos_ne_zero hcos]
  nlinarith

/-- Negative-$p$ rupture momentum at the physical third-quadrant critical angle
$\varphi_{\mathrm{crit}} = \pi + \varphi_1$: $p(\varphi_{\mathrm{crit}}) < 0$ whenever
$y_0 > 0$ and $0 < C < y_0^3$. -/
theorem ruptureCartesianP_critAngleQ3_neg {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ruptureCartesianP y₀ z₀ (critAngleQ3 y₀ z₀) < 0 := by
  obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  have hcos : Real.cos (critAngleQ3 y₀ z₀) < 0 := by
    rw [critAngleQ3_def, add_comm, Real.cos_add_pi, cos_critBaseAngle hy₀ hC0 hCy, neg_lt_zero]
    exact Real.sqrt_pos.mpr (by linarith)
  have hr : 0 < radialRuptureRadius y₀ z₀ (critAngleQ3 y₀ z₀) :=
    radialRuptureRadius_pos_of_pos_C hy₀ hC0 hcos
  have hsin : Real.sin (critAngleQ3 y₀ z₀) < 0 := by
    rw [critAngleQ3_def, add_comm, Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  rw [ruptureCartesianP_def]
  exact mul_neg_of_pos_of_neg hr hsin

/-- For any positive sub-separatrix initial displacement $0 < z_0 < \frac{1}{2} y_0^{5/2}$ with
$y_0 > 0$, the physical third-quadrant rupture occurs strictly in the negative-$z$, negative-$p$
quadrant ($z < 0$ and $p < 0$). -/
theorem ruptureCartesian_critAngleQ3_neg_of_pos_subSep {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hz₀ : 0 < z₀) (hsub : z₀ < y₀ ^ ((5 : ℝ) / 2) / 2) :
    ruptureCartesianZ y₀ z₀ (critAngleQ3 y₀ z₀) < 0 ∧
      ruptureCartesianP y₀ z₀ (critAngleQ3 y₀ z₀) < 0 := by
  have hC0 : 0 < ruptureParamC y₀ z₀ := by
    apply ruptureParamC_pos hy₀ hz₀.ne'
    have hs : 0 < y₀ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
    linarith
  have hCy : ruptureParamC y₀ z₀ < y₀ ^ 3 :=
    (ruptureParamC_lt_pow_three_iff_of_pos hy₀ hz₀).mpr hsub
  exact ⟨ruptureCartesianZ_critAngleQ3_neg hy₀ hC0 hCy,
    ruptureCartesianP_critAngleQ3_neg hy₀ hC0 hCy⟩

/-! ### Half-Angle Representation, Sharp Domain Threshold, and Uniqueness of Q3 Branch -/

/-- Half-angle rational cosine expression
$$A(C, y_0) = \frac{C^{1/3}}{2 y_0 - C^{1/3}}$$
entering the equivalent symbolic formula $\varphi_{\mathrm{crit}} = \pm\frac{1}{2}\arccos A(C, y_0)$
from Subsection 2.1 (`paper3.tex`, lines 415–421). -/
noncomputable def critHalfAngleCos (y₀ z₀ : ℝ) : ℝ :=
  Real.signedCbrt (ruptureParamC y₀ z₀) / (2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))

/-- Definitional unfolding of `critHalfAngleCos`. -/
theorem critHalfAngleCos_def (y₀ z₀ : ℝ) :
    critHalfAngleCos y₀ z₀ =
      Real.signedCbrt (ruptureParamC y₀ z₀) / (2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) :=
  rfl

/-- In the sub-separatrix regime $y_0 > 0$ and $0 < C < y_0^3$, the half-angle cosine
$A(C, y_0) = \frac{C^{1/3}}{2 y_0 - C^{1/3}}$ lies strictly in $(0, 1)$. -/
theorem critHalfAngleCos_mem_Ioo {y₀ z₀ : ℝ}
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critHalfAngleCos y₀ z₀ ∈ Set.Ioo 0 1 := by
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
  have hden : 0 < 2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) := by linarith
  rw [critHalfAngleCos_def, Set.mem_Ioo]
  exact ⟨div_pos hc0 hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Double-angle identity $\cos(2\varphi_1) = \frac{C^{1/3}}{2 y_0 - C^{1/3}}$ linking
`critBaseAngle` to `critHalfAngleCos`. -/
theorem cos_two_mul_critBaseAngle {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.cos (2 * critBaseAngle y₀ z₀) = critHalfAngleCos y₀ z₀ := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
  have hden : 2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) ≠ 0 := by linarith
  rw [Real.cos_two_mul, ← critAngleQ1_def, cos_sq_critAngleQ1 hy₀ hC0 hCy, critCosSq_def,
    critHalfAngleCos_def]
  field_simp
  ring

/-- Equivalent half-angle representation
$\varphi_1 = \frac{1}{2}\arccos\!\left(\frac{C^{1/3}}{2 y_0 - C^{1/3}}\right)$
from Subsection 2.1 (`paper3.tex`, lines 415–421). -/
theorem critBaseAngle_eq_half_arccos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    critBaseAngle y₀ z₀ = Real.arccos (critHalfAngleCos y₀ z₀) / 2 := by
  obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  have h2 : 2 * critBaseAngle y₀ z₀ = Real.arccos (critHalfAngleCos y₀ z₀) := by
    rw [← cos_two_mul_critBaseAngle hy₀ hC0 hCy,
      Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  linarith

/-- Sharp domain threshold: the hypothesis $2 y_0 - C^{1/3} > 0$ stated at line 401 of `paper3.tex`
is strictly weaker than the sub-separatrix condition $C < y_0^3$. Whenever $y_0 < C^{1/3} < 2 y_0$,
$2 y_0 - C^{1/3} > 0$ holds yet $\mathrm{critCosSq} > 1$, so no real angle satisfies
$\cos^2\varphi = \mathrm{critCosSq}$. -/
theorem one_lt_critCosSq_of_lt_signedCbrt_lt_two_mul {y₀ z₀ : ℝ}
    (h1 : y₀ < Real.signedCbrt (ruptureParamC y₀ z₀))
    (h2 : Real.signedCbrt (ruptureParamC y₀ z₀) < 2 * y₀) :
    1 < critCosSq y₀ z₀ ∧ ∀ φ : ℝ, Real.cos φ ^ 2 ≠ critCosSq y₀ z₀ := by
  have hden : 0 < 2 * y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) := by linarith
  have hgt : 1 < critCosSq y₀ z₀ := by
    rw [critCosSq_def, one_lt_div hden]
    linarith
  refine ⟨hgt, fun φ hEq ↦ ?_⟩
  have hle : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
  linarith

/-- Uniqueness of the physically realized third-quadrant rupture angle on $(0, 2\pi)$:
for $y_0 > 0$, $\varepsilon \ne 0$, and $0 < C < y_0^3$, `critAngleQ3 y₀ z₀` is the unique
angle $\varphi \in (0, 2\pi)$ satisfying $r^*(\varphi) > 0$, $n(\varphi) > 0$, and
$n(\varphi) = n_{\mathrm{crit}}$. -/
theorem existsUnique_physical_rupture_angle {y₀ ε z₀ : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0)
    (hC0 : 0 < ruptureParamC y₀ z₀) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    ∃! φ : ℝ, φ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      Real.cos φ ≠ 0 ∧ Real.sin (2 * φ) ≠ 0 ∧
      0 < radialRuptureRadius y₀ z₀ φ ∧
      0 < ruptureIndexFn y₀ ε z₀ φ ∧
      ruptureIndexFn y₀ ε z₀ φ = criticalRuptureIndex y₀ ε z₀ := by
  obtain ⟨hidx, hn_pos, hr_pos⟩ := critAngleQ3_branch_signs hy₀ hε hC0 hCy
  obtain ⟨hlo, _⟩ := critCosSq_mem_Ioo hy₀ hC0 hCy
  obtain ⟨hmem_pi, hmem_3pi2⟩ := critAngleQ3_mem_Ioo hy₀ hC0 hCy
  have hcos3 : Real.cos (critAngleQ3 y₀ z₀) < 0 := by
    rw [critAngleQ3_def, add_comm, Real.cos_add_pi, cos_critBaseAngle hy₀ hC0 hCy, neg_lt_zero]
    exact Real.sqrt_pos.mpr (by linarith)
  have hsin3 : Real.sin (critAngleQ3 y₀ z₀) < 0 := by
    obtain ⟨h0, h4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
    rw [critAngleQ3_def, add_comm, Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hsin2_3 : Real.sin (2 * critAngleQ3 y₀ z₀) ≠ 0 := by
    rw [Real.sin_two_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsin3.ne) hcos3.ne
  refine ⟨critAngleQ3 y₀ z₀, ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    hcos3.ne, hsin2_3, hr_pos, hn_pos, hidx⟩, ?_⟩
  rintro φ ⟨⟨hφ0, hφ2π⟩, hcos_ne, hsin2_ne, hr_φ, hn_φ, heq_φ⟩
  have hcos_neg : Real.cos φ < 0 := by
    rcases lt_or_gt_of_ne hcos_ne with hlt | hgt
    · exact hlt
    · exact absurd (radialRuptureRadius_neg_of_pos_C hy₀ hC0 hgt) (not_lt.mpr hr_φ.le)
  have hsin2_pos : 0 < Real.sin (2 * φ) := by
    have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt hCy
    have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
    have hnum : 0 < y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 := by
      have hle : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤
          Real.signedCbrt (ruptureParamC y₀ z₀) := by nlinarith [Real.cos_sq_le_one φ]
      linarith
    have hpref : 0 < 96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) := by
      have hpi := Real.pi_pos
      have he2 := sq_pos_of_ne_zero hε
      positivity
    rw [ruptureIndexFn_def, reducedRuptureFn_def] at hn_φ
    rcases lt_or_gt_of_ne hsin2_ne with hlt | hgt
    · have hred_neg :
          (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) /
            Real.sin (2 * φ) < 0 := div_neg_of_pos_of_neg hnum hlt
      exact absurd (mul_neg_of_pos_of_neg hpref hred_neg) (not_lt.mpr hn_φ.le)
    · exact hgt
  have hsin_neg : Real.sin φ < 0 := by
    rw [Real.sin_two_mul] at hsin2_pos
    nlinarith
  have hφ_gt_pi : Real.pi < φ := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0.le hle
    linarith
  have hφ_lt_3pi2 : φ < 3 * Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hcos_eq : Real.cos φ = Real.cos (φ - 2 * Real.pi) := by
      rw [← Real.cos_add_two_pi (φ - 2 * Real.pi)]
      ring_nf
    have hnonneg : 0 ≤ Real.cos (φ - 2 * Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith
  have hcos_sq : Real.cos φ ^ 2 = critCosSq y₀ z₀ :=
    (ruptureIndexFn_eq_criticalRuptureIndex_iff hy₀ hε hCy hsin2_pos).mp heq_φ
  have hcos_eq_q3 : Real.cos φ = Real.cos (critAngleQ3 y₀ z₀) := by
    have hsq : Real.cos φ ^ 2 = Real.cos (critAngleQ3 y₀ z₀) ^ 2 := by
      rw [hcos_sq, cos_sq_critAngleQ3 hy₀ hC0 hCy]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
    · exact heq
    · linarith
  have hshift_eq : Real.cos (φ - Real.pi) = Real.cos (critBaseAngle y₀ z₀) := by
    have h1 : Real.cos (φ - Real.pi) = -Real.cos φ := by
      rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
      ring
    have h2 : Real.cos (critAngleQ3 y₀ z₀) = -Real.cos (critBaseAngle y₀ z₀) := by
      rw [critAngleQ3_def, add_comm, Real.cos_add_pi]
    linarith
  obtain ⟨hb0, hb4⟩ := critBaseAngle_mem_Ioo hy₀ hC0 hCy
  have hφp_mem : φ - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hb_mem : critBaseAngle y₀ z₀ ∈ Set.Icc 0 Real.pi := ⟨hb0.le, by linarith [Real.pi_pos]⟩
  have harc : φ - Real.pi = critBaseAngle y₀ z₀ := by
    calc
      φ - Real.pi = Real.arccos (Real.cos (φ - Real.pi)) :=
        (Real.arccos_cos hφp_mem.1 hφp_mem.2).symm
      _ = Real.arccos (Real.cos (critBaseAngle y₀ z₀)) := by rw [hshift_eq]
      _ = critBaseAngle y₀ z₀ := Real.arccos_cos hb_mem.1 hb_mem.2
  rw [critAngleQ3_def]
  linarith

end Papers.arxiv_2512_00121
