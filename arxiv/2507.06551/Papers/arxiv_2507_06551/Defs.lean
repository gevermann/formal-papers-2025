module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for IMVL Block-Centered Contaminant Transport Schemes

Foundational definitions for the equilibrium-adsorption contaminant transport model, the Integral
Method with Variational Limit (IMVL) triple integral and moments, the four-parameter family of
node-centered and staggered block-centered stencil operators (including HOS1–HOS4), and the
periodic discrete inner product spaces and fully discrete Euler schemes on `ZMod J`.

## Main declarations

* Isotherms and standing assumptions (`Section 2`): `linearIsotherm`,
  `langmuirIsotherm`, `langmuirIsothermSigned`, `freundlichIsotherm`, `freundlichIsothermSigned`,
  `adsorptionTerm`, `psiFn`, `IsModelH1`, `IsModelH2`, `IsModelH3`, `IsModelH4`.
* IMVL triple integral and moments (`Section 3.1`): `imvlInt`, `imvlMoment`, `imvlAbsMoment`,
  `imvlNormMoment`, `imvlNormAbsMoment`.
* Four-parameter stencil coefficients and continuous operators (`Section 3.2`): `coeffA2`,
  `coeffA1`, `coeffA0`, `coeffD1`, `coeffD2`, `coeffB1`, `coeffB2`, `coercivityRadius`,
  `upperRadius`, `advectionBoundConst`, `contAvgOp`, `contNodeDiffOp`, `contStagDiffOp`, and
  the specialized parameter sets `hos1*`, `hos2*`, `hos3*`, `hos4*`.
* Periodic grid spaces, circulant discrete operators, and fully discrete scheme (`Section 3.3`):
  `gridNode`, `gridCenter`, `gridInner`, `gridNormSq`, `gridNorm`, `gridMaxNorm`, `avgOp`,
  `avgKernel`, `nodeDiffOp`, `stagDiffCellToNodeOp`, `stagDiffNodeToCellOp`, `timeDiff`,
  `PeriodicSchemeEq1`, `PeriodicSchemeEq2`, `IsPeriodicSchemeSolution`,
  `IsPeriodicFirstOrderSolution`.

## Source correspondence

* Section 2 (`Manuscript.tex:241-296`): isotherms, `\eqref{eq-3}`, `(H1)`–`(H4)`.
* Section 3.1 (`Manuscript.tex:341-376`): triple integral, $e_k$, $B_k$, $\tilde{e}_k$,
  $\tilde{B}_k$.
* Section 3.2 (`Manuscript.tex:383-603`): `coeffA*`, `coeffD*`, `coeffB*`, continuous operators,
  HOS1–HOS4.
* Section 3.3.1 & Section 3.3.2 end (`Manuscript.tex:606-705, 810-816`): periodic spaces $S_c$,
  $S_z$, discrete norms, `\eqref{eq-dis1}`–`\eqref{eq-dis2}`, and 4-equation discrete form.

## Formalization Notes

* `coercivityRadius` uses the repaired expression $R_a = a_0 - 2|a_1| - 2|a_2|$ matching the
  standing stability criterion (`Manuscript.tex:818`), rather than $a_0 - 2a_1 - 2a_2$ stated in
  Lemma 4.1 (`\label{lem-3.1}`, `Manuscript.tex:869`).
* For HOS4 (`Manuscript.tex:587-592`), the parameter pairs $(9\sqrt{3/119}, 183/76160)$ and
  $(2\sqrt{6/7}, 1/70)$ belong to the staggered $(\mathcal{A}, \delta)$ and node-centered
  $(\mathcal{A}^*, \mathcal{H})$ operators respectively.

-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators Matrix

/-! ### 1. Contaminant Transport Model and Adsorption Isotherms -/

section ModelDefs

/-- Linear equilibrium adsorption isotherm $\varphi(c) = K_d c$. -/
def linearIsotherm (Kd c : ℝ) : ℝ := Kd * c

theorem linearIsotherm_def (Kd : ℝ) : linearIsotherm Kd = fun c ↦ Kd * c := by rfl

@[simp, grind =]
theorem linearIsotherm_apply (Kd c : ℝ) : linearIsotherm Kd c = Kd * c := by rfl

/-- Langmuir equilibrium adsorption isotherm $\varphi(c) = \frac{K_L S_m c}{1 + K_L c}$. -/
noncomputable def langmuirIsotherm (KL Sm c : ℝ) : ℝ := KL * Sm * c / (1 + KL * c)

theorem langmuirIsotherm_def (KL Sm : ℝ) :
    langmuirIsotherm KL Sm = fun c ↦ KL * Sm * c / (1 + KL * c) := by rfl

@[simp, grind =]
theorem langmuirIsotherm_apply (KL Sm c : ℝ) :
    langmuirIsotherm KL Sm c = KL * Sm * c / (1 + KL * c) := by rfl

/-- Odd monotone extension of the Langmuir isotherm to all of $\mathbb{R}$, matching
`langmuirIsotherm KL Sm c` on $c \ge 0$. -/
noncomputable def langmuirIsothermSigned (KL Sm c : ℝ) : ℝ := KL * Sm * c / (1 + KL * |c|)

theorem langmuirIsothermSigned_def (KL Sm : ℝ) :
    langmuirIsothermSigned KL Sm = fun c ↦ KL * Sm * c / (1 + KL * |c|) := by rfl

@[simp, grind =]
theorem langmuirIsothermSigned_apply (KL Sm c : ℝ) :
    langmuirIsothermSigned KL Sm c = KL * Sm * c / (1 + KL * |c|) := by rfl

theorem langmuirIsothermSigned_eq_of_nonneg {KL Sm c : ℝ} (hc : 0 ≤ c) :
    langmuirIsothermSigned KL Sm c = langmuirIsotherm KL Sm c := by
  simp [langmuirIsothermSigned_apply, langmuirIsotherm_apply, abs_of_nonneg hc]

/-- Freundlich equilibrium adsorption isotherm $\varphi(c) = K_F c^\alpha$ for $c \ge 0$. -/
noncomputable def freundlichIsotherm (KF α c : ℝ) : ℝ := KF * c ^ α

theorem freundlichIsotherm_def (KF α : ℝ) :
    freundlichIsotherm KF α = fun c ↦ KF * c ^ α := by rfl

@[simp, grind =]
theorem freundlichIsotherm_apply (KF α c : ℝ) :
    freundlichIsotherm KF α c = KF * c ^ α := by rfl

/-- Odd monotone extension of the Freundlich isotherm to all of $\mathbb{R}$, matching
`freundlichIsotherm KF α c` on $c \ge 0$. -/
noncomputable def freundlichIsothermSigned (KF α c : ℝ) : ℝ :=
  if 0 ≤ c then KF * c ^ α else -(KF * (-c) ^ α)

theorem freundlichIsothermSigned_def (KF α : ℝ) :
    freundlichIsothermSigned KF α =
      fun c ↦ if 0 ≤ c then KF * c ^ α else -(KF * (-c) ^ α) := by rfl

@[simp, grind =]
theorem freundlichIsothermSigned_apply (KF α c : ℝ) :
    freundlichIsothermSigned KF α c =
      if 0 ≤ c then KF * c ^ α else -(KF * (-c) ^ α) := by rfl

theorem freundlichIsothermSigned_eq_of_nonneg {KF α c : ℝ} (hc : 0 ≤ c) :
    freundlichIsothermSigned KF α c = freundlichIsotherm KF α c := by
  simp [freundlichIsothermSigned_apply, freundlichIsotherm_apply, hc]

/-- Scaled sorption function $\phi(c) = \frac{\rho_b}{n} \varphi(c)$ in `\eqref{eq-3}`. -/
noncomputable def adsorptionTerm (rhob n : ℝ) (φ : ℝ → ℝ) (c : ℝ) : ℝ := (rhob / n) * φ c

theorem adsorptionTerm_def (rhob n : ℝ) (φ : ℝ → ℝ) :
    adsorptionTerm rhob n φ = fun c ↦ (rhob / n) * φ c := by rfl

@[simp, grind =]
theorem adsorptionTerm_apply (rhob n : ℝ) (φ : ℝ → ℝ) (c : ℝ) :
    adsorptionTerm rhob n φ c = (rhob / n) * φ c := by rfl

/-- Total mass density function $\psi(c) = c + \phi(c)$ appearing in assumption `(H4)`. -/
def psiFn (φ : ℝ → ℝ) (c : ℝ) : ℝ := c + φ c

theorem psiFn_def (φ : ℝ → ℝ) : psiFn φ = fun c ↦ c + φ c := by rfl

@[simp, grind =]
theorem psiFn_apply (φ : ℝ → ℝ) (c : ℝ) : psiFn φ c = c + φ c := by rfl

/-- Global Hölder continuity on $\mathbb{R}$ with exponent $\alpha \in (0, 1]$. -/
def IsHolderContinuousOnReal (φ : ℝ → ℝ) : Prop :=
  ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧ ∀ a b : ℝ, |φ a - φ b| ≤ C * |a - b| ^ α

theorem isHolderContinuousOnReal_iff (φ : ℝ → ℝ) :
    IsHolderContinuousOnReal φ ↔
      ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧ ∀ a b : ℝ, |φ a - φ b| ≤ C * |a - b| ^ α := by rfl

/-- Assumption `(H1)`: $\phi$ is Hölder continuous and monotone increasing on $\mathbb{R}$. -/
def IsModelH1 (φ : ℝ → ℝ) : Prop :=
  IsHolderContinuousOnReal φ ∧ Monotone φ

theorem isModelH1_iff (φ : ℝ → ℝ) :
    IsModelH1 φ ↔ IsHolderContinuousOnReal φ ∧ Monotone φ := by rfl

/-- Assumption `(H2)`: initial data $c_0$ is continuous and non-negative on $(0, x_R)$. -/
def IsModelH2 (xR : ℝ) (c0 : ℝ → ℝ) : Prop :=
  ContinuousOn c0 (Set.Ioo 0 xR) ∧ ∀ x ∈ Set.Ioo 0 xR, 0 ≤ c0 x

theorem isModelH2_iff (xR : ℝ) (c0 : ℝ → ℝ) :
    IsModelH2 xR c0 ↔ ContinuousOn c0 (Set.Ioo 0 xR) ∧ ∀ x ∈ Set.Ioo 0 xR, 0 ≤ c0 x := by rfl

/-- Assumption `(H3)`: $u \in C^1(\mathbb{R})$ and $D$ are $x_R$-periodic with
$0 < D_* \le D(x) \le D^*$. -/
def IsModelH3 (xR Dmin Dmax : ℝ) (u D : ℝ → ℝ) : Prop :=
  0 < Dmin ∧ Dmin ≤ Dmax ∧
    Function.Periodic u xR ∧ ContDiff ℝ 1 u ∧
    Function.Periodic D xR ∧ ∀ x : ℝ, Dmin ≤ D x ∧ D x ≤ Dmax

theorem isModelH3_iff (xR Dmin Dmax : ℝ) (u D : ℝ → ℝ) :
    IsModelH3 xR Dmin Dmax u D ↔
      0 < Dmin ∧ Dmin ≤ Dmax ∧
        Function.Periodic u xR ∧ ContDiff ℝ 1 u ∧
        Function.Periodic D xR ∧ ∀ x : ℝ, Dmin ≤ D x ∧ D x ≤ Dmax := by rfl

/-- Assumption `(H4)`: $\psi(c) = c + \phi(c)$ is continuous, satisfies $\psi(0) = 0$, is
strictly increasing, and satisfies $(\psi(a) - \psi(b))/(a - b) \ge 1$ for all $a \ne b$. -/
def IsModelH4 (φ : ℝ → ℝ) : Prop :=
  Continuous (psiFn φ) ∧ psiFn φ 0 = 0 ∧ StrictMono (psiFn φ) ∧
    ∀ a b : ℝ, a ≠ b → 1 ≤ (psiFn φ a - psiFn φ b) / (a - b)

theorem isModelH4_iff (φ : ℝ → ℝ) :
    IsModelH4 φ ↔
      Continuous (psiFn φ) ∧ psiFn φ 0 = 0 ∧ StrictMono (psiFn φ) ∧
        ∀ a b : ℝ, a ≠ b → 1 ≤ (psiFn φ a - psiFn φ b) / (a - b) := by rfl

/-- Any continuous monotone function $\phi$ with $\phi(0) = 0$ satisfies `(H4)`. -/
theorem isModelH4_of_continuous_monotone {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hmono : Monotone φ) (hzero : φ 0 = 0) : IsModelH4 φ := by
  rw [isModelH4_iff]
  refine ⟨continuous_id.add hcont, by simp [psiFn_apply, hzero], ?_, ?_⟩
  · intro a b hab
    have hle : φ a ≤ φ b := hmono hab.le
    simp only [psiFn_apply]
    linarith
  · intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : φ a ≤ φ b := hmono hlt.le
      have hden : a - b < 0 := sub_neg.mpr hlt
      have hnum : psiFn φ a - psiFn φ b ≤ a - b := by simp only [psiFn_apply]; linarith
      rw [one_le_div_of_neg hden]
      exact hnum
    · have hle : φ b ≤ φ a := hmono hgt.le
      have hden : 0 < a - b := sub_pos.mpr hgt
      have hnum : a - b ≤ psiFn φ a - psiFn φ b := by simp only [psiFn_apply]; linarith
      exact (le_div_iff₀ hden).mpr (by linarith)

/-- Assumption `(H4)` implies `Monotone φ`. -/
theorem IsModelH4.monotone_phi {φ : ℝ → ℝ} (h4 : IsModelH4 φ) : Monotone φ := by
  rw [isModelH4_iff] at h4
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hstep := h4.2.2.2 b a hlt.ne'
    have hden : 0 < b - a := sub_pos.mpr hlt
    have hmul := (le_div_iff₀ hden).mp hstep
    simp only [psiFn_apply] at hmul
    linarith

/-- Assumption `(H4)` implies $\phi(0) = 0$. -/
theorem IsModelH4.phi_zero {φ : ℝ → ℝ} (h4 : IsModelH4 φ) : φ 0 = 0 := by
  rw [isModelH4_iff] at h4
  have hz := h4.2.1
  simp only [psiFn_apply, zero_add] at hz
  exact hz

/-- Assumption `(H4)` implies continuity of $\phi$. -/
theorem IsModelH4.continuous_phi {φ : ℝ → ℝ} (h4 : IsModelH4 φ) : Continuous φ := by
  rw [isModelH4_iff] at h4
  have hc : (fun c ↦ psiFn φ c - c) = φ := by ext c; simp [psiFn_apply]
  rw [← hc]
  exact h4.1.sub continuous_id

end ModelDefs

/-! ### 2. IMVL Triple Integral and Moments -/

section ImvlDefs

/-- Triple variational-limit integral $\int_{xx} f$ centered at $x_i$ with parameters
$\varepsilon_1, \varepsilon_2$:
$\int_{x_i}^{x_i+\varepsilon_2} \int_{x_i-\varepsilon_1}^{x_i} \int_{x_a}^{x_b}
f(x)\,\mathrm{d}x\,\mathrm{d}x_a\,\mathrm{d}x_b$. -/
noncomputable def imvlInt (xi eps1 eps2 : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ xb in xi..(xi + eps2), ∫ xa in (xi - eps1)..xi, ∫ x in xa..xb, f x

theorem imvlInt_def (xi eps1 eps2 : ℝ) :
    imvlInt xi eps1 eps2 =
      fun f ↦ ∫ xb in xi..(xi + eps2), ∫ xa in (xi - eps1)..xi, ∫ x in xa..xb, f x := by rfl

@[simp]
theorem imvlInt_apply (xi eps1 eps2 : ℝ) (f : ℝ → ℝ) :
    imvlInt xi eps1 eps2 f =
      ∫ xb in xi..(xi + eps2), ∫ xa in (xi - eps1)..xi, ∫ x in xa..xb, f x := by rfl

/-- Exact IMVL moment $e_k = \frac{\varepsilon_1 \varepsilon_2^{k+2} +
\varepsilon_2 (-\varepsilon_1)^{k+2}}{(k+2)!}$. -/
noncomputable def imvlMoment (k : ℕ) (eps1 eps2 : ℝ) : ℝ :=
  (eps1 * eps2 ^ (k + 2) + eps2 * (-eps1) ^ (k + 2)) / ((k + 2).factorial : ℝ)

theorem imvlMoment_def (k : ℕ) :
    imvlMoment k =
      fun eps1 eps2 ↦
        (eps1 * eps2 ^ (k + 2) + eps2 * (-eps1) ^ (k + 2)) / ((k + 2).factorial : ℝ) := by rfl

@[simp, grind =]
theorem imvlMoment_apply (k : ℕ) (eps1 eps2 : ℝ) :
    imvlMoment k eps1 eps2 =
      (eps1 * eps2 ^ (k + 2) + eps2 * (-eps1) ^ (k + 2)) / ((k + 2).factorial : ℝ) := by rfl

/-- Absolute IMVL moment $B_k = \frac{\varepsilon_1 \varepsilon_2^{k+2} +
\varepsilon_2 \varepsilon_1^{k+2}}{(k+2)!}$. -/
noncomputable def imvlAbsMoment (k : ℕ) (eps1 eps2 : ℝ) : ℝ :=
  (eps1 * eps2 ^ (k + 2) + eps2 * eps1 ^ (k + 2)) / ((k + 2).factorial : ℝ)

theorem imvlAbsMoment_def (k : ℕ) :
    imvlAbsMoment k =
      fun eps1 eps2 ↦
        (eps1 * eps2 ^ (k + 2) + eps2 * eps1 ^ (k + 2)) / ((k + 2).factorial : ℝ) := by rfl

@[simp, grind =]
theorem imvlAbsMoment_apply (k : ℕ) (eps1 eps2 : ℝ) :
    imvlAbsMoment k eps1 eps2 =
      (eps1 * eps2 ^ (k + 2) + eps2 * eps1 ^ (k + 2)) / ((k + 2).factorial : ℝ) := by rfl

/-- Normalized IMVL moment $\tilde{e}_k = \frac{2(\varepsilon_2^{k+1} -
(-\varepsilon_1)^{k+1})}{(\varepsilon_1 + \varepsilon_2)(k+2)!}$. -/
noncomputable def imvlNormMoment (k : ℕ) (eps1 eps2 : ℝ) : ℝ :=
  2 * (eps2 ^ (k + 1) - (-eps1) ^ (k + 1)) / ((eps1 + eps2) * ((k + 2).factorial : ℝ))

theorem imvlNormMoment_def (k : ℕ) :
    imvlNormMoment k =
      fun eps1 eps2 ↦
        2 * (eps2 ^ (k + 1) - (-eps1) ^ (k + 1)) /
          ((eps1 + eps2) * ((k + 2).factorial : ℝ)) := by rfl

@[simp, grind =]
theorem imvlNormMoment_apply (k : ℕ) (eps1 eps2 : ℝ) :
    imvlNormMoment k eps1 eps2 =
      2 * (eps2 ^ (k + 1) - (-eps1) ^ (k + 1)) /
        ((eps1 + eps2) * ((k + 2).factorial : ℝ)) := by rfl

/-- Normalized absolute IMVL moment $\tilde{B}_k = \frac{2(\varepsilon_2^{k+1} +
\varepsilon_1^{k+1})}{(\varepsilon_1 + \varepsilon_2)(k+2)!}$. -/
noncomputable def imvlNormAbsMoment (k : ℕ) (eps1 eps2 : ℝ) : ℝ :=
  2 * (eps2 ^ (k + 1) + eps1 ^ (k + 1)) / ((eps1 + eps2) * ((k + 2).factorial : ℝ))

theorem imvlNormAbsMoment_def (k : ℕ) :
    imvlNormAbsMoment k =
      fun eps1 eps2 ↦
        2 * (eps2 ^ (k + 1) + eps1 ^ (k + 1)) /
          ((eps1 + eps2) * ((k + 2).factorial : ℝ)) := by rfl

@[simp, grind =]
theorem imvlNormAbsMoment_apply (k : ℕ) (eps1 eps2 : ℝ) :
    imvlNormAbsMoment k eps1 eps2 =
      2 * (eps2 ^ (k + 1) + eps1 ^ (k + 1)) /
        ((eps1 + eps2) * ((k + 2).factorial : ℝ)) := by rfl

end ImvlDefs

/-! ### 3. Parameterized Stencil Coefficients, Continuous Operators, and HOS1–HOS4 -/

section SchemeCoefficients

/-- Outer averaging stencil weight $a_2 = a_{-2}$. -/
def coeffA2 (a2 : ℝ) : ℝ := a2

theorem coeffA2_def : coeffA2 = fun a2 : ℝ ↦ a2 := by rfl

@[simp, grind =]
theorem coeffA2_apply (a2 : ℝ) : coeffA2 a2 = a2 := by rfl

/-- Nearest-neighbor averaging stencil weight $a_1 = a_{-1} = \frac{-48 a_2 + m^2}{12}$. -/
noncomputable def coeffA1 (m a2 : ℝ) : ℝ := (-48 * a2 + m ^ 2) / 12

theorem coeffA1_def (m : ℝ) : coeffA1 m = fun a2 ↦ (-48 * a2 + m ^ 2) / 12 := by rfl

@[simp, grind =]
theorem coeffA1_apply (m a2 : ℝ) : coeffA1 m a2 = (-48 * a2 + m ^ 2) / 12 := by rfl

/-- Center averaging stencil weight $a_0 = \frac{6 + 36 a_2 - m^2}{6}$. -/
noncomputable def coeffA0 (m a2 : ℝ) : ℝ := (6 + 36 * a2 - m ^ 2) / 6

theorem coeffA0_def (m : ℝ) : coeffA0 m = fun a2 ↦ (6 + 36 * a2 - m ^ 2) / 6 := by rfl

@[simp, grind =]
theorem coeffA0_apply (m a2 : ℝ) : coeffA0 m a2 = (6 + 36 * a2 - m ^ 2) / 6 := by rfl

/-- Inner node-centered derivative weight $d_1 = -d_{-1} = \frac{8 - m^2}{12}$. -/
noncomputable def coeffD1 (m : ℝ) : ℝ := (8 - m ^ 2) / 12

theorem coeffD1_def : coeffD1 = fun m : ℝ ↦ (8 - m ^ 2) / 12 := by rfl

@[simp, grind =]
theorem coeffD1_apply (m : ℝ) : coeffD1 m = (8 - m ^ 2) / 12 := by rfl

/-- Outer node-centered derivative weight $d_2 = -d_{-2} = \frac{-2 + m^2}{24}$. -/
noncomputable def coeffD2 (m : ℝ) : ℝ := (-2 + m ^ 2) / 24

theorem coeffD2_def : coeffD2 = fun m : ℝ ↦ (-2 + m ^ 2) / 24 := by rfl

@[simp, grind =]
theorem coeffD2_apply (m : ℝ) : coeffD2 m = (-2 + m ^ 2) / 24 := by rfl

/-- Inner staggered derivative weight $b_1 = -b_0 = \frac{9 - 2 m^2}{8}$. -/
noncomputable def coeffB1 (m : ℝ) : ℝ := (9 - 2 * m ^ 2) / 8

theorem coeffB1_def : coeffB1 = fun m : ℝ ↦ (9 - 2 * m ^ 2) / 8 := by rfl

@[simp, grind =]
theorem coeffB1_apply (m : ℝ) : coeffB1 m = (9 - 2 * m ^ 2) / 8 := by rfl

/-- Outer staggered derivative weight $b_2 = -b_{-1} = \frac{-1 + 2 m^2}{24}$. -/
noncomputable def coeffB2 (m : ℝ) : ℝ := (-1 + 2 * m ^ 2) / 24

theorem coeffB2_def : coeffB2 = fun m : ℝ ↦ (-1 + 2 * m ^ 2) / 24 := by rfl

@[simp, grind =]
theorem coeffB2_apply (m : ℝ) : coeffB2 m = (-1 + 2 * m ^ 2) / 24 := by rfl

/-- Averaging weights always sum to $1$: $a_0 + 2 a_1 + 2 a_2 = 1$. -/
theorem coeffA_sum (m a2 : ℝ) : coeffA0 m a2 + 2 * coeffA1 m a2 + 2 * coeffA2 a2 = 1 := by
  simp only [coeffA0_apply, coeffA1_apply, coeffA2_apply]
  ring

/-- Node-centered first-order consistency sum $2 d_1 + 4 d_2 = 1$. -/
theorem coeffD_weighted_sum (m : ℝ) : 2 * coeffD1 m + 4 * coeffD2 m = 1 := by
  simp only [coeffD1_apply, coeffD2_apply]
  ring

/-- Staggered first-order consistency sum $b_1 + 3 b_2 = 1$. -/
theorem coeffB_weighted_sum (m : ℝ) : coeffB1 m + 3 * coeffB2 m = 1 := by
  simp only [coeffB1_apply, coeffB2_apply]
  ring

/-- Repaired coercivity radius $R_a = a_0 - 2|a_1| - 2|a_2|$ matching the standing stability
criterion (`Manuscript.tex:818`). -/
noncomputable def coercivityRadius (m a2 : ℝ) : ℝ :=
  coeffA0 m a2 - 2 * |coeffA1 m a2| - 2 * |coeffA2 a2|

theorem coercivityRadius_def (m : ℝ) :
    coercivityRadius m = fun a2 ↦ coeffA0 m a2 - 2 * |coeffA1 m a2| - 2 * |coeffA2 a2| := by rfl

@[simp, grind =]
theorem coercivityRadius_apply (m a2 : ℝ) :
    coercivityRadius m a2 = coeffA0 m a2 - 2 * |coeffA1 m a2| - 2 * |coeffA2 a2| := by rfl

/-- Upper norm radius $R_b = |a_0| + 2|a_1| + 2|a_2|$. -/
noncomputable def upperRadius (m a2 : ℝ) : ℝ :=
  |coeffA0 m a2| + 2 * |coeffA1 m a2| + 2 * |coeffA2 a2|

theorem upperRadius_def (m : ℝ) :
    upperRadius m = fun a2 ↦ |coeffA0 m a2| + 2 * |coeffA1 m a2| + 2 * |coeffA2 a2| := by rfl

@[simp, grind =]
theorem upperRadius_apply (m a2 : ℝ) :
    upperRadius m a2 = |coeffA0 m a2| + 2 * |coeffA1 m a2| + 2 * |coeffA2 a2| := by rfl

/-- Constant $R_d = 4 d_1^2 + 4 d_2^2 + 8 |d_1 d_2|$ in Lemma 4.4. -/
noncomputable def advectionBoundConst (m : ℝ) : ℝ :=
  4 * (coeffD1 m) ^ 2 + 4 * (coeffD2 m) ^ 2 + 8 * |coeffD1 m * coeffD2 m|

theorem advectionBoundConst_def :
    advectionBoundConst =
      fun m ↦ 4 * (coeffD1 m) ^ 2 + 4 * (coeffD2 m) ^ 2 + 8 * |coeffD1 m * coeffD2 m| := by rfl

@[simp, grind =]
theorem advectionBoundConst_apply (m : ℝ) :
    advectionBoundConst m =
      4 * (coeffD1 m) ^ 2 + 4 * (coeffD2 m) ^ 2 + 8 * |coeffD1 m * coeffD2 m| := by rfl

theorem advectionBoundConst_eq_four_mul_sq (m : ℝ) :
    advectionBoundConst m = 4 * (|coeffD1 m| + |coeffD2 m|) ^ 2 := by
  simp only [advectionBoundConst_apply]
  rw [add_sq, sq_abs, sq_abs, abs_mul]
  ring

theorem coercivityRadius_le_upperRadius (m a2 : ℝ) :
    coercivityRadius m a2 ≤ upperRadius m a2 := by
  simp only [coercivityRadius_apply, upperRadius_apply]
  have h0 : coeffA0 m a2 ≤ |coeffA0 m a2| := le_abs_self _
  have h1 : 0 ≤ |coeffA1 m a2| := abs_nonneg _
  have h2 : 0 ≤ |coeffA2 a2| := abs_nonneg _
  linarith

/-- Continuous five-point averaging operator $\mathcal{A}(m, a_2) v(x)$ with spacing $h$. -/
noncomputable def contAvgOp (m a2 : ℝ) (v : ℝ → ℝ) (h x : ℝ) : ℝ :=
  coeffA2 a2 * v (x - 2 * h) + coeffA1 m a2 * v (x - h) + coeffA0 m a2 * v x +
    coeffA1 m a2 * v (x + h) + coeffA2 a2 * v (x + 2 * h)

theorem contAvgOp_def (m a2 : ℝ) (v : ℝ → ℝ) :
    contAvgOp m a2 v =
      fun h x ↦
        coeffA2 a2 * v (x - 2 * h) + coeffA1 m a2 * v (x - h) + coeffA0 m a2 * v x +
          coeffA1 m a2 * v (x + h) + coeffA2 a2 * v (x + 2 * h) := by rfl

@[simp, grind =]
theorem contAvgOp_apply (m a2 : ℝ) (v : ℝ → ℝ) (h x : ℝ) :
    contAvgOp m a2 v h x =
      coeffA2 a2 * v (x - 2 * h) + coeffA1 m a2 * v (x - h) + coeffA0 m a2 * v x +
        coeffA1 m a2 * v (x + h) + coeffA2 a2 * v (x + 2 * h) := by rfl

/-- Continuous node-centered derivative operator $\mathcal{H}(m) w(x)$ with spacing $h$. -/
noncomputable def contNodeDiffOp (m : ℝ) (w : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (coeffD2 m * w (x + 2 * h) + coeffD1 m * w (x + h) -
    coeffD1 m * w (x - h) - coeffD2 m * w (x - 2 * h)) / h

theorem contNodeDiffOp_def (m : ℝ) (w : ℝ → ℝ) :
    contNodeDiffOp m w =
      fun h x ↦
        (coeffD2 m * w (x + 2 * h) + coeffD1 m * w (x + h) -
          coeffD1 m * w (x - h) - coeffD2 m * w (x - 2 * h)) / h := by rfl

@[simp, grind =]
theorem contNodeDiffOp_apply (m : ℝ) (w : ℝ → ℝ) (h x : ℝ) :
    contNodeDiffOp m w h x =
      (coeffD2 m * w (x + 2 * h) + coeffD1 m * w (x + h) -
        coeffD1 m * w (x - h) - coeffD2 m * w (x - 2 * h)) / h := by rfl

/-- Continuous staggered-grid derivative operator $\delta(m) w(x)$ with spacing $h$. -/
noncomputable def contStagDiffOp (m : ℝ) (w : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (coeffB2 m * w (x + 3 * h / 2) + coeffB1 m * w (x + h / 2) -
    coeffB1 m * w (x - h / 2) - coeffB2 m * w (x - 3 * h / 2)) / h

theorem contStagDiffOp_def (m : ℝ) (w : ℝ → ℝ) :
    contStagDiffOp m w =
      fun h x ↦
        (coeffB2 m * w (x + 3 * h / 2) + coeffB1 m * w (x + h / 2) -
          coeffB1 m * w (x - h / 2) - coeffB2 m * w (x - 3 * h / 2)) / h := by rfl

@[simp, grind =]
theorem contStagDiffOp_apply (m : ℝ) (w : ℝ → ℝ) (h x : ℝ) :
    contStagDiffOp m w h x =
      (coeffB2 m * w (x + 3 * h / 2) + coeffB1 m * w (x + h / 2) -
        coeffB1 m * w (x - h / 2) - coeffB2 m * w (x - 3 * h / 2)) / h := by rfl

/-! #### Named High-Order Schemes HOS1–HOS4 -/

/-- Parameter $m = \frac{\sqrt{2}}{2}$ for fourth-order scheme HOS1. -/
noncomputable def hos1M : ℝ := Real.sqrt 2 / 2

/-- Parameter $a_2 = 0$ for fourth-order scheme HOS1. -/
def hos1A2 : ℝ := 0

/-- Parameter $m = \sqrt{2}$ for fourth-order scheme HOS2. -/
noncomputable def hos2M : ℝ := Real.sqrt 2

/-- Parameter $a_2 = 0$ for fourth-order scheme HOS2. -/
def hos2A2 : ℝ := 0

/-- Parameter $m = \frac{\sqrt{11}}{2}$ for sixth-order scheme HOS3. -/
noncomputable def hos3M : ℝ := Real.sqrt 11 / 2

/-- Parameter $a_2 = \frac{7}{1440}$ for sixth-order scheme HOS3. -/
noncomputable def hos3A2 : ℝ := 7 / 1440

/-- Staggered parameter $m = 9\sqrt{\frac{3}{119}}$ for eighth-order scheme HOS4. -/
noncomputable def hos4StagM : ℝ := 9 * Real.sqrt (3 / 119)

/-- Staggered parameter $a_2 = \frac{183}{76160}$ for eighth-order scheme HOS4. -/
noncomputable def hos4StagA2 : ℝ := 183 / 76160

/-- Node-centered parameter $m^* = 2\sqrt{\frac{6}{7}}$ for eighth-order scheme HOS4. -/
noncomputable def hos4NodeM : ℝ := 2 * Real.sqrt (6 / 7)

/-- Node-centered parameter $a_2^* = \frac{1}{70}$ for eighth-order scheme HOS4. -/
noncomputable def hos4NodeA2 : ℝ := 1 / 70

theorem hos1M_eq : hos1M = Real.sqrt 2 / 2 := by rfl
theorem hos1A2_eq : hos1A2 = 0 := by rfl
theorem hos2M_eq : hos2M = Real.sqrt 2 := by rfl
theorem hos2A2_eq : hos2A2 = 0 := by rfl
theorem hos3M_eq : hos3M = Real.sqrt 11 / 2 := by rfl
theorem hos3A2_eq : hos3A2 = 7 / 1440 := by rfl
theorem hos4StagM_eq : hos4StagM = 9 * Real.sqrt (3 / 119) := by rfl
theorem hos4StagA2_eq : hos4StagA2 = 183 / 76160 := by rfl
theorem hos4NodeM_eq : hos4NodeM = 2 * Real.sqrt (6 / 7) := by rfl
theorem hos4NodeA2_eq : hos4NodeA2 = 1 / 70 := by rfl

@[simp]
theorem hos1M_sq : hos1M ^ 2 = 1 / 2 := by
  have h : hos1M = Real.sqrt 2 / 2 := by rfl
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

@[simp]
theorem hos2M_sq : hos2M ^ 2 = 2 := by
  have h : hos2M = Real.sqrt 2 := by rfl
  rw [h]
  exact Real.sq_sqrt (by norm_num)

@[simp]
theorem hos3M_sq : hos3M ^ 2 = 11 / 4 := by
  have h : hos3M = Real.sqrt 11 / 2 := by rfl
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

@[simp]
theorem hos4StagM_sq : hos4StagM ^ 2 = 243 / 119 := by
  have h : hos4StagM = 9 * Real.sqrt (3 / 119) := by rfl
  rw [h, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

@[simp]
theorem hos4NodeM_sq : hos4NodeM ^ 2 = 24 / 7 := by
  have h : hos4NodeM = 2 * Real.sqrt (6 / 7) := by rfl
  rw [h, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem hos1_coercivityRadius : coercivityRadius hos1M hos1A2 = 5 / 6 := by
  have ha : hos1A2 = 0 := by rfl
  simp only [coercivityRadius_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, hos1M_sq, ha]
  norm_num

theorem hos2_coercivityRadius : coercivityRadius hos2M hos2A2 = 1 / 3 := by
  have ha : hos2A2 = 0 := by rfl
  simp only [coercivityRadius_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, hos2M_sq, ha]
  norm_num

theorem hos3_coercivityRadius : coercivityRadius hos3M hos3A2 = 17 / 120 := by
  have ha : hos3A2 = 7 / 1440 := by rfl
  simp only [coercivityRadius_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply, hos3M_sq, ha]
  norm_num

theorem hos4Stag_coercivityRadius : coercivityRadius hos4StagM hos4StagA2 = 947 / 2720 := by
  have ha : hos4StagA2 = 183 / 76160 := by rfl
  simp only [coercivityRadius_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply,
    hos4StagM_sq, ha]
  norm_num

theorem hos4Node_coercivityRadius : coercivityRadius hos4NodeM hos4NodeA2 = 1 / 35 := by
  have ha : hos4NodeA2 = 1 / 70 := by rfl
  simp only [coercivityRadius_apply, coeffA0_apply, coeffA1_apply, coeffA2_apply,
    hos4NodeM_sq, ha]
  norm_num

theorem hos1M_sq_lt : hos1M ^ 2 < 7 / 2 := by rw [hos1M_sq]; norm_num
theorem hos2M_sq_lt : hos2M ^ 2 < 7 / 2 := by rw [hos2M_sq]; norm_num
theorem hos3M_sq_lt : hos3M ^ 2 < 7 / 2 := by rw [hos3M_sq]; norm_num
theorem hos4StagM_sq_lt : hos4StagM ^ 2 < 7 / 2 := by rw [hos4StagM_sq]; norm_num
theorem hos4NodeM_sq_lt : hos4NodeM ^ 2 < 7 / 2 := by rw [hos4NodeM_sq]; norm_num

end SchemeCoefficients

/-! ### 4. Periodic Grid Spaces, Circulant Operators, and Discrete Scheme -/

section PeriodicGrid

/-- Grid boundary coordinate $x_i = i h$ with $h = x_R / J$. -/
noncomputable def gridNode (xR : ℝ) (J i : ℕ) : ℝ := (i : ℝ) * (xR / J)

theorem gridNode_def (xR : ℝ) (J : ℕ) :
    gridNode xR J = fun i : ℕ ↦ (i : ℝ) * (xR / J) := by rfl

@[simp, grind =]
theorem gridNode_apply (xR : ℝ) (J i : ℕ) :
    gridNode xR J i = (i : ℝ) * (xR / J) := by rfl

/-- Cell-center coordinate $x_{i+1/2} = (i + 1/2) h$ with $h = x_R / J$. -/
noncomputable def gridCenter (xR : ℝ) (J i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) * (xR / J)

theorem gridCenter_def (xR : ℝ) (J : ℕ) :
    gridCenter xR J = fun i : ℕ ↦ ((i : ℝ) + 1 / 2) * (xR / J) := by rfl

@[simp, grind =]
theorem gridCenter_apply (xR : ℝ) (J i : ℕ) :
    gridCenter xR J i = ((i : ℝ) + 1 / 2) * (xR / J) := by rfl

section InnerDefs

variable {J : ℕ} [NeZero J]

/-- Discrete $L^2$ inner product $\langle P, Q \rangle = \sum_{i \in \mathbb{Z}_J} h P_i Q_i$
(also serving as $(U, V)$ on $S_z = \mathbb{Z}_J \to \mathbb{R}$). -/
def gridInner (h : ℝ) (P Q : ZMod J → ℝ) : ℝ := h * ∑ i : ZMod J, P i * Q i

theorem gridInner_def (h : ℝ) (P : ZMod J → ℝ) :
    gridInner h P = fun Q ↦ h * ∑ i : ZMod J, P i * Q i := by rfl

@[simp, grind =]
theorem gridInner_apply (h : ℝ) (P Q : ZMod J → ℝ) :
    gridInner h P Q = h * ∑ i : ZMod J, P i * Q i := by rfl

/-- Discrete squared $L^2$ norm $\lVert P \rVert^2 = \langle P, P \rangle$. -/
def gridNormSq (h : ℝ) (P : ZMod J → ℝ) : ℝ := gridInner h P P

theorem gridNormSq_def (h : ℝ) :
    gridNormSq (J := J) h = fun P ↦ gridInner h P P := by rfl

@[simp, grind =]
theorem gridNormSq_apply (h : ℝ) (P : ZMod J → ℝ) :
    gridNormSq h P = h * ∑ i : ZMod J, P i * P i := by rfl

theorem gridNormSq_eq_gridInner (h : ℝ) (P : ZMod J → ℝ) :
    gridNormSq h P = gridInner h P P := by rfl

theorem gridNormSq_eq_sum_sq (h : ℝ) (P : ZMod J → ℝ) :
    gridNormSq h P = h * ∑ i : ZMod J, (P i) ^ 2 := by
  simp only [gridNormSq_apply, sq]

/-- Discrete $L^2$ norm $\lVert P \rVert = \sqrt{\langle P, P \rangle}$. -/
noncomputable def gridNorm (h : ℝ) (P : ZMod J → ℝ) : ℝ :=
  Real.sqrt (gridNormSq h P)

theorem gridNorm_def (h : ℝ) :
    gridNorm (J := J) h = fun P ↦ Real.sqrt (gridNormSq h P) := by rfl

@[simp, grind =]
theorem gridNorm_apply (h : ℝ) (P : ZMod J → ℝ) :
    gridNorm h P = Real.sqrt (gridNormSq h P) := by rfl

/-- Discrete $L^\infty$ norm $\lVert P \rVert_C = \max_{i \in \mathbb{Z}_J} |P_i|$. -/
noncomputable def gridMaxNorm (P : ZMod J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : ZMod J ↦ |P i|)

theorem gridMaxNorm_def :
    gridMaxNorm (J := J) =
      fun P ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : ZMod J ↦ |P i|) := by rfl

@[simp, grind =]
theorem gridMaxNorm_apply (P : ZMod J → ℝ) :
    gridMaxNorm P = Finset.univ.sup' Finset.univ_nonempty (fun i : ZMod J ↦ |P i|) := by rfl

theorem gridInner_symm (h : ℝ) (P Q : ZMod J → ℝ) : gridInner h P Q = gridInner h Q P := by
  simp only [gridInner_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (P i) (Q i)

theorem gridInner_add_left (h : ℝ) (P₁ P₂ Q : ZMod J → ℝ) :
    gridInner h (P₁ + P₂) Q = gridInner h P₁ Q + gridInner h P₂ Q := by
  simp only [gridInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem gridInner_add_right (h : ℝ) (P Q₁ Q₂ : ZMod J → ℝ) :
    gridInner h P (Q₁ + Q₂) = gridInner h P Q₁ + gridInner h P Q₂ := by
  simp only [gridInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem gridInner_sub_left (h : ℝ) (P₁ P₂ Q : ZMod J → ℝ) :
    gridInner h (P₁ - P₂) Q = gridInner h P₁ Q - gridInner h P₂ Q := by
  simp only [gridInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem gridInner_sub_right (h : ℝ) (P Q₁ Q₂ : ZMod J → ℝ) :
    gridInner h P (Q₁ - Q₂) = gridInner h P Q₁ - gridInner h P Q₂ := by
  simp only [gridInner_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem gridInner_smul_left (h c : ℝ) (P Q : ZMod J → ℝ) :
    gridInner h (c • P) Q = c * gridInner h P Q := by
  simp only [gridInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem gridInner_smul_right (h c : ℝ) (P Q : ZMod J → ℝ) :
    gridInner h P (c • Q) = c * gridInner h P Q := by
  rw [gridInner_symm, gridInner_smul_left, gridInner_symm]

theorem gridInner_zero_left (h : ℝ) (Q : ZMod J → ℝ) : gridInner h 0 Q = 0 := by
  simp [gridInner_apply]

theorem gridInner_zero_right (h : ℝ) (P : ZMod J → ℝ) : gridInner h P 0 = 0 := by
  simp [gridInner_apply]

theorem gridNormSq_nonneg {h : ℝ} (hh : 0 ≤ h) (P : ZMod J → ℝ) : 0 ≤ gridNormSq h P := by
  rw [gridNormSq_eq_sum_sq]
  exact mul_nonneg hh (Finset.sum_nonneg fun i _ ↦ sq_nonneg (P i))

theorem gridNorm_sq {h : ℝ} (hh : 0 ≤ h) (P : ZMod J → ℝ) :
    gridNorm h P ^ 2 = gridNormSq h P := by
  rw [gridNorm_apply]
  exact Real.sq_sqrt (gridNormSq_nonneg hh P)

theorem gridNorm_nonneg (h : ℝ) (P : ZMod J → ℝ) : 0 ≤ gridNorm h P := by
  rw [gridNorm_apply]
  exact Real.sqrt_nonneg _

theorem gridNormSq_smul (h c : ℝ) (P : ZMod J → ℝ) :
    gridNormSq h (c • P) = c ^ 2 * gridNormSq h P := by
  rw [gridNormSq_eq_gridInner, gridInner_smul_left, gridInner_smul_right,
    ← gridNormSq_eq_gridInner]
  ring

theorem gridNormSq_add (h : ℝ) (P Q : ZMod J → ℝ) :
    gridNormSq h (P + Q) = gridNormSq h P + 2 * gridInner h P Q + gridNormSq h Q := by
  rw [gridNormSq_eq_gridInner, gridInner_add_left, gridInner_add_right, gridInner_add_right,
    gridInner_symm h Q P, ← gridNormSq_eq_gridInner, ← gridNormSq_eq_gridInner]
  ring

theorem gridNormSq_sub (h : ℝ) (P Q : ZMod J → ℝ) :
    gridNormSq h (P - Q) = gridNormSq h P - 2 * gridInner h P Q + gridNormSq h Q := by
  rw [gridNormSq_eq_gridInner, gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_symm h Q P, ← gridNormSq_eq_gridInner, ← gridNormSq_eq_gridInner]
  ring

theorem abs_le_gridMaxNorm (P : ZMod J → ℝ) (i : ZMod J) :
    |P i| ≤ gridMaxNorm P := by
  rw [gridMaxNorm_apply]
  exact Finset.le_sup' (fun j : ZMod J ↦ |P j|) (Finset.mem_univ i)

end InnerDefs

section CirculantOps

variable (J : ℕ)

/-- Periodic five-point averaging kernel on `ZMod J`, matching `avgOp` under `Matrix.circulant`
convolution uniformly for all $J \ge 1$. -/
noncomputable def avgKernel (m a2 : ℝ) : ZMod J → ℝ :=
  coeffA2 a2 • Pi.single (-2 : ZMod J) 1 +
    coeffA1 m a2 • Pi.single (-1 : ZMod J) 1 +
    coeffA0 m a2 • Pi.single (0 : ZMod J) 1 +
    coeffA1 m a2 • Pi.single (1 : ZMod J) 1 +
    coeffA2 a2 • Pi.single (2 : ZMod J) 1

theorem avgKernel_def (m a2 : ℝ) :
    avgKernel J m a2 =
      coeffA2 a2 • Pi.single (-2 : ZMod J) 1 +
        coeffA1 m a2 • Pi.single (-1 : ZMod J) 1 +
        coeffA0 m a2 • Pi.single (0 : ZMod J) 1 +
        coeffA1 m a2 • Pi.single (1 : ZMod J) 1 +
        coeffA2 a2 • Pi.single (2 : ZMod J) 1 := by rfl

/-- Periodic five-point averaging linear operator $\mathcal{A}(m, a_2)$ on `ZMod J → ℝ`. -/
noncomputable def avgOp (m a2 : ℝ) : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ) where
  toFun v i :=
    coeffA2 a2 * v (i - 2) + coeffA1 m a2 * v (i - 1) + coeffA0 m a2 * v i +
      coeffA1 m a2 * v (i + 1) + coeffA2 a2 * v (i + 2)
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem avgOp_def (m a2 : ℝ) :
    (avgOp J m a2 : (ZMod J → ℝ) → (ZMod J → ℝ)) =
      fun v i ↦
        coeffA2 a2 * v (i - 2) + coeffA1 m a2 * v (i - 1) + coeffA0 m a2 * v i +
          coeffA1 m a2 * v (i + 1) + coeffA2 a2 * v (i + 2) := by rfl

@[simp, grind =]
theorem avgOp_apply (m a2 : ℝ) (v : ZMod J → ℝ) (i : ZMod J) :
    avgOp J m a2 v i =
      coeffA2 a2 * v (i - 2) + coeffA1 m a2 * v (i - 1) + coeffA0 m a2 * v i +
        coeffA1 m a2 * v (i + 1) + coeffA2 a2 * v (i + 2) := by rfl

/-- Periodic node-centered derivative kernel on `ZMod J`, matching `nodeDiffOp`. -/
noncomputable def nodeDiffKernel (m h : ℝ) : ZMod J → ℝ :=
  (coeffD2 m / h) • Pi.single (-2 : ZMod J) 1 +
    (coeffD1 m / h) • Pi.single (-1 : ZMod J) 1 -
    (coeffD1 m / h) • Pi.single (1 : ZMod J) 1 -
    (coeffD2 m / h) • Pi.single (2 : ZMod J) 1

theorem nodeDiffKernel_def (m h : ℝ) :
    nodeDiffKernel J m h =
      (coeffD2 m / h) • Pi.single (-2 : ZMod J) 1 +
        (coeffD1 m / h) • Pi.single (-1 : ZMod J) 1 -
        (coeffD1 m / h) • Pi.single (1 : ZMod J) 1 -
        (coeffD2 m / h) • Pi.single (2 : ZMod J) 1 := by rfl

/-- Periodic node-centered derivative operator $\mathcal{H}(m)$ on `ZMod J → ℝ`. -/
noncomputable def nodeDiffOp (m h : ℝ) : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ) where
  toFun w i :=
    (coeffD2 m * w (i + 2) + coeffD1 m * w (i + 1) -
      coeffD1 m * w (i - 1) - coeffD2 m * w (i - 2)) / h
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem nodeDiffOp_def (m h : ℝ) :
    (nodeDiffOp J m h : (ZMod J → ℝ) → (ZMod J → ℝ)) =
      fun w i ↦
        (coeffD2 m * w (i + 2) + coeffD1 m * w (i + 1) -
          coeffD1 m * w (i - 1) - coeffD2 m * w (i - 2)) / h := by rfl

@[simp, grind =]
theorem nodeDiffOp_apply (m h : ℝ) (w : ZMod J → ℝ) (i : ZMod J) :
    nodeDiffOp J m h w i =
      (coeffD2 m * w (i + 2) + coeffD1 m * w (i + 1) -
        coeffD1 m * w (i - 1) - coeffD2 m * w (i - 2)) / h := by rfl

/-- Periodic staggered derivative kernel mapping cell centers $S_z$ to grid nodes $S_c$. -/
noncomputable def stagDiffCellToNodeKernel (m h : ℝ) : ZMod J → ℝ :=
  (coeffB2 m / h) • Pi.single (-1 : ZMod J) 1 +
    (coeffB1 m / h) • Pi.single (0 : ZMod J) 1 -
    (coeffB1 m / h) • Pi.single (1 : ZMod J) 1 -
    (coeffB2 m / h) • Pi.single (2 : ZMod J) 1

theorem stagDiffCellToNodeKernel_def (m h : ℝ) :
    stagDiffCellToNodeKernel J m h =
      (coeffB2 m / h) • Pi.single (-1 : ZMod J) 1 +
        (coeffB1 m / h) • Pi.single (0 : ZMod J) 1 -
        (coeffB1 m / h) • Pi.single (1 : ZMod J) 1 -
        (coeffB2 m / h) • Pi.single (2 : ZMod J) 1 := by rfl

/-- Periodic staggered derivative operator $\delta(m) : S_z \to S_c$ evaluating at node $x_i$
via $(\delta Z)_i = \frac{1}{h}(b_2 Z_{i+3/2} + b_1 Z_{i+1/2} - b_1 Z_{i-1/2} - b_2 Z_{i-3/2})$
where `Z k` represents $Z_{k + 1/2}$. -/
noncomputable def stagDiffCellToNodeOp (m h : ℝ) : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ) where
  toFun z i :=
    (coeffB2 m * z (i + 1) + coeffB1 m * z i -
      coeffB1 m * z (i - 1) - coeffB2 m * z (i - 2)) / h
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem stagDiffCellToNodeOp_def (m h : ℝ) :
    (stagDiffCellToNodeOp J m h : (ZMod J → ℝ) → (ZMod J → ℝ)) =
      fun z i ↦
        (coeffB2 m * z (i + 1) + coeffB1 m * z i -
          coeffB1 m * z (i - 1) - coeffB2 m * z (i - 2)) / h := by rfl

@[simp, grind =]
theorem stagDiffCellToNodeOp_apply (m h : ℝ) (z : ZMod J → ℝ) (i : ZMod J) :
    stagDiffCellToNodeOp J m h z i =
      (coeffB2 m * z (i + 1) + coeffB1 m * z i -
        coeffB1 m * z (i - 1) - coeffB2 m * z (i - 2)) / h := by rfl

/-- Periodic staggered derivative kernel mapping grid nodes $S_c$ to cell centers $S_z$. -/
noncomputable def stagDiffNodeToCellKernel (m h : ℝ) : ZMod J → ℝ :=
  (coeffB2 m / h) • Pi.single (-2 : ZMod J) 1 +
    (coeffB1 m / h) • Pi.single (-1 : ZMod J) 1 -
    (coeffB1 m / h) • Pi.single (0 : ZMod J) 1 -
    (coeffB2 m / h) • Pi.single (1 : ZMod J) 1

theorem stagDiffNodeToCellKernel_def (m h : ℝ) :
    stagDiffNodeToCellKernel J m h =
      (coeffB2 m / h) • Pi.single (-2 : ZMod J) 1 +
        (coeffB1 m / h) • Pi.single (-1 : ZMod J) 1 -
        (coeffB1 m / h) • Pi.single (0 : ZMod J) 1 -
        (coeffB2 m / h) • Pi.single (1 : ZMod J) 1 := by rfl

/-- Periodic staggered derivative operator $\delta(m) : S_c \to S_z$ evaluating at center
$x_{i+1/2}$ via $(\delta C)_{i+1/2} = \frac{1}{h}(b_2 C_{i+2} + b_1 C_{i+1} - b_1 C_i -
b_2 C_{i-1})$. -/
noncomputable def stagDiffNodeToCellOp (m h : ℝ) : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ) where
  toFun c i :=
    (coeffB2 m * c (i + 2) + coeffB1 m * c (i + 1) -
      coeffB1 m * c i - coeffB2 m * c (i - 1)) / h
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' r v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem stagDiffNodeToCellOp_def (m h : ℝ) :
    (stagDiffNodeToCellOp J m h : (ZMod J → ℝ) → (ZMod J → ℝ)) =
      fun c i ↦
        (coeffB2 m * c (i + 2) + coeffB1 m * c (i + 1) -
          coeffB1 m * c i - coeffB2 m * c (i - 1)) / h := by rfl

@[simp, grind =]
theorem stagDiffNodeToCellOp_apply (m h : ℝ) (c : ZMod J → ℝ) (i : ZMod J) :
    stagDiffNodeToCellOp J m h c i =
      (coeffB2 m * c (i + 2) + coeffB1 m * c (i + 1) -
        coeffB1 m * c i - coeffB2 m * c (i - 1)) / h := by rfl

private lemma circulant_single_mulVec [NeZero J] (a : ZMod J) (v : ZMod J → ℝ) (i : ZMod J) :
    (Matrix.circulant (Pi.single a (1 : ℝ)) *ᵥ v) i = v (i - a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Pi.single_apply]
  have hiff : ∀ j : ZMod J, i - j = a ↔ j = i - a := fun j ↦
    ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩
  have hsum :
      (∑ j : ZMod J, (if i - j = a then (1 : ℝ) else 0) * v j) =
        ∑ j : ZMod J, if j = i - a then v j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i - j = a
    · simp [(hiff j).mp h1]
    · have h2 : j ≠ i - a := fun h ↦ h1 ((hiff j).mpr h)
      simp [h1, h2]
  rw [hsum, Finset.sum_ite_eq']
  simp

theorem avgOp_eq_circulant_mulVec [NeZero J] (m a2 : ℝ) (v : ZMod J → ℝ) :
    avgOp J m a2 v = Matrix.circulant (avgKernel J m a2) *ᵥ v := by
  ext i
  rw [avgKernel_def, Matrix.circulant_add, Matrix.circulant_add, Matrix.circulant_add,
    Matrix.circulant_add, Matrix.circulant_smul, Matrix.circulant_smul, Matrix.circulant_smul,
    Matrix.circulant_smul, Matrix.circulant_smul]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, circulant_single_mulVec, sub_neg_eq_add, sub_zero, avgOp_apply]
  ring

theorem nodeDiffOp_eq_circulant_mulVec [NeZero J] (m h : ℝ) (w : ZMod J → ℝ) :
    nodeDiffOp J m h w = Matrix.circulant (nodeDiffKernel J m h) *ᵥ w := by
  ext i
  rw [nodeDiffKernel_def, Matrix.circulant_sub, Matrix.circulant_sub, Matrix.circulant_add,
    Matrix.circulant_smul, Matrix.circulant_smul, Matrix.circulant_smul, Matrix.circulant_smul]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, circulant_single_mulVec, sub_neg_eq_add,
    nodeDiffOp_apply]
  ring

theorem stagDiffCellToNodeOp_eq_circulant_mulVec [NeZero J] (m h : ℝ) (z : ZMod J → ℝ) :
    stagDiffCellToNodeOp J m h z = Matrix.circulant (stagDiffCellToNodeKernel J m h) *ᵥ z := by
  ext i
  rw [stagDiffCellToNodeKernel_def, Matrix.circulant_sub, Matrix.circulant_sub,
    Matrix.circulant_add, Matrix.circulant_smul, Matrix.circulant_smul, Matrix.circulant_smul,
    Matrix.circulant_smul]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, circulant_single_mulVec, sub_neg_eq_add,
    sub_zero, stagDiffCellToNodeOp_apply]
  ring

theorem stagDiffNodeToCellOp_eq_circulant_mulVec [NeZero J] (m h : ℝ) (c : ZMod J → ℝ) :
    stagDiffNodeToCellOp J m h c = Matrix.circulant (stagDiffNodeToCellKernel J m h) *ᵥ c := by
  ext i
  rw [stagDiffNodeToCellKernel_def, Matrix.circulant_sub, Matrix.circulant_sub,
    Matrix.circulant_add, Matrix.circulant_smul, Matrix.circulant_smul, Matrix.circulant_smul,
    Matrix.circulant_smul]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, circulant_single_mulVec, sub_neg_eq_add,
    sub_zero, stagDiffNodeToCellOp_apply]
  ring

end CirculantOps

/-! ### 5. Fully Discrete Periodic IMVL Scheme (`\eqref{eq-dis1}`–`\eqref{eq-dis2}`) -/

section DiscreteScheme

variable {J : ℕ}

/-- Forward Euler backward difference quotient $\partial_t v^{n+1} = (v^{n+1} - v^n)/\Delta t$. -/
noncomputable def timeDiff (dt : ℝ) (v : ℕ → ZMod J → ℝ) (n : ℕ) : ZMod J → ℝ :=
  fun i ↦ (v (n + 1) i - v n i) / dt

theorem timeDiff_def (dt : ℝ) (v : ℕ → ZMod J → ℝ) (n : ℕ) :
    timeDiff dt v n = fun i ↦ (v (n + 1) i - v n i) / dt := by rfl

@[simp, grind =]
theorem timeDiff_apply (dt : ℝ) (v : ℕ → ZMod J → ℝ) (n : ℕ) (i : ZMod J) :
    timeDiff dt v n i = (v (n + 1) i - v n i) / dt := by rfl

/-- Inverse of an injective linear endomorphism on the finite-dimensional space `ZMod J → ℝ`,
used for $\mathcal{A}^{-1}$ and $(\mathcal{A}^*)^{-1}$. -/
noncomputable def linEquivOfInj [NeZero J] (f : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (hf : Function.Injective f) : (ZMod J → ℝ) ≃ₗ[ℝ] (ZMod J → ℝ) :=
  LinearEquiv.ofBijective f ⟨hf, LinearMap.surjective_of_injective hf⟩

theorem linEquivOfInj_apply [NeZero J] (f : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (hf : Function.Injective f) (x : ZMod J → ℝ) :
    linEquivOfInj f hf x = f x := by rfl

@[simp]
theorem linEquivOfInj_apply_symm [NeZero J] (f : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (hf : Function.Injective f) (x : ZMod J → ℝ) :
    f ((linEquivOfInj f hf).symm x) = x := by
  exact (linEquivOfInj f hf).apply_symm_apply x

@[simp]
theorem linEquivOfInj_symm_apply [NeZero J] (f : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (hf : Function.Injective f) (x : ZMod J → ℝ) :
    (linEquivOfInj f hf).symm (f x) = x := by
  exact (linEquivOfInj f hf).symm_apply_apply x

/-- First reduced scheme equation `\eqref{eq-dis1}` at time step `n`:
$\mathcal{A}\partial_t C^{n+1} + \mathcal{A}\partial_t \Phi^{n+1} + \delta Z^{n+1} =
-\mathcal{A}(\mathcal{A}^*)^{-1}\mathcal{H}(u C^n) + \mathcal{A} f^{n+1}$. -/
def PeriodicSchemeEq1 (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (φ : ℝ → ℝ) (u f C Z : ℕ → ZMod J → ℝ) (n : ℕ) : Prop :=
  avgOp J m a2 (timeDiff dt C n) +
      avgOp J m a2 (timeDiff dt (fun k i ↦ φ (C k i)) n) +
      stagDiffCellToNodeOp J m h (Z (n + 1)) =
    -(avgOp J m a2 (invAvgStar (nodeDiffOp J mStar h (fun i ↦ u n i * C n i)))) +
      avgOp J m a2 (f (n + 1))

theorem periodicSchemeEq1_iff (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (φ : ℝ → ℝ) (u f C Z : ℕ → ZMod J → ℝ) (n : ℕ) :
    PeriodicSchemeEq1 m a2 mStar h dt invAvgStar φ u f C Z n ↔
      avgOp J m a2 (timeDiff dt C n) +
          avgOp J m a2 (timeDiff dt (fun k i ↦ φ (C k i)) n) +
          stagDiffCellToNodeOp J m h (Z (n + 1)) =
        -(avgOp J m a2 (invAvgStar (nodeDiffOp J mStar h (fun i ↦ u n i * C n i)))) +
          avgOp J m a2 (f (n + 1)) := by rfl

/-- Second reduced scheme equation `\eqref{eq-dis2}` at a time level `k`:
$\delta C^k + \mathcal{A}(Z^k / D) = 0$. -/
def PeriodicSchemeEq2 (m a2 h : ℝ) (D C Z : ZMod J → ℝ) : Prop :=
  stagDiffNodeToCellOp J m h C + avgOp J m a2 (fun i ↦ Z i / D i) = 0

theorem periodicSchemeEq2_iff (m a2 h : ℝ) (D C Z : ZMod J → ℝ) :
    PeriodicSchemeEq2 m a2 h D C Z ↔
      stagDiffNodeToCellOp J m h C + avgOp J m a2 (fun i ↦ Z i / D i) = 0 := by rfl

/-- Full solution predicate for `\eqref{eq-dis1}`–`\eqref{eq-dis2}` on time steps `0..N`,
including `\eqref{eq-dis2}` at $n = 0$ as used in the energy proof (`\eqref{eq-sta-left2}`). -/
def IsPeriodicSchemeSolution (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (φ : ℝ → ℝ) (u D : ZMod J → ℝ) (f C Z : ℕ → ZMod J → ℝ) (N : ℕ) : Prop :=
  (∀ n < N, PeriodicSchemeEq1 m a2 mStar h dt invAvgStar φ (fun _ ↦ u) f C Z n) ∧
    (∀ n ≤ N, PeriodicSchemeEq2 m a2 h D (C n) (Z n))

theorem isPeriodicSchemeSolution_iff (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (φ : ℝ → ℝ) (u D : ZMod J → ℝ) (f C Z : ℕ → ZMod J → ℝ) (N : ℕ) :
    IsPeriodicSchemeSolution m a2 mStar h dt invAvgStar φ u D f C Z N ↔
      (∀ n < N, PeriodicSchemeEq1 m a2 mStar h dt invAvgStar φ (fun _ ↦ u) f C Z n) ∧
        (∀ n ≤ N, PeriodicSchemeEq2 m a2 h D (C n) (Z n)) := by rfl

/-- First-order 4-equation periodic scheme (lines 686–690) before eliminating $P, Q$. -/
def IsPeriodicFirstOrderSolution (m a2 mStar a2Star h dt : ℝ)
    (φ : ℝ → ℝ) (u D : ZMod J → ℝ) (f C Z P Q : ℕ → ZMod J → ℝ) (N : ℕ) : Prop :=
  (∀ n < N,
    timeDiff dt C n + timeDiff dt (fun k i ↦ φ (C k i)) n + Q (n + 1) + P n = f (n + 1)) ∧
    (∀ n ≤ N, avgOp J m a2 (fun i ↦ Z n i / D i) = -(stagDiffNodeToCellOp J m h (C n))) ∧
    (∀ n ≤ N, avgOp J m a2 (Q n) = stagDiffCellToNodeOp J m h (Z n)) ∧
    (∀ n < N, avgOp J mStar a2Star (P n) = nodeDiffOp J mStar h (fun i ↦ u i * C n i))

theorem isPeriodicFirstOrderSolution_iff (m a2 mStar a2Star h dt : ℝ)
    (φ : ℝ → ℝ) (u D : ZMod J → ℝ) (f C Z P Q : ℕ → ZMod J → ℝ) (N : ℕ) :
    IsPeriodicFirstOrderSolution m a2 mStar a2Star h dt φ u D f C Z P Q N ↔
      (∀ n < N,
        timeDiff dt C n + timeDiff dt (fun k i ↦ φ (C k i)) n + Q (n + 1) + P n = f (n + 1)) ∧
      (∀ n ≤ N, avgOp J m a2 (fun i ↦ Z n i / D i) = -(stagDiffNodeToCellOp J m h (C n))) ∧
      (∀ n ≤ N, avgOp J m a2 (Q n) = stagDiffCellToNodeOp J m h (Z n)) ∧
      (∀ n < N, avgOp J mStar a2Star (P n) = nodeDiffOp J mStar h (fun i ↦ u i * C n i)) := by
  rfl

end DiscreteScheme

end PeriodicGrid

end Papers.arxiv_2507_06551
