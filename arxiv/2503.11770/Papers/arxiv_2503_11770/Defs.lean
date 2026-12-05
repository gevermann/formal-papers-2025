module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Definitions and Exact Solutions for Fast Diffusion and Porous Medium Cutoff

Core definitions and Section 1 identities from Djalil Chafaï, Max Fathi, and Nikita Simonov,
*On the cutoff phenomenon for fast diffusion and porous medium equations* (`arXiv:2503.11770`):
the anomalous scaling exponent $\alpha$, full-space and compactly supported Barenblatt profiles,
self-similar solutions of the fast diffusion / porous medium equation and its Fokker–Planck
counterpart, the location-scale representation, the quadratic Wasserstein distance, the
Tsallis–Rényi relative entropy, the relative Fisher information, and the linear diffusion limit.

## Main declarations

- Scaling exponents: `barenblattAlpha`, `barenblattExponentOfAlpha`,
  `barenblattAlpha_barenblattExponentOfAlpha`, `criticalMass_lt_barenblattExponentOfAlpha`,
  `barenblattExponentOfAlpha_lt_one`, `one_lt_barenblattExponentOfAlpha`,
  `barenblattAlpha_pos_of_one_lt`.
- Barenblatt profiles & solutions: `fullSpaceBarenblattConst`, `fullSpaceBarenblatt`,
  `compactBarenblattConst`, `compactBarenblatt`, `barenblattPDEProfile`, `fdeSolution`,
  `fpScaleR`, `fpTimeTau`, `fpTimeTauInv`, `fpScaleA`, `fpShiftH`, `fpSolution`,
  `fpEquilibrium`.
- Change-of-variables, ODE & location-scale identities: `fpTimeTauInv_fpTimeTau`,
  `fpTimeTau_fpTimeTauInv`, `hasDerivAt_fpScaleR`, `fpTimeTau_eq_log_fpScaleR`,
  `fpScaleR_fpTimeTauInv`, `fpSolution_eq_rescaled_fdeSolution`, `fpSolution_eq_locationScale`,
  `fpEquilibrium_eq_rescaled_barenblattPDEProfile`, `fpEquilibrium_eq_fullSpaceBarenblatt`,
  `fpEquilibrium_eq_compactBarenblatt`.
- Distances & divergences: `wassersteinSq`, `wassersteinEDist_two_rpow_two_eq_ofReal`,
  `tsallisRelEntropy`, `bregmanTsallisEntropy`, `tsallisRelEntropy_eq_bregmanTsallisEntropy`,
  `relFisherInfo`.
- Linear diffusion limit ($m = 1$): `gaussianHeatKernel`, `ornsteinUhlenbeckDensity`,
  `tendsto_barenblattKernel_nhds_one`.

## Source correspondence

- `cutfast-arxiv2.tex`, Section 1 (Subsections 1.2–1.4), Section 3 (eq. (3.1)),
  Section 4 (eq. (4.1)): all declarations above.
-/

@[expose] public section

public noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2503_11770

/-! ### Scaling exponents -/

/-- Anomalous Barenblatt scaling exponent $\alpha = \frac{1}{2 - d(1 - m)}$, guarded by $0$ when
$2 - d(1 - m) = 0$. -/
def barenblattAlpha (d : ℕ) (m : ℝ) : ℝ :=
  if 2 - (d : ℝ) * (1 - m) = 0 then 0 else 1 / (2 - (d : ℝ) * (1 - m))

theorem barenblattAlpha_def (d : ℕ) (m : ℝ) :
    barenblattAlpha d m =
      if 2 - (d : ℝ) * (1 - m) = 0 then 0 else 1 / (2 - (d : ℝ) * (1 - m)) := rfl

theorem barenblattAlpha_of_ne {d : ℕ} {m : ℝ} (h : 2 - (d : ℝ) * (1 - m) ≠ 0) :
    barenblattAlpha d m = 1 / (2 - (d : ℝ) * (1 - m)) :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

/-- Porous-medium / fast-diffusion exponent $m(\alpha, d) = \frac{(d - 2)\alpha + 1}{d\alpha}$
along a curve of constant $\alpha$, guarded by $0$ when $d = 0$ or $\alpha = 0$. -/
def barenblattExponentOfAlpha (d : ℕ) (α : ℝ) : ℝ :=
  if d = 0 ∨ α = 0 then 0 else (((d : ℝ) - 2) * α + 1) / ((d : ℝ) * α)

theorem barenblattExponentOfAlpha_def (d : ℕ) (α : ℝ) :
    barenblattExponentOfAlpha d α =
      if d = 0 ∨ α = 0 then 0 else (((d : ℝ) - 2) * α + 1) / ((d : ℝ) * α) := rfl

theorem barenblattExponentOfAlpha_of_ne {d : ℕ} {α : ℝ} (hd : d ≠ 0) (hα : α ≠ 0) :
    barenblattExponentOfAlpha d α = (((d : ℝ) - 2) * α + 1) / ((d : ℝ) * α) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hd, hα⟩)

/-- Equivalent porous-medium form $m = 1 + \frac{1 - 2\alpha}{d\alpha}$ of
`barenblattExponentOfAlpha`. -/
theorem barenblattExponentOfAlpha_eq_one_add {d : ℕ} {α : ℝ} (hd : d ≠ 0) (hα : α ≠ 0) :
    barenblattExponentOfAlpha d α = 1 + (1 - 2 * α) / ((d : ℝ) * α) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [barenblattExponentOfAlpha_of_ne hd hα]
  field_simp [hd0, hα]
  ring

/-- Along $m = \frac{(d - 2)\alpha + 1}{d\alpha}$ with $d \ge 1$ and $\alpha \ne 0$, the scaling
exponent recovers $\alpha$. -/
theorem barenblattAlpha_barenblattExponentOfAlpha {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα : α ≠ 0) :
    barenblattAlpha d (barenblattExponentOfAlpha d α) = α := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm := barenblattExponentOfAlpha_of_ne (by omega : d ≠ 0) hα
  have hden : 2 - (d : ℝ) * (1 - barenblattExponentOfAlpha d α) = 1 / α := by
    rw [hm]; field_simp [hd0, hα]; ring
  rw [barenblattAlpha_of_ne (by rw [hden]; exact one_div_ne_zero hα), hden, one_div_one_div]

/-- For $d \ge 1$ and $\alpha > 0$, $m(\alpha, d) > \frac{d - 2}{d}$. -/
theorem criticalMass_lt_barenblattExponentOfAlpha {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα : 0 < α) :
    ((d : ℝ) - 2) / (d : ℝ) < barenblattExponentOfAlpha d α := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [barenblattExponentOfAlpha_of_ne (by omega) hα.ne',
    show (((d : ℝ) - 2) * α + 1) / ((d : ℝ) * α) =
      ((d : ℝ) - 2) / (d : ℝ) + 1 / ((d : ℝ) * α) by field_simp [hd0.ne', hα.ne']]
  linarith [div_pos zero_lt_one (mul_pos hd0 hα)]

/-- For $d \ge 1$ and $\alpha > 1/2$, $m(\alpha, d) < 1$. -/
theorem barenblattExponentOfAlpha_lt_one {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα : 1 / 2 < α) :
    barenblattExponentOfAlpha d α < 1 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα0 : 0 < α := by linarith
  rw [barenblattExponentOfAlpha_eq_one_add (by omega) hα0.ne']
  linarith [div_neg_of_neg_of_pos (show 1 - 2 * α < 0 by linarith) (mul_pos hd0 hα0)]

/-- For $d \ge 1$ and $0 < \alpha < 1/2$, $1 < m(\alpha, d)$. -/
theorem one_lt_barenblattExponentOfAlpha {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα0 : 0 < α)
    (hα : α < 1 / 2) : 1 < barenblattExponentOfAlpha d α := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [barenblattExponentOfAlpha_eq_one_add (by omega) hα0.ne']
  linarith [div_pos (show 0 < 1 - 2 * α by linarith) (mul_pos hd0 hα0)]

/-- For $m > 1$ and $d \ge 1$, the scaling exponent $\alpha = \frac{1}{2 - d(1 - m)}$ is strictly
positive. -/
theorem barenblattAlpha_pos_of_one_lt {d : ℕ} {m : ℝ} (hm : 1 < m) :
    0 < barenblattAlpha d m := by
  have hden : 0 < 2 - (d : ℝ) * (1 - m) := by
    have : 0 ≤ (d : ℝ) * (m - 1) := mul_nonneg (Nat.cast_nonneg d) (sub_pos.mpr hm).le
    linarith
  rw [barenblattAlpha_of_ne hden.ne']
  exact div_pos zero_lt_one hden

/-! ### Barenblatt profiles and Fokker–Planck solutions -/

/-- Normalizing constant
$c = \left(\frac{\pi^{d/2}\Gamma(p - d/2)}{b^{d/2}\Gamma(p)}\right)^{2/(2p-d)}$
for the full-space Barenblatt profile (`\eqref{eq:Bxc}`), guarded by $0$ when $2p - d = 0$. -/
def fullSpaceBarenblattConst (d : ℕ) (p b : ℝ) : ℝ :=
  if 2 * p - (d : ℝ) = 0 then 0
  else (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2) /
      (b ^ ((d : ℝ) / 2) * Real.Gamma p)) ^ (2 / (2 * p - (d : ℝ)))

theorem fullSpaceBarenblattConst_def (d : ℕ) (p b : ℝ) :
    fullSpaceBarenblattConst d p b =
      if 2 * p - (d : ℝ) = 0 then 0
      else (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2) /
          (b ^ ((d : ℝ) / 2) * Real.Gamma p)) ^ (2 / (2 * p - (d : ℝ))) := rfl

theorem fullSpaceBarenblattConst_of_ne {d : ℕ} {p b : ℝ} (h : 2 * p - (d : ℝ) ≠ 0) :
    fullSpaceBarenblattConst d p b =
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2) /
        (b ^ ((d : ℝ) / 2) * Real.Gamma p)) ^ (2 / (2 * p - (d : ℝ))) :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

theorem fullSpaceBarenblattConst_pos {d : ℕ} {p b : ℝ} (hp : (d : ℝ) / 2 < p) (hb : 0 < b) :
    0 < fullSpaceBarenblattConst d p b := by
  have hden : 2 * p - (d : ℝ) ≠ 0 := by linarith
  rw [fullSpaceBarenblattConst_of_ne hden]
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  exact Real.rpow_pos_of_pos (div_pos
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos hp0))) _

/-- Full-space Barenblatt probability density $B(x) = (c + b \|x\|^2)^{-p}$ (`\eqref{eq:Bxc}`). -/
def fullSpaceBarenblatt (d : ℕ) (p b : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fullSpaceBarenblattConst d p b + b * ‖x‖ ^ 2) ^ (-p)

theorem fullSpaceBarenblatt_def (d : ℕ) (p b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fullSpaceBarenblatt d p b x = (fullSpaceBarenblattConst d p b + b * ‖x‖ ^ 2) ^ (-p) := rfl

theorem fullSpaceBarenblatt_pos {d : ℕ} {p b : ℝ} (hp : (d : ℝ) / 2 < p) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < fullSpaceBarenblatt d p b x := by
  rw [fullSpaceBarenblatt_def]
  have hc := fullSpaceBarenblattConst_pos hp hb
  exact Real.rpow_pos_of_pos (by positivity) _

theorem fullSpaceBarenblatt_nonneg {d : ℕ} {p b : ℝ} (hp : (d : ℝ) / 2 < p) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ fullSpaceBarenblatt d p b x :=
  (fullSpaceBarenblatt_pos hp hb x).le

@[fun_prop]
theorem measurable_fullSpaceBarenblatt (d : ℕ) (p b : ℝ) :
    Measurable (fullSpaceBarenblatt d p b) := by
  have heq : fullSpaceBarenblatt d p b =
      fun x ↦ (fullSpaceBarenblattConst d p b + b * ‖x‖ ^ 2) ^ (-p) :=
    funext (fullSpaceBarenblatt_def d p b)
  rw [heq]; fun_prop

/-- Normalizing constant
$c = \left(\frac{b^{d/2}\Gamma(p + 1 + d/2)}{\pi^{d/2}\Gamma(p + 1)}\right)^{2/(2p + d)}$ for the
compactly supported Barenblatt profile (`\eqref{eq:CBxc}`), guarded by $0$ when $2p + d = 0$. -/
def compactBarenblattConst (d : ℕ) (p b : ℝ) : ℝ :=
  if 2 * p + (d : ℝ) = 0 then 0
  else (b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))) ^ (2 / (2 * p + (d : ℝ)))

theorem compactBarenblattConst_def (d : ℕ) (p b : ℝ) :
    compactBarenblattConst d p b =
      if 2 * p + (d : ℝ) = 0 then 0
      else (b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
          (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))) ^ (2 / (2 * p + (d : ℝ))) := rfl

theorem compactBarenblattConst_of_ne {d : ℕ} {p b : ℝ} (h : 2 * p + (d : ℝ) ≠ 0) :
    compactBarenblattConst d p b =
      (b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))) ^ (2 / (2 * p + (d : ℝ))) :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

theorem compactBarenblattConst_pos {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    0 < compactBarenblattConst d p b := by
  have hden : 2 * p + (d : ℝ) ≠ 0 := by positivity
  rw [compactBarenblattConst_of_ne hden]
  exact Real.rpow_pos_of_pos (div_pos
    (mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity)))) _

/-- Compactly supported Barenblatt probability density $B(x) = \max(c - b \|x\|^2, 0)^p$
(`\eqref{eq:CBxc}`). -/
def compactBarenblatt (d : ℕ) (p b : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (max (compactBarenblattConst d p b - b * ‖x‖ ^ 2) 0) ^ p

theorem compactBarenblatt_def (d : ℕ) (p b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    compactBarenblatt d p b x = (max (compactBarenblattConst d p b - b * ‖x‖ ^ 2) 0) ^ p := rfl

theorem compactBarenblatt_nonneg (d : ℕ) (p b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ compactBarenblatt d p b x :=
  Real.rpow_nonneg (le_max_right _ _) _

@[fun_prop]
theorem measurable_compactBarenblatt (d : ℕ) (p b : ℝ) :
    Measurable (compactBarenblatt d p b) := by
  have heq : compactBarenblatt d p b =
      fun x ↦ (max (compactBarenblattConst d p b - b * ‖x‖ ^ 2) 0) ^ p :=
    funext (compactBarenblatt_def d p b)
  rw [heq]; fun_prop

/-- Unified Barenblatt–Pattle profile
$B(x) = \max\bigl(c + \alpha \frac{1 - m}{2m} \|x\|^2, 0\bigr)^{1/(m - 1)}$ (`\eqref{eq:B}`),
guarded by $0$ when $m = 0$ or $m = 1$. -/
def barenblattPDEProfile (d : ℕ) (m c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if m = 0 ∨ m = 1 then 0
  else (max (c + barenblattAlpha d m * ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1))

theorem barenblattPDEProfile_def (d : ℕ) (m c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    barenblattPDEProfile d m c x =
      if m = 0 ∨ m = 1 then 0
      else (max (c + barenblattAlpha d m * ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^
        (1 / (m - 1)) := rfl

theorem barenblattPDEProfile_of_ne {d : ℕ} {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    barenblattPDEProfile d m c x =
      (max (c + barenblattAlpha d m * ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hm0, hm1⟩)

@[fun_prop]
theorem measurable_barenblattPDEProfile (d : ℕ) (m c : ℝ) :
    Measurable (barenblattPDEProfile d m c) := by
  have heq : barenblattPDEProfile d m c = fun x ↦
      if m = 0 ∨ m = 1 then 0
      else (max (c + barenblattAlpha d m * ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1)) :=
    funext (barenblattPDEProfile_def d m c)
  rw [heq]; split_ifs <;> fun_prop

/-- Self-similar solution $u(t, x) = t^{-\alpha d} B((x - x_0) / t^\alpha)$ of
$\partial_t u = \Delta(u^m)$ (`\eqref{eq:sol}`), guarded by $0$ when $t \le 0$. -/
def fdeSolution (d : ℕ) (m c t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t ≤ 0 then 0
  else
    let α := barenblattAlpha d m
    t ^ (-α * (d : ℝ)) * barenblattPDEProfile d m c ((t ^ (-α)) • (x - x₀))

theorem fdeSolution_def (d : ℕ) (m c t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fdeSolution d m c t x₀ x =
      if t ≤ 0 then 0
      else
        let α := barenblattAlpha d m
        t ^ (-α * (d : ℝ)) * barenblattPDEProfile d m c ((t ^ (-α)) • (x - x₀)) := rfl

theorem fdeSolution_of_pos {d : ℕ} {m c t : ℝ} (ht : 0 < t) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fdeSolution d m c t x₀ x =
      let α := barenblattAlpha d m
      t ^ (-α * (d : ℝ)) * barenblattPDEProfile d m c ((t ^ (-α)) • (x - x₀)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

/-- Spatial rescaling $R(t) = (1 + t/\alpha)^\alpha$ linking `\eqref{eq:FDE}` and
`\eqref{eq:FDEFP}`. -/
def fpScaleR (α t : ℝ) : ℝ :=
  if α = 0 then 1 else (1 + t / α) ^ α

theorem fpScaleR_def (α t : ℝ) :
    fpScaleR α t = if α = 0 then 1 else (1 + t / α) ^ α := rfl

/-- Time reparametrization $\tau(t) = \alpha \log(1 + t/\alpha)$ (`\eqref{eq:uv}`). -/
def fpTimeTau (α t : ℝ) : ℝ :=
  α * Real.log (1 + t / α)

theorem fpTimeTau_def (α t : ℝ) : fpTimeTau α t = α * Real.log (1 + t / α) := rfl

/-- Inverse time reparametrization $\tau^{-1}(s) = \alpha (e^{s/\alpha} - 1)$
(`\eqref{eq:FDEFPv}`). -/
def fpTimeTauInv (α s : ℝ) : ℝ :=
  α * (Real.exp (s / α) - 1)

theorem fpTimeTauInv_def (α s : ℝ) : fpTimeTauInv α s = α * (Real.exp (s / α) - 1) := rfl

theorem fpTimeTau_fpTimeTauInv {α s : ℝ} (hα : α ≠ 0) :
    fpTimeTau α (fpTimeTauInv α s) = s := by
  rw [fpTimeTau_def, fpTimeTauInv_def]
  rw [mul_div_cancel_left₀ _ hα, add_sub_cancel, Real.log_exp, mul_div_cancel₀ _ hα]

theorem fpTimeTauInv_fpTimeTau {α t : ℝ} (hα : α ≠ 0) (ht : 0 < 1 + t / α) :
    fpTimeTauInv α (fpTimeTau α t) = t := by
  rw [fpTimeTauInv_def, fpTimeTau_def]
  rw [mul_div_cancel_left₀ _ hα, Real.exp_log ht, add_sub_cancel_left, mul_div_cancel₀ _ hα]

/-- Scale factor $a(t) = (1 - e^{-t/\alpha})^\alpha$ of the Fokker–Planck Barenblatt solution. -/
def fpScaleA (α t : ℝ) : ℝ :=
  if α = 0 then 1 else (1 - Real.exp (-t / α)) ^ α

theorem fpScaleA_def (α t : ℝ) :
    fpScaleA α t = if α = 0 then 1 else (1 - Real.exp (-t / α)) ^ α := rfl

theorem fpScaleA_of_ne {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    fpScaleA α t = (1 - Real.exp (-t / α)) ^ α :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

theorem fpScaleA_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) : 0 < fpScaleA α t := by
  rw [fpScaleA_of_ne hα.ne']
  have hexp : Real.exp (-t / α) < 1 := by
    rw [Real.exp_lt_one_iff, div_neg_iff]
    exact Or.inr ⟨neg_lt_zero.mpr ht, hα⟩
  exact Real.rpow_pos_of_pos (by linarith) _

/-- Mean trajectory $h(t) = e^{-t} x_0$ of the Fokker–Planck Barenblatt solution. -/
def fpShiftH {d : ℕ} (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Real.exp (-t) • x₀

theorem fpShiftH_def {d : ℕ} (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    fpShiftH t x₀ = Real.exp (-t) • x₀ := rfl

/-- Exact Barenblatt solution $v(t, x)$ of the nonlinear Fokker–Planck equation
$\partial_t v = \Delta(v^m) + \mathrm{div}(x v)$ with initial datum $\delta_{x_0}$
(`\eqref{eq:FDEFPv}`), guarded by $0$ when $t \le 0$ or $\alpha = 0$. -/
def fpSolution (d : ℕ) (m c t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let α := barenblattAlpha d m
  if t ≤ 0 ∨ α = 0 then 0
  else
    (α * (1 - Real.exp (-t / α))) ^ (-α * (d : ℝ)) *
      barenblattPDEProfile d m c
        (((α * (1 - Real.exp (-t / α))) ^ (-α)) • (x - fpShiftH t x₀))

theorem fpSolution_def (d : ℕ) (m c t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fpSolution d m c t x₀ x =
      let α := barenblattAlpha d m
      if t ≤ 0 ∨ α = 0 then 0
      else
        (α * (1 - Real.exp (-t / α))) ^ (-α * (d : ℝ)) *
          barenblattPDEProfile d m c
            (((α * (1 - Real.exp (-t / α))) ^ (-α)) • (x - fpShiftH t x₀)) := rfl

theorem fpSolution_of_pos {d : ℕ} {m c t : ℝ} (ht : 0 < t)
    (hα : barenblattAlpha d m ≠ 0) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fpSolution d m c t x₀ x =
      let α := barenblattAlpha d m
      (α * (1 - Real.exp (-t / α))) ^ (-α * (d : ℝ)) *
        barenblattPDEProfile d m c
          (((α * (1 - Real.exp (-t / α))) ^ (-α)) • (x - fpShiftH t x₀)) := by
  rw [fpSolution_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨ht.not_ge, hα⟩)

@[fun_prop]
theorem measurable_fpSolution (d : ℕ) (m c t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fpSolution d m c t x₀) := by
  have heq : fpSolution d m c t x₀ = fun x ↦
      let α := barenblattAlpha d m
      if t ≤ 0 ∨ α = 0 then 0
      else (α * (1 - Real.exp (-t / α))) ^ (-α * (d : ℝ)) *
        barenblattPDEProfile d m c (((α * (1 - Real.exp (-t / α))) ^ (-α)) • (x - fpShiftH t x₀)) :=
    funext (fpSolution_def d m c t x₀)
  rw [heq]; dsimp only; split_ifs <;> fun_prop

/-- Change-of-variables identity `\eqref{eq:FDEFPv}` connecting `fpSolution` and `fdeSolution`:
$v(t, x) = e^{d t} u(\alpha(e^{t/\alpha} - 1), e^t x)$ for $t > 0$ and $\alpha > 0$. -/
theorem fpSolution_eq_rescaled_fdeSolution {d : ℕ} {m c t : ℝ} (ht : 0 < t)
    (hα : 0 < barenblattAlpha d m) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fpSolution d m c t x₀ x =
      Real.exp ((d : ℝ) * t) *
        fdeSolution d m c (fpTimeTauInv (barenblattAlpha d m) t) x₀ (Real.exp t • x) := by
  set α := barenblattAlpha d m
  have htau_pos : 0 < fpTimeTauInv α t := by
    rw [fpTimeTauInv_def]
    have h1 : 1 < Real.exp (t / α) := Real.one_lt_exp_iff.mpr (div_pos ht hα)
    exact mul_pos hα (by linarith)
  have h1m : 0 < 1 - Real.exp (-t / α) := by
    have : Real.exp (-t / α) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hα)
    linarith
  have hfac : α * (1 - Real.exp (-t / α)) = fpTimeTauInv α t * Real.exp (-t / α) := by
    rw [fpTimeTauInv_def]
    calc
      α * (1 - Real.exp (-t / α)) = α * (Real.exp 0 - Real.exp (-t / α)) := by rw [Real.exp_zero]
      _ = α * (Real.exp (t / α + -t / α) - Real.exp (-t / α)) := by
          congr 2; rw [show t / α + -t / α = 0 by ring]
      _ = α * (Real.exp (t / α) - 1) * Real.exp (-t / α) := by rw [Real.exp_add]; ring
  rw [fpSolution_of_pos ht hα.ne', fdeSolution_of_pos htau_pos]
  dsimp only
  change (α * (1 - Real.exp (-t / α))) ^ (-α * (d : ℝ)) *
      barenblattPDEProfile d m c (((α * (1 - Real.exp (-t / α))) ^ (-α)) • (x - fpShiftH t x₀)) =
    Real.exp ((d : ℝ) * t) * ((fpTimeTauInv α t) ^ (-α * (d : ℝ)) *
      barenblattPDEProfile d m c ((fpTimeTauInv α t) ^ (-α) • (Real.exp t • x - x₀)))
  rw [hfac, Real.mul_rpow htau_pos.le (Real.exp_nonneg _),
    Real.mul_rpow htau_pos.le (Real.exp_nonneg _)]
  have hexp1 : (Real.exp (-t / α)) ^ (-α * (d : ℝ)) = Real.exp ((d : ℝ) * t) := by
    rw [← Real.exp_mul, show -t / α * (-α * (d : ℝ)) = (d : ℝ) * t by field_simp [hα.ne']]
  have hexp2 : (Real.exp (-t / α)) ^ (-α) = Real.exp t := by
    rw [← Real.exp_mul, show -t / α * (-α) = t by field_simp [hα.ne']]
  have hvec : ((fpTimeTauInv α t) ^ (-α) * Real.exp t) • (x - fpShiftH t x₀) =
      (fpTimeTauInv α t) ^ (-α) • (Real.exp t • x - x₀) := by
    rw [fpShiftH_def]
    have hexp0 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [smul_sub, smul_sub, mul_smul, mul_smul,
      smul_smul (Real.exp t) (Real.exp (-t)), hexp0, one_smul]
  rw [hexp1, hexp2, hvec]
  ring

/-- Stationary Barenblatt profile
$v_\infty(x) = \max\bigl(C + \frac{1 - m}{2m}\|x\|^2, 0\bigr)^{1/(m-1)}$
(`\eqref{eq:vinf}`), guarded by $0$ when $m = 0$ or $m = 1$. -/
def fpEquilibrium (d : ℕ) (m C : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if m = 0 ∨ m = 1 then 0
  else (max (C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1))

theorem fpEquilibrium_def (d : ℕ) (m C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fpEquilibrium d m C x =
      if m = 0 ∨ m = 1 then 0
      else (max (C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1)) := rfl

theorem fpEquilibrium_of_ne {d : ℕ} {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) (C : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fpEquilibrium d m C x =
      (max (C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hm0, hm1⟩)

theorem fpEquilibrium_nonneg (d : ℕ) (m C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fpEquilibrium d m C x := by
  rw [fpEquilibrium_def]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (le_max_right _ _) _

@[simp]
theorem fpEquilibrium_neg (d : ℕ) (m C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fpEquilibrium d m C (-x) = fpEquilibrium d m C x := by
  simp only [fpEquilibrium_def, norm_neg]

@[fun_prop]
theorem measurable_fpEquilibrium (d : ℕ) (m C : ℝ) :
    Measurable (fpEquilibrium d m C) := by
  have heq : fpEquilibrium d m C = fun x ↦
      if m = 0 ∨ m = 1 then 0
      else (max (C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1)) :=
    funext (fpEquilibrium_def d m C)
  rw [heq]; split_ifs <;> fun_prop

/-- Exact scaling relation `\eqref{eq:vinf}` between $v_\infty$ and $B$:
$\alpha^{-\alpha d} B(x / \alpha^\alpha) = v_\infty(x)$ with $C = \alpha^{-\alpha d(m - 1)} c$. -/
theorem fpEquilibrium_eq_rescaled_barenblattPDEProfile {d : ℕ} {m c : ℝ}
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    α ^ (-α * (d : ℝ)) * barenblattPDEProfile d m c ((α ^ (-α)) • x) =
      fpEquilibrium d m (α ^ (-α * (d : ℝ) * (m - 1)) * c) x := by
  intro α
  have hm1_ne : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have hα_eq : α = 1 / (2 - (d : ℝ) * (1 - m)) := barenblattAlpha_of_ne hden
  have hpow_pref : α ^ (-α * (d : ℝ)) = (α ^ (-α * (d : ℝ) * (m - 1))) ^ (1 / (m - 1)) := by
    rw [← Real.rpow_mul hα.le]
    congr 1; field_simp [hm1_ne]
  have hpow_quad : α * (α ^ (-α)) ^ 2 * α ^ (-α * (d : ℝ) * (m - 1)) = 1 := by
    calc
      α * (α ^ (-α)) ^ 2 * α ^ (-α * (d : ℝ) * (m - 1)) =
          α ^ (1 : ℝ) * α ^ (-α * ↑(2 : ℕ)) * α ^ (-α * (d : ℝ) * (m - 1)) := by
        rw [Real.rpow_one, ← Real.rpow_natCast (α ^ (-α)) 2, ← Real.rpow_mul hα.le]
      _ = α ^ (1 + -α * ↑(2 : ℕ) + -α * (d : ℝ) * (m - 1)) := by
        rw [← Real.rpow_add hα, ← Real.rpow_add hα]
      _ = 1 := by
        have hexp : 1 + -α * ↑(2 : ℕ) + -α * (d : ℝ) * (m - 1) = 0 := by
          push_cast; rw [hα_eq]; field_simp [hden]; ring
        rw [hexp, Real.rpow_zero]
  rw [barenblattPDEProfile_of_ne hm0 hm1, fpEquilibrium_of_ne hm0 hm1, hpow_pref,
    ← Real.mul_rpow (Real.rpow_nonneg hα.le _) (le_max_right _ _),
    mul_max_of_nonneg _ _ (Real.rpow_nonneg hα.le _), mul_zero, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hα.le _), mul_pow]
  congr 2
  have hterm : α ^ (-α * (d : ℝ) * (m - 1)) *
      (α * ((1 - m) / (2 * m)) * ((α ^ (-α)) ^ 2 * ‖x‖ ^ 2)) =
      (α * (α ^ (-α)) ^ 2 * α ^ (-α * (d : ℝ) * (m - 1))) * (((1 - m) / (2 * m)) * ‖x‖ ^ 2) := by
    ring
  rw [mul_add, hterm, hpow_quad, one_mul]

/-- Location-scale identity: `fpSolution d m c t x₀` is the pushforward density of
`fpEquilibrium d m C` under $x \mapsto a(t) x + h(t)$. -/
theorem fpSolution_eq_locationScale {d : ℕ} {m c t : ℝ} (ht : 0 < t)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    let a := fpScaleA α t
    let C := α ^ (-α * (d : ℝ) * (m - 1)) * c
    fpSolution d m c t x₀ x =
      a ^ (-(d : ℝ)) * fpEquilibrium d m C (a⁻¹ • (x - fpShiftH t x₀)) := by
  intro α a C
  have h1m : 0 < 1 - Real.exp (-t / α) := by
    have : Real.exp (-t / α) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hα)
    linarith
  have ha_eq : a = (1 - Real.exp (-t / α)) ^ α := fpScaleA_of_ne hα.ne' t
  have ha_pow_d : a ^ (-(d : ℝ)) = (1 - Real.exp (-t / α)) ^ (-α * (d : ℝ)) := by
    rw [ha_eq, ← Real.rpow_mul h1m.le]; congr 1; ring
  have ha_inv : a⁻¹ = (1 - Real.exp (-t / α)) ^ (-α) := by
    rw [ha_eq, ← Real.rpow_neg h1m.le]
  rw [fpSolution_of_pos ht hα.ne']
  dsimp only
  change (α * (1 - Real.exp (-t / α))) ^ (-α * (d : ℝ)) *
      barenblattPDEProfile d m c (((α * (1 - Real.exp (-t / α))) ^ (-α)) • (x - fpShiftH t x₀)) =
    a ^ (-(d : ℝ)) * fpEquilibrium d m C (a⁻¹ • (x - fpShiftH t x₀))
  rw [Real.mul_rpow hα.le h1m.le, Real.mul_rpow hα.le h1m.le, mul_smul]
  change α ^ (-α * (d : ℝ)) * (1 - Real.exp (-t / α)) ^ (-α * (d : ℝ)) *
      barenblattPDEProfile d m c
        (α ^ (-α) • ((1 - Real.exp (-t / α)) ^ (-α) • (x - fpShiftH t x₀))) =
    a ^ (-(d : ℝ)) * fpEquilibrium d m C (a⁻¹ • (x - fpShiftH t x₀))
  rw [mul_assoc (α ^ (-α * (d : ℝ))),
    mul_left_comm (α ^ (-α * (d : ℝ))) ((1 - Real.exp (-t / α)) ^ (-α * (d : ℝ)))]
  have hres := fpEquilibrium_eq_rescaled_barenblattPDEProfile (c := c) hm0 hm1 hα hden
    ((1 - Real.exp (-t / α)) ^ (-α) • (x - fpShiftH t x₀))
  dsimp only at hres
  rw [hres, ha_pow_d, ha_inv]

/-- Identification of `fpEquilibrium` with `fullSpaceBarenblatt` in the fast-diffusion regime
$0 < m < 1$ (for $p > d / 2$). -/
theorem fpEquilibrium_eq_fullSpaceBarenblatt {d : ℕ} {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hp : (d : ℝ) / 2 < 1 / (1 - m)) (x : EuclideanSpace ℝ (Fin d)) :
    let p := 1 / (1 - m)
    let b := (1 - m) / (2 * m)
    fpEquilibrium d m (fullSpaceBarenblattConst d p b) x = fullSpaceBarenblatt d p b x := by
  intro p b
  have hm1_ne : m - 1 ≠ 0 := sub_ne_zero.mpr hm1.ne
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have hb_pos : 0 < b := div_pos h1m_pos (mul_pos two_pos hm0)
  have hc_pos : 0 < fullSpaceBarenblattConst d p b := fullSpaceBarenblattConst_pos hp hb_pos
  have hinner : 0 ≤ fullSpaceBarenblattConst d p b + ((1 - m) / (2 * m)) * ‖x‖ ^ 2 := by
    change 0 ≤ fullSpaceBarenblattConst d p b + b * ‖x‖ ^ 2
    positivity
  have hexp : 1 / (m - 1) = -p := by
    dsimp only [p]; field_simp [hm1_ne, h1m_pos.ne']; ring
  rw [fpEquilibrium_of_ne hm0.ne' hm1.ne, fullSpaceBarenblatt_def, max_eq_left hinner, hexp]

/-- Identification of `fpEquilibrium` with `compactBarenblatt` in the porous-medium regime
$1 < m$. -/
theorem fpEquilibrium_eq_compactBarenblatt {d : ℕ} {m : ℝ} (hm1 : 1 < m)
    (x : EuclideanSpace ℝ (Fin d)) :
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    fpEquilibrium d m (compactBarenblattConst d p b) x = compactBarenblatt d p b x := by
  intro p b
  have hm0 : 0 < m := zero_lt_one.trans hm1
  rw [fpEquilibrium_of_ne hm0.ne' hm1.ne', compactBarenblatt_def]
  have hsub : compactBarenblattConst d p b + ((1 - m) / (2 * m)) * ‖x‖ ^ 2 =
      compactBarenblattConst d p b - b * ‖x‖ ^ 2 := by
    dsimp only [b]; ring
  rw [hsub]

/-! ### Distances and divergences -/

/-- Squared quadratic Wasserstein distance $W_2^2(\mu, \nu)$ on `EuclideanSpace ℝ (Fin d)`,
defined from `TauCeti.wassersteinEDist 2 μ ν`. -/
def wassersteinSq {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2

theorem wassersteinSq_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wassersteinSq μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := rfl

theorem wassersteinSq_nonneg {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ wassersteinSq μ ν :=
  sq_nonneg _

theorem wassersteinEDist_two_rpow_two_eq_ofReal {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} (hfin : TauCeti.wassersteinEDist 2 μ ν ≠ ⊤) :
    TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) = ENNReal.ofReal (wassersteinSq μ ν) := by
  rw [wassersteinSq_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin, ENNReal.rpow_two]

/-- Tsallis–Rényi relative entropy / free energy `\eqref{eq:tsalis}`:
$\mathrm{H}_m(f \mid v_\infty) = \frac{1}{m - 1}\int_{\mathbb{R}^d}
\bigl(f(x)^m - v_\infty(x)^m - \frac{1 - m}{2}\|x\|^2 (f(x) - v_\infty(x))\bigr)\,dx$. -/
def tsallisRelEntropy (d : ℕ) (m : ℝ)
    (f vInf : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / (m - 1)) *
    ∫ x : EuclideanSpace ℝ (Fin d),
      ((f x) ^ m - (vInf x) ^ m - ((1 - m) / 2) * ‖x‖ ^ 2 * (f x - vInf x))

theorem tsallisRelEntropy_def (d : ℕ) (m : ℝ) (f vInf : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsallisRelEntropy d m f vInf =
      (1 / (m - 1)) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          ((f x) ^ m - (vInf x) ^ m - ((1 - m) / 2) * ‖x‖ ^ 2 * (f x - vInf x)) := rfl

/-- Bregman–Rényi–Tsallis divergence `\eqref{eq:tsalisbis}`:
$\frac{1}{m - 1}\int_{\mathbb{R}^d}
\bigl(f(x)^m - v_\infty(x)^m - m\, v_\infty(x)^{m - 1}(f(x) - v_\infty(x))\bigr)\,dx$. -/
def bregmanTsallisEntropy (d : ℕ) (m : ℝ)
    (f vInf : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / (m - 1)) *
    ∫ x : EuclideanSpace ℝ (Fin d),
      ((f x) ^ m - (vInf x) ^ m - m * (vInf x) ^ (m - 1) * (f x - vInf x))

theorem bregmanTsallisEntropy_def (d : ℕ) (m : ℝ) (f vInf : EuclideanSpace ℝ (Fin d) → ℝ) :
    bregmanTsallisEntropy d m f vInf =
      (1 / (m - 1)) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          ((f x) ^ m - (vInf x) ^ m - m * (vInf x) ^ (m - 1) * (f x - vInf x)) := rfl

/-- Equivalence `\eqref{eq:tsalisbis}` of `tsallisRelEntropy` and `bregmanTsallisEntropy` for
probability densities $f, v_\infty$ when $0 < m < 1$ and $C > 0$, or $1 < m$ and
$\mathrm{supp}(f) \subseteq \{x \mid 0 < C + \frac{1 - m}{2m}\|x\|^2\}$. -/
theorem tsallisRelEntropy_eq_bregmanTsallisEntropy {d : ℕ} {m C : ℝ}
    (hm0 : 0 < m) (hm1 : m ≠ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f volume) (hv_int : Integrable (fpEquilibrium d m C) volume)
    (hmass : ∫ x, f x = ∫ x, fpEquilibrium d m C x)
    (hsupp : m < 1 ∧ 0 < C ∨
      ∀ x, f x ≠ 0 → 0 < C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2) :
    tsallisRelEntropy d m f (fpEquilibrium d m C) =
      bregmanTsallisEntropy d m f (fpEquilibrium d m C) := by
  set vInf := fpEquilibrium d m C
  have hm1_ne : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have hpos_val : ∀ x, 0 < C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2 →
      m * (vInf x) ^ (m - 1) = m * C + ((1 - m) / 2) * ‖x‖ ^ 2 := by
    intro x hx
    dsimp only [vInf]
    rw [fpEquilibrium_of_ne hm0.ne' hm1, max_eq_left hx.le, ← Real.rpow_mul hx.le,
      one_div_mul_cancel hm1_ne, Real.rpow_one]
    field_simp [hm0.ne']
  have hpt : ∀ x, ((1 - m) / 2) * ‖x‖ ^ 2 * (f x - vInf x) =
      m * (vInf x) ^ (m - 1) * (f x - vInf x) - (m * C) * (f x - vInf x) := by
    intro x
    rcases hsupp with ⟨hm_lt, hC⟩ | hsupp'
    · have hx : 0 < C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2 := by
        have : 0 ≤ ((1 - m) / (2 * m)) * ‖x‖ ^ 2 := by
          have : 0 < 1 - m := sub_pos.mpr hm_lt
          positivity
        linarith
      rw [hpos_val x hx]; ring
    · by_cases hfx : f x = 0
      · by_cases hvx : 0 < C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2
        · rw [hpos_val x hvx]; ring
        · have hv0 : vInf x = 0 := by
            dsimp only [vInf]
            rw [fpEquilibrium_of_ne hm0.ne' hm1, max_eq_right (not_lt.mp hvx),
              Real.zero_rpow (one_div_ne_zero hm1_ne)]
          simp [hfx, hv0]
      · rw [hpos_val x (hsupp' x hfx)]; ring
  rw [tsallisRelEntropy_def, bregmanTsallisEntropy_def]
  congr 1
  have hint_diff : Integrable (fun x ↦ f x - vInf x) volume := hf_int.sub hv_int
  have hzero : ∫ x, (m * C) * (f x - vInf x) = 0 := by
    rw [integral_const_mul, integral_sub hf_int hv_int, hmass, sub_self, mul_zero]
  calc
    ∫ x, ((f x) ^ m - (vInf x) ^ m - ((1 - m) / 2) * ‖x‖ ^ 2 * (f x - vInf x)) =
        ∫ x, (((f x) ^ m - (vInf x) ^ m - m * (vInf x) ^ (m - 1) * (f x - vInf x)) +
          (m * C) * (f x - vInf x)) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hpt x]; ring
    _ = ∫ x, ((f x) ^ m - (vInf x) ^ m - m * (vInf x) ^ (m - 1) * (f x - vInf x)) := by
      by_cases hintA : Integrable (fun x ↦
          (f x) ^ m - (vInf x) ^ m - m * (vInf x) ^ (m - 1) * (f x - vInf x)) volume
      · rw [integral_add hintA (hint_diff.const_mul _), hzero, add_zero]
      · have hintB : ¬ Integrable (fun x ↦
            (f x) ^ m - (vInf x) ^ m - ((1 - m) / 2) * ‖x‖ ^ 2 * (f x - vInf x)) volume := by
          intro hB
          have hA : Integrable (fun x ↦
              ((f x) ^ m - (vInf x) ^ m - ((1 - m) / 2) * ‖x‖ ^ 2 * (f x - vInf x)) -
                (m * C) * (f x - vInf x)) volume := hB.sub (hint_diff.const_mul _)
          exact hintA (hA.congr (.of_forall fun x ↦ by dsimp only; rw [hpt x]; ring))
        have hcongr : (fun x ↦
              ((f x) ^ m - (vInf x) ^ m - m * (vInf x) ^ (m - 1) * (f x - vInf x)) +
                (m * C) * (f x - vInf x)) =
            (fun x ↦
              (f x) ^ m - (vInf x) ^ m - ((1 - m) / 2) * ‖x‖ ^ 2 * (f x - vInf x)) := by
          ext x; rw [hpt x]; ring
        rw [integral_undef hintA, hcongr, integral_undef hintB]

/-- Relative Fisher information `\eqref{eq:fisher}`:
$\mathrm{I}_m(f) = \int_{\mathbb{R}^d} f(x)\,
\bigl\|x + \frac{m}{m - 1}\nabla(f^{m - 1})(x)\bigr\|^2\,dx$. -/
def relFisherInfo (d : ℕ) (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    f x * ‖x + (m / (m - 1)) • gradient (fun y ↦ (f y) ^ (m - 1)) x‖ ^ 2

theorem relFisherInfo_def (d : ℕ) (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    relFisherInfo d m f =
      ∫ x : EuclideanSpace ℝ (Fin d),
        f x * ‖x + (m / (m - 1)) • gradient (fun y ↦ (f y) ^ (m - 1)) x‖ ^ 2 := rfl

/-! ### Fokker–Planck ODE rescaling and linear diffusion limit ($m = 1$) -/

/-- Differential equation $\dot{R}(t) = R(t)^{(\alpha - 1)/\alpha}$ for
$R(t) = (1 + t/\alpha)^\alpha$ (`\eqref{eq:uv}`). -/
theorem hasDerivAt_fpScaleR {α t : ℝ} (hα : α ≠ 0) (ht : 0 < 1 + t / α) :
    HasDerivAt (fpScaleR α) ((fpScaleR α t) ^ ((α - 1) / α)) t := by
  have hR_eq : fpScaleR α = fun s ↦ (1 + s / α) ^ α := funext fun s ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hα
  have hbase : HasDerivAt (fun s ↦ 1 + s / α) (1 / α) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const α⁻¹).const_add 1
  rw [hR_eq]
  refine (hbase.rpow_const (Or.inl ht.ne')).congr_deriv ?_
  rw [← Real.rpow_mul ht.le]
  have hexp : α * ((α - 1) / α) = α - 1 := by field_simp [hα]
  rw [hexp]; field_simp [hα]

/-- Logarithmic relation $\tau(t) = \log R(t)$ (`\eqref{eq:uv}`). -/
theorem fpTimeTau_eq_log_fpScaleR {α t : ℝ} (hα : α ≠ 0) (ht : 0 < 1 + t / α) :
    fpTimeTau α t = Real.log (fpScaleR α t) := by
  have hR_eq : fpScaleR α t = (1 + t / α) ^ α := ite_eq_right_iff.mpr fun h ↦ absurd h hα
  rw [fpTimeTau, hR_eq, Real.log_rpow ht]

/-- Rescaled radius $R(\tau^{-1}(s)) = e^s$ (`\eqref{eq:FDEFPv}`). -/
theorem fpScaleR_fpTimeTauInv {α s : ℝ} (hα : α ≠ 0) :
    fpScaleR α (fpTimeTauInv α s) = Real.exp s := by
  have hR_eq : fpScaleR α (fpTimeTauInv α s) = (1 + fpTimeTauInv α s / α) ^ α :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hα
  rw [hR_eq, fpTimeTauInv, mul_div_cancel_left₀ _ hα, add_sub_cancel,
    ← Real.exp_mul, div_mul_cancel₀ _ hα]

/-- Gaussian heat kernel $(4\pi t)^{-d/2}\exp(-\|x - x_0\|^2 / (4t))$ (`\eqref{eq:heatkernel}`). -/
def gaussianHeatKernel (d : ℕ) (t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * t))

theorem gaussianHeatKernel_def (d : ℕ) (t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatKernel d t x₀ x =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * t)) := rfl

/-- Standard Ornstein–Uhlenbeck transition density (Mehler kernel, `\label{ss:difflim}`). -/
def ornsteinUhlenbeckDensity (d : ℕ) (t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * (1 - Real.exp (-2 * t))) ^ (-(d : ℝ) / 2) *
    Real.exp (-‖x - Real.exp (-t) • x₀‖ ^ 2 / (2 * (1 - Real.exp (-2 * t))))

theorem ornsteinUhlenbeckDensity_def (d : ℕ) (t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    ornsteinUhlenbeckDensity d t x₀ x =
      (2 * Real.pi * (1 - Real.exp (-2 * t))) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-t) • x₀‖ ^ 2 / (2 * (1 - Real.exp (-2 * t)))) := rfl

end Papers.arxiv_2503_11770
end
