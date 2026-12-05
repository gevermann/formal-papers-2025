module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian

/-!
# Best Möbius Approximations, Pole Function, and Pommerenke's Operator

This module formalizes Sections 1 and 2 of Hugo Arbeláez, Martin Chuaqui, Rodrigo Hernández, and
Willy Sierra, *On the localization of the poles of the best Möbius approximations of $f$*
(`arXiv:2510.20065`).

## Main declarations

* `Papers.«arxiv-2510.20065».IsLocallyUnivalentOnDisc`, `Papers.«arxiv-2510.20065».preSchwarzian`:
  locally univalent holomorphic mappings on the open unit disk `Metric.ball (0 : ℂ) 1` and the
  pre-Schwarzian derivative $f'' / f'$.
* `Papers.«arxiv-2510.20065».bmaMap`, `Papers.«arxiv-2510.20065».bmaPole`,
  `Papers.«arxiv-2510.20065».bmaPoleSphere`,
  `Papers.«arxiv-2510.20065».discMoebiusSphere`: the best Möbius approximation $M_f(z, \zeta)$,
  its pole $P_f(\zeta) = \zeta + 2 f'(\zeta) / f''(\zeta)$ in $\mathbb{C}$ and on the Riemann
  sphere `OnePoint ℂ`, and the Riemann-sphere extension of disk automorphisms $\sigma_a$.
* `Papers.«arxiv-2510.20065».pommerenkeOp`, `Papers.«arxiv-2510.20065».upperLinearOrder`,
  `Papers.«arxiv-2510.20065».lowerLinearOrder`: Pommerenke's differential operator $A_f$, upper
  linear-invariant order $\alpha_f$, and lower linear-invariant order $\mu_f$.
* `Papers.«arxiv-2510.20065».IsConvexOnDisc`, `Papers.«arxiv-2510.20065».IsConcaveOnDisc`:
  convexity and concavity on the open unit disk.
* `Papers.«arxiv-2510.20065».theorem_A_norm_gt_iff`,
  `Papers.«arxiv-2510.20065».theorem_A_norm_eq_iff`,
  `Papers.«arxiv-2510.20065».theorem_A_norm_lt_iff`,
  `Papers.«arxiv-2510.20065».theorem_A_collinear_iff`,
  `Papers.«arxiv-2510.20065».theorem_A_eq_neg_iff`: geometric characterization of $|P_f(\zeta)|$
  relative to $|\zeta|$, collinearity of $0, \zeta, P_f(\zeta)$, and $P_f(\zeta) = -\zeta$.
* `Papers.«arxiv-2510.20065».bmaMap_no_pole_closedBall_iff`,
  `Papers.«arxiv-2510.20065».bmaMap_pole_mem_ball_iff`: geometric disk-curvature proof of pole
  location on subdisks $\overline{\mathbb{D}_r}$.
* `Papers.«arxiv-2510.20065».bmaPole_affine_comp`,
  `Papers.«arxiv-2510.20065».bmaPole_comp_discMoebius`,
  `Papers.«arxiv-2510.20065».bmaPoleSphere_comp_discMoebius`,
  `Papers.«arxiv-2510.20065».bmaPole_dilation`: transformation laws of $P_f$ under post-affine
  maps, disk automorphisms, and radial dilations.
* `Papers.«arxiv-2510.20065».bmaPole_eq_moebius_inv_pommerenkeOp`,
  `Papers.«arxiv-2510.20065».norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one`,
  `Papers.«arxiv-2510.20065».isConvexOnDisc_iff_norm_pommerenkeOp_le_one`,
  `Papers.«arxiv-2510.20065».isConcaveOnDisc_iff_norm_pommerenkeOp_gt_one`: connection between
  $P_f$ and $A_f$.

## Source correspondence

Corresponds to `BMA-Polos_1.tex`:

* Section 1.1 (eq. (1)–(2), Theorem A, geometric disk proof, $A_f$, $\alpha_f$, $\mu_f$):
  `bmaMap`, `bmaPole`, `bmaPoleSphere`, `pommerenkeOp`, `upperLinearOrder`, `lowerLinearOrder`,
  `theorem_A_norm_gt_iff`, `theorem_A_norm_eq_iff`, `theorem_A_norm_lt_iff`,
  `theorem_A_collinear_iff`, `theorem_A_eq_neg_iff`, `bmaMap_no_pole_closedBall_iff`,
  `bmaMap_pole_mem_ball_iff`.
* Proposition 2.1 (`\label{Propie}`): `bmaPole_affine_comp`, `bmaPole_comp_discMoebius`,
  `bmaPoleSphere_comp_discMoebius`, `bmaPole_dilation`, `bmaPoleSphere_dilation_eq_top_iff`.
* Remark 2.2: `norm_bmaPole_dilation_lt_one_of_curv_nonpos`.
* Lemma 2.3 (`\label{lema P_f}`): `bmaPole_eq_moebius_inv_pommerenkeOp`.
* Remark 2.4: `norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one`,
  `norm_pommerenkeOp_lt_one_iff_norm_bmaPole_gt_one`, `isConvexOnDisc_iff_norm_pommerenkeOp_le_one`,
  `isConcaveOnDisc_iff_norm_pommerenkeOp_gt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology
open scoped ComplexConjugate

/-! ### Core definitions: local univalence, pre-Schwarzian, BMA, pole, and Pommerenke's operator -/

section Defs

/-- A function `f : ℂ → ℂ` is locally univalent and holomorphic on the open unit disk
`Metric.ball (0 : ℂ) 1` if it is complex differentiable on `Metric.ball 0 1` with nonvanishing
first derivative throughout `Metric.ball 0 1`. -/
def IsLocallyUnivalentOnDisc (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0

/-- Definitional characterization of `IsLocallyUnivalentOnDisc`. -/
@[simp, grind =]
theorem isLocallyUnivalentOnDisc_iff {f : ℂ → ℂ} :
    IsLocallyUnivalentOnDisc f ↔
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
  Iff.rfl

/-- The pre-Schwarzian derivative `f''(z) / f'(z)` of `f : ℂ → ℂ` at `z`. -/
noncomputable def preSchwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv 2 f z / deriv f z

/-- Definitional formula for `preSchwarzian`. -/
theorem preSchwarzian_def (f : ℂ → ℂ) :
    preSchwarzian f = fun z ↦ iteratedDeriv 2 f z / deriv f z :=
  rfl

/-- Pointwise evaluation formula for `preSchwarzian`. -/
@[simp, grind =]
theorem preSchwarzian_apply (f : ℂ → ℂ) (z : ℂ) :
    preSchwarzian f z = iteratedDeriv 2 f z / deriv f z :=
  rfl

/-- The best Möbius approximation `M_f(z, ζ)` to `f` at `ζ`, defined as the unique Möbius
transformation in `z` agreeing with `f` to second order at `ζ`. -/
noncomputable def bmaMap (f : ℂ → ℂ) (ζ z : ℂ) : ℂ :=
  f ζ + (z - ζ) * deriv f ζ / (1 - (1 / 2 : ℂ) * (z - ζ) * preSchwarzian f ζ)

/-- Definitional formula for `bmaMap`. -/
theorem bmaMap_def (f : ℂ → ℂ) (ζ : ℂ) :
    bmaMap f ζ =
      fun z ↦ f ζ + (z - ζ) * deriv f ζ / (1 - (1 / 2 : ℂ) * (z - ζ) * preSchwarzian f ζ) :=
  rfl

/-- Pointwise evaluation formula for `bmaMap`. -/
@[simp, grind =]
theorem bmaMap_apply (f : ℂ → ℂ) (ζ z : ℂ) :
    bmaMap f ζ z =
      f ζ + (z - ζ) * deriv f ζ / (1 - (1 / 2 : ℂ) * (z - ζ) * preSchwarzian f ζ) :=
  rfl

/-- The finite complex pole `P_f(ζ) = ζ + 2 * f'(ζ) / f''(ζ)` of the best Möbius approximation to
`f` at `ζ` (valid when `f''(ζ) ≠ 0`). -/
noncomputable def bmaPole (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ζ + 2 * deriv f ζ / iteratedDeriv 2 f ζ

/-- Definitional formula for `bmaPole`. -/
theorem bmaPole_def (f : ℂ → ℂ) :
    bmaPole f = fun ζ ↦ ζ + 2 * deriv f ζ / iteratedDeriv 2 f ζ :=
  rfl

/-- Pointwise evaluation formula for `bmaPole`. -/
@[simp, grind =]
theorem bmaPole_apply (f : ℂ → ℂ) (ζ : ℂ) :
    bmaPole f ζ = ζ + 2 * deriv f ζ / iteratedDeriv 2 f ζ :=
  rfl

/-- The pole of the best Möbius approximation to `f` at `ζ` valued on the Riemann sphere
`OnePoint ℂ`, taking the value `OnePoint.infty` (`∞`) when `f''(ζ) = 0`. -/
noncomputable def bmaPoleSphere (f : ℂ → ℂ) (ζ : ℂ) : OnePoint ℂ :=
  if iteratedDeriv 2 f ζ = 0 then OnePoint.infty else (bmaPole f ζ : OnePoint ℂ)

/-- Definitional formula for `bmaPoleSphere`. -/
theorem bmaPoleSphere_def (f : ℂ → ℂ) (ζ : ℂ) :
    bmaPoleSphere f ζ =
      if iteratedDeriv 2 f ζ = 0 then OnePoint.infty else (bmaPole f ζ : OnePoint ℂ) :=
  rfl

/-- When `f''(ζ) = 0`, the spherical BMA pole is `OnePoint.infty` (`∞`). -/
@[simp]
theorem bmaPoleSphere_of_iteratedDeriv_two_eq_zero {f : ℂ → ℂ} {ζ : ℂ}
    (h : iteratedDeriv 2 f ζ = 0) : bmaPoleSphere f ζ = OnePoint.infty :=
  ite_eq_left_iff.mpr fun h0 ↦ absurd h h0

/-- When `f''(ζ) ≠ 0`, the spherical BMA pole is the finite complex number `bmaPole f ζ`. -/
@[simp]
theorem bmaPoleSphere_of_iteratedDeriv_two_ne_zero {f : ℂ → ℂ} {ζ : ℂ}
    (h : iteratedDeriv 2 f ζ ≠ 0) : bmaPoleSphere f ζ = (bmaPole f ζ : OnePoint ℂ) :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

/-- The Riemann-sphere extension of the disk automorphism `σ_a(ζ) = (ζ + a) / (1 + conj a * ζ)`
for `a : Complex.UnitDisc`, sending `OnePoint.infty` to `(conj a)⁻¹` (or `OnePoint.infty` if
`a = 0`) and the finite pole `ζ = -(conj a)⁻¹` to `OnePoint.infty`. -/
noncomputable def discMoebiusSphere (a : Complex.UnitDisc) (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim
    (if (a : ℂ) = 0 then OnePoint.infty else (((starRingEnd ℂ (a : ℂ))⁻¹ : ℂ) : OnePoint ℂ))
    fun ζ ↦
      if 1 + starRingEnd ℂ (a : ℂ) * ζ = 0 then OnePoint.infty
      else (((ζ + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * ζ) : ℂ) : OnePoint ℂ)

/-- Definitional formula for `discMoebiusSphere`. -/
theorem discMoebiusSphere_def (a : Complex.UnitDisc) (w : OnePoint ℂ) :
    discMoebiusSphere a w =
      w.elim
        (if (a : ℂ) = 0 then OnePoint.infty else (((starRingEnd ℂ (a : ℂ))⁻¹ : ℂ) : OnePoint ℂ))
        fun ζ ↦
          if 1 + starRingEnd ℂ (a : ℂ) * ζ = 0 then OnePoint.infty
          else (((ζ + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * ζ) : ℂ) : OnePoint ℂ) :=
  rfl

/-- Evaluation of `discMoebiusSphere` at `OnePoint.infty`. -/
@[simp]
theorem discMoebiusSphere_infty (a : Complex.UnitDisc) :
    discMoebiusSphere a OnePoint.infty =
      if (a : ℂ) = 0 then OnePoint.infty else (((starRingEnd ℂ (a : ℂ))⁻¹ : ℂ) : OnePoint ℂ) :=
  rfl

/-- Evaluation of `discMoebiusSphere` at a finite point `(ζ : OnePoint ℂ)`. -/
@[simp]
theorem discMoebiusSphere_coe (a : Complex.UnitDisc) (ζ : ℂ) :
    discMoebiusSphere a (ζ : OnePoint ℂ) =
      if 1 + starRingEnd ℂ (a : ℂ) * ζ = 0 then OnePoint.infty
      else (((ζ + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * ζ) : ℂ) : OnePoint ℂ) :=
  rfl

/-- Pommerenke's linear-invariant operator
`A_f(z) = ((1 - ‖z‖ ^ 2) / 2) * (f''(z) / f'(z)) - conj z` on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def pommerenkeOp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) * preSchwarzian f z - starRingEnd ℂ z

/-- Definitional formula for `pommerenkeOp`. -/
theorem pommerenkeOp_def (f : ℂ → ℂ) :
    pommerenkeOp f =
      fun z ↦ (((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) * preSchwarzian f z - starRingEnd ℂ z :=
  rfl

/-- Pointwise evaluation formula for `pommerenkeOp`. -/
@[simp, grind =]
theorem pommerenkeOp_apply (f : ℂ → ℂ) (z : ℂ) :
    pommerenkeOp f z = (((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) * preSchwarzian f z - starRingEnd ℂ z :=
  rfl

/-- Pommerenke's upper linear-invariant order `α_f = sup_{z ∈ 𝔻} ‖A_f(z)‖`. -/
noncomputable def upperLinearOrder (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1)

/-- Definitional formula for `upperLinearOrder`. -/
theorem upperLinearOrder_def (f : ℂ → ℂ) :
    upperLinearOrder f = sSup ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1) :=
  rfl

/-- Pommerenke's lower linear-invariant order `μ_f = inf_{z ∈ 𝔻} ‖A_f(z)‖`. -/
noncomputable def lowerLinearOrder (f : ℂ → ℂ) : ℝ :=
  sInf ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1)

/-- Definitional formula for `lowerLinearOrder`. -/
theorem lowerLinearOrder_def (f : ℂ → ℂ) :
    lowerLinearOrder f = sInf ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1) :=
  rfl

/-- A locally univalent holomorphic function `f` on `Metric.ball (0 : ℂ) 1` is convex on the unit
disk if `0 < (1 + z * (f''(z) / f'(z))).re` for all `z ∈ Metric.ball 0 1`. -/
def IsConvexOnDisc (f : ℂ → ℂ) : Prop :=
  IsLocallyUnivalentOnDisc f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * preSchwarzian f z).re

/-- Definitional characterization of `IsConvexOnDisc`. -/
@[simp, grind =]
theorem isConvexOnDisc_iff {f : ℂ → ℂ} :
    IsConvexOnDisc f ↔
      IsLocallyUnivalentOnDisc f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * preSchwarzian f z).re :=
  Iff.rfl

/-- A locally univalent holomorphic function `f` on `Metric.ball (0 : ℂ) 1` is concave on the unit
disk if all poles of its best Möbius approximations lie inside `Metric.ball (0 : ℂ) 1`, i.e.,
`f''(z) ≠ 0` and `‖bmaPole f z‖ < 1` for all `z ∈ Metric.ball 0 1` (Cruz–Pommerenke 2007;
Chuaqui–Osgood 2024). -/
def IsConcaveOnDisc (f : ℂ → ℂ) : Prop :=
  IsLocallyUnivalentOnDisc f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 ∧ ‖bmaPole f z‖ < 1

/-- Definitional characterization of `IsConcaveOnDisc`. -/
@[simp, grind =]
theorem isConcaveOnDisc_iff {f : ℂ → ℂ} :
    IsConcaveOnDisc f ↔
      IsLocallyUnivalentOnDisc f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 ∧ ‖bmaPole f z‖ < 1 :=
  Iff.rfl

end Defs

/-! ### Basic API for local univalence, pre-Schwarzian, BMA contact, and linear orders -/

section BasicAPI

/-- A locally univalent function on `Metric.ball 0 1` is analytic at every point of the disk. -/
theorem IsLocallyUnivalentOnDisc.analyticAt {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : AnalyticAt ℂ f z :=
  hf.1.analyticAt (isOpen_ball.mem_nhds hz)

/-- A locally univalent function on `Metric.ball 0 1` is analytic on `Metric.ball 0 1`. -/
theorem IsLocallyUnivalentOnDisc.analyticOnNhd {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ hf.analyticAt hz

/-- The first derivative of a locally univalent function on `Metric.ball 0 1` does not vanish. -/
theorem IsLocallyUnivalentOnDisc.deriv_ne_zero {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  hf.2 z hz

/-- Agreement on `Metric.ball 0 1` preserves `IsLocallyUnivalentOnDisc`. -/
theorem IsLocallyUnivalentOnDisc.congr {f g : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (heq : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) : IsLocallyUnivalentOnDisc g := by
  refine ⟨hf.1.congr heq.symm, fun z hz ↦ ?_⟩
  have hev : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩
  rw [← hev.deriv_eq]
  exact hf.2 z hz

/-- Expressing `preSchwarzian` as `logDeriv (deriv f)`. -/
theorem preSchwarzian_eq_logDeriv_deriv (f : ℂ → ℂ) (z : ℂ) :
    preSchwarzian f z = logDeriv (deriv f) z := by
  rw [preSchwarzian_apply, logDeriv_apply, iteratedDeriv_succ, iteratedDeriv_one]

/-- Expressing `bmaPole` via `preSchwarzian`. -/
theorem bmaPole_eq_add_two_div_preSchwarzian (f : ℂ → ℂ) (ζ : ℂ) :
    bmaPole f ζ = ζ + 2 / preSchwarzian f ζ := by
  rw [bmaPole_apply, preSchwarzian_apply, div_div_eq_mul_div]

/-- The best Möbius approximation `bmaMap f ζ` agrees with `f` at `ζ`. -/
theorem bmaMap_self (f : ℂ → ℂ) (ζ : ℂ) : bmaMap f ζ ζ = f ζ := by
  simp [bmaMap_apply]

/-- The first derivative of `bmaMap f ζ` at `ζ` equals `deriv f ζ`. -/
theorem deriv_bmaMap_self (f : ℂ → ℂ) (ζ : ℂ) : deriv (bmaMap f ζ) ζ = deriv f ζ := by
  set P : ℂ := preSchwarzian f ζ
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (1 / 2 : ℂ) * (z - ζ) * P) ζ := by fun_prop
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (z - ζ) * deriv f ζ) ζ := by fun_prop
  have hquo : HasDerivAt
      (fun z : ℂ ↦ (z - ζ) * deriv f ζ / (1 - (1 / 2 : ℂ) * (z - ζ) * P))
      (deriv f ζ) ζ := by
    have hq := hnum.hasDerivAt.div hden.hasDerivAt (by simp)
    convert hq using 1
    have hd1 : deriv (fun z : ℂ ↦ (z - ζ) * deriv f ζ) ζ = deriv f ζ := by
      rw [deriv_mul_const_field, deriv_sub_const, deriv_id'', one_mul]
    rw [hd1]
    simp
  have htot : HasDerivAt (bmaMap f ζ) (deriv f ζ) ζ := by
    convert (hasDerivAt_const ζ (f ζ)).add hquo using 1
    · ext z
      simp [bmaMap_apply, P]
    · ring
  exact htot.deriv

/-- The second derivative of `bmaMap f ζ` at `ζ` equals `iteratedDeriv 2 f ζ` whenever
`deriv f ζ ≠ 0`. -/
theorem iteratedDeriv_two_bmaMap_self {f : ℂ → ℂ} {ζ : ℂ} (h1 : deriv f ζ ≠ 0) :
    iteratedDeriv 2 (bmaMap f ζ) ζ = iteratedDeriv 2 f ζ := by
  set P : ℂ := preSchwarzian f ζ
  let den : ℂ → ℂ := fun z ↦ 1 - (1 / 2 : ℂ) * (z - ζ) * P
  have hden_ne : ∀ᶠ z in 𝓝 ζ, den z ≠ 0 := by
    have hcont : ContinuousAt den ζ := by dsimp [den]; fun_prop
    exact hcont.eventually_ne (by simp [den])
  have hderiv_ev : deriv (bmaMap f ζ) =ᶠ[𝓝 ζ]
      fun z ↦ deriv f ζ / (den z) ^ 2 := by
    filter_upwards [hden_ne] with z hz
    have hnum : HasDerivAt (fun w : ℂ ↦ (w - ζ) * deriv f ζ) (deriv f ζ) z := by
      simpa using ((hasDerivAt_id z).sub_const ζ).mul_const (deriv f ζ)
    have hden : HasDerivAt den (-(1 / 2 : ℂ) * P) z := by
      dsimp [den]
      have hsub : HasDerivAt (fun w : ℂ ↦ w - ζ) 1 z := (hasDerivAt_id z).sub_const ζ
      have hmul : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * (w - ζ) * P)
          ((1 / 2 : ℂ) * 1 * P) z :=
        (hsub.const_mul (1 / 2 : ℂ)).mul_const P
      convert (hasDerivAt_const z (1 : ℂ)).sub hmul using 1
      ring
    have htot : HasDerivAt (bmaMap f ζ)
        (0 + (deriv f ζ * den z - (z - ζ) * deriv f ζ * (-(1 / 2 : ℂ) * P)) / (den z) ^ 2) z :=
      (hasDerivAt_const z (f ζ)).add (hnum.div hden hz)
    rw [htot.deriv]
    dsimp [den]
    ring_nf
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq]
  have hden2 : HasDerivAt (fun z : ℂ ↦ (den z) ^ 2)
      (2 * den ζ ^ 1 * (-(1 / 2 : ℂ) * P)) ζ := by
    have hden : HasDerivAt den (-(1 / 2 : ℂ) * P) ζ := by
      dsimp [den]
      have hsub : HasDerivAt (fun w : ℂ ↦ w - ζ) 1 ζ := (hasDerivAt_id ζ).sub_const ζ
      have hmul : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * (w - ζ) * P)
          ((1 / 2 : ℂ) * 1 * P) ζ :=
        (hsub.const_mul (1 / 2 : ℂ)).mul_const P
      convert (hasDerivAt_const ζ (1 : ℂ)).sub hmul using 1
      ring
    convert hden.pow 2 using 1
  have hq : HasDerivAt (fun z : ℂ ↦ deriv f ζ / (den z) ^ 2)
      ((0 * den ζ ^ 2 - deriv f ζ * (2 * den ζ ^ 1 * (-(1 / 2 : ℂ) * P))) / (den ζ ^ 2) ^ 2) ζ :=
    (hasDerivAt_const ζ (deriv f ζ)).div hden2 (by simp [den])
  rw [hq.deriv]
  simp only [zero_mul, zero_sub, pow_one, one_pow, div_one, den, sub_self, mul_zero, sub_zero,
    mul_one, P, preSchwarzian_apply]
  field_simp [h1]

/-- The lower linear-invariant order `lowerLinearOrder f` is always nonnegative. -/
theorem lowerLinearOrder_nonneg (f : ℂ → ℂ) : 0 ≤ lowerLinearOrder f := by
  rw [lowerLinearOrder_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- Pointwise lower bound `lowerLinearOrder f ≤ ‖pommerenkeOp f z‖` on `Metric.ball 0 1`. -/
theorem lowerLinearOrder_le_norm_pommerenkeOp (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : lowerLinearOrder f ≤ ‖pommerenkeOp f z‖ := by
  rw [lowerLinearOrder_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _⟩ ⟨z, hz, rfl⟩

/-- Pointwise upper bound `‖pommerenkeOp f z‖ ≤ upperLinearOrder f` when bounded above on
`Metric.ball 0 1`. -/
theorem norm_pommerenkeOp_le_upperLinearOrder {f : ℂ → ℂ}
    (hbdd : BddAbove ((fun z ↦ ‖pommerenkeOp f z‖) '' Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖pommerenkeOp f z‖ ≤ upperLinearOrder f := by
  rw [upperLinearOrder_def]
  exact le_csSup hbdd ⟨z, hz, rfl⟩

end BasicAPI

/-! ### Theorem A and the geometric disk-curvature proof -/

section TheoremA

private lemma norm_bmaPole_sq_sub_norm_sq {f : ℂ → ℂ} {ζ : ℂ}
    (h1 : deriv f ζ ≠ 0) (h2 : iteratedDeriv 2 f ζ ≠ 0) :
    ‖bmaPole f ζ‖ ^ 2 - ‖ζ‖ ^ 2 =
      4 * (1 + ζ * preSchwarzian f ζ).re / ‖preSchwarzian f ζ‖ ^ 2 := by
  set P : ℂ := preSchwarzian f ζ
  have hP : P ≠ 0 := div_ne_zero h2 h1
  rw [bmaPole_eq_add_two_div_preSchwarzian]
  change ‖ζ + 2 / P‖ ^ 2 - ‖ζ‖ ^ 2 = 4 * (1 + ζ * P).re / ‖P‖ ^ 2
  have h1' : ‖ζ + 2 / P‖ ^ 2 = ‖ζ‖ ^ 2 + 2 * (ζ * starRingEnd ℂ (2 / P)).re + ‖2 / P‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add]
    ring
  have h2' : (ζ * starRingEnd ℂ (2 / P)).re = 2 * (ζ * P).re / ‖P‖ ^ 2 := by
    rw [map_div₀, map_ofNat]
    have hP' : P * starRingEnd ℂ P = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    have hPc : starRingEnd ℂ P ≠ 0 := star_ne_zero.mpr hP
    have hmul : ζ * (2 / starRingEnd ℂ P) = (2 * (ζ * P)) / ((‖P‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hP']
      field_simp [hPc, hP]
    rw [hmul, div_ofReal_re]
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  have h3' : ‖2 / P‖ ^ 2 = 4 / ‖P‖ ^ 2 := by
    rw [norm_div, Complex.norm_ofNat, div_pow]
    norm_num
  rw [h1', h2', h3']
  simp only [add_re, one_re]
  ring

/-- **Theorem A (i), positive curvature case**: for locally univalent `f` with `f''(ζ) ≠ 0`,
`‖ζ‖ < ‖bmaPole f ζ‖` if and only if `0 < (1 + ζ * (f''(ζ) / f'(ζ))).re`. -/
theorem theorem_A_norm_gt_iff {f : ℂ → ℂ} {ζ : ℂ}
    (h1 : deriv f ζ ≠ 0) (h2 : iteratedDeriv 2 f ζ ≠ 0) :
    ‖ζ‖ < ‖bmaPole f ζ‖ ↔ 0 < (1 + ζ * preSchwarzian f ζ).re := by
  have hP : 0 < ‖preSchwarzian f ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero h2 h1))
  have hid := norm_bmaPole_sq_sub_norm_sq h1 h2
  constructor
  · intro hlt
    have hsq : ‖ζ‖ ^ 2 < ‖bmaPole f ζ‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    rw [← sub_pos, hid, div_pos_iff_of_pos_right hP] at hsq
    linarith
  · intro hpos
    have hsq : 0 < ‖bmaPole f ζ‖ ^ 2 - ‖ζ‖ ^ 2 := by
      rw [hid]
      exact div_pos (by linarith) hP
    rw [sub_pos] at hsq
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- **Theorem A (i), zero curvature case**: for locally univalent `f` with `f''(ζ) ≠ 0`,
`‖bmaPole f ζ‖ = ‖ζ‖` if and only if `(1 + ζ * (f''(ζ) / f'(ζ))).re = 0`. -/
theorem theorem_A_norm_eq_iff {f : ℂ → ℂ} {ζ : ℂ}
    (h1 : deriv f ζ ≠ 0) (h2 : iteratedDeriv 2 f ζ ≠ 0) :
    ‖bmaPole f ζ‖ = ‖ζ‖ ↔ (1 + ζ * preSchwarzian f ζ).re = 0 := by
  have hP : ‖preSchwarzian f ζ‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero h2 h1))).ne'
  have hid := norm_bmaPole_sq_sub_norm_sq h1 h2
  constructor
  · intro heq
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hid
    rcases hid with hnum | hden
    · linarith
    · exact absurd hden hP
  · intro hzero
    rw [hzero, mul_zero, zero_div, sub_eq_zero] at hid
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid

/-- **Theorem A (i), negative curvature case**: for locally univalent `f` with `f''(ζ) ≠ 0`,
`‖bmaPole f ζ‖ < ‖ζ‖` if and only if `(1 + ζ * (f''(ζ) / f'(ζ))).re < 0`. -/
theorem theorem_A_norm_lt_iff {f : ℂ → ℂ} {ζ : ℂ}
    (h1 : deriv f ζ ≠ 0) (h2 : iteratedDeriv 2 f ζ ≠ 0) :
    ‖bmaPole f ζ‖ < ‖ζ‖ ↔ (1 + ζ * preSchwarzian f ζ).re < 0 := by
  have hP : 0 < ‖preSchwarzian f ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero h2 h1))
  have hid := norm_bmaPole_sq_sub_norm_sq h1 h2
  constructor
  · intro hlt
    have hsq : ‖bmaPole f ζ‖ ^ 2 - ‖ζ‖ ^ 2 < 0 :=
      sub_neg.mpr (pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num))
    rw [hid, div_neg_iff] at hsq
    rcases hsq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  · intro hneg
    have hsq : ‖bmaPole f ζ‖ ^ 2 - ‖ζ‖ ^ 2 < 0 := by
      rw [hid]
      exact div_neg_of_neg_of_pos (by linarith) hP
    rw [sub_neg] at hsq
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- **Theorem A (ii), collinearity criterion**: for locally univalent `f` with `f''(ζ) ≠ 0`,
the points `0`, `ζ`, and `bmaPole f ζ` are collinear (`(bmaPole f ζ * conj ζ).im = 0`) if and
only if `(ζ * (f''(ζ) / f'(ζ))).im = 0`. -/
theorem theorem_A_collinear_iff {f : ℂ → ℂ} {ζ : ℂ}
    (h1 : deriv f ζ ≠ 0) (h2 : iteratedDeriv 2 f ζ ≠ 0) :
    (bmaPole f ζ * starRingEnd ℂ ζ).im = 0 ↔ (ζ * preSchwarzian f ζ).im = 0 := by
  set P : ℂ := preSchwarzian f ζ
  have hP : P ≠ 0 := div_ne_zero h2 h1
  rw [bmaPole_eq_add_two_div_preSchwarzian]
  change ((ζ + 2 / P) * starRingEnd ℂ ζ).im = 0 ↔ (ζ * P).im = 0
  have hid : ((ζ + 2 / P) * starRingEnd ℂ ζ).im = -2 * (ζ * P).im / ‖P‖ ^ 2 := by
    have hmul : (ζ + 2 / P) * starRingEnd ℂ ζ =
        ((‖ζ‖ ^ 2 : ℝ) : ℂ) + 2 * (starRingEnd ℂ (ζ * P)) / ((‖P‖ ^ 2 : ℝ) : ℂ) := by
      have hζ : ζ * starRingEnd ℂ ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      have hP' : P * starRingEnd ℂ P = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      have hP_norm_ne : ((‖P‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hP)).ne'
      rw [add_mul, hζ, map_mul, ← hP']
      field_simp [hP, hP_norm_ne]
    rw [hmul, add_im, ofReal_im, zero_add, div_ofReal_im]
    simp only [mul_im, Complex.conj_im]
    norm_num
    ring
  rw [hid]
  have hP_sq : ‖P‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hP)).ne'
  rw [div_eq_zero_iff]
  simp [hP_sq]

/-- **Theorem A (iii), antipodal pole criterion**: for locally univalent `f` with `f''(ζ) ≠ 0`,
`bmaPole f ζ = -ζ` if and only if `1 + ζ * (f''(ζ) / f'(ζ)) = 0`. -/
theorem theorem_A_eq_neg_iff {f : ℂ → ℂ} {ζ : ℂ}
    (h1 : deriv f ζ ≠ 0) (h2 : iteratedDeriv 2 f ζ ≠ 0) :
    bmaPole f ζ = -ζ ↔ 1 + ζ * preSchwarzian f ζ = 0 := by
  set P : ℂ := preSchwarzian f ζ
  have hP : P ≠ 0 := div_ne_zero h2 h1
  rw [bmaPole_eq_add_two_div_preSchwarzian]
  change ζ + 2 / P = -ζ ↔ 1 + ζ * P = 0
  constructor
  · intro h
    have h1' : (ζ + 2 / P) * P = (-ζ) * P := congrArg (· * P) h
    rw [add_mul, div_mul_cancel₀ _ hP] at h1'
    linear_combination (1 / 2 : ℂ) * h1'
  · intro h
    have h1' : ζ * P + 2 = -ζ * P := by linear_combination 2 * h
    apply mul_right_cancel₀ hP
    rw [add_mul, div_mul_cancel₀ _ hP]
    exact h1'

/-- **Geometric disk proof (positive curvature)**: for `‖z‖ = r` and `deriv f z ≠ 0`, the best
Möbius approximation `bmaMap f z` has no pole in `Metric.closedBall (0 : ℂ) r` if and only if
`0 < (1 + z * preSchwarzian f z).re`. -/
theorem bmaMap_no_pole_closedBall_iff {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hz : ‖z‖ = r) (h1 : deriv f z ≠ 0) :
    (∀ w ∈ Metric.closedBall (0 : ℂ) r,
      1 - (1 / 2 : ℂ) * (w - z) * preSchwarzian f z ≠ 0) ↔
      0 < (1 + z * preSchwarzian f z).re := by
  by_cases h2 : iteratedDeriv 2 f z = 0
  · simp [preSchwarzian_apply, h2]
  · have hpole_zero : ∀ w : ℂ,
        1 - (1 / 2 : ℂ) * (w - z) * preSchwarzian f z = 0 ↔ w = bmaPole f z := by
      intro w
      have hP : preSchwarzian f z ≠ 0 := div_ne_zero h2 h1
      rw [bmaPole_eq_add_two_div_preSchwarzian]
      constructor
      · intro h0
        have hmul : (w - z) * preSchwarzian f z = 2 := by linear_combination -2 * h0
        have hsub : w - z = 2 / preSchwarzian f z := (eq_div_iff hP).mpr hmul
        linear_combination hsub
      · rintro rfl
        field_simp [hP]
        ring
    rw [← theorem_A_norm_gt_iff h1 h2, hz]
    constructor
    · intro hno
      by_contra hle
      push Not at hle
      have hmem : bmaPole f z ∈ Metric.closedBall (0 : ℂ) r :=
        mem_closedBall_zero_iff.mpr hle
      exact hno (bmaPole f z) hmem ((hpole_zero (bmaPole f z)).mpr rfl)
    · intro hgt w hw h0
      rw [hpole_zero] at h0
      subst h0
      linarith [mem_closedBall_zero_iff.mp hw]

/-- **Geometric disk proof (negative curvature)**: for `‖z‖ = r` and `deriv f z ≠ 0`, the pole
of `bmaMap f z` lies in `Metric.ball (0 : ℂ) r` if and only if
`(1 + z * preSchwarzian f z).re < 0`. -/
theorem bmaMap_pole_mem_ball_iff {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hz : ‖z‖ = r) (h1 : deriv f z ≠ 0) :
    (∃ w ∈ Metric.ball (0 : ℂ) r,
      1 - (1 / 2 : ℂ) * (w - z) * preSchwarzian f z = 0) ↔
      (1 + z * preSchwarzian f z).re < 0 := by
  by_cases h2 : iteratedDeriv 2 f z = 0
  · simp [preSchwarzian_apply, h2]
  · have hpole_zero : ∀ w : ℂ,
        1 - (1 / 2 : ℂ) * (w - z) * preSchwarzian f z = 0 ↔ w = bmaPole f z := by
      intro w
      have hP : preSchwarzian f z ≠ 0 := div_ne_zero h2 h1
      rw [bmaPole_eq_add_two_div_preSchwarzian]
      constructor
      · intro h0
        have hmul : (w - z) * preSchwarzian f z = 2 := by linear_combination -2 * h0
        have hsub : w - z = 2 / preSchwarzian f z := (eq_div_iff hP).mpr hmul
        linear_combination hsub
      · rintro rfl
        field_simp [hP]
        ring
    rw [← theorem_A_norm_lt_iff h1 h2, hz]
    constructor
    · rintro ⟨w, hw, h0⟩
      rw [hpole_zero] at h0
      subst h0
      exact mem_ball_zero_iff.mp hw
    · intro hlt
      exact ⟨bmaPole f z, mem_ball_zero_iff.mpr hlt, (hpole_zero (bmaPole f z)).mpr rfl⟩

end TheoremA

/-! ### Section 2: Transformation laws of `P_f` and connection with `A_f` -/

section Section2

private lemma deriv_const_mul_add_eq (f : ℂ → ℂ) (a b : ℂ) :
    deriv (fun z ↦ a * f z + b) = fun z ↦ a * deriv f z := by
  ext z
  rw [deriv_add_const, deriv_const_mul_field']

private lemma iteratedDeriv_two_const_mul_add_eq (f : ℂ → ℂ) (a b : ℂ) :
    iteratedDeriv 2 (fun z ↦ a * f z + b) = fun z ↦ a * iteratedDeriv 2 f z := by
  ext z
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_add_eq,
    deriv_const_mul_field', iteratedDeriv_succ, iteratedDeriv_one]

/-- Postcomposition with a nondegenerate affine map `T(w) = a * w + b` (`a ≠ 0`) preserves local
univalence on the unit disk. -/
theorem IsLocallyUnivalentOnDisc.affine_comp {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsLocallyUnivalentOnDisc (fun z ↦ a * f z + b) := by
  refine ⟨(hf.1.const_mul a).add (differentiableOn_const b), fun z hz ↦ ?_⟩
  rw [deriv_const_mul_add_eq]
  exact mul_ne_zero ha (hf.2 z hz)

/-- **Proposition 2.1 (i)**: `P_{T ∘ f} = P_f` for any nondegenerate affine map `T(w) = a * w + b`
(`a ≠ 0`). -/
theorem bmaPole_affine_comp (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (b ζ : ℂ) :
    bmaPole (fun z ↦ a * f z + b) ζ = bmaPole f ζ := by
  rw [bmaPole_apply, bmaPole_apply, deriv_const_mul_add_eq, iteratedDeriv_two_const_mul_add_eq]
  by_cases h2 : iteratedDeriv 2 f ζ = 0
  · simp [h2]
  · field_simp [ha, h2]

/-- Spherical version of **Proposition 2.1 (i)**: `bmaPoleSphere (a * f + b) = bmaPoleSphere f` for
`a ≠ 0`. -/
theorem bmaPoleSphere_affine_comp (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (b ζ : ℂ) :
    bmaPoleSphere (fun z ↦ a * f z + b) ζ = bmaPoleSphere f ζ := by
  by_cases h0 : iteratedDeriv 2 f ζ = 0
  · simp [iteratedDeriv_two_const_mul_add_eq, h0]
  · have h0' : iteratedDeriv 2 (fun z ↦ a * f z + b) ζ ≠ 0 := by
      rw [iteratedDeriv_two_const_mul_add_eq]
      exact mul_ne_zero ha h0
    simp only [bmaPoleSphere_of_iteratedDeriv_two_ne_zero h0,
      bmaPoleSphere_of_iteratedDeriv_two_ne_zero h0', bmaPole_affine_comp f ha b ζ]

private noncomputable def discMob (a : Complex.UnitDisc) (z : ℂ) : ℂ :=
  (z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z)

private lemma discMob_eq_unitDiscMoebius (a : Complex.UnitDisc) (z : ℂ) :
    discMob a z = (z - ((-a : Complex.UnitDisc) : ℂ)) /
      (1 - starRingEnd ℂ ((-a : Complex.UnitDisc) : ℂ) * z) := by
  simp [discMob, sub_neg_eq_add]

private lemma discMob_mapsTo_ball (a : Complex.UnitDisc) :
    MapsTo (discMob a) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [discMob_eq_unitDiscMoebius]
  exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula (-a) hz

private lemma discMob_differentiableOn (a : Complex.UnitDisc) :
    DifferentiableOn ℂ (discMob a) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have heq : discMob a = fun w ↦ (w - ((-a : Complex.UnitDisc) : ℂ)) /
      (1 - starRingEnd ℂ ((-a : Complex.UnitDisc) : ℂ) * w) := by
    ext w
    exact discMob_eq_unitDiscMoebius a w
  rw [heq]
  exact TauCeti.differentiableOn_unitDiscMoebiusFormula (-a) z hz

private lemma discMob_den_ne_zero (a : Complex.UnitDisc) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + starRingEnd ℂ (a : ℂ) * z ≠ 0 := by
  have h := TauCeti.one_sub_conj_mul_ne_zero_unitDisc
    (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)) (-a)
  simpa [sub_neg_eq_add] using h

private lemma deriv_discMob (a : Complex.UnitDisc) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (discMob a) z =
      ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ (a : ℂ) * z) ^ 2 := by
  have hden := discMob_den_ne_zero a hz
  have h := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-(a : ℂ)) z
    (by simpa [sub_neg_eq_add] using hden)
  have heq : (fun w : ℂ ↦ (w - -(a : ℂ)) / (1 - starRingEnd ℂ (-(a : ℂ)) * w)) = discMob a := by
    ext w
    simp [discMob, sub_neg_eq_add]
  rw [heq] at h
  rw [h.deriv]
  have hconj : 1 - starRingEnd ℂ (-(a : ℂ)) * -(a : ℂ) = ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [map_neg, neg_mul, mul_neg, neg_neg]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul']
  rw [hconj]
  simp [sub_neg_eq_add]

private lemma preSchwarzian_discMob (a : Complex.UnitDisc) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    preSchwarzian (discMob a) z =
      -2 * starRingEnd ℂ (a : ℂ) / (1 + starRingEnd ℂ (a : ℂ) * z) := by
  have hden := discMob_den_ne_zero a hz
  have h1a : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)])
  have hev : deriv (discMob a) =ᶠ[𝓝 z]
      fun w ↦ ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ (a : ℂ) * w) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_discMob a hw
  have hd2 : iteratedDeriv 2 (discMob a) z =
      ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) * (-2 * starRingEnd ℂ (a : ℂ)) /
        (1 + starRingEnd ℂ (a : ℂ) * z) ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 + starRingEnd ℂ (a : ℂ) * w)
        (starRingEnd ℂ (a : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ (a : ℂ))).const_add 1
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 + starRingEnd ℂ (a : ℂ) * w) ^ 2)
        (2 * (1 + starRingEnd ℂ (a : ℂ) * z) ^ 1 * starRingEnd ℂ (a : ℂ)) z :=
      hlin.pow 2
    have hq : HasDerivAt (fun w : ℂ ↦ ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) /
        (1 + starRingEnd ℂ (a : ℂ) * w) ^ 2)
        ((0 * (1 + starRingEnd ℂ (a : ℂ) * z) ^ 2 -
          ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            (2 * (1 + starRingEnd ℂ (a : ℂ) * z) ^ 1 * starRingEnd ℂ (a : ℂ))) /
          ((1 + starRingEnd ℂ (a : ℂ) * z) ^ 2) ^ 2) z :=
      (hasDerivAt_const z ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ)).div hpow (pow_ne_zero 2 hden)
    rw [hq.deriv]
    field_simp [hden]
    ring
  rw [preSchwarzian_apply, hd2, deriv_discMob a hz]
  field_simp [hden, h1a]

private lemma preSchwarzian_comp_discMob {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (a : Complex.UnitDisc) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    preSchwarzian (f ∘ discMob a) z =
      preSchwarzian f (discMob a z) * deriv (discMob a) z + preSchwarzian (discMob a) z := by
  rw [preSchwarzian_eq_logDeriv_deriv, preSchwarzian_eq_logDeriv_deriv,
    preSchwarzian_eq_logDeriv_deriv]
  exact TauCeti.logDeriv_deriv_comp (hf.analyticAt (discMob_mapsTo_ball a hz))
    ((discMob_differentiableOn a).analyticAt (isOpen_ball.mem_nhds hz))
    (hf.2 (discMob a z) (discMob_mapsTo_ball a hz))

/-- Precomposition with a disk automorphism `z ↦ (z + a) / (1 + conj a * z)` preserves local
univalence on the unit disk. -/
theorem IsLocallyUnivalentOnDisc.comp_discMoebius {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) (a : Complex.UnitDisc) :
    IsLocallyUnivalentOnDisc
      (fun z ↦ f ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z))) := by
  change IsLocallyUnivalentOnDisc (f ∘ discMob a)
  refine ⟨hf.1.comp (discMob_differentiableOn a) (discMob_mapsTo_ball a), fun z hz ↦ ?_⟩
  have hd_mob_at : HasDerivAt (discMob a) (deriv (discMob a) z) z :=
    ((discMob_differentiableOn a).analyticAt (isOpen_ball.mem_nhds hz)).differentiableAt.hasDerivAt
  have hd : HasDerivAt (f ∘ discMob a)
      (deriv f (discMob a z) * deriv (discMob a) z) z :=
    ((hf.analyticAt (discMob_mapsTo_ball a hz)).differentiableAt.hasDerivAt).comp z hd_mob_at
  rw [hd.deriv]
  have h1a : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ)])
  have hd_mob : deriv (discMob a) z ≠ 0 := by
    rw [deriv_discMob a hz]
    exact div_ne_zero h1a (pow_ne_zero 2 (discMob_den_ne_zero a hz))
  exact mul_ne_zero (hf.2 (discMob a z) (discMob_mapsTo_ball a hz)) hd_mob

/-- **Proposition 2.1 (ii)** (finite pole version): for `a ∈ Complex.UnitDisc`,
`σ_a(z) = (z + a) / (1 + conj a * z)`, and `z ∈ Metric.ball 0 1`, away from the poles where
`f''(σ_a(z)) = 0` or `(f ∘ σ_a)''(z) = 0`, we have `P_{f ∘ σ_a}(z) = σ_{-a}(P_f(σ_a(z)))`. -/
theorem bmaPole_comp_discMoebius {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (a : Complex.UnitDisc) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2f : iteratedDeriv 2 f ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z)) ≠ 0)
    (h2F : iteratedDeriv 2
      (fun w ↦ f ((w + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * w))) z ≠ 0) :
    bmaPole (fun w ↦ f ((w + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * w))) z =
      (bmaPole f ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z)) - (a : ℂ)) /
        (1 - starRingEnd ℂ (a : ℂ) *
          bmaPole f ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z))) := by
  let F : ℂ → ℂ := f ∘ discMob a
  have hF : IsLocallyUnivalentOnDisc F := hf.comp_discMoebius a
  have h1f : deriv f (discMob a z) ≠ 0 := hf.2 (discMob a z) (discMob_mapsTo_ball a hz)
  have h1F : deriv F z ≠ 0 := hF.2 z hz
  have hPf_ne : preSchwarzian f (discMob a z) ≠ 0 := div_ne_zero h2f h1f
  have hPF_ne : preSchwarzian F z ≠ 0 := div_ne_zero h2F h1F
  have hden_z : 1 + starRingEnd ℂ (a : ℂ) * z ≠ 0 := discMob_den_ne_zero a hz
  have h1a_eq : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  have hchain := preSchwarzian_comp_discMob hf a hz
  rw [deriv_discMob a hz, preSchwarzian_discMob a hz, h1a_eq] at hchain
  change bmaPole F z =
    (bmaPole f (discMob a z) - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * bmaPole f (discMob a z))
  rw [bmaPole_eq_add_two_div_preSchwarzian, bmaPole_eq_add_two_div_preSchwarzian]
  set Q : ℂ := preSchwarzian f (discMob a z)
  set D1 : ℂ := Q * (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) -
    2 * starRingEnd ℂ (a : ℂ) * (1 + starRingEnd ℂ (a : ℂ) * z)
  have hPF_eq : preSchwarzian F z = D1 / (1 + starRingEnd ℂ (a : ℂ) * z) ^ 2 := by
    dsimp [F, D1]
    rw [← preSchwarzian_apply, hchain]
    field_simp [hden_z]
    ring
  have hD1_ne : D1 ≠ 0 := by
    intro h0
    apply hPF_ne
    rw [hPF_eq, h0, zero_div]
  have hlhs : z + 2 / preSchwarzian F z =
      (z * D1 + 2 * (1 + starRingEnd ℂ (a : ℂ) * z) ^ 2) / D1 := by
    rw [hPF_eq]
    field_simp [hD1_ne]
  have hden_pole : 1 - starRingEnd ℂ (a : ℂ) *
      ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z) + 2 / Q) ≠ 0 := by
    intro h0
    apply hD1_ne
    have hmul : (1 - starRingEnd ℂ (a : ℂ) *
        ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z) + 2 / Q)) *
        ((1 + starRingEnd ℂ (a : ℂ) * z) * Q) = 0 := by
      rw [h0, zero_mul]
    have hmul' : (1 + starRingEnd ℂ (a : ℂ) * z) * Q -
        starRingEnd ℂ (a : ℂ) * ((z + (a : ℂ)) * Q + 2 * (1 + starRingEnd ℂ (a : ℂ) * z)) = 0 := by
      convert hmul using 1
      field_simp [hden_z, Q]
    dsimp [D1]
    linear_combination hmul'
  have h1_clear : ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z) + 2 / Q - (a : ℂ)) *
      ((1 + starRingEnd ℂ (a : ℂ) * z) * Q) =
      (z + (a : ℂ)) * Q + 2 * (1 + starRingEnd ℂ (a : ℂ) * z) -
        (a : ℂ) * ((1 + starRingEnd ℂ (a : ℂ) * z) * Q) := by
    have hden_z' : 1 + z * starRingEnd ℂ (a : ℂ) ≠ 0 := by rwa [mul_comm]
    field_simp [hden_z, hden_z', Q]
  have hnum_clear : (z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z) + 2 / Q - (a : ℂ) =
      ((z + (a : ℂ)) * Q + 2 * (1 + starRingEnd ℂ (a : ℂ) * z) -
        (a : ℂ) * ((1 + starRingEnd ℂ (a : ℂ) * z) * Q)) /
      ((1 + starRingEnd ℂ (a : ℂ) * z) * Q) :=
    eq_div_of_mul_eq (mul_ne_zero hden_z hPf_ne) h1_clear
  have hden_clear : 1 - starRingEnd ℂ (a : ℂ) *
      ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z) + 2 / Q) =
      ((1 + starRingEnd ℂ (a : ℂ) * z) * Q -
        starRingEnd ℂ (a : ℂ) * ((z + (a : ℂ)) * Q + 2 * (1 + starRingEnd ℂ (a : ℂ) * z))) /
      ((1 + starRingEnd ℂ (a : ℂ) * z) * Q) := by
    field_simp [hden_z, Q]
  have hrhs : ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z) + 2 / Q - (a : ℂ)) /
      (1 - starRingEnd ℂ (a : ℂ) *
        ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z) + 2 / Q)) =
      ((z + (a : ℂ)) * Q + 2 * (1 + starRingEnd ℂ (a : ℂ) * z) -
        (a : ℂ) * ((1 + starRingEnd ℂ (a : ℂ) * z) * Q)) /
      ((1 + starRingEnd ℂ (a : ℂ) * z) * Q -
        starRingEnd ℂ (a : ℂ) * ((z + (a : ℂ)) * Q + 2 * (1 + starRingEnd ℂ (a : ℂ) * z))) := by
    rw [hnum_clear, hden_clear, div_div_div_cancel_right₀ (mul_ne_zero hden_z hPf_ne)]
  rw [hlhs]
  dsimp [discMob]
  rw [hrhs]
  congr 1 <;> [dsimp [D1]; dsimp [D1]] <;> ring

/-- **Proposition 2.1 (ii)** (Riemann-sphere version): for `a ∈ Complex.UnitDisc`,
`σ_a(z) = (z + a) / (1 + conj a * z)`, and all `z ∈ Metric.ball 0 1`,
`bmaPoleSphere (f ∘ σ_a) z = discMoebiusSphere (-a) (bmaPoleSphere f (σ_a z))`. -/
theorem bmaPoleSphere_comp_discMoebius {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (a : Complex.UnitDisc) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bmaPoleSphere (fun w ↦ f ((w + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * w))) z =
      discMoebiusSphere (-a)
        (bmaPoleSphere f ((z + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * z))) := by
  let F : ℂ → ℂ := f ∘ discMob a
  change bmaPoleSphere F z = discMoebiusSphere (-a) (bmaPoleSphere f (discMob a z))
  have hF : IsLocallyUnivalentOnDisc F := hf.comp_discMoebius a
  have h1f : deriv f (discMob a z) ≠ 0 := hf.2 (discMob a z) (discMob_mapsTo_ball a hz)
  have h1F : deriv F z ≠ 0 := hF.2 z hz
  have hden_z : 1 + starRingEnd ℂ (a : ℂ) * z ≠ 0 := discMob_den_ne_zero a hz
  have h1a_eq : ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  have hchain := preSchwarzian_comp_discMob hf a hz
  rw [deriv_discMob a hz, preSchwarzian_discMob a hz, h1a_eq] at hchain
  set Q : ℂ := preSchwarzian f (discMob a z)
  set D1 : ℂ := Q * (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) -
    2 * starRingEnd ℂ (a : ℂ) * (1 + starRingEnd ℂ (a : ℂ) * z)
  have hPF_eq : preSchwarzian F z = D1 / (1 + starRingEnd ℂ (a : ℂ) * z) ^ 2 := by
    dsimp [F, D1]
    rw [← preSchwarzian_apply, hchain]
    field_simp [hden_z]
    ring
  have h2F_iff : iteratedDeriv 2 F z = 0 ↔ D1 = 0 := by
    have hpow : (1 + starRingEnd ℂ (a : ℂ) * z) ^ 2 ≠ 0 := pow_ne_zero 2 hden_z
    calc
      iteratedDeriv 2 F z = 0 ↔ iteratedDeriv 2 F z / deriv F z = 0 := by simp [h1F]
      _ ↔ D1 / (1 + starRingEnd ℂ (a : ℂ) * z) ^ 2 = 0 := by
        rw [← preSchwarzian_apply, hPF_eq]
      _ ↔ D1 = 0 := by simp [hpow]
  by_cases h2f : iteratedDeriv 2 f (discMob a z) = 0
  · have hQ : Q = 0 := by simp [Q, preSchwarzian_apply, h2f]
    rw [bmaPoleSphere_of_iteratedDeriv_two_eq_zero h2f, discMoebiusSphere_infty]
    by_cases ha0 : (a : ℂ) = 0
    · have hna0 : ((-a : Complex.UnitDisc) : ℂ) = 0 := by simp [ha0]
      have hD1 : D1 = 0 := by dsimp [D1]; rw [hQ, ha0]; simp
      rw [bmaPoleSphere_of_iteratedDeriv_two_eq_zero (h2F_iff.mpr hD1)]
      simp [hna0]
    · have hna0 : ((-a : Complex.UnitDisc) : ℂ) ≠ 0 := by simp [ha0]
      have hca : starRingEnd ℂ (a : ℂ) ≠ 0 := star_ne_zero.mpr ha0
      have hD1_eq : D1 = -2 * starRingEnd ℂ (a : ℂ) * (1 + starRingEnd ℂ (a : ℂ) * z) := by
        dsimp [D1]; rw [hQ]; ring
      have hD1_ne : D1 ≠ 0 := by
        rw [hD1_eq]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hca) hden_z
      have h2F : iteratedDeriv 2 F z ≠ 0 := fun h ↦ hD1_ne (h2F_iff.mp h)
      rw [bmaPoleSphere_of_iteratedDeriv_two_ne_zero h2F]
      simp only [hna0, ↓reduceIte]
      congr 1
      rw [bmaPole_eq_add_two_div_preSchwarzian, hPF_eq, hD1_eq]
      simp only [Complex.UnitDisc.coe_neg, map_neg]
      field_simp [hca, hden_z]
      ring
  · have hQ_ne : Q ≠ 0 := div_ne_zero h2f h1f
    rw [bmaPoleSphere_of_iteratedDeriv_two_ne_zero h2f, discMoebiusSphere_coe]
    have hrel : (1 + starRingEnd ℂ ((-a : Complex.UnitDisc) : ℂ) * bmaPole f (discMob a z)) *
        ((1 + starRingEnd ℂ (a : ℂ) * z) * Q) = D1 := by
      simp only [Complex.UnitDisc.coe_neg, map_neg, neg_mul, ← sub_eq_add_neg]
      rw [bmaPole_eq_add_two_div_preSchwarzian]
      change (1 - starRingEnd ℂ (a : ℂ) * (discMob a z + 2 / Q)) *
          ((1 + starRingEnd ℂ (a : ℂ) * z) * Q) = D1
      dsimp [discMob, D1]
      field_simp [hden_z, hQ_ne]
      ring
    have hmul_ne : (1 + starRingEnd ℂ (a : ℂ) * z) * Q ≠ 0 := mul_ne_zero hden_z hQ_ne
    have hden_p_iff :
        1 + starRingEnd ℂ ((-a : Complex.UnitDisc) : ℂ) * bmaPole f (discMob a z) = 0 ↔
          D1 = 0 := by
      rw [← hrel, mul_eq_zero, or_iff_left hmul_ne]
    by_cases h2F : iteratedDeriv 2 F z = 0
    · have hD1 : D1 = 0 := h2F_iff.mp h2F
      rw [bmaPoleSphere_of_iteratedDeriv_two_eq_zero h2F]
      simp only [hden_p_iff.mpr hD1, ↓reduceIte]
    · have hD1_ne : D1 ≠ 0 := fun h ↦ h2F (h2F_iff.mpr h)
      have hden_p_ne :
          1 + starRingEnd ℂ ((-a : Complex.UnitDisc) : ℂ) * bmaPole f (discMob a z) ≠ 0 :=
        fun h ↦ hD1_ne (hden_p_iff.mp h)
      rw [bmaPoleSphere_of_iteratedDeriv_two_ne_zero h2F]
      simp only [hden_p_ne, ↓reduceIte]
      congr 1
      have hfin := bmaPole_comp_discMoebius hf a hz h2f h2F
      change bmaPole F z = _ at hfin
      rw [hfin]
      simp only [Complex.UnitDisc.coe_neg, map_neg, neg_mul, sub_eq_add_neg, discMob]

private lemma deriv_dilation_eq (f : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r) :
    deriv (fun w : ℂ ↦ f ((r : ℂ) * w)) = fun w ↦ (r : ℂ) * deriv f ((r : ℂ) * w) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  ext w
  by_cases hf : DifferentiableAt ℂ f ((r : ℂ) * w)
  · have h := deriv_comp w hf (differentiableAt_id.const_mul (r : ℂ))
    simpa [Function.comp_def, mul_comm] using h
  · have hnot : ¬ DifferentiableAt ℂ (fun u : ℂ ↦ f ((r : ℂ) * u)) w := by
      intro hd
      have hpt : ((r : ℂ))⁻¹ * ((r : ℂ) * w) = w := by
        rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
      have hd' := hd
      rw [← hpt] at hd'
      have hinv : DifferentiableAt ℂ
          ((fun u : ℂ ↦ f ((r : ℂ) * u)) ∘ fun u : ℂ ↦ ((r : ℂ))⁻¹ * u) ((r : ℂ) * w) :=
        hd'.comp ((r : ℂ) * w) (differentiableAt_id.const_mul (((r : ℂ))⁻¹))
      have heq : ((fun u : ℂ ↦ f ((r : ℂ) * u)) ∘ fun u : ℂ ↦ ((r : ℂ))⁻¹ * u) = f := by
        ext u
        dsimp [Function.comp_def]
        rw [← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
      rw [heq] at hinv
      exact hf hinv
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, mul_zero]

private lemma iteratedDeriv_two_dilation_eq (f : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r) (z : ℂ) :
    iteratedDeriv 2 (fun w : ℂ ↦ f ((r : ℂ) * w)) z =
      (r : ℂ) ^ 2 * iteratedDeriv 2 f ((r : ℂ) * z) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_dilation_eq f hr0, deriv_const_mul_field']
  have hd_inner : deriv (fun w : ℂ ↦ deriv f ((r : ℂ) * w)) z =
      (r : ℂ) * iteratedDeriv 2 f ((r : ℂ) * z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    by_cases hf : DifferentiableAt ℂ (deriv f) ((r : ℂ) * z)
    · have h := deriv_comp z hf (differentiableAt_id.const_mul (r : ℂ))
      simpa [Function.comp_def, mul_comm] using h
    · have hnot : ¬ DifferentiableAt ℂ (fun u : ℂ ↦ deriv f ((r : ℂ) * u)) z := by
        intro hd
        have hpt : ((r : ℂ))⁻¹ * ((r : ℂ) * z) = z := by
          rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
        have hd' := hd
        rw [← hpt] at hd'
        have hinv : DifferentiableAt ℂ
            ((fun u : ℂ ↦ deriv f ((r : ℂ) * u)) ∘ fun u : ℂ ↦ ((r : ℂ))⁻¹ * u) ((r : ℂ) * z) :=
          hd'.comp ((r : ℂ) * z) (differentiableAt_id.const_mul (((r : ℂ))⁻¹))
        have heq : ((fun u : ℂ ↦ deriv f ((r : ℂ) * u)) ∘ fun u : ℂ ↦ ((r : ℂ))⁻¹ * u) =
            deriv f := by
          ext u
          dsimp [Function.comp_def]
          rw [← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
        rw [heq] at hinv
        exact hf hinv
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, mul_zero]
  dsimp only
  rw [hd_inner]
  ring

/-- Radial dilation `f_r(z) = f(r * z)` (`r ∈ (0, 1)`) preserves local univalence on the open
unit disk. -/
theorem IsLocallyUnivalentOnDisc.dilation {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsLocallyUnivalentOnDisc (fun z ↦ f ((r : ℂ) * z)) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hmap : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [mem_ball_zero_iff.mp hz]
  refine ⟨hf.1.comp (differentiableOn_id.const_mul _) hmap, fun z hz ↦ ?_⟩
  rw [deriv_dilation_eq f hr0]
  exact mul_ne_zero hrc (hf.2 _ (hmap hz))

/-- **Proposition 2.1 (iii)**: for `r ∈ (0, 1)` and `z ∈ Metric.ball 0 1`, the radial dilation
`f_r(w) = f(r * w)` satisfies `P_{f_r}(z) = r⁻¹ * P_f(r * z)`. -/
theorem bmaPole_dilation (f : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r) (z : ℂ) :
    bmaPole (fun w ↦ f ((r : ℂ) * w)) z = ((r : ℂ))⁻¹ * bmaPole f ((r : ℂ) * z) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [bmaPole_apply, bmaPole_apply, deriv_dilation_eq f hr0, iteratedDeriv_two_dilation_eq f hr0 z]
  by_cases h2 : iteratedDeriv 2 f ((r : ℂ) * z) = 0
  · simp only [h2, mul_zero, div_zero, add_zero]
    field_simp [hrc]
  · field_simp [hrc, h2]

/-- Spherical version of **Proposition 2.1 (iii)**: for `r ∈ (0, 1)`,
`bmaPoleSphere (fun w ↦ f (r * w)) z = OnePoint.infty` iff
`bmaPoleSphere f (r * z) = OnePoint.infty`. -/
theorem bmaPoleSphere_dilation_eq_top_iff (f : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r) (z : ℂ) :
    bmaPoleSphere (fun w ↦ f ((r : ℂ) * w)) z = OnePoint.infty ↔
      bmaPoleSphere f ((r : ℂ) * z) = OnePoint.infty := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  by_cases h0 : iteratedDeriv 2 f ((r : ℂ) * z) = 0
  · simp [iteratedDeriv_two_dilation_eq f hr0 z, h0]
  · have h0' : (r : ℂ) ^ 2 * iteratedDeriv 2 f ((r : ℂ) * z) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hrc) h0
    simp [iteratedDeriv_two_dilation_eq f hr0 z, h0, h0']

/-- **Remark 2.2**: if `r ∈ (0, 1)` and `z ∈ Metric.ball 0 1` satisfies negative curvature
`(1 + (r * z) * preSchwarzian f (r * z)).re < 0` with `deriv f (r * z) ≠ 0` and
`iteratedDeriv 2 f (r * z) ≠ 0`, then `‖bmaPole (fun w ↦ f (r * w)) z‖ < 1`. -/
theorem norm_bmaPole_dilation_lt_one_of_curv_nonpos {f : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h1f : deriv f ((r : ℂ) * z) ≠ 0) (h2f : iteratedDeriv 2 f ((r : ℂ) * z) ≠ 0)
    (hcurv : (1 + ((r : ℂ) * z) * preSchwarzian f ((r : ℂ) * z)).re < 0) :
    ‖bmaPole (fun w ↦ f ((r : ℂ) * w)) z‖ < 1 := by
  rw [bmaPole_dilation f hr0 z, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hr0.le]
  have hlt : ‖bmaPole f ((r : ℂ) * z)‖ < ‖(r : ℂ) * z‖ :=
    (theorem_A_norm_lt_iff h1f h2f).mpr hcurv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hlt
  rw [inv_mul_lt_iff₀ hr0]
  nlinarith [mem_ball_zero_iff.mp hz]

/-- **Lemma 2.3**: for locally univalent `f` on `Metric.ball 0 1` and `z ∈ Metric.ball 0 1` with
`pommerenkeOp f z ≠ 0` and `iteratedDeriv 2 f z ≠ 0`, `P_f(z) = (w + z) / (1 + conj z * w)` where
`w = (pommerenkeOp f z)⁻¹`. -/
theorem bmaPole_eq_moebius_inv_pommerenkeOp {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hA : pommerenkeOp f z ≠ 0) (h2 : iteratedDeriv 2 f z ≠ 0) :
    bmaPole f z = ((pommerenkeOp f z)⁻¹ + z) / (1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹) := by
  have h1 : deriv f z ≠ 0 := hf.2 z hz
  set P : ℂ := preSchwarzian f z
  have hP : P ≠ 0 := div_ne_zero h2 h1
  have h1z_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * starRingEnd ℂ z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  have h1z_half : (((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) = (1 - z * starRingEnd ℂ z) / 2 := by
    rw [ofReal_div, ofReal_ofNat, h1z_eq]
  have h1z : 1 - z * starRingEnd ℂ z ≠ 0 := by
    rw [← h1z_eq]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])
  set N : ℂ := (1 - z * starRingEnd ℂ z) * P - 2 * starRingEnd ℂ z
  have hA_eq : pommerenkeOp f z = N / 2 := by
    rw [pommerenkeOp_apply, h1z_half]
    change ((1 - z * starRingEnd ℂ z) / 2) * P - starRingEnd ℂ z = N / 2
    dsimp [N]
    ring
  have hN_ne : N ≠ 0 := by
    intro h0
    apply hA
    rw [hA_eq, h0, zero_div]
  have hden : 1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹ ≠ 0 := by
    intro h0
    apply hP
    have hmul : (1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹) * pommerenkeOp f z = 0 := by
      rw [h0, zero_mul]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hA, mul_one, hA_eq] at hmul
    have hmul' : (1 - z * starRingEnd ℂ z) * P = 0 := by
      dsimp [N] at hmul
      linear_combination 2 * hmul
    exact (mul_eq_zero.mp hmul').resolve_left h1z
  rw [hA_eq] at hden
  rw [bmaPole_eq_add_two_div_preSchwarzian]
  change z + 2 / P =
    ((pommerenkeOp f z)⁻¹ + z) / (1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹)
  rw [hA_eq]
  have hd1 : N + 2 * starRingEnd ℂ z ≠ 0 := by
    intro h0
    apply hP
    have hmul : (1 - z * starRingEnd ℂ z) * P = 0 := by
      dsimp [N] at h0
      linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left h1z
  have hrhs : ((N / 2)⁻¹ + z) / (1 + starRingEnd ℂ z * (N / 2)⁻¹) =
      (2 + z * N) / (N + 2 * starRingEnd ℂ z) := by
    rw [div_eq_div_iff hden hd1]
    field_simp [hN_ne]
  have hlhs : z + 2 / P = (z * P + 2) / P := by
    field_simp [hP]
  rw [hlhs, hrhs, div_eq_div_iff hP hd1]
  dsimp [N]
  ring

private lemma norm_bmaPole_gt_one_of_pommerenkeOp_eq_zero {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) (hA : pommerenkeOp f z = 0) :
    1 < ‖bmaPole f z‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : deriv f z ≠ 0 := hf.2 z hz
  have hP : preSchwarzian f z ≠ 0 := div_ne_zero h2 h1
  have hz_ne : z ≠ 0 := by
    rintro rfl
    rw [pommerenkeOp_apply] at hA
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      ofReal_div, ofReal_one, ofReal_ofNat, map_zero] at hA
    exact hP (by linear_combination 2 * hA)
  have h1z_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * starRingEnd ℂ z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  have h1z_half : (((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) = (1 - z * starRingEnd ℂ z) / 2 := by
    rw [ofReal_div, ofReal_ofNat, h1z_eq]
  have h1zc : 1 - z * starRingEnd ℂ z ≠ 0 := by
    rw [← h1z_eq]
    exact Complex.ofReal_ne_zero.mpr h1z_pos.ne'
  have hP_val : preSchwarzian f z = 2 * starRingEnd ℂ z / (1 - z * starRingEnd ℂ z) := by
    rw [pommerenkeOp_apply, h1z_half] at hA
    rw [eq_div_iff h1zc]
    linear_combination 2 * hA
  rw [bmaPole_eq_add_two_div_preSchwarzian, hP_val]
  have hpole_eq : z + 2 / (2 * starRingEnd ℂ z / (1 - z * starRingEnd ℂ z)) =
      (starRingEnd ℂ z)⁻¹ := by
    have hcz : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz_ne
    field_simp [hcz, h1zc]
    ring
  rw [hpole_eq, norm_inv, Complex.norm_conj]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz_ne)).mpr hz_lt

private lemma pommerenkeOp_den_ne_zero {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hA : pommerenkeOp f z ≠ 0)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹ ≠ 0 := by
  intro h0
  apply h2
  have h1 : deriv f z ≠ 0 := hf.2 z hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have h1z_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * starRingEnd ℂ z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  have h1z_half : (((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) = (1 - z * starRingEnd ℂ z) / 2 := by
    rw [ofReal_div, ofReal_ofNat, h1z_eq]
  have h1zc : 1 - z * starRingEnd ℂ z ≠ 0 := by
    rw [← h1z_eq]
    exact Complex.ofReal_ne_zero.mpr h1z_pos.ne'
  have hmul : (1 + starRingEnd ℂ z * (pommerenkeOp f z)⁻¹) * pommerenkeOp f z = 0 := by
    rw [h0, zero_mul]
  rw [add_mul, mul_assoc, inv_mul_cancel₀ hA, mul_one, pommerenkeOp_apply, h1z_half] at hmul
  have hsub : (1 - z * starRingEnd ℂ z) * preSchwarzian f z = 0 := by
    linear_combination 2 * hmul
  have hp : preSchwarzian f z = 0 := (mul_eq_zero.mp hsub).resolve_left h1zc
  exact (div_eq_zero_iff.mp hp).resolve_right h1

/-- **Remark 2.4 (interior pole dichotomy)**: for locally univalent `f` on `Metric.ball 0 1` and
`z ∈ Metric.ball 0 1` with `iteratedDeriv 2 f z ≠ 0`, `1 < ‖pommerenkeOp f z‖` if and only if
`‖bmaPole f z‖ < 1`. -/
theorem norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    1 < ‖pommerenkeOp f z‖ ↔ ‖bmaPole f z‖ < 1 := by
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  by_cases hA : pommerenkeOp f z = 0
  · simp only [hA, norm_zero, not_lt_of_ge zero_le_one, false_iff, not_lt]
    exact (norm_bmaPole_gt_one_of_pommerenkeOp_eq_zero hf hz h2 hA).le
  · have hA_pos : 0 < ‖pommerenkeOp f z‖ := norm_pos_iff.mpr hA
    rw [bmaPole_eq_moebius_inv_pommerenkeOp hf hz hA h2]
    set w : ℂ := (pommerenkeOp f z)⁻¹
    have hw_norm : ‖w‖ = ‖pommerenkeOp f z‖⁻¹ := norm_inv _
    have hden_ne : 1 + starRingEnd ℂ z * w ≠ 0 := pommerenkeOp_den_ne_zero hf hz hA h2
    have hid : ‖1 + starRingEnd ℂ z * w‖ ^ 2 - ‖w + z‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, mul_re,
        mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
    have hsq_iff : ‖w + z‖ < ‖1 + starRingEnd ℂ z * w‖ ↔
        0 < ‖1 + starRingEnd ℂ z * w‖ ^ 2 - ‖w + z‖ ^ 2 := by
      rw [sub_pos]
      exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num),
        fun h ↦ lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h⟩
    rw [hsq_iff, hid, mul_pos_iff_of_pos_left h1z_pos, sub_pos, hw_norm]
    have hlt_iff : ‖pommerenkeOp f z‖⁻¹ ^ 2 < 1 ↔ ‖pommerenkeOp f z‖⁻¹ < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (inv_pos.mpr hA_pos)]
    rw [hlt_iff]
    exact ⟨fun h ↦ inv_lt_one_of_one_lt₀ h,
      fun h ↦ by
        have h1 : (‖pommerenkeOp f z‖⁻¹)⁻¹ > 1⁻¹ := inv_strictAnti₀ (inv_pos.mpr hA_pos) h
        simpa using h1⟩

/-- **Remark 2.4 (exterior pole dichotomy)**: for locally univalent `f` on `Metric.ball 0 1` and
`z ∈ Metric.ball 0 1` with `iteratedDeriv 2 f z ≠ 0`, `‖pommerenkeOp f z‖ < 1` if and only if
`1 < ‖bmaPole f z‖`. -/
theorem norm_pommerenkeOp_lt_one_iff_norm_bmaPole_gt_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    ‖pommerenkeOp f z‖ < 1 ↔ 1 < ‖bmaPole f z‖ := by
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  by_cases hA : pommerenkeOp f z = 0
  · simp only [hA, norm_zero, zero_lt_one, true_iff]
    exact norm_bmaPole_gt_one_of_pommerenkeOp_eq_zero hf hz h2 hA
  · have hA_pos : 0 < ‖pommerenkeOp f z‖ := norm_pos_iff.mpr hA
    rw [bmaPole_eq_moebius_inv_pommerenkeOp hf hz hA h2]
    set w : ℂ := (pommerenkeOp f z)⁻¹
    have hw_norm : ‖w‖ = ‖pommerenkeOp f z‖⁻¹ := norm_inv _
    have hden_ne : 1 + starRingEnd ℂ z * w ≠ 0 := pommerenkeOp_den_ne_zero hf hz hA h2
    have hid : ‖w + z‖ ^ 2 - ‖1 + starRingEnd ℂ z * w‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * (‖w‖ ^ 2 - 1) := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, mul_re,
        mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [norm_div, one_lt_div (norm_pos_iff.mpr hden_ne)]
    have hsq_iff : ‖1 + starRingEnd ℂ z * w‖ < ‖w + z‖ ↔
        0 < ‖w + z‖ ^ 2 - ‖1 + starRingEnd ℂ z * w‖ ^ 2 := by
      rw [sub_pos]
      exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num),
        fun h ↦ lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h⟩
    rw [hsq_iff, hid, mul_pos_iff_of_pos_left h1z_pos, sub_pos, hw_norm]
    have hgt_iff : 1 < ‖pommerenkeOp f z‖⁻¹ ^ 2 ↔ 1 < ‖pommerenkeOp f z‖⁻¹ := by
      constructor
      · intro h
        by_contra hle
        push Not at hle
        have : ‖pommerenkeOp f z‖⁻¹ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hA_pos.le) hle 2
        linarith
      · intro h
        have : 1 ^ 2 < ‖pommerenkeOp f z‖⁻¹ ^ 2 := pow_lt_pow_left₀ h zero_le_one (by norm_num)
        linarith
    rw [hgt_iff, one_lt_inv₀ hA_pos]

/-- **Remark 2.4 (unit-circle pole dichotomy)**: for locally univalent `f` on `Metric.ball 0 1`
and `z ∈ Metric.ball 0 1` with `iteratedDeriv 2 f z ≠ 0`, `‖pommerenkeOp f z‖ ≤ 1` if and only
if `1 ≤ ‖bmaPole f z‖`. -/
theorem norm_pommerenkeOp_le_one_iff_one_le_norm_bmaPole {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h2 : iteratedDeriv 2 f z ≠ 0) :
    ‖pommerenkeOp f z‖ ≤ 1 ↔ 1 ≤ ‖bmaPole f z‖ := by
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    linarith [(norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one hf hz h2).mpr hlt]
  · intro hge
    by_contra hgt
    push Not at hgt
    linarith [(norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one hf hz h2).mp hgt]

/-- **Remark 2.4 (convexity characterization)**: a locally univalent holomorphic function `f` on
`Metric.ball 0 1` is convex on `Metric.ball 0 1` if and only if `‖pommerenkeOp f z‖ ≤ 1` for all
`z ∈ Metric.ball 0 1` (equivalently, all BMA poles lie outside `Metric.ball 0 1` and
`upperLinearOrder f = 1`). -/
theorem isConvexOnDisc_iff_norm_pommerenkeOp_le_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) :
    IsConvexOnDisc f ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖pommerenkeOp f z‖ ≤ 1 := by
  rw [isConvexOnDisc_iff, and_iff_right hf]
  constructor
  · intro hconv
    let g : ℂ → ℂ := fun w ↦ w * preSchwarzian f w / (2 + w * preSchwarzian f w)
    have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 2 + w * preSchwarzian f w ≠ 0 := by
      intro w hw h0
      have hpos := hconv w hw
      have hsub : 1 + w * preSchwarzian f w = -1 := by linear_combination h0
      rw [hsub] at hpos
      norm_num at hpos
    have hg_maps : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff]
      change ‖w * preSchwarzian f w / (2 + w * preSchwarzian f w)‖ < 1
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne w hw))]
      have hpos := hconv w hw
      have hid : ‖2 + w * preSchwarzian f w‖ ^ 2 - ‖w * preSchwarzian f w‖ ^ 2 =
          4 * (1 + w * preSchwarzian f w).re := by
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, re_ofNat, im_ofNat]
        ring
      have hsq : ‖w * preSchwarzian f w‖ ^ 2 < ‖2 + w * preSchwarzian f w‖ ^ 2 := by
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
      intro w hw
      have han : AnalyticAt ℂ f w := hf.analyticAt hw
      have hd1 : DifferentiableAt ℂ (deriv f) w := han.deriv.differentiableAt
      have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) w := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact han.deriv.deriv.differentiableAt
      have hp : DifferentiableAt ℂ (preSchwarzian f) w := hd2.div hd1 (hf.2 w hw)
      have hnum : DifferentiableAt ℂ (fun u ↦ u * preSchwarzian f u) w := differentiableAt_id.mul hp
      exact (hnum.div (hnum.const_add 2) (hden_ne w hw)).differentiableWithinAt
    have hg0 : g 0 = 0 := by simp [g]
    have hg_closed : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
      fun x hx ↦ ball_subset_closedBall (hg_maps hx)
    have hg_closed_g0 : MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (g 0) 1) := by
      rw [hg0]
      exact hg_closed
    intro z hz
    by_cases h2 : iteratedDeriv 2 f z = 0
    · rw [pommerenkeOp_apply, preSchwarzian_apply, h2, zero_div, mul_zero, zero_sub,
        norm_neg, Complex.norm_conj]
      exact (mem_ball_zero_iff.mp hz).le
    · rw [norm_pommerenkeOp_le_one_iff_one_le_norm_bmaPole hf hz h2,
        bmaPole_eq_add_two_div_preSchwarzian]
      have hP : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hf.2 z hz)
      have hratio : ‖preSchwarzian f z / (2 + z * preSchwarzian f z)‖ ≤ 1 := by
        by_cases hz0 : z = 0
        · subst hz0
          have hd0 := Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff hg_closed_g0 zero_lt_one
          have hderiv0 : HasDerivAt g (preSchwarzian f 0 / 2) 0 := by
            have han : AnalyticAt ℂ f 0 := hf.analyticAt hz
            have hd1 : DifferentiableAt ℂ (deriv f) 0 := han.deriv.differentiableAt
            have hd2 : DifferentiableAt ℂ (iteratedDeriv 2 f) 0 := by
              rw [iteratedDeriv_succ, iteratedDeriv_one]
              exact han.deriv.deriv.differentiableAt
            have hp : DifferentiableAt ℂ (preSchwarzian f) 0 := hd2.div hd1 (hf.2 0 hz)
            have hnum : HasDerivAt (fun u ↦ u * preSchwarzian f u) (preSchwarzian f 0) 0 := by
              convert (hasDerivAt_id (0 : ℂ)).mul hp.hasDerivAt using 1
              · rfl
              · simp
            have hden : HasDerivAt (fun u ↦ 2 + u * preSchwarzian f u) (preSchwarzian f 0) 0 := by
              simpa using hnum.const_add (2 : ℂ)
            convert hnum.div hden (hden_ne 0 hz) using 1
            field_simp
            ring
          rw [hderiv0.deriv] at hd0
          simpa using hd0
        · have hneg : -z ∈ Metric.ball (0 : ℂ) 1 := by
            simpa using hz
          have hle_z : ‖g z‖ ≤ ‖z‖ := by
            simpa using Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_closed hg0 hneg
          change ‖z * preSchwarzian f z / (2 + z * preSchwarzian f z)‖ ≤ ‖z‖ at hle_z
          rw [mul_div_assoc, norm_mul] at hle_z
          exact le_of_mul_le_mul_left (hle_z.trans_eq (mul_one _).symm) (norm_pos_iff.mpr hz0)
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne z hz))] at hratio
      have hpole_eq : z + 2 / preSchwarzian f z =
          (2 + z * preSchwarzian f z) / preSchwarzian f z := by
        field_simp [hP]
        ring
      rw [hpole_eq, norm_div, one_le_div (norm_pos_iff.mpr hP)]
      exact hratio
  · intro hle z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    set P : ℂ := preSchwarzian f z
    have hsq : ‖pommerenkeOp f z‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hle z hz) 2
      simpa using this
    rw [pommerenkeOp_apply] at hsq
    have hexp : ‖(((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) * P - starRingEnd ℂ z‖ ^ 2 =
        ((1 - ‖z‖ ^ 2) / 2) ^ 2 * ‖P‖ ^ 2 - (1 - ‖z‖ ^ 2) * (z * P).re + ‖z‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq,
        Complex.norm_conj, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      have hre : ((((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) * P * starRingEnd ℂ (starRingEnd ℂ z)).re =
          ((1 - ‖z‖ ^ 2) / 2) * (z * P).re := by
        rw [starRingEnd_self_apply, mul_comm ((((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ) * P) z,
          ← mul_assoc, mul_comm z (((1 - ‖z‖ ^ 2) / 2 : ℝ) : ℂ), mul_assoc]
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rw [hre]
      ring
    rw [hexp] at hsq
    by_cases hP : P = 0
    · simp [hP]
    · have hP_pos : 0 < ‖P‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hP)
      have hbound : 0 < (1 - ‖z‖ ^ 2) * (1 + (z * P).re) := by
        nlinarith [sq_pos_of_pos h1z_pos]
      have hre_pos : 0 < 1 + (z * P).re := (mul_pos_iff_of_pos_left h1z_pos).mp hbound
      simpa using hre_pos

/-- **Remark 2.4 (concavity characterization)**: a locally univalent holomorphic function `f` on
`Metric.ball 0 1` is concave on `Metric.ball 0 1` if and only if `1 < ‖pommerenkeOp f z‖` for all
`z ∈ Metric.ball 0 1`. -/
theorem isConcaveOnDisc_iff_norm_pommerenkeOp_gt_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) :
    IsConcaveOnDisc f ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 < ‖pommerenkeOp f z‖ := by
  rw [isConcaveOnDisc_iff, and_iff_right hf]
  refine forall₂_congr fun z hz ↦ ?_
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  constructor
  · rintro ⟨h2, hpole⟩
    exact (norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one hf hz h2).mpr hpole
  · intro hgt
    have h2 : iteratedDeriv 2 f z ≠ 0 := by
      intro h0
      rw [pommerenkeOp_apply, preSchwarzian_apply, h0, zero_div, mul_zero, zero_sub,
        norm_neg, Complex.norm_conj] at hgt
      linarith
    exact ⟨h2, (norm_pommerenkeOp_gt_one_iff_norm_bmaPole_lt_one hf hz h2).mp hgt⟩

end Section2

end Papers.arxiv_2510_20065
