module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.PeriodIntegrals
public import PaperLib.Dynamics.Flow.IsochronousAveraging.Bifurcation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Dynamics.Flow.IsochronousAveraging.Volterra
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Weighted Polar Coordinates and Local Picard Flow for System `(1.6)`

This module establishes the weighted polar coordinate transformation and local smooth Picard flow
for the perturbed cubic reversible isochronous system `(1.6)_ε` in Jihua Yang and Qipeng Zhang
(`arXiv:2503.09004`):

1. **Weighted polar ODE & planar equivalence**: defines `polarOmega0`, `polarThetaSpeed`,
   `polarHSpeed`, `polarHSpeedNorm`, `polarThetaSpeedXY`, and `polarOdeDomain`, proves `C^∞` /
   `C^ω` regularity on `polarOdeDomain`, exact planar-polar equivalence
   (`hasDerivAt_sys16_polarPoint_iff`, `hasDerivAt_sys16_iff_polar`), and the angle-lift lemma
   (`polarPoint_eq_of_hasDerivAt_sys16`).
2. **Local `C^∞` Picard box**: solves the scaled nonautonomous Picard equation on `C(Icc 0 1, ℝ)`
   via `ContinuousMap.contDiffAt_mkD_comp` and
   `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction` (`exists_local_picard_box`).

## Main declarations

* `polarOmega0`, `polarThetaSpeed`, `polarHSpeed`, `polarHSpeedNorm`, `polarThetaSpeedXY`,
  `polarOdeDomain`
* `contDiff_fPoly`, `contDiffOn_polarPoint`, `contDiffOn_polarThetaSpeed`,
  `isOpen_polarOdeDomain`, `contDiffOn_polarHSpeedNorm`, `contDiffOn_polarHSpeed`
* `deriv_polarPoint_fst`, `deriv_polarPoint_snd`, `hasDerivAt_sys16_polarPoint_iff`,
  `hasDerivAt_sys16_iff_polar`, `polarPoint_eq_of_hasDerivAt_sys16`
* `exists_local_picard_box`

## Source correspondence

* `main.tex`: Section 1 (`(1.5)`–`(1.7)`).

## Formalization Notes

None for the definitions and local polar flow results in this module.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09004

/-! ### 1. Angular and Energy Dynamics in Weighted Polar Coordinates -/

section PolarDynamics

/-- Unperturbed angular speed `ω₀(x) = ((x + 1) / 2)² + ((x + 1) / 2 - 1)² = (x² + 1) / 2`
in weighted polar coordinates around the center `(-1, 0)`. -/
def polarOmega0 (x : ℝ) : ℝ :=
  ((x + 1) / 2) ^ 2 + ((x + 1) / 2 - 1) ^ 2

lemma polarOmega0_def (x : ℝ) :
    polarOmega0 x = ((x + 1) / 2) ^ 2 + ((x + 1) / 2 - 1) ^ 2 := by
  rw [polarOmega0]

lemma polarOmega0_eq (x : ℝ) : polarOmega0 x = (x ^ 2 + 1) / 2 := by
  rw [polarOmega0_def]; ring

lemma half_le_polarOmega0 (x : ℝ) : (1 / 2 : ℝ) ≤ polarOmega0 x := by
  rw [polarOmega0_eq]; nlinarith [sq_nonneg x]

lemma polarOmega0_pos (x : ℝ) : 0 < polarOmega0 x :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_polarOmega0 x)

/-- Polar angular velocity `dθ/dt` along the perturbed planar vector field. -/
def polarThetaSpeed (f : ℝ → ℝ) (θ H ε : ℝ) : ℝ :=
  polarOmega0 (polarPoint θ H).1 +
    ε * f (polarPoint θ H).1 * Real.sin θ * Real.cos θ

lemma polarThetaSpeed_def (f : ℝ → ℝ) (θ H ε : ℝ) :
    polarThetaSpeed f θ H ε =
      polarOmega0 (polarPoint θ H).1 +
        ε * f (polarPoint θ H).1 * Real.sin θ * Real.cos θ := by
  rw [polarThetaSpeed]

@[simp]
lemma polarThetaSpeed_zero (f : ℝ → ℝ) (θ H : ℝ) :
    polarThetaSpeed f θ H 0 = polarOmega0 (polarPoint θ H).1 := by
  simp [polarThetaSpeed_def]

/-- Reduced energy ODE right-hand side `dH/dθ` in weighted polar coordinates. -/
def polarHSpeed (f : ℝ → ℝ) (θ H ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ε * ((polarPoint θ H).1 - 1) ^ 2 * (polarPoint θ H).1 ^ (-2 : ℤ) *
      f (polarPoint θ H).1 * (polarPoint θ H).2 ^ 2 /
    polarThetaSpeed f θ H ε

lemma polarHSpeed_def (f : ℝ → ℝ) (θ H ε : ℝ) :
    polarHSpeed f θ H ε =
      (1 / 2 : ℝ) * ε * ((polarPoint θ H).1 - 1) ^ 2 * (polarPoint θ H).1 ^ (-2 : ℤ) *
          f (polarPoint θ H).1 * (polarPoint θ H).2 ^ 2 /
        polarThetaSpeed f θ H ε := by
  rw [polarHSpeed]

@[simp]
lemma polarHSpeed_zero (f : ℝ → ℝ) (θ H : ℝ) : polarHSpeed f θ H 0 = 0 := by
  simp [polarHSpeed_def]

/-- Normalized `O(1)` factor `(dH/dθ) / ε` of the reduced energy ODE right-hand side. -/
def polarHSpeedNorm (f : ℝ → ℝ) (θ H ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((polarPoint θ H).1 - 1) ^ 2 * (polarPoint θ H).1 ^ (-2 : ℤ) *
      f (polarPoint θ H).1 * (polarPoint θ H).2 ^ 2 /
    polarThetaSpeed f θ H ε

lemma polarHSpeedNorm_def (f : ℝ → ℝ) (θ H ε : ℝ) :
    polarHSpeedNorm f θ H ε =
      (1 / 2 : ℝ) * ((polarPoint θ H).1 - 1) ^ 2 * (polarPoint θ H).1 ^ (-2 : ℤ) *
          f (polarPoint θ H).1 * (polarPoint θ H).2 ^ 2 /
        polarThetaSpeed f θ H ε := by
  rw [polarHSpeedNorm]

lemma polarHSpeed_eq_mul (f : ℝ → ℝ) (θ H ε : ℝ) :
    polarHSpeed f θ H ε = ε * polarHSpeedNorm f θ H ε := by
  rw [polarHSpeed_def, polarHSpeedNorm_def]; ring

/-- Planar expression for the polar angular velocity `dθ/dt` away from the center `(-1, 0)`. -/
def polarThetaSpeedXY (f : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  polarOmega0 p.1 +
    ε * f p.1 * ((p.1 + 1) / 2) * p.2 / (((p.1 + 1) / 2) ^ 2 + p.2 ^ 2)

lemma polarThetaSpeedXY_def (f : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    polarThetaSpeedXY f ε p =
      polarOmega0 p.1 +
        ε * f p.1 * ((p.1 + 1) / 2) * p.2 / (((p.1 + 1) / 2) ^ 2 + p.2 ^ 2) := by
  rw [polarThetaSpeedXY]

lemma polarThetaSpeedXY_polarPoint (f : ℝ → ℝ) (ε θ : ℝ) {H : ℝ} (hH : 0 < H) :
    polarThetaSpeedXY f ε (polarPoint θ H) = polarThetaSpeed f θ H ε := by
  rw [polarThetaSpeedXY_def, polarThetaSpeed_def, polarPoint_def]
  set r := polarRadius θ H
  have hr : r ≠ 0 := (polarRadius_pos (θ := θ) hH).ne'
  have hX : (-1 + 2 * r * Real.cos θ + 1) / 2 = r * Real.cos θ := by ring
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  dsimp only
  rw [hX, hsq]
  congr 1
  field_simp [hr]

/-- Open smoothness domain `{(θ, H, ε) : H > 0 ∧ polarThetaSpeed f θ H ε ≠ 0}` for the polar
energy equation. -/
def polarOdeDomain (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < q.2.1 ∧ polarThetaSpeed f q.1 q.2.1 q.2.2 ≠ 0}

lemma polarOdeDomain_def (f : ℝ → ℝ) :
    polarOdeDomain f = {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧ polarThetaSpeed f q.1 q.2.1 q.2.2 ≠ 0} := by
  rw [polarOdeDomain]

/-- Any perturbation polynomial `fPoly a n` is smooth of arbitrary order `m : ℕ∞ω`. -/
lemma contDiff_fPoly (a : ℕ → ℝ) (n : ℕ) {m : ℕ∞ω} : ContDiff ℝ m (fPoly a n) := by
  have heq : fPoly a n = fun x ↦ ∑ i ∈ Finset.range (n + 1), a i * x ^ i := by
    ext x; exact fPoly_def a n x
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

/-- Weighted polar parameterization `(θ, H, ε) ↦ polarPoint θ H` is `C^m` on
`ℝ × (0, ∞) × ℝ` for every smoothness order `m : ℕ∞ω`. -/
lemma contDiffOn_polarPoint {m : ℕ∞ω} :
    ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1) (univ ×ˢ Ioi 0 ×ˢ univ) := by
  have hfst : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ q.1) (univ ×ˢ Ioi 0 ×ˢ univ) :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hsqrtH : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt q.2.1)
      (univ ×ˢ Ioi 0 ×ˢ univ) := fun q hq ↦
    ((contDiffAt_sqrt hq.2.1.ne').comp q (hsnd.contDiffAt
      ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds hq))).contDiffWithinAt
  have hcos : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ Real.cos q.1) (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (Real.contDiff_cos.comp contDiff_fst).contDiffOn
  have hsin : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.1) (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hrad_in : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ 1 + 4 * q.2.1 * Real.cos q.1 ^ 2)
      (univ ×ˢ Ioi 0 ×ˢ univ) :=
    ((contDiff_const.add ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
      ((Real.contDiff_cos.comp contDiff_fst).pow 2)))).contDiffOn
  have hrad_sqrt : ContDiffOn ℝ m
      (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt (1 + 4 * q.2.1 * Real.cos q.1 ^ 2))
      (univ ×ˢ Ioi 0 ×ˢ univ) := fun q hq ↦ by
    have hpos : 0 < 1 + 4 * q.2.1 * Real.cos q.1 ^ 2 := by
      have : 0 < q.2.1 := hq.2.1
      positivity
    exact ((contDiffAt_sqrt hpos.ne').comp q (hrad_in.contDiffAt
      ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds hq))).contDiffWithinAt
  have hden : ContDiffOn ℝ m
      (fun q : ℝ × ℝ × ℝ ↦ 2 * Real.sqrt q.2.1 * Real.cos q.1 + 1 +
        Real.sqrt (1 + 4 * q.2.1 * Real.cos q.1 ^ 2))
      (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (((contDiffOn_const.mul hsqrtH).mul hcos).add contDiffOn_const).add hrad_sqrt
  have hrad : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ polarRadius q.1 q.2.1)
      (univ ×ˢ Ioi 0 ×ˢ univ) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ polarRadius q.1 q.2.1) = fun q ↦
        2 * Real.sqrt q.2.1 / (2 * Real.sqrt q.2.1 * Real.cos q.1 + 1 +
          Real.sqrt (1 + 4 * q.2.1 * Real.cos q.1 ^ 2)) := by
      ext q; exact polarRadius_def q.1 q.2.1
    rw [heq]
    exact (contDiffOn_const.mul hsqrtH).div hden fun q hq ↦ (polarDenom_pos hq.2.1).ne'
  have heq : (fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1) =
      fun q ↦ (-1 + 2 * polarRadius q.1 q.2.1 * Real.cos q.1,
        polarRadius q.1 q.2.1 * Real.sin q.1) := by
    funext q; exact polarPoint_def q.1 q.2.1
  rw [heq]
  exact (contDiffOn_const.add ((contDiffOn_const.mul hrad).mul hcos)).prodMk (hrad.mul hsin)

/-- `polarThetaSpeed f` is `C^m` on `ℝ × (0, ∞) × ℝ` whenever `f` is `C^m`. -/
lemma contDiffOn_polarThetaSpeed {m : ℕ∞ω} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ polarThetaSpeed f q.1 q.2.1 q.2.2)
      (univ ×ˢ Ioi 0 ×ˢ univ) := by
  have heq : (fun q : ℝ × ℝ × ℝ ↦ polarThetaSpeed f q.1 q.2.1 q.2.2) = fun q ↦
      (((polarPoint q.1 q.2.1).1 + 1) / 2) ^ 2 +
        (((polarPoint q.1 q.2.1).1 + 1) / 2 - 1) ^ 2 +
        q.2.2 * f (polarPoint q.1 q.2.1).1 * Real.sin q.1 * Real.cos q.1 := by
    ext q; rw [polarThetaSpeed_def, polarOmega0_def]
  rw [heq]
  have hp1 : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ (polarPoint q.1 q.2.1).1)
      (univ ×ˢ Ioi 0 ×ˢ univ) := contDiffOn_polarPoint.fst
  have hΩ : ContDiffOn ℝ m
      (fun q : ℝ × ℝ × ℝ ↦
        (((polarPoint q.1 q.2.1).1 + 1) / 2) ^ 2 +
          (((polarPoint q.1 q.2.1).1 + 1) / 2 - 1) ^ 2)
      (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (((hp1.add contDiffOn_const).div_const 2).pow 2).add
      ((((hp1.add contDiffOn_const).div_const 2).sub contDiffOn_const).pow 2)
  have hε : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hfp : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ f (polarPoint q.1 q.2.1).1)
      (univ ×ˢ Ioi 0 ×ˢ univ) := hf.comp_contDiffOn hp1
  have hsin : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.1) (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hcos : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ Real.cos q.1) (univ ×ˢ Ioi 0 ×ˢ univ) :=
    (Real.contDiff_cos.comp contDiff_fst).contDiffOn
  exact hΩ.add (((hε.mul hfp).mul hsin).mul hcos)

lemma isOpen_polarOdeDomain {f : ℝ → ℝ} (hf : Continuous f) :
    IsOpen (polarOdeDomain f) := by
  have hU : IsOpen (univ ×ˢ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (isOpen_univ : IsOpen (univ : Set ℝ)).prod
      ((isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).prod (isOpen_univ : IsOpen (univ : Set ℝ)))
  have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ polarThetaSpeed f q.1 q.2.1 q.2.2)
      (univ ×ˢ Ioi 0 ×ˢ univ) := by
    have hpt : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1)
        (univ ×ˢ Ioi 0 ×ˢ univ) := (contDiffOn_polarPoint (m := 0)).continuousOn
    have heq : (fun q : ℝ × ℝ × ℝ ↦ polarThetaSpeed f q.1 q.2.1 q.2.2) = fun q ↦
        polarOmega0 (polarPoint q.1 q.2.1).1 +
          q.2.2 * f (polarPoint q.1 q.2.1).1 * Real.sin q.1 * Real.cos q.1 := by
      ext q; exact polarThetaSpeed_def f q.1 q.2.1 q.2.2
    rw [heq]
    have hp1 := hpt.fst
    refine (((((hp1.add continuousOn_const).div_const 2).pow 2).add
      ((((hp1.add continuousOn_const).div_const 2).sub continuousOn_const).pow 2)).add ?_)
    exact (((continuous_snd.comp continuous_snd).continuousOn).mul
      (hf.comp_continuousOn hp1) |>.mul (Real.continuous_sin.comp continuous_fst).continuousOn
      |>.mul (Real.continuous_cos.comp continuous_fst).continuousOn)
  have heq : polarOdeDomain f = (univ ×ˢ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩
      {q : ℝ × ℝ × ℝ | polarThetaSpeed f q.1 q.2.1 q.2.2 ≠ 0} := by
    ext q; simp [polarOdeDomain_def]
  rw [heq]
  exact hcont.isOpen_inter_preimage hU isOpen_ne

/-- `polarHSpeedNorm f` is `C^m` on `polarOdeDomain f` whenever `f` is `C^m`. -/
lemma contDiffOn_polarHSpeedNorm {m : ℕ∞ω} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ polarHSpeedNorm f q.1 q.2.1 q.2.2)
      (polarOdeDomain f) := by
  have hsub : polarOdeDomain f ⊆ univ ×ˢ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := fun q hq ↦
    ⟨trivial, hq.1, trivial⟩
  have hp1 : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ (polarPoint q.1 q.2.1).1) (polarOdeDomain f) :=
    contDiffOn_polarPoint.fst.mono hsub
  have hp2 : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ (polarPoint q.1 q.2.1).2) (polarOdeDomain f) :=
    contDiffOn_polarPoint.snd.mono hsub
  have hzpow : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ (polarPoint q.1 q.2.1).1 ^ (-2 : ℤ))
      (polarOdeDomain f) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ (polarPoint q.1 q.2.1).1 ^ (-2 : ℤ)) =
        fun q ↦ ((polarPoint q.1 q.2.1).1 ^ 2)⁻¹ := by
      ext q; rw [zpow_neg, zpow_two, sq]
    rw [heq]
    exact (hp1.pow 2).inv fun q hq ↦ pow_ne_zero 2 (polarPoint_fst_neg hq.1).ne
  have hnum : ContDiffOn ℝ m
      (fun q : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * ((polarPoint q.1 q.2.1).1 - 1) ^ 2 *
        (polarPoint q.1 q.2.1).1 ^ (-2 : ℤ) * f (polarPoint q.1 q.2.1).1 *
        (polarPoint q.1 q.2.1).2 ^ 2) (polarOdeDomain f) :=
    ((((contDiffOn_const.mul ((hp1.sub contDiffOn_const).pow 2)).mul hzpow).mul
      (hf.comp_contDiffOn hp1)).mul (hp2.pow 2))
  have hden : ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ polarThetaSpeed f q.1 q.2.1 q.2.2)
      (polarOdeDomain f) := (contDiffOn_polarThetaSpeed hf).mono hsub
  have heq : (fun q : ℝ × ℝ × ℝ ↦ polarHSpeedNorm f q.1 q.2.1 q.2.2) = fun q ↦
      ((1 / 2 : ℝ) * ((polarPoint q.1 q.2.1).1 - 1) ^ 2 * (polarPoint q.1 q.2.1).1 ^ (-2 : ℤ) *
        f (polarPoint q.1 q.2.1).1 * (polarPoint q.1 q.2.1).2 ^ 2) /
        polarThetaSpeed f q.1 q.2.1 q.2.2 := by
    ext q; exact polarHSpeedNorm_def f q.1 q.2.1 q.2.2
  rw [heq]
  exact hnum.div hden fun _ hq ↦ hq.2

/-- `polarHSpeed f` is `C^m` on `polarOdeDomain f` whenever `f` is `C^m`. -/
lemma contDiffOn_polarHSpeed {m : ℕ∞ω} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ × ℝ ↦ polarHSpeed f q.1 q.2.1 q.2.2)
      (polarOdeDomain f) := by
  have heq : (fun q : ℝ × ℝ × ℝ ↦ polarHSpeed f q.1 q.2.1 q.2.2) =
      fun q ↦ q.2.2 * polarHSpeedNorm f q.1 q.2.1 q.2.2 := by
    ext q; exact polarHSpeed_eq_mul f q.1 q.2.1 q.2.2
  rw [heq]
  exact (contDiff_snd.comp contDiff_snd).contDiffOn.mul (contDiffOn_polarHSpeedNorm hf)

private lemma hasDerivAt_firstIntegralH_comp {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx_ne : x t ≠ 0) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ firstIntegralH (x s) (y s))
      (integratingFactor (x t) *
        ((sys16Unperturbed (x t, y t)).2 * x' - (sys16Unperturbed (x t, y t)).1 * y')) t := by
  have heq : (fun s ↦ firstIntegralH (x s) (y s)) = fun s ↦
      ((1 / 16 : ℝ) * x s ^ (-2 : ℤ) * (x s - 1) ^ 2) * ((x s + 1) ^ 2 + 4 * y s ^ 2) := by
    ext s; exact firstIntegralH_def (x s) (y s)
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ (1 / 16 : ℝ) * x s ^ (-2 : ℤ))
      ((1 / 16 : ℝ) * ((-2 : ℤ) * x t ^ (-2 - 1 : ℤ) * x')) t :=
    ((hasDerivAt_zpow (-2) (x t) (Or.inl hx_ne)).comp t hx).const_mul (1 / 16 : ℝ)
  have h2 : HasDerivAt (fun s ↦ (x s - 1) ^ 2) (2 * (x t - 1) ^ 1 * x') t :=
    (hx.sub_const 1).pow 2
  have h3 : HasDerivAt (fun s ↦ (x s + 1) ^ 2 + 4 * y s ^ 2)
      (2 * (x t + 1) ^ 1 * x' + 4 * (2 * y t ^ 1 * y')) t :=
    ((hx.add_const 1).pow 2).add ((hy.pow 2).const_mul 4)
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Pi.mul_apply, integratingFactor_def, sys16Unperturbed_def]
  have hz3 : x t ^ (-2 - 1 : ℤ) = (x t ^ 3)⁻¹ := by
    rw [show (-2 - 1 : ℤ) = -3 by norm_num, zpow_neg,
      show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  have hz2 : x t ^ (-2 : ℤ) = (x t ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, sq]
  have hz3' : x t ^ (-3 : ℤ) = (x t ^ 3)⁻¹ := by
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  rw [hz3, hz2, hz3']
  field_simp [hx_ne]
  ring

private lemma integratingFactor_ne_zero_of_neg {x : ℝ} (hx : x < 0) :
    integratingFactor x ≠ 0 := by
  rw [integratingFactor_def]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (zpow_ne_zero (-3) hx.ne)

private lemma polar_det_identity (θ : ℝ) {H : ℝ} (_hH : 0 < H) :
    2 * ((polarPoint θ H).1 + 1) / 2 * (sys16Unperturbed (polarPoint θ H)).2 -
        (polarPoint θ H).2 * (sys16Unperturbed (polarPoint θ H)).1 =
      2 * (polarRadius θ H) ^ 2 * polarOmega0 (polarPoint θ H).1 := by
  set x := (polarPoint θ H).1
  set y := (polarPoint θ H).2
  set r := polarRadius θ H
  have hX : (x + 1) / 2 = r * Real.cos θ := by
    rw [show x = (polarPoint θ H).1 from rfl, polarPoint_def]; ring
  have hy : y = r * Real.sin θ := by rw [show y = (polarPoint θ H).2 from rfl, polarPoint_def]
  have hr2 : ((x + 1) / 2) ^ 2 + y ^ 2 = r ^ 2 := by
    rw [hX, hy]
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [sys16Unperturbed_def, polarOmega0_def, ← hr2]
  dsimp only
  ring

private lemma polar_linear_solve {X y Q₀ P₀ Ω x' y' r'₁ r'₂ : ℝ} (hdet : 2 * X * Q₀ - y * P₀ = Ω)
    (hΩ : Ω ≠ 0) (heq1 : 2 * X * y' - y * x' = r'₁) (heq2 : Q₀ * x' - P₀ * y' = r'₂) :
    x' = (P₀ * r'₁ + 2 * X * r'₂) / Ω ∧ y' = (Q₀ * r'₁ + y * r'₂) / Ω := by
  constructor <;> field_simp [hΩ]
  · linear_combination P₀ * heq1 + 2 * X * heq2 - x' * hdet
  · linear_combination Q₀ * heq1 + y * heq2 - y' * hdet

/-- Exact `θ`-derivative of the first coordinate of the weighted polar parameterization. -/
theorem deriv_polarPoint_fst {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    deriv (fun α ↦ (polarPoint α h).1) θ =
      (sys16Unperturbed (polarPoint θ h)).1 / polarOmega0 (polarPoint θ h).1 := by
  have hx := (polarPoint_fst_hasDerivAt hh θ).hasDerivAt
  have hy := (polarPoint_snd_hasDerivAt hh θ).hasDerivAt
  set x' := deriv (fun α ↦ (polarPoint α h).1) θ
  set y' := deriv (fun α ↦ (polarPoint α h).2) θ
  have hψ0 : (fun α ↦ ((polarPoint α h).1 + 1) / 2 * Real.sin α -
      (polarPoint α h).2 * Real.cos α) = fun _ ↦ (0 : ℝ) := by
    funext α
    rw [polarPoint_def]
    dsimp only
    ring
  have hψd : HasDerivAt (fun α ↦ ((polarPoint α h).1 + 1) / 2 * Real.sin α -
      (polarPoint α h).2 * Real.cos α)
      ((x' / 2) * Real.sin θ + ((polarPoint θ h).1 + 1) / 2 * Real.cos θ -
        (y' * Real.cos θ + (polarPoint θ h).2 * (-Real.sin θ))) θ :=
    (((hx.add_const 1).div_const 2).mul (Real.hasDerivAt_sin θ)).sub
      (hy.mul (Real.hasDerivAt_cos θ))
  rw [hψ0] at hψd
  have h01 := hψd.unique (hasDerivAt_const θ (0 : ℝ))
  have hX : ((polarPoint θ h).1 + 1) / 2 = polarRadius θ h * Real.cos θ := by
    rw [polarPoint_def]; ring
  have hy_eq : (polarPoint θ h).2 = polarRadius θ h * Real.sin θ := by
    rw [polarPoint_def]
  have heq1 : 2 * (((polarPoint θ h).1 + 1) / 2) * y' - (polarPoint θ h).2 * x' =
      2 * (polarRadius θ h) ^ 2 := by
    rw [hX, hy_eq]
    have hr1 : y' * Real.cos θ - (x' / 2) * Real.sin θ = polarRadius θ h := by
      rw [hX, hy_eq] at h01
      linear_combination (Real.cos_sq_add_sin_sq θ) * polarRadius θ h - h01
    linear_combination 2 * polarRadius θ h * hr1
  have hH0 : (fun α ↦ firstIntegralH (polarPoint α h).1 (polarPoint α h).2) = fun _ ↦ h := by
    ext α; exact firstIntegralH_polarPoint hh
  have hHd := hasDerivAt_firstIntegralH_comp (polarPoint_fst_neg hh).ne hx hy
  rw [hH0] at hHd
  have h02 := hHd.unique (hasDerivAt_const θ h)
  have heq2 : (sys16Unperturbed (polarPoint θ h)).2 * x' -
      (sys16Unperturbed (polarPoint θ h)).1 * y' = 0 :=
    (mul_eq_zero.mp h02).resolve_left (integratingFactor_ne_zero_of_neg (polarPoint_fst_neg hh))
  have hdet := polar_det_identity θ hh
  have hdet' : 2 * (((polarPoint θ h).1 + 1) / 2) * (sys16Unperturbed (polarPoint θ h)).2 -
      (polarPoint θ h).2 * (sys16Unperturbed (polarPoint θ h)).1 =
      2 * (polarRadius θ h) ^ 2 * polarOmega0 (polarPoint θ h).1 := by
    linarith [hdet]
  have hr_ne : polarRadius θ h ≠ 0 := (polarRadius_pos (θ := θ) hh).ne'
  have hΩ_ne : 2 * (polarRadius θ h) ^ 2 * polarOmega0 (polarPoint θ h).1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_ne)) (polarOmega0_pos _).ne'
  have hsol := (polar_linear_solve hdet' hΩ_ne heq1 heq2).1
  rw [hsol]
  field_simp [hr_ne, (polarOmega0_pos (polarPoint θ h).1).ne']
  ring

/-- Exact `θ`-derivative of the second coordinate of the weighted polar parameterization. -/
theorem deriv_polarPoint_snd {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    deriv (fun α ↦ (polarPoint α h).2) θ =
      (sys16Unperturbed (polarPoint θ h)).2 / polarOmega0 (polarPoint θ h).1 := by
  have hx := (polarPoint_fst_hasDerivAt hh θ).hasDerivAt
  have hy := (polarPoint_snd_hasDerivAt hh θ).hasDerivAt
  set x' := deriv (fun α ↦ (polarPoint α h).1) θ
  set y' := deriv (fun α ↦ (polarPoint α h).2) θ
  have hψ0 : (fun α ↦ ((polarPoint α h).1 + 1) / 2 * Real.sin α -
      (polarPoint α h).2 * Real.cos α) = fun _ ↦ (0 : ℝ) := by
    funext α; rw [polarPoint_def]; dsimp only; ring
  have hψd : HasDerivAt (fun α ↦ ((polarPoint α h).1 + 1) / 2 * Real.sin α -
      (polarPoint α h).2 * Real.cos α)
      ((x' / 2) * Real.sin θ + ((polarPoint θ h).1 + 1) / 2 * Real.cos θ -
        (y' * Real.cos θ + (polarPoint θ h).2 * (-Real.sin θ))) θ :=
    (((hx.add_const 1).div_const 2).mul (Real.hasDerivAt_sin θ)).sub
      (hy.mul (Real.hasDerivAt_cos θ))
  rw [hψ0] at hψd
  have h01 := hψd.unique (hasDerivAt_const θ (0 : ℝ))
  have hX : ((polarPoint θ h).1 + 1) / 2 = polarRadius θ h * Real.cos θ := by
    rw [polarPoint_def]; ring
  have hy_eq : (polarPoint θ h).2 = polarRadius θ h * Real.sin θ := by
    rw [polarPoint_def]
  have heq1 : 2 * (((polarPoint θ h).1 + 1) / 2) * y' - (polarPoint θ h).2 * x' =
      2 * (polarRadius θ h) ^ 2 := by
    rw [hX, hy_eq]
    have hr1 : y' * Real.cos θ - (x' / 2) * Real.sin θ = polarRadius θ h := by
      rw [hX, hy_eq] at h01
      linear_combination (Real.cos_sq_add_sin_sq θ) * polarRadius θ h - h01
    linear_combination 2 * polarRadius θ h * hr1
  have hH0 : (fun α ↦ firstIntegralH (polarPoint α h).1 (polarPoint α h).2) = fun _ ↦ h := by
    ext α; exact firstIntegralH_polarPoint hh
  have hHd := hasDerivAt_firstIntegralH_comp (polarPoint_fst_neg hh).ne hx hy
  rw [hH0] at hHd
  have h02 := hHd.unique (hasDerivAt_const θ h)
  have heq2 : (sys16Unperturbed (polarPoint θ h)).2 * x' -
      (sys16Unperturbed (polarPoint θ h)).1 * y' = 0 :=
    (mul_eq_zero.mp h02).resolve_left (integratingFactor_ne_zero_of_neg (polarPoint_fst_neg hh))
  have hdet' : 2 * (((polarPoint θ h).1 + 1) / 2) * (sys16Unperturbed (polarPoint θ h)).2 -
      (polarPoint θ h).2 * (sys16Unperturbed (polarPoint θ h)).1 =
      2 * (polarRadius θ h) ^ 2 * polarOmega0 (polarPoint θ h).1 := by
    linarith [polar_det_identity θ hh]
  have hr_ne : polarRadius θ h ≠ 0 := (polarRadius_pos (θ := θ) hh).ne'
  have hΩ_ne : 2 * (polarRadius θ h) ^ 2 * polarOmega0 (polarPoint θ h).1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_ne)) (polarOmega0_pos _).ne'
  have hsol := (polar_linear_solve hdet' hΩ_ne heq1 heq2).2
  rw [hsol]
  field_simp [hr_ne, (polarOmega0_pos (polarPoint θ h).1).ne']
  ring

/-- Equivalence between solving the perturbed planar system along `polarPoint (θ s) (H s)` and
satisfying the weighted polar `(θ', H')` equations. -/
theorem hasDerivAt_sys16_polarPoint_iff {f : ℝ → ℝ} {ε : ℝ} {θ H : ℝ → ℝ} {θ' H' t : ℝ}
    (hH_pos : 0 < H t) (hθ : HasDerivAt θ θ' t) (hH : HasDerivAt H H' t) :
    HasDerivAt (fun s ↦ polarPoint (θ s) (H s))
        (sys16Field f ε (polarPoint (θ t) (H t))) t ↔
      θ' = polarThetaSpeed f (θ t) (H t) ε ∧
        H' = (1 / 2 : ℝ) * ε * ((polarPoint (θ t) (H t)).1 - 1) ^ 2 *
          (polarPoint (θ t) (H t)).1 ^ (-2 : ℤ) * f (polarPoint (θ t) (H t)).1 *
          (polarPoint (θ t) (H t)).2 ^ 2 := by
  have hpt_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1) (θ t, H t, 0) :=
    (contDiffOn_polarPoint (m := 1)).contDiffAt
      ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hH_pos, trivial⟩)
  have hq : HasDerivAt (fun s ↦ (θ s, H s, (0 : ℝ))) (θ', H', 0) t :=
    hθ.prodMk (hH.prodMk (hasDerivAt_const t (0 : ℝ)))
  have hcomp : HasDerivAt (fun s ↦ polarPoint (θ s) (H s))
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1) (θ t, H t, 0) (θ', H', 0)) t := by
    change HasDerivAt ((fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1) ∘
        fun s ↦ (θ s, H s, (0 : ℝ)))
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1) (θ t, H t, 0) (θ', H', 0)) t
    exact (hpt_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hq
  set x := fun s ↦ (polarPoint (θ s) (H s)).1
  set y := fun s ↦ (polarPoint (θ s) (H s)).2
  set v := fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ polarPoint q.1 q.2.1) (θ t, H t, 0) (θ', H', 0)
  have hx : HasDerivAt x v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hcomp
  have hy : HasDerivAt y v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hcomp
  have hψ0 : (fun s ↦ (x s + 1) / 2 * Real.sin (θ s) - y s * Real.cos (θ s)) =
      fun _ ↦ (0 : ℝ) := by
    funext s; simp only [x, y, polarPoint_def]; ring
  have hψd : HasDerivAt (fun s ↦ (x s + 1) / 2 * Real.sin (θ s) - y s * Real.cos (θ s))
      ((v.1 / 2) * Real.sin (θ t) + (x t + 1) / 2 * (Real.cos (θ t) * θ') -
        (v.2 * Real.cos (θ t) + y t * (-Real.sin (θ t) * θ'))) t :=
    (((hx.add_const 1).div_const 2).mul ((Real.hasDerivAt_sin (θ t)).comp t hθ)).sub
      (hy.mul ((Real.hasDerivAt_cos (θ t)).comp t hθ))
  rw [hψ0] at hψd
  have h01 := hψd.unique (hasDerivAt_const t (0 : ℝ))
  have hX : (x t + 1) / 2 = polarRadius (θ t) (H t) * Real.cos (θ t) := by
    simp only [x, polarPoint_def]; ring
  have hy_eq : y t = polarRadius (θ t) (H t) * Real.sin (θ t) := by
    simp only [y, polarPoint_def]
  have heq1 : 2 * ((x t + 1) / 2) * v.2 - y t * v.1 =
      2 * (polarRadius (θ t) (H t)) ^ 2 * θ' := by
    rw [hX, hy_eq]
    have hr1 : v.2 * Real.cos (θ t) - (v.1 / 2) * Real.sin (θ t) =
        polarRadius (θ t) (H t) * θ' := by
      rw [hX, hy_eq] at h01
      linear_combination (Real.cos_sq_add_sin_sq (θ t)) * (polarRadius (θ t) (H t) * θ') - h01
    linear_combination 2 * polarRadius (θ t) (H t) * hr1
  have hHev : (fun s ↦ firstIntegralH (x s) (y s)) =ᶠ[𝓝 t] H := by
    filter_upwards [hH.continuousAt.eventually (Ioi_mem_nhds hH_pos)] with s hs
    exact firstIntegralH_polarPoint hs
  have hx_neg := polarPoint_fst_neg (θ := θ t) hH_pos
  have hHd := (hasDerivAt_firstIntegralH_comp hx_neg.ne hx hy).congr_of_eventuallyEq hHev.symm
  have heq2_raw := hHd.unique hH
  have heq2 : (sys16Unperturbed (polarPoint (θ t) (H t))).2 * v.1 -
      (sys16Unperturbed (polarPoint (θ t) (H t))).1 * v.2 =
      H' / integratingFactor (x t) := by
    have hμ_ne : integratingFactor (x t) ≠ 0 := integratingFactor_ne_zero_of_neg hx_neg
    field_simp [hμ_ne]; linarith
  have hdet : 2 * ((x t + 1) / 2) * (sys16Unperturbed (polarPoint (θ t) (H t))).2 -
      y t * (sys16Unperturbed (polarPoint (θ t) (H t))).1 =
      2 * (polarRadius (θ t) (H t)) ^ 2 * polarOmega0 (x t) := by
    linarith [polar_det_identity (θ t) hH_pos]
  have hr_ne : polarRadius (θ t) (H t) ≠ 0 := (polarRadius_pos (θ := θ t) hH_pos).ne'
  have hΩ_ne : 2 * (polarRadius (θ t) (H t)) ^ 2 * polarOmega0 (x t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_ne)) (polarOmega0_pos _).ne'
  have hf1 : 2 * ((x t + 1) / 2) * (sys16Field f ε (polarPoint (θ t) (H t))).2 -
      y t * (sys16Field f ε (polarPoint (θ t) (H t))).1 =
      2 * (polarRadius (θ t) (H t)) ^ 2 * polarThetaSpeed f (θ t) (H t) ε := by
    rw [sys16Field_apply, polarThetaSpeed_def]
    have hdet' : 2 * ((x t + 1) / 2) * (sys16Unperturbed (polarPoint (θ t) (H t))).2 -
        y t * (sys16Unperturbed (polarPoint (θ t) (H t))).1 =
        2 * (polarRadius (θ t) (H t)) ^ 2 * polarOmega0 (x t) := hdet
    rw [sys16Unperturbed_def] at hdet'
    dsimp only [x, y] at hX hy_eq hdet' ⊢
    rw [hX, hy_eq] at hdet' ⊢
    linear_combination hdet'
  have hf2 : (sys16Unperturbed (polarPoint (θ t) (H t))).2 *
        (sys16Field f ε (polarPoint (θ t) (H t))).1 -
      (sys16Unperturbed (polarPoint (θ t) (H t))).1 *
        (sys16Field f ε (polarPoint (θ t) (H t))).2 =
      ((1 / 2 : ℝ) * ε * (x t - 1) ^ 2 * x t ^ (-2 : ℤ) * f (x t) * y t ^ 2) /
        integratingFactor (x t) := by
    rw [sys16Field_apply, sys16Unperturbed_def, integratingFactor_def]
    dsimp only [x, y]
    have hμ_ne : (1 / 2 : ℝ) * ((polarPoint (θ t) (H t)).1 - 1) *
        (polarPoint (θ t) (H t)).1 ^ (-3 : ℤ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (zpow_ne_zero (-3) hx_neg.ne)
    have hpow : (polarPoint (θ t) (H t)).1 ^ (-2 : ℤ) =
        (polarPoint (θ t) (H t)).1 * (polarPoint (θ t) (H t)).1 ^ (-3 : ℤ) := by
      rw [← zpow_one_add₀ hx_neg.ne]; norm_num
    rw [hpow]
    field_simp [hμ_ne]
    ring
  constructor
  · intro hsys
    have hv_eq : v = sys16Field f ε (polarPoint (θ t) (H t)) := hcomp.unique hsys
    rw [hv_eq] at heq1 heq2
    refine ⟨?_, ?_⟩
    · have hmul : 2 * (polarRadius (θ t) (H t)) ^ 2 * θ' =
          2 * (polarRadius (θ t) (H t)) ^ 2 * polarThetaSpeed f (θ t) (H t) ε := by
        linarith [heq1, hf1]
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_ne)) hmul
    · have hdiv : H' / integratingFactor (x t) =
          ((1 / 2 : ℝ) * ε * (x t - 1) ^ 2 * x t ^ (-2 : ℤ) * f (x t) * y t ^ 2) /
            integratingFactor (x t) := by
        linarith [heq2, hf2]
      have hμ_ne : integratingFactor (x t) ≠ 0 := integratingFactor_ne_zero_of_neg hx_neg
      dsimp only [x, y] at hdiv hμ_ne ⊢
      calc H' = (H' / integratingFactor (polarPoint (θ t) (H t)).1) *
            integratingFactor (polarPoint (θ t) (H t)).1 := (div_mul_cancel₀ _ hμ_ne).symm
        _ = _ := by rw [hdiv, div_mul_cancel₀ _ hμ_ne]
  · rintro ⟨rfl, rfl⟩
    have hv1 : v.1 = (sys16Field f ε (polarPoint (θ t) (H t))).1 := by
      have s1 := (polar_linear_solve hdet hΩ_ne heq1 heq2).1
      have s2 := (polar_linear_solve hdet hΩ_ne hf1 hf2).1
      rw [s1, s2]
    have hv2 : v.2 = (sys16Field f ε (polarPoint (θ t) (H t))).2 := by
      have s1 := (polar_linear_solve hdet hΩ_ne heq1 heq2).2
      have s2 := (polar_linear_solve hdet hΩ_ne hf1 hf2).2
      rw [s1, s2]
    have hv : v = sys16Field f ε (polarPoint (θ t) (H t)) := Prod.ext hv1 hv2
    exact hv ▸ hcomp

/-- Planar-polar derivative equivalence written in terms of `polarHSpeed * polarThetaSpeed`
whenever `polarThetaSpeed ≠ 0`. -/
theorem hasDerivAt_sys16_iff_polar {f : ℝ → ℝ} {ε : ℝ} {θ H : ℝ → ℝ} {θ' H' t : ℝ}
    (hH_pos : 0 < H t) (hθ : HasDerivAt θ θ' t) (hH : HasDerivAt H H' t)
    (hΩ : polarThetaSpeed f (θ t) (H t) ε ≠ 0) :
    HasDerivAt (fun s ↦ polarPoint (θ s) (H s))
        (sys16Field f ε (polarPoint (θ t) (H t))) t ↔
      θ' = polarThetaSpeed f (θ t) (H t) ε ∧
        H' = polarHSpeed f (θ t) (H t) ε * polarThetaSpeed f (θ t) (H t) ε := by
  rw [hasDerivAt_sys16_polarPoint_iff hH_pos hθ hH, polarHSpeed_def, div_mul_cancel₀ _ hΩ]

private lemma polarRadius_eq_of_cos_sin {x y θ h : ℝ} (hh : 0 < h) (hx : x < 0)
    (hH : firstIntegralH x y = h) (hr_pos : 0 < Real.sqrt (((x + 1) / 2) ^ 2 + y ^ 2))
    (hcos : Real.cos θ = ((x + 1) / 2) / Real.sqrt (((x + 1) / 2) ^ 2 + y ^ 2))
    (hsin : Real.sin θ = y / Real.sqrt (((x + 1) / 2) ^ 2 + y ^ 2)) :
    polarPoint θ h = (x, y) := by
  set r0 := Real.sqrt (((x + 1) / 2) ^ 2 + y ^ 2)
  have hcos_mul : r0 * Real.cos θ = (x + 1) / 2 := by rw [hcos]; field_simp [hr_pos.ne']
  have hsin_mul : r0 * Real.sin θ = y := by rw [hsin]; field_simp [hr_pos.ne']
  have hr0_sq : r0 ^ 2 = ((x + 1) / 2) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hsum : (x + 1) ^ 2 + 4 * y ^ 2 = 4 * r0 ^ 2 := by linarith
  have hx_sub : x - 1 = 2 * (r0 * Real.cos θ - 1) := by linarith
  have hx_eq : x = -(1 - 2 * r0 * Real.cos θ) := by linarith
  have hden_pos : 0 < 1 - 2 * r0 * Real.cos θ := by linarith
  have hr1 : 0 < 1 - r0 * Real.cos θ := by linarith
  have hH' := firstIntegralH_eq_div hx.ne y
  rw [hH] at hH'
  have hquad_pos : (r0 * (1 - r0 * Real.cos θ) / (1 - 2 * r0 * Real.cos θ)) ^ 2 = h := by
    have hnum : (x - 1) ^ 2 * ((x + 1) ^ 2 + 4 * y ^ 2) =
        16 * r0 ^ 2 * (1 - r0 * Real.cos θ) ^ 2 := by
      rw [hsum, hx_sub]; ring
    have hden : 16 * x ^ 2 = 16 * (1 - 2 * r0 * Real.cos θ) ^ 2 := by rw [hx_eq]; ring
    rw [hH', hnum, hden]; field_simp [hden_pos.ne']
  have hsq_r : r0 * (1 - r0 * Real.cos θ) / (1 - 2 * r0 * Real.cos θ) = Real.sqrt h :=
    (sq_eq_sq₀ (div_nonneg (mul_nonneg hr_pos.le hr1.le) hden_pos.le)
      (Real.sqrt_nonneg _)).mp (by rw [hquad_pos, Real.sq_sqrt hh.le])
  have hquad_r0 : Real.cos θ * r0 ^ 2 - (2 * Real.cos θ * Real.sqrt h + 1) * r0 +
      Real.sqrt h = 0 := by
    rw [div_eq_iff hden_pos.ne'] at hsq_r; linarith
  set D := 2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)
  have hD_pos : 0 < D := polarDenom_pos hh
  have hD_quad : (D - (2 * Real.sqrt h * Real.cos θ + 1)) ^ 2 =
      1 + 4 * h * Real.cos θ ^ 2 := by
    rw [show D - (2 * Real.sqrt h * Real.cos θ + 1) = Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)
      by dsimp only [D]; ring]
    exact Real.sq_sqrt (by positivity)
  have hquad_rp : Real.cos θ * (polarRadius θ h) ^ 2 -
      (2 * Real.cos θ * Real.sqrt h + 1) * polarRadius θ h + Real.sqrt h = 0 := by
    rw [polarRadius_def]
    change Real.cos θ * (2 * Real.sqrt h / D) ^ 2 -
        (2 * Real.cos θ * Real.sqrt h + 1) * (2 * Real.sqrt h / D) + Real.sqrt h = 0
    field_simp [hD_pos.ne']
    linear_combination Real.sqrt h * (hD_quad - (4 * Real.cos θ ^ 2) * Real.sq_sqrt hh.le)
  have hdiff : (r0 - polarRadius θ h) * (Real.cos θ * (r0 + polarRadius θ h) -
      (2 * Real.cos θ * Real.sqrt h + 1)) = 0 := by
    linear_combination hquad_r0 - hquad_rp
  have hr_eq : polarRadius θ h = r0 := by
    rcases mul_eq_zero.mp hdiff with hzero | hother
    · linarith
    · exfalso
      have hsign_rp : 2 * Real.cos θ * polarRadius θ h -
          (2 * Real.cos θ * Real.sqrt h + 1) = -Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
        rw [polarRadius_def]
        change 2 * Real.cos θ * (2 * Real.sqrt h / D) - (2 * Real.cos θ * Real.sqrt h + 1) =
          -Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)
        field_simp [hD_pos.ne']
        have hrad_comm : 1 + Real.cos θ ^ 2 * 4 * h = 1 + 4 * h * Real.cos θ ^ 2 := by ring
        rw [hrad_comm]
        have hD_eq : D = 2 * Real.sqrt h * Real.cos θ + 1 +
            Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := rfl
        linear_combination (2 * Real.sqrt h * Real.cos θ + 1) * hD_eq +
          Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) * hD_eq +
          Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * h * Real.cos θ ^ 2) -
          (4 * Real.cos θ ^ 2) * Real.sq_sqrt hh.le
      have hpos_r0 : 2 * Real.cos θ * r0 - (2 * Real.cos θ * Real.sqrt h + 1) =
          Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
        linarith
      have hrad_pos : 0 < Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      rcases le_or_gt 0 (Real.cos θ) with hc0 | hc0
      · have : 0 ≤ 2 * Real.cos θ * Real.sqrt h := by positivity
        linarith
      · have : 2 * Real.cos θ * r0 < 0 := by nlinarith
        nlinarith [mul_neg_of_neg_of_pos hc0 (Real.sqrt_pos.mpr hh)]
  rw [polarPoint_def, hr_eq]
  exact Prod.ext (by linarith) hsin_mul

/-- Angle-lift lemma: any `C¹` trajectory `γ` solving the perturbed planar system in
`{x < 0} \ {(-1, 0)}` with `γ 0 = polarPoint θ₀ H₀` and `θ 0 = θ₀`, `θ'(t) = polarThetaSpeedXY`,
satisfies `γ t = polarPoint (θ t) (firstIntegralH (γ t).1 (γ t).2)` on any convex time domain `I`
containing `0`. -/
theorem polarPoint_eq_of_hasDerivAt_sys16 {f : ℝ → ℝ} {ε : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (h0I : (0 : ℝ) ∈ I) {γ : ℝ → ℝ × ℝ} {θ : ℝ → ℝ} {θ₀ H₀ : ℝ} (hH₀ : 0 < H₀)
    (hγ0 : γ 0 = polarPoint θ₀ H₀) (hθ0 : θ 0 = θ₀)
    (hx_neg : ∀ t ∈ I, (γ t).1 < 0) (hne : ∀ t ∈ I, γ t ≠ (-1, 0))
    (hγ : ∀ t ∈ I, HasDerivAt γ (sys16Field f ε (γ t)) t)
    (hθ : ∀ t ∈ I, HasDerivAt θ (polarThetaSpeedXY f ε (γ t)) t) :
    ∀ t ∈ I, γ t = polarPoint (θ t) (firstIntegralH (γ t).1 (γ t).2) := by
  let X : ℝ → ℝ := fun t ↦ ((γ t).1 + 1) / 2
  let y : ℝ → ℝ := fun t ↦ (γ t).2
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (X t ^ 2 + y t ^ 2)
  let u : ℝ → ℝ := fun t ↦ (X t * Real.cos (θ t) + y t * Real.sin (θ t)) / r t
  let v : ℝ → ℝ := fun t ↦ (X t * Real.sin (θ t) - y t * Real.cos (θ t)) / r t
  have hr_pos : ∀ t ∈ I, 0 < r t := fun t ht ↦ by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle
    have hX0 : X t = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (y t)])
      (sq_nonneg _))
    have hy0 : y t = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (X t)])
      (sq_nonneg _))
    exact hne t ht (Prod.ext (by dsimp only [X] at hX0; linarith) hy0)
  have hderiv_uv : ∀ t ∈ I, HasDerivAt u 0 t ∧ HasDerivAt v 0 t := fun t ht ↦ by
    have hX' : HasDerivAt X ((sys16Field f ε (γ t)).1 / 2) t :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)).add_const
        1).div_const 2
    have hy' : HasDerivAt y (sys16Field f ε (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have hsq_pos : 0 < X t ^ 2 + y t ^ 2 := by
      have : r t ^ 2 = X t ^ 2 + y t ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith [hr_pos t ht]
    have hr' : HasDerivAt r
        ((X t * (sys16Field f ε (γ t)).1 + 2 * y t * (sys16Field f ε (γ t)).2) /
          (2 * r t)) t := by
      have hsq : HasDerivAt (fun s ↦ X s ^ 2 + y s ^ 2)
          (2 * X t * ((sys16Field f ε (γ t)).1 / 2) + 2 * y t * (sys16Field f ε (γ t)).2) t :=
        ((hX'.fun_pow 2).fun_add (hy'.fun_pow 2)).congr_deriv (by simp)
      exact (hsq.sqrt hsq_pos.ne').congr_deriv (by ring)
    have hcos' : HasDerivAt (fun s ↦ Real.cos (θ s))
        (-Real.sin (θ t) * polarThetaSpeedXY f ε (γ t)) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ t ht)
    have hsin' : HasDerivAt (fun s ↦ Real.sin (θ s))
        (Real.cos (θ t) * polarThetaSpeedXY f ε (γ t)) t :=
      (Real.hasDerivAt_sin (θ t)).comp t (hθ t ht)
    have hnum_u := (hX'.fun_mul hcos').fun_add (hy'.fun_mul hsin')
    have hnum_v := (hX'.fun_mul hsin').fun_sub (hy'.fun_mul hcos')
    have hr2 : r t ^ 2 = X t ^ 2 + y t ^ 2 := Real.sq_sqrt (by positivity)
    have hθ_rel : (X t * (sys16Field f ε (γ t)).2 - y t * ((sys16Field f ε (γ t)).1 / 2)) =
        r t ^ 2 * polarThetaSpeedXY f ε (γ t) := by
      rw [hr2, polarThetaSpeedXY_def, sys16Field_apply, polarOmega0_def]
      have hX_def : X t = ((γ t).1 + 1) / 2 := rfl
      have hy_def : y t = (γ t).2 := rfl
      rw [← hX_def, ← hy_def, mul_add (X t ^ 2 + y t ^ 2), mul_div_cancel₀ _ hsq_pos.ne',
        hX_def, hy_def]
      dsimp only [X, y]
      ring
    have hr_ne := (hr_pos t ht).ne'
    have hθ_rel' : (X t * (sys16Field f ε (γ t)).2 - y t * ((sys16Field f ε (γ t)).1 / 2)) =
        (X t ^ 2 + y t ^ 2) * polarThetaSpeedXY f ε (γ t) := by
      rwa [← hr2]
    refine ⟨(hnum_u.fun_div hr' hr_ne).congr_deriv ?_,
      (hnum_v.fun_div hr' hr_ne).congr_deriv ?_⟩
    · field_simp [hr_ne]
      rw [hr2]
      dsimp only [X, y] at hθ_rel' ⊢
      linear_combination 2 * (((γ t).1 + 1) / 2 * Real.sin (θ t) -
        (γ t).2 * Real.cos (θ t)) * hθ_rel'
    · field_simp [hr_ne]
      rw [hr2]
      dsimp only [X, y] at hθ_rel' ⊢
      linear_combination -2 * (((γ t).1 + 1) / 2 * Real.cos (θ t) +
        (γ t).2 * Real.sin (θ t)) * hθ_rel'
  have hu_const : ∀ t ∈ I, u t = u 0 := fun t ht ↦ by
    have hbound := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
      (fun s hs ↦ ((hderiv_uv s hs).1.hasFDerivAt.hasFDerivWithinAt))
      (fun _ _ ↦ by simp) h0I ht
    simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hbound
    exact hbound
  have hv_const : ∀ t ∈ I, v t = v 0 := fun t ht ↦ by
    have hbound := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
      (fun s hs ↦ ((hderiv_uv s hs).2.hasFDerivAt.hasFDerivWithinAt))
      (fun _ _ ↦ by simp) h0I ht
    simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hbound
    exact hbound
  have hX0 : X 0 = polarRadius θ₀ H₀ * Real.cos θ₀ := by
    simp only [X, hγ0, polarPoint_def]; ring
  have hy0 : y 0 = polarRadius θ₀ H₀ * Real.sin θ₀ := by
    simp only [y, hγ0, polarPoint_def]
  have hr0 : r 0 = polarRadius θ₀ H₀ := by
    dsimp only [r]
    rw [hX0, hy0, show (polarRadius θ₀ H₀ * Real.cos θ₀) ^ 2 +
        (polarRadius θ₀ H₀ * Real.sin θ₀) ^ 2 = (polarRadius θ₀ H₀) ^ 2 by
      calc _ = (polarRadius θ₀ H₀) ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]]
    exact Real.sqrt_sq (polarRadius_pos hH₀).le
  have hu0 : u 0 = 1 := by
    dsimp only [u]
    rw [hX0, hy0, hθ0, hr0]
    have hr0_ne := (polarRadius_pos (θ := θ₀) hH₀).ne'
    field_simp [hr0_ne]
    nlinarith [Real.cos_sq_add_sin_sq θ₀]
  have hv0 : v 0 = 0 := by
    dsimp only [v]
    rw [hX0, hy0, hθ0, hr0]
    have hr0_ne := (polarRadius_pos (θ := θ₀) hH₀).ne'
    field_simp [hr0_ne]; ring
  intro t ht
  have hut : u t = 1 := (hu_const t ht).trans hu0
  have hvt : v t = 0 := (hv_const t ht).trans hv0
  have hr_ne := (hr_pos t ht).ne'
  have hut' : X t * Real.cos (θ t) + y t * Real.sin (θ t) = r t := by
    dsimp only [u] at hut; rwa [div_eq_one_iff_eq hr_ne] at hut
  have hvt' : X t * Real.sin (θ t) - y t * Real.cos (θ t) = 0 := by
    dsimp only [v] at hvt; rwa [div_eq_zero_iff, or_iff_left hr_ne] at hvt
  have hcos : Real.cos (θ t) = X t / r t := by
    have hnum : r t * Real.cos (θ t) = X t := calc
      r t * Real.cos (θ t)
          = (X t * Real.cos (θ t) + y t * Real.sin (θ t)) * Real.cos (θ t) +
              (X t * Real.sin (θ t) - y t * Real.cos (θ t)) * Real.sin (θ t) := by
                rw [hut', hvt']; ring
      _ = X t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = X t := by rw [Real.cos_sq_add_sin_sq, mul_one]
    exact (eq_div_iff hr_ne).mpr (by linarith)
  have hsin : Real.sin (θ t) = y t / r t := by
    have hnum : r t * Real.sin (θ t) = y t := calc
      r t * Real.sin (θ t)
          = (X t * Real.cos (θ t) + y t * Real.sin (θ t)) * Real.sin (θ t) -
              (X t * Real.sin (θ t) - y t * Real.cos (θ t)) * Real.cos (θ t) := by
                rw [hut', hvt']; ring
      _ = y t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = y t := by rw [Real.cos_sq_add_sin_sq, mul_one]
    exact (eq_div_iff hr_ne).mpr (by linarith)
  have hHt : 0 < firstIntegralH (γ t).1 (γ t).2 :=
    firstIntegralH_pos_of_ne_center (hx_neg t ht) (hne t ht)
  exact (polarRadius_eq_of_cos_sin hHt (hx_neg t ht) rfl (hr_pos t ht) hcos hsin).symm

end PolarDynamics

/-! ### 2. Global `C^∞` Nonautonomous Picard Flow and Poincaré Return Map -/

section PicardPoincare

private def polarPicardConst : C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) :=
  ((2 * π) • (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (0 : ℝ) 1, ℝ))).prodMk
    (0 : C(Icc (0 : ℝ) 1, ℝ × ℝ))

private def polarPicardLin :
    (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) :=
  let cFst : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) C(Icc (0 : ℝ) 1, ℝ)))) +
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) C(Icc (0 : ℝ) 1, ℝ)
  let cSnd : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) C(Icc (0 : ℝ) 1, ℝ)))
  ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).compLeftContinuous ℝ _).comp
    ((((ContinuousLinearMap.inl ℝ ℝ ℝ).compLeftContinuous ℝ _).comp cFst) +
      (((ContinuousLinearMap.inr ℝ ℝ ℝ).compLeftContinuous ℝ _).comp cSnd))

private def polarPicardInput (q : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ)) :
    C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) :=
  polarPicardConst + polarPicardLin q

@[simp]
private lemma polarPicardInput_apply (q : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ)) (s : Icc (0 : ℝ) 1) :
    polarPicardInput q s = (2 * π * s.1, q.1.1 + q.2 s, q.1.2) := by
  simp [polarPicardInput, polarPicardConst, polarPicardLin]

private def polarPicardResidual (f : ℝ → ℝ) (q : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ)) :
    C(Icc (0 : ℝ) 1, ℝ) :=
  q.2 - ContinuousMap.unitIntervalIntegral
    (ContinuousMap.mkD (fun s ↦ 2 * π * polarHSpeed f (polarPicardInput q s).1
      (polarPicardInput q s).2.1 (polarPicardInput q s).2.2) 0)

private lemma isOpen_polarPicardDomain (f : ℝ → ℝ) (hf : Continuous f) :
    IsOpen {q : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ) | ∀ s, polarPicardInput q s ∈ polarOdeDomain f} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hcont : Continuous (polarPicardInput : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ) →
      C(Icc (0 : ℝ) 1, ℝ × ℝ × ℝ)) :=
    continuous_const.add polarPicardLin.continuous
  have hnear := hcont.continuousAt.eventually
    (ContinuousMap.eventually_mapsTo isCompact_univ (isOpen_polarOdeDomain hf)
      (fun s _ ↦ hq s))
  filter_upwards [hnear] with q' hq' s
  exact hq' (mem_univ s)

private lemma polarPicardResidual_eq_zero_iff (f : ℝ → ℝ) (hf : Continuous f) (p : ℝ × ℝ)
    (u : C(Icc (0 : ℝ) 1, ℝ)) (hp : ∀ s, polarPicardInput (p, u) s ∈ polarOdeDomain f) :
    polarPicardResidual f (p, u) = 0 ↔ ∀ s : Icc (0 : ℝ) 1,
      u s = ∫ r in (0 : ℝ)..s, 2 * π *
        polarHSpeed f (2 * π * projIcc 0 1 zero_le_one r)
          (p.1 + u (projIcc 0 1 zero_le_one r)) p.2 := by
  have hg : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ 2 * π * polarHSpeed f q.1 q.2.1 q.2.2)
      (polarOdeDomain f) :=
    continuousOn_const.mul ((contDiffOn_polarHSpeed (m := 0) (contDiff_zero.mpr hf)).continuousOn)
  have hcomp : ContinuousMap.mkD (fun s ↦ 2 * π * polarHSpeed f (polarPicardInput (p, u) s).1
      (polarPicardInput (p, u) s).2.1 (polarPicardInput (p, u) s).2.2) 0 =
      ⟨fun s ↦ 2 * π * polarHSpeed f (polarPicardInput (p, u) s).1
        (polarPicardInput (p, u) s).2.1 (polarPicardInput (p, u) s).2.2,
        hg.comp_continuous (polarPicardInput (p, u)).continuous hp⟩ :=
    ContinuousMap.mkD_of_continuous _
  rw [polarPicardResidual, hcomp, sub_eq_zero, ContinuousMap.ext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.coe_mk,
    polarPicardInput_apply]

private lemma contDiffAt_polarPicardResidual {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (q : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ)) (hq : ∀ s, polarPicardInput q s ∈ polarOdeDomain f) :
    ContDiffAt ℝ ∞ (polarPicardResidual f) q := by
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun z : ℝ × ℝ × ℝ ↦ 2 * π * polarHSpeed f z.1 z.2.1 z.2.2) (polarOdeDomain f) :=
    contDiffOn_const.mul (contDiffOn_polarHSpeed hf)
  have hcomp := (ContinuousMap.contDiffAt_mkD_comp (⊤ : ℕ∞)
    (isOpen_polarOdeDomain hf.continuous) hg hq 0).comp q
    (contDiff_const.add polarPicardLin.contDiff).contDiffAt
  have hI : ContDiff ℝ ∞
      (ContinuousMap.unitIntervalIntegral : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)) :=
    ContinuousLinearMap.contDiff _
  exact contDiffAt_snd.sub (hI.comp_contDiffAt q hcomp)

private lemma isInvertible_fderiv_polarPicardResidual (f : ℝ → ℝ) (h₀ : ℝ)
    (hR : DifferentiableAt ℝ (polarPicardResidual f) ((h₀, 0), 0)) :
    (fderiv ℝ (polarPicardResidual f) ((h₀, 0), 0) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(Icc (0 : ℝ) 1, ℝ)).IsInvertible := by
  have heq : (fun u : C(Icc (0 : ℝ) 1, ℝ) ↦ u) =ᶠ[𝓝 0]
      (fun u ↦ polarPicardResidual f ((h₀, 0), u)) :=
    Filter.Eventually.of_forall fun u ↦ by
      have hzero : (fun s : Icc (0 : ℝ) 1 ↦ 2 * π * polarHSpeed f
          (polarPicardInput ((h₀, 0), u) s).1 (polarPicardInput ((h₀, 0), u) s).2.1
          (polarPicardInput ((h₀, 0), u) s).2.2) = (0 : C(Icc (0 : ℝ) 1, ℝ)) := by
        ext s; simp [polarPicardInput_apply]
      dsimp only
      rw [polarPicardResidual, hzero, ContinuousMap.mkD_eq_self, map_zero, sub_zero]
  have hid := (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : C(Icc (0 : ℝ) 1, ℝ))).congr_of_eventuallyEq heq
  have hcomp := (hR.hasFDerivAt.comp (0 : C(Icc (0 : ℝ) 1, ℝ))
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (h₀, 0) (0 : C(Icc (0 : ℝ) 1, ℝ)))).unique
      hid.hasFDerivAt
  rw [hcomp]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

/-- Existence of a smooth local Picard solution box around `(h₀, 0)` on `[0, 1]` for the scaled
polar energy ODE. -/
theorem exists_local_picard_box {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {h₁ h₂ h₀ : ℝ} (hh₁ : 0 < h₁) (hh₀ : h₀ ∈ Icc h₁ h₂) :
    ∃ (U : Set ℝ) (ε₀ : ℝ) (γ : ℝ × ℝ → C(Icc (0 : ℝ) 1, ℝ)),
      IsOpen U ∧ h₀ ∈ U ∧ 0 < ε₀ ∧ U ⊆ Ioo (h₁ * 3 / 4) (h₂ + 1 / 2) ∧
      ContDiffOn ℝ ∞ γ (U ×ˢ Ioo (-ε₀) ε₀) ∧
      (∀ p ∈ U ×ˢ Ioo (-ε₀) ε₀,
        (∀ s : Icc (0 : ℝ) 1, p.1 + γ p s ∈ Ioo (h₁ / 2) (h₂ + 1)) ∧
        (∀ s : Icc (0 : ℝ) 1, 0 < polarThetaSpeed f (2 * π * s.1) (p.1 + γ p s) p.2) ∧
        (∀ s : Icc (0 : ℝ) 1, γ p s = ∫ r in (0 : ℝ)..s, 2 * π *
          polarHSpeed f (2 * π * projIcc 0 1 zero_le_one r)
            (p.1 + γ p (projIcc 0 1 zero_le_one r)) p.2)) := by
  have hh₀_pos : 0 < h₀ := hh₁.trans_le hh₀.1
  let S := {q : (ℝ × ℝ) × C(Icc (0 : ℝ) 1, ℝ) |
    ∀ s, polarPicardInput q s ∈ polarOdeDomain f}
  have hS : IsOpen S := isOpen_polarPicardDomain f hf.continuous
  have hbase : ((h₀, 0), (0 : C(Icc (0 : ℝ) 1, ℝ))) ∈ S := fun s ↦ by
    simp only [polarPicardInput_apply, polarOdeDomain_def, ContinuousMap.zero_apply, add_zero,
      Set.mem_ofPred_eq, polarThetaSpeed_zero]
    exact ⟨hh₀_pos, (polarOmega0_pos _).ne'⟩
  have hRS : ContDiffOn ℝ ∞ (polarPicardResidual f) S := fun q hq ↦
    (contDiffAt_polarPicardResidual hf q hq).contDiffWithinAt
  have hRbase_at : ContDiffAt ℝ ∞ (polarPicardResidual f) ((h₀, 0), 0) :=
    hRS.contDiffAt (hS.mem_nhds hbase)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hinv := isInvertible_fderiv_polarPicardResidual f h₀ (hRbase_at.differentiableAt hn)
  obtain ⟨O, hO, hp₀O, hγO⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hRS hS hbase hn hinv
  let γ := hRbase_at.implicitFunction hn hinv
  have hR0 : polarPicardResidual f ((h₀, 0), 0) = 0 := by
    rw [polarPicardResidual_eq_zero_iff f hf.continuous (h₀, 0) 0 hbase]
    intro s; simp
  have hγ_eq : ∀ᶠ p in 𝓝 (h₀, (0 : ℝ)), polarPicardResidual f (p, γ p) = 0 := by
    filter_upwards [hRbase_at.eventually_apply_implicitFunction hn hinv] with p hp
    rw [hp, hR0]
  have hγ_base : γ (h₀, 0) = 0 := hRbase_at.implicitFunction_apply_self hn hinv
  have hγ_at : ContDiffAt ℝ ∞ γ (h₀, 0) := hγO.contDiffAt (hO.mem_nhds hp₀O)
  have hγ_S : ∀ᶠ p in 𝓝 (h₀, (0 : ℝ)), (p, γ p) ∈ S :=
    (continuousAt_id.prodMk hγ_at.continuousAt).eventually
      (hS.mem_nhds (by simpa only [hγ_base, id_eq] using hbase))
  have hγ_small : ∀ᶠ p in 𝓝 (h₀, (0 : ℝ)), ‖γ p‖ < min (h₁ / 4) (1 / 2) := by
    have hball : Metric.ball (0 : C(Icc (0 : ℝ) 1, ℝ)) (min (h₁ / 4) (1 / 2)) ∈
        𝓝 (0 : C(Icc (0 : ℝ) 1, ℝ)) :=
      Metric.ball_mem_nhds 0 (lt_min (by positivity) (by norm_num))
    filter_upwards [hγ_at.continuousAt.eventually (hγ_base ▸ hball)] with p hp
    simpa [Metric.mem_ball, dist_eq_norm, hγ_base] using hp
  have hθ_pos : ∀ᶠ p in 𝓝 (h₀, (0 : ℝ)), ∀ s : Icc (0 : ℝ) 1,
      0 < polarThetaSpeed f (2 * π * s.1) (p.1 + γ p s) p.2 := by
    have hΩ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ polarThetaSpeed f q.1 q.2.1 q.2.2)
        (univ ×ˢ Ioi 0 ×ˢ univ) :=
      (contDiffOn_polarThetaSpeed (m := 0) (contDiff_zero.mpr hf.continuous)).continuousOn
    have hΩ_open : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧ 0 < polarThetaSpeed f q.1 q.2.1 q.2.2} := by
      have heq : {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧ 0 < polarThetaSpeed f q.1 q.2.1 q.2.2} =
          (univ ×ˢ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩
            {q : ℝ × ℝ × ℝ | 0 < polarThetaSpeed f q.1 q.2.1 q.2.2} := by
        ext q; simp
      rw [heq]
      exact hΩ_cont.isOpen_inter_preimage
        (isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)) isOpen_Ioi
    have hmap_cont : ContinuousAt (fun p : ℝ × ℝ ↦ polarPicardInput (p, γ p)) (h₀, 0) :=
      (continuous_const.add polarPicardLin.continuous).continuousAt.comp
        (continuousAt_id.prodMk hγ_at.continuousAt)
    have hbase_mem : ∀ s ∈ (univ : Set (Icc (0 : ℝ) 1)),
        polarPicardInput ((h₀, 0), γ (h₀, 0)) s ∈
          {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧ 0 < polarThetaSpeed f q.1 q.2.1 q.2.2} := fun s _ ↦ by
      rw [hγ_base]
      simp only [polarPicardInput_apply, ContinuousMap.zero_apply, add_zero, Set.mem_ofPred_eq,
        polarThetaSpeed_zero]
      exact ⟨hh₀_pos, polarOmega0_pos _⟩
    have hev := hmap_cont.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hΩ_open
      hbase_mem)
    filter_upwards [hev] with p hp s
    simpa only [polarPicardInput_apply] using (hp (mem_univ s)).2
  have hU_box : Ioo (h₁ * 3 / 4) (h₂ + 1 / 2) ∈ 𝓝 h₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [hh₁, hh₀.1], by linarith [hh₀.2]⟩
  have hprod_nhds : {p : ℝ × ℝ | p ∈ O ∧ polarPicardResidual f (p, γ p) = 0 ∧
      (p, γ p) ∈ S ∧ ‖γ p‖ < min (h₁ / 4) (1 / 2) ∧
      (∀ s : Icc (0 : ℝ) 1, 0 < polarThetaSpeed f (2 * π * s.1) (p.1 + γ p s) p.2) ∧
      p.1 ∈ Ioo (h₁ * 3 / 4) (h₂ + 1 / 2)} ∈ 𝓝 (h₀, (0 : ℝ)) :=
    (hO.eventually_mem hp₀O).and
      (hγ_eq.and (hγ_S.and (hγ_small.and (hθ_pos.and (continuousAt_fst.eventually hU_box)))))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_nhds
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := hprod_nhds
  obtain ⟨U, hUsub, hUopen, hh₀U⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp hV₀
  refine ⟨U, ε₀, γ, hUopen, hh₀U, hε₀, fun h hh ↦ (hUV (a := (h, 0)) ⟨hUsub hh, hball (by
    simpa [Metric.mem_ball] using hε₀)⟩).2.2.2.2.2, ?_, ?_⟩
  · exact hγO.mono fun p hp ↦ (hUV ⟨hUsub hp.1, hball (by
      simpa [Metric.mem_ball, dist_eq_norm] using abs_lt.mpr hp.2)⟩).1
  · intro p hp
    have hmem : p ∈ U₀ ×ˢ V₀ := ⟨hUsub hp.1, hball (by
      simpa [Metric.mem_ball, dist_eq_norm] using abs_lt.mpr hp.2)⟩
    obtain ⟨_, hres, hpS, hnorm, hθp, hbox⟩ := hUV hmem
    have hbound : ∀ s : Icc (0 : ℝ) 1, p.1 + γ p s ∈ Ioo (h₁ / 2) (h₂ + 1) := fun s ↦ by
      have habs : |γ p s| ≤ ‖γ p‖ := ContinuousMap.norm_coe_le_norm (γ p) s
      have h1 := (abs_le.mp ((habs.trans hnorm.le).trans (min_le_left _ _))).1
      have h2 := (abs_le.mp ((habs.trans hnorm.le).trans (min_le_right _ _))).2
      exact ⟨by linarith [hbox.1], by linarith [hbox.2]⟩
    exact ⟨hbound, hθp, (polarPicardResidual_eq_zero_iff f hf.continuous p (γ p) hpS).mp hres⟩

end PicardPoincare

end Papers.arxiv_2503_09004
