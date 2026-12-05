module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhe Shu, Mingpei Lin, "Analysis of
   pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem",
   arXiv:2503.17838, https://arxiv.org/abs/2503.17838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dynamical Model of the Elliptic Restricted Three-Body Problem

This module formalizes Section 2 (`\label{sec2}`, lines 64–154) of Haozhe Shu and Mingpei Lin,
*Analysis of pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body
problem* (`arXiv:2503.17838`), excluding the recurrent Legendre polynomial expansion (treated in
`Papers.arxiv_2503_17838.LegendreExpansion`). All proofs hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17838.ertbpPotential`: effective potential `\Omega(X, Y, Z, f)` in the
  pulsating-synodic coordinate frame.
* `Papers.arxiv_2503_17838.IsERTBPSolution`: governing second-order differential equations of the
  spatial elliptic restricted three-body problem.
* `Papers.arxiv_2503_17838.symS1State`, `symS2State`, `symS3State`, and
  `IsERTBPSolution.symS1`, `IsERTBPSolution.symS2`, `IsERTBPSolution.symS3`: exact Klein
  four-group symmetries `S_1, S_2, S_3`.
* `Papers.arxiv_2503_17838.LibrationIndex`, `eulerQuintic`, `existsUnique_pos_eulerQuintic_root`,
  and `librationDist`: collinear libration points `L_1, L_2, L_3` and unique positive roots
  `\gamma_i` of Euler's quintic equations.
* `Papers.arxiv_2503_17838.IsLocalERTBPSolution` and `isLocalERTBPSolution_iff`: libration-point
  centered governing equations and equivalence with `\label{ERTBP1}`.
* `Papers.arxiv_2503_17838.collinearCoeff` and `one_lt_collinearCoeff_two`: expansion
  coefficients `c_n(\mu)` and strict bound `1 < c_2(\mu)` for `\mu \in (0, 1)` at `L_1, L_2, L_3`.

## Source correspondence

* Pulsating-synodic governing equations (`main.tex:66–85`): `ertbpPotential`,
  `distPrimary1`, `distPrimary2`, `IsERTBPSolution`, `hasDerivAt_ertbpPotential_X/Y/Z`.
* Symmetries `S_1, S_2, S_3` (`main.tex:87–97`): `symS1State`, `symS2State`,
  `symS3State`, `symS3State_eq_comp`, `isERTBPSolution_symS1_iff`, `isERTBPSolution_symS2_iff`,
  `isERTBPSolution_symS3_iff`.
* Collinear libration points and Euler's quintics (`main.tex:99–111`): `LibrationIndex`,
  `synodicX`, `synodicY`, `synodicZ`, `eulerQuintic`, `existsUnique_pos_eulerQuintic_root`,
  `librationDist`, `isInstantaneousEquilibrium_librationPoint`.
* Centered governing system (`main.tex:113–122`): `localPotential`,
  `IsLocalERTBPSolution`, `isLocalERTBPSolution_iff`.
* Collinear coefficients `c_n(\mu)` (`main.tex:147–153`): `collinearCoeff`,
  `one_lt_collinearCoeff_two`, `collinearCoeff_one_cancel`.

## Formalization Notes

In `main.tex:118`, the third equation is printed as
`z'' = (1/\gamma_i^2) \partial \Omega / \partial z`, omitting `+ z` on the left-hand side when
transforming `Z'' + Z = \partial \Omega / \partial Z` (`\label{ERTBP1}`, `main.tex:70`) under
`Z = \gamma_i z`. `IsLocalERTBPSolution` uses the exact transformed equation
`z'' + z = (1/\gamma_i^2) \partial \Omega / \partial z` (which matches the paper's linearized
equation `\label{non-autonomous_linear_sol}` at `main.tex:165`); see `README.md#formalization-notes`
and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2503_17838

open Set

/-! ### Pulsating-synodic distances and effective potential -/

/-- Squared distance `(X - \mu)^2 + Y^2 + Z^2` to the larger primary at `(\mu, 0, 0)`. -/
def distPrimary1Sq (μ X Y Z : ℝ) : ℝ :=
  (X - μ) ^ 2 + Y ^ 2 + Z ^ 2

theorem distPrimary1Sq_def (μ X Y Z : ℝ) :
    distPrimary1Sq μ X Y Z = (X - μ) ^ 2 + Y ^ 2 + Z ^ 2 := by rfl

@[simp]
theorem distPrimary1Sq_apply (μ X Y Z : ℝ) :
    distPrimary1Sq μ X Y Z = (X - μ) ^ 2 + Y ^ 2 + Z ^ 2 := by rfl

/-- Squared distance `(X + 1 - \mu)^2 + Y^2 + Z^2` to the smaller primary at `(\mu - 1, 0, 0)`. -/
def distPrimary2Sq (μ X Y Z : ℝ) : ℝ :=
  (X + 1 - μ) ^ 2 + Y ^ 2 + Z ^ 2

theorem distPrimary2Sq_def (μ X Y Z : ℝ) :
    distPrimary2Sq μ X Y Z = (X + 1 - μ) ^ 2 + Y ^ 2 + Z ^ 2 := by rfl

@[simp]
theorem distPrimary2Sq_apply (μ X Y Z : ℝ) :
    distPrimary2Sq μ X Y Z = (X + 1 - μ) ^ 2 + Y ^ 2 + Z ^ 2 := by rfl

/-- Instantaneous distance `r_1` from `(X, Y, Z)` to the massive primary at `(\mu, 0, 0)`. -/
noncomputable def distPrimary1 (μ X Y Z : ℝ) : ℝ :=
  Real.sqrt (distPrimary1Sq μ X Y Z)

theorem distPrimary1_def (μ X Y Z : ℝ) :
    distPrimary1 μ X Y Z = Real.sqrt ((X - μ) ^ 2 + Y ^ 2 + Z ^ 2) := by rfl

/-- Instantaneous distance `r_2` from `(X, Y, Z)` to the secondary primary at `(\mu - 1, 0, 0)`. -/
noncomputable def distPrimary2 (μ X Y Z : ℝ) : ℝ :=
  Real.sqrt (distPrimary2Sq μ X Y Z)

theorem distPrimary2_def (μ X Y Z : ℝ) :
    distPrimary2 μ X Y Z = Real.sqrt ((X + 1 - μ) ^ 2 + Y ^ 2 + Z ^ 2) := by rfl

/-- Non-collision condition asserting that `(X, Y, Z)` coincides with neither primary. -/
def AvoidsPrimaries (μ X Y Z : ℝ) : Prop :=
  0 < distPrimary1Sq μ X Y Z ∧ 0 < distPrimary2Sq μ X Y Z

@[simp]
theorem avoidsPrimaries_iff (μ X Y Z : ℝ) :
    AvoidsPrimaries μ X Y Z ↔
      0 < (X - μ) ^ 2 + Y ^ 2 + Z ^ 2 ∧ 0 < (X + 1 - μ) ^ 2 + Y ^ 2 + Z ^ 2 := by rfl

theorem AvoidsPrimaries.distPrimary1_pos {μ X Y Z : ℝ} (h : AvoidsPrimaries μ X Y Z) :
    0 < distPrimary1 μ X Y Z :=
  Real.sqrt_pos.mpr h.1

theorem AvoidsPrimaries.distPrimary2_pos {μ X Y Z : ℝ} (h : AvoidsPrimaries μ X Y Z) :
    0 < distPrimary2 μ X Y Z :=
  Real.sqrt_pos.mpr h.2

@[simp]
theorem distPrimary1_sq {μ X Y Z : ℝ} :
    (distPrimary1 μ X Y Z) ^ 2 = (X - μ) ^ 2 + Y ^ 2 + Z ^ 2 := by
  simp only [distPrimary1, distPrimary1Sq]
  apply Real.sq_sqrt
  positivity

@[simp]
theorem distPrimary2_sq {μ X Y Z : ℝ} :
    (distPrimary2 μ X Y Z) ^ 2 = (X + 1 - μ) ^ 2 + Y ^ 2 + Z ^ 2 := by
  simp only [distPrimary2, distPrimary2Sq]
  apply Real.sq_sqrt
  positivity

/-- Effective potential `\Omega(X, Y, Z, f)` of the spatial ERTBP in pulsating coordinates. -/
noncomputable def ertbpPotential (μ e X Y Z f : ℝ) : ℝ :=
  (1 / (1 + e * Real.cos f)) *
    ((1 / 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) + (1 - μ) / distPrimary1 μ X Y Z +
      μ / distPrimary2 μ X Y Z + (1 / 2) * μ * (1 - μ))

theorem ertbpPotential_def (μ e X Y Z f : ℝ) :
    ertbpPotential μ e X Y Z f =
      (1 / (1 + e * Real.cos f)) *
        ((1 / 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) + (1 - μ) / distPrimary1 μ X Y Z +
          μ / distPrimary2 μ X Y Z + (1 / 2) * μ * (1 - μ)) := by rfl

/-- For `|e| < 1`, the Keplerian pulsating factor `1 + e \cos f` is strictly positive. -/
theorem one_add_ecc_mul_cos_pos {e : ℝ} (he : |e| < 1) (f : ℝ) :
    0 < 1 + e * Real.cos f := by
  have h1 : |e * Real.cos f| < 1 := by
    calc |e * Real.cos f| = |e| * |Real.cos f| := abs_mul e (Real.cos f)
      _ ≤ |e| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one f) (abs_nonneg e)
      _ = |e| := mul_one |e|
      _ < 1 := he
  linarith [(abs_lt.mp h1).1]

/-- At zero eccentricity `e = 0`, `ertbpPotential` reduces to the autonomous CRTBP potential. -/
@[simp]
theorem ertbpPotential_zero_ecc (μ X Y Z f : ℝ) :
    ertbpPotential μ 0 X Y Z f =
      (1 / 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) + (1 - μ) / distPrimary1 μ X Y Z +
        μ / distPrimary2 μ X Y Z + (1 / 2) * μ * (1 - μ) := by
  simp [ertbpPotential]

@[simp]
theorem ertbpPotential_neg_Z (μ e X Y Z f : ℝ) :
    ertbpPotential μ e X Y (-Z) f = ertbpPotential μ e X Y Z f := by
  simp [ertbpPotential, distPrimary1, distPrimary2, distPrimary1Sq, distPrimary2Sq]

@[simp]
theorem ertbpPotential_neg_Y (μ e X Y Z f : ℝ) :
    ertbpPotential μ e X (-Y) Z f = ertbpPotential μ e X Y Z f := by
  simp [ertbpPotential, distPrimary1, distPrimary2, distPrimary1Sq, distPrimary2Sq]

@[simp]
theorem ertbpPotential_neg_f (μ e X Y Z f : ℝ) :
    ertbpPotential μ e X Y Z (-f) = ertbpPotential μ e X Y Z f := by
  simp [ertbpPotential]

private lemma hasDerivAt_inv_sqrt_shifted_sq {c a u : ℝ} (hpos : 0 < (u - c) ^ 2 + a) :
    HasDerivAt (fun x ↦ (Real.sqrt ((x - c) ^ 2 + a))⁻¹)
      (-(u - c) / (Real.sqrt ((u - c) ^ 2 + a)) ^ 3) u := by
  have hinner : HasDerivAt (fun x ↦ (x - c) ^ 2 + a) (2 * (u - c)) u := by
    simpa using (((hasDerivAt_id u).sub_const c).pow 2).add_const a
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt ((x - c) ^ 2 + a))
      ((2 * (u - c)) / (2 * Real.sqrt ((u - c) ^ 2 + a))) u :=
    hinner.sqrt hpos.ne'
  have hne : Real.sqrt ((u - c) ^ 2 + a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinv := hsqrt.inv hne
  refine hinv.congr_deriv ?_
  have hsq : (Real.sqrt ((u - c) ^ 2 + a)) ^ 2 = (u - c) ^ 2 + a := Real.sq_sqrt hpos.le
  have hcube : (Real.sqrt ((u - c) ^ 2 + a)) ^ 3 =
      ((u - c) ^ 2 + a) * Real.sqrt ((u - c) ^ 2 + a) := by
    calc (Real.sqrt ((u - c) ^ 2 + a)) ^ 3
        = (Real.sqrt ((u - c) ^ 2 + a)) ^ 2 * Real.sqrt ((u - c) ^ 2 + a) := by ring
      _ = ((u - c) ^ 2 + a) * Real.sqrt ((u - c) ^ 2 + a) := by rw [hsq]
  rw [hcube]
  field_simp [hne, hpos.ne']
  rw [hsq]

/-- Exact partial derivative of `ertbpPotential` with respect to `X`. -/
theorem hasDerivAt_ertbpPotential_X {μ e X Y Z f : ℝ} (hav : AvoidsPrimaries μ X Y Z) :
    HasDerivAt (fun u ↦ ertbpPotential μ e u Y Z f)
      ((1 / (1 + e * Real.cos f)) *
        (X - (1 - μ) * (X - μ) / (distPrimary1 μ X Y Z) ^ 3 -
          μ * (X + 1 - μ) / (distPrimary2 μ X Y Z) ^ 3)) X := by
  have h1 := hasDerivAt_inv_sqrt_shifted_sq (c := μ) (a := Y ^ 2 + Z ^ 2) (u := X) (by
    have : (X - μ) ^ 2 + (Y ^ 2 + Z ^ 2) = distPrimary1Sq μ X Y Z := by
      simp [distPrimary1Sq]; ring
    rw [this]; exact hav.1)
  have h2 : HasDerivAt (fun u ↦ (Real.sqrt ((u + 1 - μ) ^ 2 + (Y ^ 2 + Z ^ 2)))⁻¹)
      (-(X + 1 - μ) / (Real.sqrt ((X + 1 - μ) ^ 2 + (Y ^ 2 + Z ^ 2))) ^ 3) X := by
    have h2' := hasDerivAt_inv_sqrt_shifted_sq (c := μ - 1) (a := Y ^ 2 + Z ^ 2) (u := X) (by
      have : (X - (μ - 1)) ^ 2 + (Y ^ 2 + Z ^ 2) = distPrimary2Sq μ X Y Z := by
        simp [distPrimary2Sq]; ring
      rw [this]; exact hav.2)
    have hfun : (fun u ↦ (Real.sqrt ((u + 1 - μ) ^ 2 + (Y ^ 2 + Z ^ 2)))⁻¹) =
        fun u ↦ (Real.sqrt ((u - (μ - 1)) ^ 2 + (Y ^ 2 + Z ^ 2)))⁻¹ := by
      ext u; congr 2; ring
    rw [hfun]
    refine h2'.congr_deriv ?_
    have : X - (μ - 1) = X + 1 - μ := by ring
    rw [this]
  have hquad : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (u ^ 2 + Y ^ 2 + Z ^ 2)) X X := by
    have hq : HasDerivAt (fun u ↦ u ^ 2 + (Y ^ 2 + Z ^ 2)) (2 * X) X := by
      simpa using ((hasDerivAt_id X).pow 2).add_const (Y ^ 2 + Z ^ 2)
    have hq' := hq.const_mul (1 / 2 : ℝ)
    have hfun : (fun u ↦ (1 / 2 : ℝ) * (u ^ 2 + Y ^ 2 + Z ^ 2)) =
        fun u ↦ (1 / 2 : ℝ) * (u ^ 2 + (Y ^ 2 + Z ^ 2)) := by ext u; ring
    rw [hfun]
    exact hq'.congr_deriv (by ring)
  have hsum := ((hquad.add (h1.const_mul (1 - μ))).add (h2.const_mul μ)).add_const
    ((1 / 2) * μ * (1 - μ))
  have htot := hsum.const_mul (1 / (1 + e * Real.cos f))
  have hfun : (fun u ↦ ertbpPotential μ e u Y Z f) =
      fun u ↦ (1 / (1 + e * Real.cos f)) *
        (((1 / 2 : ℝ) * (u ^ 2 + Y ^ 2 + Z ^ 2) +
            (1 - μ) * (Real.sqrt ((u - μ) ^ 2 + (Y ^ 2 + Z ^ 2)))⁻¹ +
            μ * (Real.sqrt ((u + 1 - μ) ^ 2 + (Y ^ 2 + Z ^ 2)))⁻¹) +
          (1 / 2) * μ * (1 - μ)) := by
    ext u
    simp only [ertbpPotential, distPrimary1, distPrimary2, distPrimary1Sq, distPrimary2Sq,
      div_eq_mul_inv, add_assoc]
  rw [hfun]
  refine htot.congr_deriv ?_
  simp only [distPrimary1, distPrimary2, distPrimary1Sq, distPrimary2Sq, add_assoc]
  ring

/-- Exact partial derivative of `ertbpPotential` with respect to `Y`. -/
theorem hasDerivAt_ertbpPotential_Y {μ e X Y Z f : ℝ} (hav : AvoidsPrimaries μ X Y Z) :
    HasDerivAt (fun v ↦ ertbpPotential μ e X v Z f)
      ((1 / (1 + e * Real.cos f)) *
        (Y - (1 - μ) * Y / (distPrimary1 μ X Y Z) ^ 3 -
          μ * Y / (distPrimary2 μ X Y Z) ^ 3)) Y := by
  have h1 := hasDerivAt_inv_sqrt_shifted_sq (c := 0) (a := (X - μ) ^ 2 + Z ^ 2) (u := Y) (by
    have : (Y - 0) ^ 2 + ((X - μ) ^ 2 + Z ^ 2) = distPrimary1Sq μ X Y Z := by
      simp [distPrimary1Sq]; ring
    rw [this]; exact hav.1)
  have h2 := hasDerivAt_inv_sqrt_shifted_sq (c := 0) (a := (X + 1 - μ) ^ 2 + Z ^ 2) (u := Y) (by
    have : (Y - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Z ^ 2) = distPrimary2Sq μ X Y Z := by
      simp [distPrimary2Sq]; ring
    rw [this]; exact hav.2)
  have hquad : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * (X ^ 2 + v ^ 2 + Z ^ 2)) Y Y := by
    have hq : HasDerivAt (fun v ↦ v ^ 2 + (X ^ 2 + Z ^ 2)) (2 * Y) Y := by
      simpa using ((hasDerivAt_id Y).pow 2).add_const (X ^ 2 + Z ^ 2)
    have hq' := hq.const_mul (1 / 2 : ℝ)
    have hfun : (fun v ↦ (1 / 2 : ℝ) * (X ^ 2 + v ^ 2 + Z ^ 2)) =
        fun v ↦ (1 / 2 : ℝ) * (v ^ 2 + (X ^ 2 + Z ^ 2)) := by ext v; ring
    rw [hfun]
    exact hq'.congr_deriv (by ring)
  have hsum := ((hquad.add (h1.const_mul (1 - μ))).add (h2.const_mul μ)).add_const
    ((1 / 2) * μ * (1 - μ))
  have htot := hsum.const_mul (1 / (1 + e * Real.cos f))
  have hfun : (fun v ↦ ertbpPotential μ e X v Z f) =
      fun v ↦ (1 / (1 + e * Real.cos f)) *
        (((1 / 2 : ℝ) * (X ^ 2 + v ^ 2 + Z ^ 2) +
            (1 - μ) * (Real.sqrt ((v - 0) ^ 2 + ((X - μ) ^ 2 + Z ^ 2)))⁻¹ +
            μ * (Real.sqrt ((v - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Z ^ 2)))⁻¹) +
          (1 / 2) * μ * (1 - μ)) := by
    ext v
    simp only [ertbpPotential, distPrimary1, distPrimary2, distPrimary1Sq, distPrimary2Sq,
      div_eq_mul_inv]
    have e1 : (X - μ) ^ 2 + v ^ 2 + Z ^ 2 = (v - 0) ^ 2 + ((X - μ) ^ 2 + Z ^ 2) := by ring
    have e2 : (X + 1 - μ) ^ 2 + v ^ 2 + Z ^ 2 = (v - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Z ^ 2) := by ring
    rw [e1, e2]
  rw [hfun]
  refine htot.congr_deriv ?_
  have ha1 : (Y - 0) ^ 2 + ((X - μ) ^ 2 + Z ^ 2) = distPrimary1Sq μ X Y Z := by
    simp [distPrimary1Sq]; ring
  have ha2 : (Y - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Z ^ 2) = distPrimary2Sq μ X Y Z := by
    simp [distPrimary2Sq]; ring
  rw [ha1, ha2]
  simp only [distPrimary1, distPrimary2, sub_zero]
  ring

/-- Exact partial derivative of `ertbpPotential` with respect to `Z`. -/
theorem hasDerivAt_ertbpPotential_Z {μ e X Y Z f : ℝ} (hav : AvoidsPrimaries μ X Y Z) :
    HasDerivAt (fun w ↦ ertbpPotential μ e X Y w f)
      ((1 / (1 + e * Real.cos f)) *
        (Z - (1 - μ) * Z / (distPrimary1 μ X Y Z) ^ 3 -
          μ * Z / (distPrimary2 μ X Y Z) ^ 3)) Z := by
  have h1 := hasDerivAt_inv_sqrt_shifted_sq (c := 0) (a := (X - μ) ^ 2 + Y ^ 2) (u := Z) (by
    have : (Z - 0) ^ 2 + ((X - μ) ^ 2 + Y ^ 2) = distPrimary1Sq μ X Y Z := by
      simp [distPrimary1Sq]; ring
    rw [this]; exact hav.1)
  have h2 := hasDerivAt_inv_sqrt_shifted_sq (c := 0) (a := (X + 1 - μ) ^ 2 + Y ^ 2) (u := Z) (by
    have : (Z - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Y ^ 2) = distPrimary2Sq μ X Y Z := by
      simp [distPrimary2Sq]; ring
    rw [this]; exact hav.2)
  have hquad : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * (X ^ 2 + Y ^ 2 + w ^ 2)) Z Z := by
    have hq : HasDerivAt (fun w ↦ (X ^ 2 + Y ^ 2) + w ^ 2) (2 * Z) Z := by
      simpa using ((hasDerivAt_id Z).pow 2).const_add (X ^ 2 + Y ^ 2)
    have hq' := hq.const_mul (1 / 2 : ℝ)
    have hfun : (fun w ↦ (1 / 2 : ℝ) * (X ^ 2 + Y ^ 2 + w ^ 2)) =
        fun w ↦ (1 / 2 : ℝ) * ((X ^ 2 + Y ^ 2) + w ^ 2) := by ext w; ring
    rw [hfun]
    exact hq'.congr_deriv (by ring)
  have hsum := ((hquad.add (h1.const_mul (1 - μ))).add (h2.const_mul μ)).add_const
    ((1 / 2) * μ * (1 - μ))
  have htot := hsum.const_mul (1 / (1 + e * Real.cos f))
  have hfun : (fun w ↦ ertbpPotential μ e X Y w f) =
      fun w ↦ (1 / (1 + e * Real.cos f)) *
        (((1 / 2 : ℝ) * (X ^ 2 + Y ^ 2 + w ^ 2) +
            (1 - μ) * (Real.sqrt ((w - 0) ^ 2 + ((X - μ) ^ 2 + Y ^ 2)))⁻¹ +
            μ * (Real.sqrt ((w - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Y ^ 2)))⁻¹) +
          (1 / 2) * μ * (1 - μ)) := by
    ext w
    simp only [ertbpPotential, distPrimary1, distPrimary2, distPrimary1Sq, distPrimary2Sq,
      div_eq_mul_inv]
    have e1 : (X - μ) ^ 2 + Y ^ 2 + w ^ 2 = (w - 0) ^ 2 + ((X - μ) ^ 2 + Y ^ 2) := by ring
    have e2 : (X + 1 - μ) ^ 2 + Y ^ 2 + w ^ 2 = (w - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Y ^ 2) := by ring
    rw [e1, e2]
  rw [hfun]
  refine htot.congr_deriv ?_
  have ha1 : (Z - 0) ^ 2 + ((X - μ) ^ 2 + Y ^ 2) = distPrimary1Sq μ X Y Z := by
    simp [distPrimary1Sq]; ring
  have ha2 : (Z - 0) ^ 2 + ((X + 1 - μ) ^ 2 + Y ^ 2) = distPrimary2Sq μ X Y Z := by
    simp [distPrimary2Sq]; ring
  rw [ha1, ha2]
  simp only [distPrimary1, distPrimary2, sub_zero]
  ring

/-! ### Governing differential equations and symmetries (`S_1, S_2, S_3`) -/

/-- Governing second-order differential equations of the spatial ERTBP in the
pulsating-synodic frame with independent variable true anomaly `f`. -/
structure IsERTBPSolution (μ e : ℝ) (X Y Z : ℝ → ℝ) : Prop where
  /-- The trajectory avoids collisions with both primaries at every true anomaly `f`. -/
  avoids : ∀ f, AvoidsPrimaries μ (X f) (Y f) (Z f)
  /-- Coordinate `X` is differentiable on `\mathbb{R}`. -/
  diff_X : Differentiable ℝ X
  /-- Coordinate `Y` is differentiable on `\mathbb{R}`. -/
  diff_Y : Differentiable ℝ Y
  /-- Coordinate `Z` is differentiable on `\mathbb{R}`. -/
  diff_Z : Differentiable ℝ Z
  /-- First derivative `X'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_X : Differentiable ℝ (deriv X)
  /-- First derivative `Y'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_Y : Differentiable ℝ (deriv Y)
  /-- First derivative `Z'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_Z : Differentiable ℝ (deriv Z)
  /-- First governing equation `X'' - 2 Y' = \partial \Omega / \partial X`. -/
  eq_X : ∀ f, deriv (deriv X) f - 2 * deriv Y f =
    deriv (fun u ↦ ertbpPotential μ e u (Y f) (Z f) f) (X f)
  /-- Second governing equation `Y'' + 2 X' = \partial \Omega / \partial Y`. -/
  eq_Y : ∀ f, deriv (deriv Y) f + 2 * deriv X f =
    deriv (fun v ↦ ertbpPotential μ e (X f) v (Z f) f) (Y f)
  /-- Third governing equation `Z'' + Z = \partial \Omega / \partial Z`. -/
  eq_Z : ∀ f, deriv (deriv Z) f + Z f =
    deriv (fun w ↦ ertbpPotential μ e (X f) (Y f) w f) (Z f)

/-- Extended phase-space reflection `S_1` across `(X, Y)`. -/
def symS1State (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (f, X, Y, Z, dX, dY, dZ) := p
  (f, X, Y, -Z, dX, dY, -dZ)

@[simp]
theorem symS1State_apply (f X Y Z dX dY dZ : ℝ) :
    symS1State (f, X, Y, Z, dX, dY, dZ) = (f, X, Y, -Z, dX, dY, -dZ) := by rfl

/-- Extended phase-space time-reversal reflection `S_2` across `(X, Z)`. -/
def symS2State (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (f, X, Y, Z, dX, dY, dZ) := p
  (-f, X, -Y, Z, -dX, dY, -dZ)

@[simp]
theorem symS2State_apply (f X Y Z dX dY dZ : ℝ) :
    symS2State (f, X, Y, Z, dX, dY, dZ) = (-f, X, -Y, Z, -dX, dY, -dZ) := by rfl

/-- Composed phase-space symmetry `S_3 = S_1 \circ S_2`. -/
def symS3State (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (f, X, Y, Z, dX, dY, dZ) := p
  (-f, X, -Y, -Z, -dX, dY, dZ)

@[simp]
theorem symS3State_apply (f X Y Z dX dY dZ : ℝ) :
    symS3State (f, X, Y, Z, dX, dY, dZ) = (-f, X, -Y, -Z, -dX, dY, dZ) := by rfl

/-- `S_3` is the direct composition of `S_1` and `S_2` in either order. -/
theorem symS3State_eq_comp :
    symS3State = symS1State ∘ symS2State ∧ symS3State = symS2State ∘ symS1State := by
  constructor <;>
  · ext ⟨f, X, Y, Z, dX, dY, dZ⟩ <;> simp [symS1State, symS2State, symS3State]

theorem symS1State_involutive : Function.Involutive symS1State := by
  intro ⟨f, X, Y, Z, dX, dY, dZ⟩
  simp [symS1State]

theorem symS2State_involutive : Function.Involutive symS2State := by
  intro ⟨f, X, Y, Z, dX, dY, dZ⟩
  simp [symS2State]

theorem symS3State_involutive : Function.Involutive symS3State := by
  intro ⟨f, X, Y, Z, dX, dY, dZ⟩
  simp [symS3State]

private lemma deriv_comp_neg_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (f : ℝ) :
    deriv (fun t ↦ g (-t)) f = -deriv g (-f) := by
  have h : HasDerivAt (fun t ↦ g (-t)) (deriv g (-f) * (-1)) f :=
    (hg (-f)).hasDerivAt.comp f (hasDerivAt_id f).neg
  simpa using h.deriv

private lemma deriv_comp_neg_eq {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    deriv (fun t ↦ g (-t)) = fun f ↦ -deriv g (-f) := by
  ext f
  exact deriv_comp_neg_apply hg f

private lemma deriv_neg_fun {g : ℝ → ℝ} (hg : Differentiable ℝ g) (f : ℝ) :
    deriv (fun t ↦ -g t) f = -deriv g f :=
  (hg f).hasDerivAt.neg.deriv

private lemma deriv_neg_comp_neg_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (f : ℝ) :
    deriv (fun t ↦ -g (-t)) f = deriv g (-f) := by
  have hcomp : Differentiable ℝ (fun t ↦ g (-t)) := hg.comp differentiable_neg
  rw [deriv_neg_fun hcomp f, deriv_comp_neg_apply hg f, neg_neg]

private lemma deriv_deriv_comp_neg_apply {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hdg : Differentiable ℝ (deriv g)) (f : ℝ) :
    deriv (deriv (fun t ↦ g (-t))) f = deriv (deriv g) (-f) := by
  rw [deriv_comp_neg_eq hg, deriv_neg_comp_neg_apply hdg f]

/-- Reflection `S_1 : (X, Y, Z) \mapsto (X, Y, -Z)` preserves solutions of the spatial ERTBP. -/
theorem IsERTBPSolution.symS1 {μ e : ℝ} {X Y Z : ℝ → ℝ}
    (hsol : IsERTBPSolution μ e X Y Z) :
    IsERTBPSolution μ e X Y (fun f ↦ -Z f) where
  avoids f := by
    obtain ⟨h1, h2⟩ := hsol.avoids f
    exact ⟨by simpa [distPrimary1Sq] using h1, by simpa [distPrimary2Sq] using h2⟩
  diff_X := hsol.diff_X
  diff_Y := hsol.diff_Y
  diff_Z := hsol.diff_Z.neg
  diff_deriv_X := hsol.diff_deriv_X
  diff_deriv_Y := hsol.diff_deriv_Y
  diff_deriv_Z := by
    have hneg : deriv (fun f ↦ -Z f) = fun f ↦ -deriv Z f := by
      ext f; exact deriv_neg_fun hsol.diff_Z f
    rw [hneg]
    exact hsol.diff_deriv_Z.neg
  eq_X f := by
    simpa [ertbpPotential_neg_Z] using hsol.eq_X f
  eq_Y f := by
    simpa [ertbpPotential_neg_Z] using hsol.eq_Y f
  eq_Z f := by
    have hneg : deriv (fun t ↦ -Z t) = fun t ↦ -deriv Z t := by
      ext t; exact deriv_neg_fun hsol.diff_Z t
    rw [hneg, deriv_neg_fun hsol.diff_deriv_Z f]
    have hd : deriv (fun w ↦ ertbpPotential μ e (X f) (Y f) w f) (-Z f) =
        -deriv (fun w ↦ ertbpPotential μ e (X f) (Y f) w f) (Z f) := by
      have hbase := hasDerivAt_ertbpPotential_Z (μ := μ) (e := e) (f := f) (hsol.avoids f)
      have hcomp := HasDerivAt.comp_of_eq (-Z f) hbase (hasDerivAt_id (-Z f)).neg (by simp)
      have hfun : (fun w ↦ ertbpPotential μ e (X f) (Y f) w f) =
          ((fun w ↦ ertbpPotential μ e (X f) (Y f) w f) ∘ (-id)) := by
        ext w; simp [ertbpPotential_neg_Z]
      rw [hbase.deriv]
      nth_rw 1 [hfun]
      rw [hcomp.deriv]
      ring
    linarith [hsol.eq_Z f]

/-- Equivalence form of `S_1`-symmetry invariance for the spatial ERTBP. -/
theorem isERTBPSolution_symS1_iff (μ e : ℝ) (X Y Z : ℝ → ℝ) :
    IsERTBPSolution μ e X Y (fun f ↦ -Z f) ↔ IsERTBPSolution μ e X Y Z :=
  ⟨fun h ↦ by simpa using h.symS1, fun h ↦ h.symS1⟩

/-- Time-reversal reflection `S_2 : (X(f), Y(f), Z(f)) \mapsto (X(-f), -Y(-f), Z(-f))`
preserves solutions of the spatial ERTBP. -/
theorem IsERTBPSolution.symS2 {μ e : ℝ} {X Y Z : ℝ → ℝ}
    (hsol : IsERTBPSolution μ e X Y Z) :
    IsERTBPSolution μ e (fun f ↦ X (-f)) (fun f ↦ -Y (-f)) (fun f ↦ Z (-f)) where
  avoids f := by
    obtain ⟨h1, h2⟩ := hsol.avoids (-f)
    exact ⟨by simpa [distPrimary1Sq] using h1, by simpa [distPrimary2Sq] using h2⟩
  diff_X := hsol.diff_X.comp differentiable_neg
  diff_Y := (hsol.diff_Y.comp differentiable_neg).neg
  diff_Z := hsol.diff_Z.comp differentiable_neg
  diff_deriv_X := by
    rw [deriv_comp_neg_eq hsol.diff_X]
    exact (hsol.diff_deriv_X.comp differentiable_neg).neg
  diff_deriv_Y := by
    have hy : deriv (fun f ↦ -Y (-f)) = fun f ↦ deriv Y (-f) := by
      ext f; exact deriv_neg_comp_neg_apply hsol.diff_Y f
    rw [hy]
    exact hsol.diff_deriv_Y.comp differentiable_neg
  diff_deriv_Z := by
    rw [deriv_comp_neg_eq hsol.diff_Z]
    exact (hsol.diff_deriv_Z.comp differentiable_neg).neg
  eq_X f := by
    rw [deriv_deriv_comp_neg_apply hsol.diff_X hsol.diff_deriv_X f,
      deriv_neg_comp_neg_apply hsol.diff_Y f]
    simpa [ertbpPotential_neg_Y, ertbpPotential_neg_f] using hsol.eq_X (-f)
  eq_Y f := by
    have hy2 : deriv (deriv (fun t ↦ -Y (-t))) f = -deriv (deriv Y) (-f) := by
      have hy1 : deriv (fun t ↦ -Y (-t)) = fun t ↦ deriv Y (-t) := by
        ext t; exact deriv_neg_comp_neg_apply hsol.diff_Y t
      rw [hy1, deriv_comp_neg_apply hsol.diff_deriv_Y f]
    rw [hy2, deriv_comp_neg_apply hsol.diff_X f]
    have hd : deriv (fun v ↦ ertbpPotential μ e (X (-f)) v (Z (-f)) f) (-Y (-f)) =
        -deriv (fun v ↦ ertbpPotential μ e (X (-f)) v (Z (-f)) (-f)) (Y (-f)) := by
      have hbase := hasDerivAt_ertbpPotential_Y (μ := μ) (e := e) (f := -f) (hsol.avoids (-f))
      have hcomp := HasDerivAt.comp_of_eq (-Y (-f)) hbase (hasDerivAt_id (-Y (-f))).neg (by simp)
      have hfun : (fun v ↦ ertbpPotential μ e (X (-f)) v (Z (-f)) f) =
          ((fun v ↦ ertbpPotential μ e (X (-f)) v (Z (-f)) (-f)) ∘ (-id)) := by
        ext v; simp [ertbpPotential_neg_Y, ertbpPotential_neg_f]
      rw [hbase.deriv, hfun, hcomp.deriv]
      ring
    rw [hd]
    linarith [hsol.eq_Y (-f)]
  eq_Z f := by
    rw [deriv_deriv_comp_neg_apply hsol.diff_Z hsol.diff_deriv_Z f]
    simpa [ertbpPotential_neg_Y, ertbpPotential_neg_f] using hsol.eq_Z (-f)

/-- Equivalence form of `S_2`-symmetry invariance for the spatial ERTBP. -/
theorem isERTBPSolution_symS2_iff (μ e : ℝ) (X Y Z : ℝ → ℝ) :
    IsERTBPSolution μ e (fun f ↦ X (-f)) (fun f ↦ -Y (-f)) (fun f ↦ Z (-f)) ↔
      IsERTBPSolution μ e X Y Z :=
  ⟨fun h ↦ by simpa using h.symS2, fun h ↦ h.symS2⟩

/-- Composed symmetry `S_3 = S_1 \circ S_2` preserves solutions of the spatial ERTBP. -/
theorem IsERTBPSolution.symS3 {μ e : ℝ} {X Y Z : ℝ → ℝ}
    (hsol : IsERTBPSolution μ e X Y Z) :
    IsERTBPSolution μ e (fun f ↦ X (-f)) (fun f ↦ -Y (-f)) (fun f ↦ -Z (-f)) :=
  hsol.symS2.symS1

/-- Equivalence form of `S_3`-symmetry invariance for the spatial ERTBP. -/
theorem isERTBPSolution_symS3_iff (μ e : ℝ) (X Y Z : ℝ → ℝ) :
    IsERTBPSolution μ e (fun f ↦ X (-f)) (fun f ↦ -Y (-f)) (fun f ↦ -Z (-f)) ↔
      IsERTBPSolution μ e X Y Z :=
  ⟨fun h ↦ by simpa using h.symS3, fun h ↦ h.symS3⟩

/-! ### Collinear libration points and Euler's quintic equations -/

/-- Index labeling the three collinear libration points `L_1, L_2, L_3`. -/
inductive LibrationIndex : Type
  /-- Interior collinear libration point `L_1` between the two primaries. -/
  | L1
  /-- Exterior collinear libration point `L_2` beyond the smaller primary. -/
  | L2
  /-- Exterior collinear libration point `L_3` beyond the larger primary. -/
  | L3
  deriving DecidableEq, Repr

/-- Euler's quintic polynomial determining `\gamma_i` for `L_i`. -/
def eulerQuintic (idx : LibrationIndex) (μ γ : ℝ) : ℝ :=
  match idx with
  | .L1 => γ ^ 5 - (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 + 2 * μ * γ - μ
  | .L2 => γ ^ 5 + (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 - 2 * μ * γ - μ
  | .L3 => γ ^ 5 + (2 + μ) * γ ^ 4 + (1 + 2 * μ) * γ ^ 3 -
      (1 - μ) * γ ^ 2 - 2 * (1 - μ) * γ - (1 - μ)

@[simp]
theorem eulerQuintic_L1 (μ γ : ℝ) :
    eulerQuintic .L1 μ γ =
      γ ^ 5 - (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 + 2 * μ * γ - μ := by rfl

@[simp]
theorem eulerQuintic_L2 (μ γ : ℝ) :
    eulerQuintic .L2 μ γ =
      γ ^ 5 + (3 - μ) * γ ^ 4 + (3 - 2 * μ) * γ ^ 3 - μ * γ ^ 2 - 2 * μ * γ - μ := by rfl

@[simp]
theorem eulerQuintic_L3 (μ γ : ℝ) :
    eulerQuintic .L3 μ γ =
      γ ^ 5 + (2 + μ) * γ ^ 4 + (1 + 2 * μ) * γ ^ 3 -
        (1 - μ) * γ ^ 2 - 2 * (1 - μ) * γ - (1 - μ) := by rfl

private lemma eulerQuintic_L1_ge_one_pos {μ γ : ℝ} (hμ : μ ∈ Ioo 0 1) (hγ : 1 ≤ γ) :
    0 < eulerQuintic .L1 μ γ := by
  rcases hμ with ⟨hμ0, hμ1⟩
  have ht : 0 ≤ γ - 1 := sub_nonneg.mpr hγ
  have hid : eulerQuintic .L1 μ γ =
      (γ - 1) ^ 2 * (((γ - 1) + μ) * γ ^ 2 - μ) + (1 - μ) * γ ^ 2 := by
    simp only [eulerQuintic_L1]; ring
  rw [hid]
  have h1 : 0 ≤ ((γ - 1) + μ) * γ ^ 2 - μ := by
    have hγ2 : 1 ≤ γ ^ 2 := by nlinarith
    nlinarith
  have h2 : 0 < (1 - μ) * γ ^ 2 := by nlinarith
  nlinarith [sq_nonneg (γ - 1)]

private lemma eulerQuintic_L1_factor {μ γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : 1 - γ ≠ 0) :
    eulerQuintic .L1 μ γ =
      γ ^ 2 * (1 - γ) ^ 2 * ((γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2) := by
  simp only [eulerQuintic_L1]
  field_simp [hγ0, hγ1]
  ring

private lemma eulerQuintic_L2_factor {μ γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : 1 + γ ≠ 0) :
    eulerQuintic .L2 μ γ =
      γ ^ 2 * (1 + γ) ^ 2 * ((γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2) := by
  simp only [eulerQuintic_L2]
  field_simp [hγ0, hγ1]
  ring

private lemma eulerQuintic_L3_factor {μ γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : 1 + γ ≠ 0) :
    eulerQuintic .L3 μ γ =
      γ ^ 2 * (1 + γ) ^ 2 * ((γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2) := by
  simp only [eulerQuintic_L3]
  field_simp [hγ0, hγ1]
  ring

/-- For every mass ratio `\mu \in (0, 1)` and each collinear index `L_1, L_2, L_3`, Euler's quintic
admits a unique positive root. -/
theorem existsUnique_pos_eulerQuintic_root (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    ∃! γ : ℝ, 0 < γ ∧ eulerQuintic idx μ γ = 0 := by
  rcases hμ with ⟨hμ0, hμ1⟩
  have hcont : Continuous (eulerQuintic idx μ) := by
    cases idx <;>
    · change Continuous (fun γ ↦ eulerQuintic _ μ γ)
      simp only [eulerQuintic_L1, eulerQuintic_L2, eulerQuintic_L3]
      fun_prop
  cases idx with
  | L1 =>
    have h0 : eulerQuintic .L1 μ 0 < 0 := by simp [eulerQuintic, hμ0]
    have h1 : 0 < eulerQuintic .L1 μ 1 := by
      simp only [eulerQuintic_L1]; linarith
    have hex : ∃ γ ∈ Icc (0 : ℝ) 1, eulerQuintic .L1 μ γ = 0 :=
      intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0.le, h1.le⟩
    rcases hex with ⟨γ₀, ⟨hγ₀_ge, hγ₀_le⟩, hroot⟩
    have hγ₀_pos : 0 < γ₀ := lt_of_le_of_ne hγ₀_ge (fun h ↦ by subst h; linarith)
    refine ⟨γ₀, ⟨hγ₀_pos, hroot⟩, ?_⟩
    rintro γ₁ ⟨hγ₁_pos, hroot₁⟩
    have hγ₀_lt1 : γ₀ < 1 := lt_of_le_of_ne hγ₀_le (fun h ↦ by subst h; linarith)
    have hγ₁_lt1 : γ₁ < 1 := by
      by_contra hge
      linarith [eulerQuintic_L1_ge_one_pos ⟨hμ0, hμ1⟩ (not_lt.mp hge)]
    let g : ℝ → ℝ := fun γ ↦ (γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2
    have hg0 : g γ₀ = 0 := by
      have hf := eulerQuintic_L1_factor (μ := μ) hγ₀_pos.ne' (sub_pos.mpr hγ₀_lt1).ne'
      rw [hroot] at hf
      have hnz : γ₀ ^ 2 * (1 - γ₀) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hγ₀_pos.ne') (pow_ne_zero 2 (sub_pos.mpr hγ₀_lt1).ne')
      exact (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hg1 : g γ₁ = 0 := by
      have hf := eulerQuintic_L1_factor (μ := μ) hγ₁_pos.ne' (sub_pos.mpr hγ₁_lt1).ne'
      rw [hroot₁] at hf
      have hnz : γ₁ ^ 2 * (1 - γ₁) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hγ₁_pos.ne') (pow_ne_zero 2 (sub_pos.mpr hγ₁_lt1).ne')
      exact (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hmono : StrictMonoOn g (Ioo 0 1) := by
      intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
      have hsub1 : (1 - a) ^ 2 > (1 - b) ^ 2 := by nlinarith
      have hdiv1 : (1 - μ) / (1 - a) ^ 2 < (1 - μ) / (1 - b) ^ 2 :=
        div_lt_div_of_pos_left (by linarith) (sq_pos_of_pos (by linarith)) hsub1
      have hsub2 : a ^ 2 < b ^ 2 := by nlinarith
      have hdiv2 : μ / b ^ 2 < μ / a ^ 2 :=
        div_lt_div_of_pos_left hμ0 (sq_pos_of_pos ha0) hsub2
      dsimp [g]
      linarith
    exact hmono.injOn ⟨hγ₁_pos, hγ₁_lt1⟩ ⟨hγ₀_pos, hγ₀_lt1⟩ (hg1.trans hg0.symm)
  | L2 =>
    have h0 : eulerQuintic .L2 μ 0 < 0 := by simp [eulerQuintic, hμ0]
    have h2 : 0 < eulerQuintic .L2 μ 2 := by
      simp only [eulerQuintic_L2]; linarith
    have hex : ∃ γ ∈ Icc (0 : ℝ) 2, eulerQuintic .L2 μ γ = 0 :=
      intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨h0.le, h2.le⟩
    rcases hex with ⟨γ₀, ⟨hγ₀_ge, _⟩, hroot⟩
    have hγ₀_pos : 0 < γ₀ := lt_of_le_of_ne hγ₀_ge (fun h ↦ by subst h; linarith)
    refine ⟨γ₀, ⟨hγ₀_pos, hroot⟩, ?_⟩
    rintro γ₁ ⟨hγ₁_pos, hroot₁⟩
    let g : ℝ → ℝ := fun γ ↦ (γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2
    have hg0 : g γ₀ = 0 := by
      have hf := eulerQuintic_L2_factor (μ := μ) hγ₀_pos.ne' (by linarith)
      rw [hroot] at hf
      have hnz : γ₀ ^ 2 * (1 + γ₀) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hg1 : g γ₁ = 0 := by
      have hf := eulerQuintic_L2_factor (μ := μ) hγ₁_pos.ne' (by linarith)
      rw [hroot₁] at hf
      have hnz : γ₁ ^ 2 * (1 + γ₁) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hmono : StrictMonoOn g (Ioi 0) := by
      intro a (ha0 : 0 < a) b (hb0 : 0 < b) hab
      have hdiv1 : (1 - μ) / (1 + b) ^ 2 < (1 - μ) / (1 + a) ^ 2 :=
        div_lt_div_of_pos_left (by linarith) (by positivity) (by nlinarith)
      have hdiv2 : μ / b ^ 2 < μ / a ^ 2 :=
        div_lt_div_of_pos_left hμ0 (by positivity) (by nlinarith)
      dsimp [g]
      linarith
    exact hmono.injOn hγ₁_pos hγ₀_pos (hg1.trans hg0.symm)
  | L3 =>
    have h0 : eulerQuintic .L3 μ 0 < 0 := by
      simp only [eulerQuintic_L3]; linarith
    have h1 : 0 < eulerQuintic .L3 μ 1 := by
      simp only [eulerQuintic_L3]; linarith
    have hex : ∃ γ ∈ Icc (0 : ℝ) 1, eulerQuintic .L3 μ γ = 0 :=
      intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0.le, h1.le⟩
    rcases hex with ⟨γ₀, ⟨hγ₀_ge, _⟩, hroot⟩
    have hγ₀_pos : 0 < γ₀ := lt_of_le_of_ne hγ₀_ge (fun h ↦ by subst h; linarith)
    refine ⟨γ₀, ⟨hγ₀_pos, hroot⟩, ?_⟩
    rintro γ₁ ⟨hγ₁_pos, hroot₁⟩
    let g : ℝ → ℝ := fun γ ↦ (γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2
    have hg0 : g γ₀ = 0 := by
      have hf := eulerQuintic_L3_factor (μ := μ) hγ₀_pos.ne' (by linarith)
      rw [hroot] at hf
      have hnz : γ₀ ^ 2 * (1 + γ₀) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hg1 : g γ₁ = 0 := by
      have hf := eulerQuintic_L3_factor (μ := μ) hγ₁_pos.ne' (by linarith)
      rw [hroot₁] at hf
      have hnz : γ₁ ^ 2 * (1 + γ₁) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hmono : StrictMonoOn g (Ioi 0) := by
      intro a (ha0 : 0 < a) b (hb0 : 0 < b) hab
      have hdiv1 : (1 - μ) / b ^ 2 < (1 - μ) / a ^ 2 :=
        div_lt_div_of_pos_left (by linarith) (by positivity) (by nlinarith)
      have hdiv2 : μ / (1 + b) ^ 2 < μ / (1 + a) ^ 2 :=
        div_lt_div_of_pos_left hμ0 (by positivity) (by nlinarith)
      dsimp [g]
      linarith
    exact hmono.injOn hγ₁_pos hγ₀_pos (hg1.trans hg0.symm)

/-- Distance `\gamma_i(\mu)` from collinear libration point `L_i` to its closest primary for
`\mu \in (0, 1)`, defaulting to `0` outside `(0, 1)`. -/
noncomputable def librationDist (idx : LibrationIndex) (μ : ℝ) : ℝ :=
  if hμ : μ ∈ Ioo 0 1 then (existsUnique_pos_eulerQuintic_root idx hμ).choose else 0

theorem librationDist_pos (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    0 < librationDist idx μ := by
  simp only [librationDist, hμ, ↓reduceDIte]
  exact (existsUnique_pos_eulerQuintic_root idx hμ).choose_spec.1.1

theorem eulerQuintic_librationDist (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    eulerQuintic idx μ (librationDist idx μ) = 0 := by
  simp only [librationDist, hμ, ↓reduceDIte]
  exact (existsUnique_pos_eulerQuintic_root idx hμ).choose_spec.1.2

theorem eq_librationDist_of_eulerQuintic_eq_zero {idx : LibrationIndex} {μ γ : ℝ}
    (hμ : μ ∈ Ioo 0 1) (hγ : 0 < γ) (hroot : eulerQuintic idx μ γ = 0) :
    γ = librationDist idx μ := by
  simp only [librationDist, hμ, ↓reduceDIte]
  exact (existsUnique_pos_eulerQuintic_root idx hμ).choose_spec.2 γ ⟨hγ, hroot⟩

theorem librationDist_L1_lt_one {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    librationDist .L1 μ < 1 := by
  by_contra hge
  have hpos := eulerQuintic_L1_ge_one_pos hμ (not_lt.mp hge)
  rw [eulerQuintic_librationDist .L1 hμ] at hpos
  exact lt_irrefl 0 hpos

theorem librationDist_L3_lt_one {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    librationDist .L3 μ < 1 := by
  rcases hμ with ⟨hμ0, hμ1⟩
  by_contra hge
  have hγ1 : 1 ≤ librationDist .L3 μ := not_lt.mp hge
  have hγpos : 0 < librationDist .L3 μ := librationDist_pos .L3 ⟨hμ0, hμ1⟩
  have hpos : 0 < eulerQuintic .L3 μ (librationDist .L3 μ) := by
    have hid : eulerQuintic .L3 μ (librationDist .L3 μ) =
        (librationDist .L3 μ - 1) *
          ((librationDist .L3 μ) ^ 4 + (3 + μ) * (librationDist .L3 μ) ^ 3 +
            (4 + 3 * μ) * (librationDist .L3 μ) ^ 2 + (3 + 4 * μ) * librationDist .L3 μ +
            (1 + 6 * μ)) + 7 * μ := by
      simp only [eulerQuintic_L3]; ring
    rw [hid]
    have hfac : 0 ≤ (librationDist .L3 μ) ^ 4 + (3 + μ) * (librationDist .L3 μ) ^ 3 +
        (4 + 3 * μ) * (librationDist .L3 μ) ^ 2 + (3 + 4 * μ) * librationDist .L3 μ +
        (1 + 6 * μ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ1) hfac]
  rw [eulerQuintic_librationDist .L3 ⟨hμ0, hμ1⟩] at hpos
  exact lt_irrefl 0 hpos

/-! ### Collinear coordinate transformation and centered governing equations -/

/-- Pulsating-synodic `X` coordinate associated with local coordinate `x` near `L_i`. -/
noncomputable def synodicX (idx : LibrationIndex) (μ x : ℝ) : ℝ :=
  let γ := librationDist idx μ
  match idx with
  | .L1 => -γ * x + μ - 1 + γ
  | .L2 => -γ * x + μ - 1 - γ
  | .L3 => γ * x + μ + γ

/-- Pulsating-synodic `Y` coordinate associated with local coordinate `y` near `L_i`. -/
noncomputable def synodicY (idx : LibrationIndex) (μ y : ℝ) : ℝ :=
  let γ := librationDist idx μ
  match idx with
  | .L1 | .L2 => -γ * y
  | .L3 => γ * y

/-- Pulsating-synodic `Z` coordinate associated with local coordinate `z` near `L_i`. -/
noncomputable def synodicZ (idx : LibrationIndex) (μ z : ℝ) : ℝ :=
  librationDist idx μ * z

@[simp]
theorem synodicX_L1 (μ x : ℝ) :
    synodicX .L1 μ x = -librationDist .L1 μ * x + μ - 1 + librationDist .L1 μ := by rfl

@[simp]
theorem synodicX_L2 (μ x : ℝ) :
    synodicX .L2 μ x = -librationDist .L2 μ * x + μ - 1 - librationDist .L2 μ := by rfl

@[simp]
theorem synodicX_L3 (μ x : ℝ) :
    synodicX .L3 μ x = librationDist .L3 μ * x + μ + librationDist .L3 μ := by rfl

@[simp]
theorem synodicY_L1 (μ y : ℝ) : synodicY .L1 μ y = -librationDist .L1 μ * y := by rfl

@[simp]
theorem synodicY_L2 (μ y : ℝ) : synodicY .L2 μ y = -librationDist .L2 μ * y := by rfl

@[simp]
theorem synodicY_L3 (μ y : ℝ) : synodicY .L3 μ y = librationDist .L3 μ * y := by rfl

@[simp]
theorem synodicZ_apply (idx : LibrationIndex) (μ z : ℝ) :
    synodicZ idx μ z = librationDist idx μ * z := by rfl

@[simp]
theorem synodicY_zero (idx : LibrationIndex) (μ : ℝ) : synodicY idx μ 0 = 0 := by
  cases idx <;> simp

theorem synodicZ_zero (idx : LibrationIndex) (μ : ℝ) : synodicZ idx μ 0 = 0 := by
  simp

/-- Each collinear libration point `(synodicX idx μ 0, 0, 0)` avoids both primaries and is an
instantaneous critical point of `ertbpPotential` for every true anomaly `f`. -/
theorem isInstantaneousEquilibrium_librationPoint (idx : LibrationIndex) {μ e : ℝ}
    (hμ : μ ∈ Ioo 0 1) (f : ℝ) :
    AvoidsPrimaries μ (synodicX idx μ 0) 0 0 ∧
      deriv (fun u ↦ ertbpPotential μ e u 0 0 f) (synodicX idx μ 0) = 0 ∧
      deriv (fun v ↦ ertbpPotential μ e (synodicX idx μ 0) v 0 f) 0 = 0 ∧
      deriv (fun w ↦ ertbpPotential μ e (synodicX idx μ 0) 0 w f) 0 = 0 := by
  set γ := librationDist idx μ
  have hγ : 0 < γ := librationDist_pos idx hμ
  have hroot : eulerQuintic idx μ γ = 0 := eulerQuintic_librationDist idx hμ
  have hav : AvoidsPrimaries μ (synodicX idx μ 0) 0 0 := by
    cases idx with
    | L1 =>
      have hlt : γ < 1 := librationDist_L1_lt_one hμ
      constructor
      · simp only [distPrimary1Sq, synodicX_L1]
        have : (-γ * 0 + μ - 1 + γ - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 - γ) ^ 2 := by ring
        rw [this]; exact sq_pos_of_pos (sub_pos.mpr hlt)
      · simp only [distPrimary2Sq, synodicX_L1]
        have : (-γ * 0 + μ - 1 + γ + 1 - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = γ ^ 2 := by ring
        rw [this]; exact sq_pos_of_pos hγ
    | L2 =>
      constructor
      · simp only [distPrimary1Sq, synodicX_L2]
        have : (-γ * 0 + μ - 1 - γ - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 + γ) ^ 2 := by ring
        rw [this]; positivity
      · simp only [distPrimary2Sq, synodicX_L2]
        have : (-γ * 0 + μ - 1 - γ + 1 - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = γ ^ 2 := by ring
        rw [this]; positivity
    | L3 =>
      constructor
      · simp only [distPrimary1Sq, synodicX_L3]
        have : (γ * 0 + μ + γ - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = γ ^ 2 := by ring
        rw [this]; positivity
      · simp only [distPrimary2Sq, synodicX_L3]
        have : (γ * 0 + μ + γ + 1 - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 + γ) ^ 2 := by ring
        rw [this]; positivity
  refine ⟨hav, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_ertbpPotential_X (e := e) (f := f) hav).deriv]
    cases idx with
    | L1 =>
      have hlt : γ < 1 := librationDist_L1_lt_one hμ
      have hr1 : distPrimary1 μ (synodicX .L1 μ 0) 0 0 = 1 - γ := by
        simp only [distPrimary1, distPrimary1Sq, synodicX_L1]
        have : (-γ * 0 + μ - 1 + γ - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 - γ) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
      have hr2 : distPrimary2 μ (synodicX .L1 μ 0) 0 0 = γ := by
        simp only [distPrimary2, distPrimary2Sq, synodicX_L1]
        have : (-γ * 0 + μ - 1 + γ + 1 - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = γ ^ 2 := by ring
        rw [this, Real.sqrt_sq hγ.le]
      rw [hr1, hr2]
      have hf := eulerQuintic_L1_factor (μ := μ) hγ.ne' (sub_pos.mpr hlt).ne'
      rw [hroot] at hf
      have hnz : γ ^ 2 * (1 - γ) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hγ.ne') (pow_ne_zero 2 (sub_pos.mpr hlt).ne')
      have hg : (γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2 = 0 :=
        (mul_eq_zero.mp hf.symm).resolve_left hnz
      have hcalc : synodicX .L1 μ 0 - (1 - μ) * (synodicX .L1 μ 0 - μ) / (1 - γ) ^ 3 -
          μ * (synodicX .L1 μ 0 + 1 - μ) / γ ^ 3 =
          (γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2 := by
        simp only [synodicX_L1]
        have h1ne : 1 - γ ≠ 0 := (sub_pos.mpr hlt).ne'
        field_simp [h1ne, hγ.ne']
        ring
      rw [hcalc, hg, mul_zero]
    | L2 =>
      have hr1 : distPrimary1 μ (synodicX .L2 μ 0) 0 0 = 1 + γ := by
        simp only [distPrimary1, distPrimary1Sq, synodicX_L2]
        have : (-γ * 0 + μ - 1 - γ - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 + γ) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
      have hr2 : distPrimary2 μ (synodicX .L2 μ 0) 0 0 = γ := by
        simp only [distPrimary2, distPrimary2Sq, synodicX_L2]
        have : (-γ * 0 + μ - 1 - γ + 1 - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = γ ^ 2 := by ring
        rw [this, Real.sqrt_sq hγ.le]
      rw [hr1, hr2]
      have hf := eulerQuintic_L2_factor (μ := μ) hγ.ne' (by linarith)
      rw [hroot] at hf
      have hnz : γ ^ 2 * (1 + γ) ^ 2 ≠ 0 := by positivity
      have hg : (γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2 = 0 :=
        (mul_eq_zero.mp hf.symm).resolve_left hnz
      have hcalc : synodicX .L2 μ 0 - (1 - μ) * (synodicX .L2 μ 0 - μ) / (1 + γ) ^ 3 -
          μ * (synodicX .L2 μ 0 + 1 - μ) / γ ^ 3 =
          -((γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2) := by
        simp only [synodicX_L2]
        have h1ne : 1 + γ ≠ 0 := by linarith
        field_simp [h1ne, hγ.ne']
        ring
      rw [hcalc, hg, neg_zero, mul_zero]
    | L3 =>
      have hr1 : distPrimary1 μ (synodicX .L3 μ 0) 0 0 = γ := by
        simp only [distPrimary1, distPrimary1Sq, synodicX_L3]
        have : (γ * 0 + μ + γ - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = γ ^ 2 := by ring
        rw [this, Real.sqrt_sq hγ.le]
      have hr2 : distPrimary2 μ (synodicX .L3 μ 0) 0 0 = 1 + γ := by
        simp only [distPrimary2, distPrimary2Sq, synodicX_L3]
        have : (γ * 0 + μ + γ + 1 - μ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 + γ) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
      rw [hr1, hr2]
      have hf := eulerQuintic_L3_factor (μ := μ) hγ.ne' (by linarith)
      rw [hroot] at hf
      have hnz : γ ^ 2 * (1 + γ) ^ 2 ≠ 0 := by positivity
      have hg : (γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2 = 0 :=
        (mul_eq_zero.mp hf.symm).resolve_left hnz
      have hcalc : synodicX .L3 μ 0 - (1 - μ) * (synodicX .L3 μ 0 - μ) / γ ^ 3 -
          μ * (synodicX .L3 μ 0 + 1 - μ) / (1 + γ) ^ 3 =
          (γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2 := by
        simp only [synodicX_L3]
        have h1ne : 1 + γ ≠ 0 := by linarith
        field_simp [h1ne, hγ.ne']
        ring
      rw [hcalc, hg, mul_zero]
  · rw [(hasDerivAt_ertbpPotential_Y (e := e) (f := f) hav).deriv]; simp
  · rw [(hasDerivAt_ertbpPotential_Z (e := e) (f := f) hav).deriv]; simp

/-- Effective potential `\Omega(x, y, z, f)` expressed in libration-point centered coordinates
near `L_i`. -/
noncomputable def localPotential (idx : LibrationIndex) (μ e x y z f : ℝ) : ℝ :=
  ertbpPotential μ e (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z) f

theorem localPotential_def (idx : LibrationIndex) (μ e x y z f : ℝ) :
    localPotential idx μ e x y z f =
      ertbpPotential μ e (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z) f := by rfl

/-- For `L_1` (`idx = .L1`), `localPotential` matches the upper-sign centered potential formula. -/
theorem localPotential_L1_eq (μ e x y z f : ℝ) :
    localPotential .L1 μ e x y z f =
      (1 / (1 + e * Real.cos f)) *
        ((1 / 2) * ((μ - 1 - librationDist .L1 μ * (x - 1)) ^ 2 +
            (librationDist .L1 μ) ^ 2 * y ^ 2 + (librationDist .L1 μ) ^ 2 * z ^ 2) +
          (1 - μ) / distPrimary1 μ (synodicX .L1 μ x) (synodicY .L1 μ y) (synodicZ .L1 μ z) +
          μ / distPrimary2 μ (synodicX .L1 μ x) (synodicY .L1 μ y) (synodicZ .L1 μ z) +
          (1 / 2) * μ * (1 - μ)) := by
  simp only [localPotential, ertbpPotential, synodicX, synodicY, synodicZ]
  congr 2
  ring

/-- For `L_2` (`idx = .L2`), `localPotential` matches the lower-sign centered potential formula. -/
theorem localPotential_L2_eq (μ e x y z f : ℝ) :
    localPotential .L2 μ e x y z f =
      (1 / (1 + e * Real.cos f)) *
        ((1 / 2) * ((μ - 1 - librationDist .L2 μ * (x + 1)) ^ 2 +
            (librationDist .L2 μ) ^ 2 * y ^ 2 + (librationDist .L2 μ) ^ 2 * z ^ 2) +
          (1 - μ) / distPrimary1 μ (synodicX .L2 μ x) (synodicY .L2 μ y) (synodicZ .L2 μ z) +
          μ / distPrimary2 μ (synodicX .L2 μ x) (synodicY .L2 μ y) (synodicZ .L2 μ z) +
          (1 / 2) * μ * (1 - μ)) := by
  simp only [localPotential, ertbpPotential, synodicX, synodicY, synodicZ]
  congr 2
  ring

/-- Centered governing equations near `L_i` with the exact transformed third equation
`z'' + z = (1 / \gamma_i^2) \partial \Omega / \partial z`. -/
structure IsLocalERTBPSolution (idx : LibrationIndex) (μ e : ℝ) (x y z : ℝ → ℝ) : Prop where
  /-- Non-collision with both primaries in centered coordinates. -/
  avoids : ∀ f, AvoidsPrimaries μ
    (synodicX idx μ (x f)) (synodicY idx μ (y f)) (synodicZ idx μ (z f))
  /-- Coordinate `x` is differentiable on `\mathbb{R}`. -/
  diff_x : Differentiable ℝ x
  /-- Coordinate `y` is differentiable on `\mathbb{R}`. -/
  diff_y : Differentiable ℝ y
  /-- Coordinate `z` is differentiable on `\mathbb{R}`. -/
  diff_z : Differentiable ℝ z
  /-- First derivative `x'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_x : Differentiable ℝ (deriv x)
  /-- First derivative `y'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_y : Differentiable ℝ (deriv y)
  /-- First derivative `z'` is differentiable on `\mathbb{R}`. -/
  diff_deriv_z : Differentiable ℝ (deriv z)
  /-- First centered equation `x'' - 2 y' = (1 / \gamma_i^2) \partial \Omega / \partial x`. -/
  eq_x : ∀ f, deriv (deriv x) f - 2 * deriv y f =
    (1 / (librationDist idx μ) ^ 2) *
      deriv (fun u ↦ localPotential idx μ e u (y f) (z f) f) (x f)
  /-- Second centered equation `y'' + 2 x' = (1 / \gamma_i^2) \partial \Omega / \partial y`. -/
  eq_y : ∀ f, deriv (deriv y) f + 2 * deriv x f =
    (1 / (librationDist idx μ) ^ 2) *
      deriv (fun v ↦ localPotential idx μ e (x f) v (z f) f) (y f)
  /-- Third centered equation `z'' + z = (1 / \gamma_i^2) \partial \Omega / \partial z`. -/
  eq_z : ∀ f, deriv (deriv z) f + z f =
    (1 / (librationDist idx μ) ^ 2) *
      deriv (fun w ↦ localPotential idx μ e (x f) (y f) w f) (z f)

private noncomputable def synodicScale (idx : LibrationIndex) (μ : ℝ) : ℝ :=
  match idx with
  | .L1 | .L2 => -librationDist idx μ
  | .L3 => librationDist idx μ

private lemma deriv_affine_comp {a b : ℝ} {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    deriv (fun f ↦ a * g f + b) = fun f ↦ a * deriv g f := by
  ext f
  exact (((hg f).hasDerivAt.const_mul a).add_const b).deriv

private lemma hasDerivAt_synodicX (idx : LibrationIndex) (μ x : ℝ) :
    HasDerivAt (synodicX idx μ) (synodicScale idx μ) x := by
  cases idx with
  | L1 =>
    have h := ((hasDerivAt_id x).const_mul (-librationDist .L1 μ)).add_const
      (μ - 1 + librationDist .L1 μ)
    have hfun : synodicX .L1 μ =
        fun u ↦ -librationDist .L1 μ * id u + (μ - 1 + librationDist .L1 μ) := by
      ext u; simp [synodicX]; ring
    rw [hfun]; exact h.congr_deriv (by simp [synodicScale])
  | L2 =>
    have h := ((hasDerivAt_id x).const_mul (-librationDist .L2 μ)).add_const
      (μ - 1 - librationDist .L2 μ)
    have hfun : synodicX .L2 μ =
        fun u ↦ -librationDist .L2 μ * id u + (μ - 1 - librationDist .L2 μ) := by
      ext u; simp [synodicX]; ring
    rw [hfun]; exact h.congr_deriv (by simp [synodicScale])
  | L3 =>
    have h := ((hasDerivAt_id x).const_mul (librationDist .L3 μ)).add_const
      (μ + librationDist .L3 μ)
    have hfun : synodicX .L3 μ =
        fun u ↦ librationDist .L3 μ * id u + (μ + librationDist .L3 μ) := by
      ext u; simp [synodicX]; ring
    rw [hfun]; exact h.congr_deriv (by simp [synodicScale])

private lemma hasDerivAt_synodicY (idx : LibrationIndex) (μ y : ℝ) :
    HasDerivAt (synodicY idx μ) (synodicScale idx μ) y := by
  have h := (hasDerivAt_id y).const_mul (synodicScale idx μ)
  have hfun : synodicY idx μ = fun v ↦ synodicScale idx μ * id v := by
    ext v; cases idx <;> simp [synodicY, synodicScale]
  rw [hfun]; exact h.congr_deriv (by ring)

private lemma hasDerivAt_synodicZ (idx : LibrationIndex) (μ z : ℝ) :
    HasDerivAt (synodicZ idx μ) (librationDist idx μ) z := by
  have h := (hasDerivAt_id z).const_mul (librationDist idx μ)
  have hfun : synodicZ idx μ = fun w ↦ librationDist idx μ * id w := by
    ext w; simp [synodicZ]
  rw [hfun]; exact h.congr_deriv (by ring)

private lemma deriv_localPotential_x {idx : LibrationIndex} {μ e x y z f : ℝ}
    (hav : AvoidsPrimaries μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) :
    deriv (fun u ↦ localPotential idx μ e u y z f) x =
      synodicScale idx μ *
        deriv (fun U ↦ ertbpPotential μ e U (synodicY idx μ y) (synodicZ idx μ z) f)
          (synodicX idx μ x) := by
  have hbase := hasDerivAt_ertbpPotential_X (e := e) (f := f) hav
  have hcomp := hbase.comp x (hasDerivAt_synodicX idx μ x)
  rw [hbase.deriv]
  have hfun : (fun u ↦ localPotential idx μ e u y z f) =
      ((fun U ↦ ertbpPotential μ e U (synodicY idx μ y) (synodicZ idx μ z) f) ∘
        synodicX idx μ) := rfl
  rw [hfun, hcomp.deriv, mul_comm]

private lemma deriv_localPotential_y {idx : LibrationIndex} {μ e x y z f : ℝ}
    (hav : AvoidsPrimaries μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) :
    deriv (fun v ↦ localPotential idx μ e x v z f) y =
      synodicScale idx μ *
        deriv (fun V ↦ ertbpPotential μ e (synodicX idx μ x) V (synodicZ idx μ z) f)
          (synodicY idx μ y) := by
  have hbase := hasDerivAt_ertbpPotential_Y (e := e) (f := f) hav
  have hcomp := hbase.comp y (hasDerivAt_synodicY idx μ y)
  rw [hbase.deriv]
  have hfun : (fun v ↦ localPotential idx μ e x v z f) =
      ((fun V ↦ ertbpPotential μ e (synodicX idx μ x) V (synodicZ idx μ z) f) ∘
        synodicY idx μ) := rfl
  rw [hfun, hcomp.deriv, mul_comm]

private lemma deriv_localPotential_z {idx : LibrationIndex} {μ e x y z f : ℝ}
    (hav : AvoidsPrimaries μ (synodicX idx μ x) (synodicY idx μ y) (synodicZ idx μ z)) :
    deriv (fun w ↦ localPotential idx μ e x y w f) z =
      librationDist idx μ *
        deriv (fun W ↦ ertbpPotential μ e (synodicX idx μ x) (synodicY idx μ y) W f)
          (synodicZ idx μ z) := by
  have hbase := hasDerivAt_ertbpPotential_Z (e := e) (f := f) hav
  have hcomp := hbase.comp z (hasDerivAt_synodicZ idx μ z)
  rw [hbase.deriv]
  have hfun : (fun w ↦ localPotential idx μ e x y w f) =
      ((fun W ↦ ertbpPotential μ e (synodicX idx μ x) (synodicY idx μ y) W f) ∘
        synodicZ idx μ) := rfl
  rw [hfun, hcomp.deriv, mul_comm]

/-- For `\mu \in (0, 1)`, a curve `(x, y, z)` solves the centered governing system
`IsLocalERTBPSolution` if and only if its pulsating-synodic image solves `IsERTBPSolution`. -/
theorem isLocalERTBPSolution_iff (idx : LibrationIndex) {μ e : ℝ} (hμ : μ ∈ Ioo 0 1)
    (x y z : ℝ → ℝ) :
    IsLocalERTBPSolution idx μ e x y z ↔
      IsERTBPSolution μ e (fun f ↦ synodicX idx μ (x f))
        (fun f ↦ synodicY idx μ (y f)) (fun f ↦ synodicZ idx μ (z f)) := by
  have hγ : 0 < librationDist idx μ := librationDist_pos idx hμ
  have hγne : librationDist idx μ ≠ 0 := hγ.ne'
  let s : ℝ := synodicScale idx μ
  set cX : ℝ := match idx with
    | .L1 => μ - 1 + librationDist .L1 μ
    | .L2 => μ - 1 - librationDist .L2 μ
    | .L3 => μ + librationDist .L3 μ
  have hs_ne : s ≠ 0 := by cases idx <;> simp [s, synodicScale, hγne]
  have hs_sq : s ^ 2 = (librationDist idx μ) ^ 2 := by cases idx <;> simp [s, synodicScale]
  have hXeq : (fun f ↦ synodicX idx μ (x f)) = fun f ↦ s * x f + cX := by
    ext f; cases idx <;> simp [synodicX, s, synodicScale, cX, add_assoc, sub_eq_add_neg]
  have hYeq : (fun f ↦ synodicY idx μ (y f)) = fun f ↦ s * y f + 0 := by
    ext f; cases idx <;> simp [synodicY, s, synodicScale]
  have hZeq : (fun f ↦ synodicZ idx μ (z f)) = fun f ↦ librationDist idx μ * z f + 0 := by
    ext f; simp [synodicZ]
  constructor
  · intro hloc
    have hdX : deriv (fun f ↦ synodicX idx μ (x f)) = fun f ↦ s * deriv x f := by
      rw [hXeq]; exact deriv_affine_comp hloc.diff_x
    have hdY : deriv (fun f ↦ synodicY idx μ (y f)) = fun f ↦ s * deriv y f := by
      rw [hYeq]; exact deriv_affine_comp hloc.diff_y
    have hdZ : deriv (fun f ↦ synodicZ idx μ (z f)) = fun f ↦ librationDist idx μ * deriv z f := by
      rw [hZeq]; exact deriv_affine_comp hloc.diff_z
    refine
      { avoids := hloc.avoids
        diff_X := by rw [hXeq]; exact (hloc.diff_x.const_mul s).add_const cX
        diff_Y := by rw [hYeq]; exact (hloc.diff_y.const_mul s).add_const 0
        diff_Z := by rw [hZeq]; exact (hloc.diff_z.const_mul _).add_const 0
        diff_deriv_X := by rw [hdX]; exact hloc.diff_deriv_x.const_mul s
        diff_deriv_Y := by rw [hdY]; exact hloc.diff_deriv_y.const_mul s
        diff_deriv_Z := by rw [hdZ]; exact hloc.diff_deriv_z.const_mul _
        eq_X := fun f ↦ ?_
        eq_Y := fun f ↦ ?_
        eq_Z := fun f ↦ ?_ }
    · have hddX : deriv (deriv (fun t ↦ synodicX idx μ (x t))) f = s * deriv (deriv x) f := by
        rw [hdX]; exact ((hloc.diff_deriv_x f).hasDerivAt.const_mul s).deriv
      rw [hddX, show deriv (fun t ↦ synodicY idx μ (y t)) f = s * deriv y f from
        congr_fun hdY f]
      have hx := hloc.eq_x f
      rw [deriv_localPotential_x (hloc.avoids f), ← hs_sq] at hx
      change s * deriv (deriv x) f - 2 * (s * deriv y f) = _
      change deriv (deriv x) f - 2 * deriv y f =
        1 / s ^ 2 * (s * deriv (fun U ↦ ertbpPotential μ e U (synodicY idx μ (y f))
          (synodicZ idx μ (z f)) f) (synodicX idx μ (x f))) at hx
      field_simp [hs_ne] at hx ⊢
      linarith
    · have hddY : deriv (deriv (fun t ↦ synodicY idx μ (y t))) f = s * deriv (deriv y) f := by
        rw [hdY]; exact ((hloc.diff_deriv_y f).hasDerivAt.const_mul s).deriv
      rw [hddY, show deriv (fun t ↦ synodicX idx μ (x t)) f = s * deriv x f from
        congr_fun hdX f]
      have hy := hloc.eq_y f
      rw [deriv_localPotential_y (hloc.avoids f), ← hs_sq] at hy
      change deriv (deriv y) f + 2 * deriv x f =
        1 / s ^ 2 * (s * deriv (fun V ↦ ertbpPotential μ e (synodicX idx μ (x f)) V
          (synodicZ idx μ (z f)) f) (synodicY idx μ (y f))) at hy
      field_simp [hs_ne] at hy ⊢
      linarith
    · have hddZ : deriv (deriv (fun t ↦ synodicZ idx μ (z t))) f =
          librationDist idx μ * deriv (deriv z) f := by
        rw [hdZ]; exact ((hloc.diff_deriv_z f).hasDerivAt.const_mul _).deriv
      rw [hddZ]
      have hz := hloc.eq_z f
      rw [deriv_localPotential_z (hloc.avoids f)] at hz
      simp only [synodicZ] at hz ⊢
      field_simp [hγne] at hz ⊢
      linarith
  · intro hsyn
    let Xf := fun f ↦ synodicX idx μ (x f)
    let Yf := fun f ↦ synodicY idx μ (y f)
    let Zf := fun f ↦ synodicZ idx μ (z f)
    have hx_recover : x = fun f ↦ s⁻¹ * Xf f + (-s⁻¹ * cX) := by
      ext f
      have : Xf f = s * x f + cX := congr_fun hXeq f
      field_simp [hs_ne]
      linarith
    have hy_recover : y = fun f ↦ s⁻¹ * Yf f + 0 := by
      ext f
      have : Yf f = s * y f + 0 := congr_fun hYeq f
      field_simp [hs_ne]
      linarith
    have hz_recover : z = fun f ↦ (librationDist idx μ)⁻¹ * Zf f + 0 := by
      ext f
      have : Zf f = librationDist idx μ * z f + 0 := congr_fun hZeq f
      field_simp [hγne]
      linarith
    have hdiff_x : Differentiable ℝ x := by
      rw [hx_recover]; exact (hsyn.diff_X.const_mul s⁻¹).add_const _
    have hdiff_y : Differentiable ℝ y := by
      rw [hy_recover]; exact (hsyn.diff_Y.const_mul s⁻¹).add_const _
    have hdiff_z : Differentiable ℝ z := by
      rw [hz_recover]; exact (hsyn.diff_Z.const_mul _).add_const _
    have hdx : deriv x = fun f ↦ s⁻¹ * deriv Xf f := by
      rw [hx_recover]; exact deriv_affine_comp hsyn.diff_X
    have hdy : deriv y = fun f ↦ s⁻¹ * deriv Yf f := by
      rw [hy_recover]; exact deriv_affine_comp hsyn.diff_Y
    have hdz : deriv z = fun f ↦ (librationDist idx μ)⁻¹ * deriv Zf f := by
      rw [hz_recover]; exact deriv_affine_comp hsyn.diff_Z
    refine
      { avoids := hsyn.avoids
        diff_x := hdiff_x
        diff_y := hdiff_y
        diff_z := hdiff_z
        diff_deriv_x := by rw [hdx]; exact hsyn.diff_deriv_X.const_mul _
        diff_deriv_y := by rw [hdy]; exact hsyn.diff_deriv_Y.const_mul _
        diff_deriv_z := by rw [hdz]; exact hsyn.diff_deriv_Z.const_mul _
        eq_x := fun f ↦ ?_
        eq_y := fun f ↦ ?_
        eq_z := fun f ↦ ?_ }
    · have hddx : deriv (deriv x) f = s⁻¹ * deriv (deriv Xf) f := by
        rw [hdx]; exact ((hsyn.diff_deriv_X f).hasDerivAt.const_mul _).deriv
      rw [hddx, show deriv y f = s⁻¹ * deriv Yf f from congr_fun hdy f,
        deriv_localPotential_x (hsyn.avoids f), ← hs_sq]
      have hx : deriv (deriv Xf) f - 2 * deriv Yf f =
          deriv (fun u ↦ ertbpPotential μ e u (synodicY idx μ (y f))
            (synodicZ idx μ (z f)) f) (synodicX idx μ (x f)) := hsyn.eq_X f
      change s⁻¹ * deriv (deriv Xf) f - 2 * (s⁻¹ * deriv Yf f) =
        1 / s ^ 2 * (s * deriv (fun U ↦ ertbpPotential μ e U (synodicY idx μ (y f))
          (synodicZ idx μ (z f)) f) (synodicX idx μ (x f)))
      field_simp [hs_ne] at hx ⊢
      linarith
    · have hddy : deriv (deriv y) f = s⁻¹ * deriv (deriv Yf) f := by
        rw [hdy]; exact ((hsyn.diff_deriv_Y f).hasDerivAt.const_mul _).deriv
      rw [hddy, show deriv x f = s⁻¹ * deriv Xf f from congr_fun hdx f,
        deriv_localPotential_y (hsyn.avoids f), ← hs_sq]
      have hy : deriv (deriv Yf) f + 2 * deriv Xf f =
          deriv (fun v ↦ ertbpPotential μ e (synodicX idx μ (x f)) v
            (synodicZ idx μ (z f)) f) (synodicY idx μ (y f)) := hsyn.eq_Y f
      change s⁻¹ * deriv (deriv Yf) f + 2 * (s⁻¹ * deriv Xf f) =
        1 / s ^ 2 * (s * deriv (fun V ↦ ertbpPotential μ e (synodicX idx μ (x f)) V
          (synodicZ idx μ (z f)) f) (synodicY idx μ (y f)))
      field_simp [hs_ne] at hy ⊢
      linarith
    · have hddz : deriv (deriv z) f = (librationDist idx μ)⁻¹ * deriv (deriv Zf) f := by
        rw [hdz]; exact ((hsyn.diff_deriv_Z f).hasDerivAt.const_mul _).deriv
      rw [hddz, deriv_localPotential_z (hsyn.avoids f)]
      have hz : deriv (deriv Zf) f + librationDist idx μ * z f =
          deriv (fun w ↦ ertbpPotential μ e (synodicX idx μ (x f))
            (synodicY idx μ (y f)) w f) (synodicZ idx μ (z f)) := hsyn.eq_Z f
      field_simp [hγne] at hz ⊢
      linarith

/-! ### Collinear gravitational expansion coefficients `c_n(\mu)` -/

/-- Gravitational expansion coefficient `c_n(\mu)` at collinear libration point `L_i`. -/
noncomputable def collinearCoeff (idx : LibrationIndex) (μ : ℝ) (n : ℕ) : ℝ :=
  let γ := librationDist idx μ
  match idx with
  | .L1 => (1 / γ ^ 3) * (μ + (-1 : ℝ) ^ n * ((1 - μ) * γ ^ (n + 1) / (1 - γ) ^ (n + 1)))
  | .L2 => (1 / γ ^ 3) *
      ((-1 : ℝ) ^ n * μ + (-1 : ℝ) ^ n * ((1 - μ) * γ ^ (n + 1) / (1 + γ) ^ (n + 1)))
  | .L3 => ((-1 : ℝ) ^ n / γ ^ 3) * (1 - μ + μ * γ ^ (n + 1) / (1 + γ) ^ (n + 1))

theorem collinearCoeff_def (idx : LibrationIndex) (μ : ℝ) (n : ℕ) :
    collinearCoeff idx μ n =
      let γ := librationDist idx μ
      match idx with
      | .L1 => (1 / γ ^ 3) * (μ + (-1 : ℝ) ^ n * ((1 - μ) * γ ^ (n + 1) / (1 - γ) ^ (n + 1)))
      | .L2 => (1 / γ ^ 3) *
          ((-1 : ℝ) ^ n * μ + (-1 : ℝ) ^ n * ((1 - μ) * γ ^ (n + 1) / (1 + γ) ^ (n + 1)))
      | .L3 => ((-1 : ℝ) ^ n / γ ^ 3) * (1 - μ + μ * γ ^ (n + 1) / (1 + γ) ^ (n + 1)) := by rfl

@[simp]
theorem collinearCoeff_L1 (μ : ℝ) (n : ℕ) :
    collinearCoeff .L1 μ n =
      (1 / (librationDist .L1 μ) ^ 3) *
        (μ + (-1 : ℝ) ^ n * ((1 - μ) * (librationDist .L1 μ) ^ (n + 1) /
          (1 - librationDist .L1 μ) ^ (n + 1))) := by rfl

@[simp]
theorem collinearCoeff_L2 (μ : ℝ) (n : ℕ) :
    collinearCoeff .L2 μ n =
      (1 / (librationDist .L2 μ) ^ 3) *
        ((-1 : ℝ) ^ n * μ + (-1 : ℝ) ^ n * ((1 - μ) * (librationDist .L2 μ) ^ (n + 1) /
          (1 + librationDist .L2 μ) ^ (n + 1))) := by rfl

@[simp]
theorem collinearCoeff_L3 (μ : ℝ) (n : ℕ) :
    collinearCoeff .L3 μ n =
      ((-1 : ℝ) ^ n / (librationDist .L3 μ) ^ 3) *
        (1 - μ + μ * (librationDist .L3 μ) ^ (n + 1) /
          (1 + librationDist .L3 μ) ^ (n + 1)) := by rfl

/-- Fundamental stability/hyperbolicity bound: `1 < c_2(\mu)` for every collinear libration point
`L_1, L_2, L_3` and every mass ratio `\mu \in (0, 1)`. -/
theorem one_lt_collinearCoeff_two (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    1 < collinearCoeff idx μ 2 := by
  rcases hμ with ⟨hμ0, hμ1⟩
  set γ := librationDist idx μ
  have hγ : 0 < γ := librationDist_pos idx ⟨hμ0, hμ1⟩
  have hroot : eulerQuintic idx μ γ = 0 := eulerQuintic_librationDist idx ⟨hμ0, hμ1⟩
  cases idx with
  | L1 =>
    have hlt : γ < 1 := librationDist_L1_lt_one ⟨hμ0, hμ1⟩
    have h1pos : 0 < 1 - γ := sub_pos.mpr hlt
    have hf := eulerQuintic_L1_factor (μ := μ) hγ.ne' h1pos.ne'
    rw [hroot] at hf
    have hnz : γ ^ 2 * (1 - γ) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hγ.ne') (pow_ne_zero 2 h1pos.ne')
    have hg : (γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2 = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hid : collinearCoeff .L1 μ 2 - 1 =
        μ * (1 + γ + γ ^ 2) / γ ^ 3 +
          ((γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2) / (1 - γ) := by
      simp only [collinearCoeff]
      change (1 / γ ^ 3) * (μ + (-1 : ℝ) ^ 2 * ((1 - μ) * γ ^ 3 / (1 - γ) ^ 3)) - 1 = _
      field_simp [hγ.ne', h1pos.ne']
      ring
    have hpos : 0 < μ * (1 + γ + γ ^ 2) / γ ^ 3 := by positivity
    linarith [show ((γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2) / (1 - γ) = 0 by
      rw [hg, zero_div]]
  | L2 =>
    have h1pos : 0 < 1 + γ := by linarith
    have hf := eulerQuintic_L2_factor (μ := μ) hγ.ne' h1pos.ne'
    rw [hroot] at hf
    have hnz : γ ^ 2 * (1 + γ) ^ 2 ≠ 0 := by positivity
    have hg : (γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2 = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hid : collinearCoeff .L2 μ 2 - 1 =
        (1 - μ) * ((2 + γ) / (1 + γ) ^ 2 + 1 / (1 + γ) ^ 3) -
          ((γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2) / γ := by
      simp only [collinearCoeff]
      change (1 / γ ^ 3) * ((-1 : ℝ) ^ 2 * μ + (-1 : ℝ) ^ 2 *
        ((1 - μ) * γ ^ 3 / (1 + γ) ^ 3)) - 1 = _
      field_simp [hγ.ne', h1pos.ne']
      ring
    have hpos : 0 < (1 - μ) * ((2 + γ) / (1 + γ) ^ 2 + 1 / (1 + γ) ^ 3) := by
      have : 0 < 1 - μ := by linarith
      positivity
    linarith [show ((γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2) / γ = 0 by
      rw [hg, zero_div]]
  | L3 =>
    have h1pos : 0 < 1 + γ := by linarith
    have hf := eulerQuintic_L3_factor (μ := μ) hγ.ne' h1pos.ne'
    rw [hroot] at hf
    have hnz : γ ^ 2 * (1 + γ) ^ 2 ≠ 0 := by positivity
    have hg : (γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2 = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hid : collinearCoeff .L3 μ 2 - 1 =
        μ * ((2 + γ) / (1 + γ) ^ 2 + 1 / (1 + γ) ^ 3) -
          ((γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2) / γ := by
      simp only [collinearCoeff]
      change ((-1 : ℝ) ^ 2 / γ ^ 3) * (1 - μ + μ * γ ^ 3 / (1 + γ) ^ 3) - 1 = _
      field_simp [hγ.ne', h1pos.ne']
      ring
    have hpos : 0 < μ * ((2 + γ) / (1 + γ) ^ 2 + 1 / (1 + γ) ^ 3) := by positivity
    linarith [show ((γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2) / γ = 0 by
      rw [hg, zero_div]]

/-- Cancellation of the first-order gravitational coefficient `c_1(\mu)` with the linear
centrifugal shift at each collinear equilibrium `L_i`. -/
theorem collinearCoeff_one_cancel (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    collinearCoeff idx μ 1 +
      (match idx with | .L1 | .L2 => -1 | .L3 => 1) *
        (synodicX idx μ 0 / librationDist idx μ) = 0 := by
  set γ := librationDist idx μ
  have hγ : 0 < γ := librationDist_pos idx hμ
  have hroot : eulerQuintic idx μ γ = 0 := eulerQuintic_librationDist idx hμ
  cases idx with
  | L1 =>
    have hlt : γ < 1 := librationDist_L1_lt_one hμ
    have h1pos : 0 < 1 - γ := sub_pos.mpr hlt
    have hf := eulerQuintic_L1_factor (μ := μ) hγ.ne' h1pos.ne'
    rw [hroot] at hf
    have hnz : γ ^ 2 * (1 - γ) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hγ.ne') (pow_ne_zero 2 h1pos.ne')
    have hg : (γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2 = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hid : collinearCoeff .L1 μ 1 + (-1) * (synodicX .L1 μ 0 / γ) =
        -((γ - 1 + μ) + (1 - μ) / (1 - γ) ^ 2 - μ / γ ^ 2) / γ := by
      simp only [collinearCoeff, synodicX_L1]
      change (1 / γ ^ 3) * (μ + (-1 : ℝ) ^ 1 * ((1 - μ) * γ ^ 2 / (1 - γ) ^ 2)) +
        (-1) * ((-γ * 0 + μ - 1 + γ) / γ) = _
      field_simp [hγ.ne', h1pos.ne']
      ring
    rw [hid, hg, neg_zero, zero_div]
  | L2 =>
    have h1pos : 0 < 1 + γ := by linarith
    have hf := eulerQuintic_L2_factor (μ := μ) hγ.ne' h1pos.ne'
    rw [hroot] at hf
    have hnz : γ ^ 2 * (1 + γ) ^ 2 ≠ 0 := by positivity
    have hg : (γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2 = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hid : collinearCoeff .L2 μ 1 + (-1) * (synodicX .L2 μ 0 / γ) =
        ((γ + 1 - μ) - (1 - μ) / (1 + γ) ^ 2 - μ / γ ^ 2) / γ := by
      simp only [collinearCoeff, synodicX_L2]
      change (1 / γ ^ 3) * ((-1 : ℝ) ^ 1 * μ + (-1 : ℝ) ^ 1 *
        ((1 - μ) * γ ^ 2 / (1 + γ) ^ 2)) + (-1) * ((-γ * 0 + μ - 1 - γ) / γ) = _
      field_simp [hγ.ne', h1pos.ne']
      ring
    rw [hid, hg, zero_div]
  | L3 =>
    have h1pos : 0 < 1 + γ := by linarith
    have hf := eulerQuintic_L3_factor (μ := μ) hγ.ne' h1pos.ne'
    rw [hroot] at hf
    have hnz : γ ^ 2 * (1 + γ) ^ 2 ≠ 0 := by positivity
    have hg : (γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2 = 0 :=
      (mul_eq_zero.mp hf.symm).resolve_left hnz
    have hid : collinearCoeff .L3 μ 1 + 1 * (synodicX .L3 μ 0 / γ) =
        ((γ + μ) - (1 - μ) / γ ^ 2 - μ / (1 + γ) ^ 2) / γ := by
      simp only [collinearCoeff, synodicX_L3]
      change ((-1 : ℝ) ^ 1 / γ ^ 3) * (1 - μ + μ * γ ^ 2 / (1 + γ) ^ 2) +
        1 * ((γ * 0 + μ + γ) / γ) = _
      field_simp [hγ.ne', h1pos.ne']
      ring
    rw [hid, hg, zero_div]

end Papers.arxiv_2503_17838
