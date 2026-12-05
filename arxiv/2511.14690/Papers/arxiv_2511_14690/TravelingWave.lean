module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "On the Modified Eguchi-Oki-Matsumura System", arXiv:2511.14690 (v1),
   https://arxiv.org/abs/2511.14690. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14690.System
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact Hyperbolic-Tangent Traveling-Wave Solution

Formalizes Section 2 (Equations (2.7)–(2.29)) of P. O. Mchedlov-Petrosyan and L. N. Davydov,
*On the Modified Eguchi-Oki-Matsumura System* (`arXiv:2511.14690v1`):

## Main declarations

- `linearAnsatzU`: linear relation `u = \gamma v + \beta` `(2.7)`.
- `waveSpeed`, `waveDiscrim`, `waveRootOne`, `waveRootTwo`, `quadCoeffP`, `quadCoeffQ`:
  front velocity `(2.13)`, discriminant `(2.15)`, asymptotic roots `(2.14)`, and quadratic
  coefficients `(2.17)`.
- `IsRiccatiWaveODE`, `SatisfiesAlgebraicConstraints`: first-order Riccati equation `(2.16)` and
  the five algebraic constraints `(2.24)`–`(2.28)`.
- `riccatiWaveODE_second_deriv`, `riccatiWaveODE_solves_integratedODE`,
  `riccatiWaveODE_solves_travelingWaveODE`: second-derivative polynomial identity `(2.21)` and
  proof that any Riccati solution under `(2.24)`–`(2.28)` solves `(2.8)`–`(2.9)` and
  `(2.5)`–`(2.6)`.
- `tanhWaveProfile`, `tanhWaveProfile_solves_riccati`, `tanhWaveProfile_deriv_extremum`,
  `tanhWaveProfile_asymptotics`: explicit kink / anti-kink profile `(2.29)`, its Riccati equation,
  derivative extremum at `z = 0`, monotonicity, and asymptotic values at `±∞`.
- `tanhWave_solves_dimensionlessPDE`, `tanhWave_solves_dimPDE`: verification that `(2.7)` and
  `(2.29)` yield exact traveling-wave solutions of `(2.1)`–`(2.2)` and `(1.6)`–`(1.7)`.

## Source correspondence

- `Modified_Eguchi_Mchedlov.tex`, Section 2 (`\label{s2}`,
  Equations `\eqref{2.7}`–`\eqref{2.29}`).
-/

namespace Papers.arxiv_2511_14690

public section

/-- Linear functional ansatz `u(z) = \gamma v(z) + \beta` in Equation `(2.7)`. -/
@[expose] noncomputable def linearAnsatzU (gamma beta : ℝ) (V : ℝ → ℝ) (z : ℝ) : ℝ :=
  gamma * V z + beta

lemma linearAnsatzU_def (gamma beta : ℝ) (V : ℝ → ℝ) (z : ℝ) :
    linearAnsatzU gamma beta V z = gamma * V z + beta := rfl

/-- Traveling-wave front velocity `\sigma = -2 \alpha \beta / (\gamma^2 + 1)` in `(2.13)`. -/
@[expose] noncomputable def waveSpeed (alpha gamma beta : ℝ) : ℝ :=
  -2 * alpha * beta / (gamma ^ 2 + 1)

lemma waveSpeed_def (alpha gamma beta : ℝ) :
    waveSpeed alpha gamma beta = -2 * alpha * beta / (gamma ^ 2 + 1) := rfl

/-- Discriminant `\Delta = b (\gamma^2 + 1) - \beta^2` inside the square root of
Equations `(2.14)`–`(2.15)`. -/
@[expose] noncomputable def waveDiscrim (b gamma beta : ℝ) : ℝ :=
  b * (gamma ^ 2 + 1) - beta ^ 2

lemma waveDiscrim_def (b gamma beta : ℝ) :
    waveDiscrim b gamma beta = b * (gamma ^ 2 + 1) - beta ^ 2 := rfl

/-- Smaller asymptotic root `v_1` in Equation `(2.14)` when `b(\gamma^2 + 1) \ge \beta^2`. -/
@[expose] noncomputable def waveRootOne (b gamma beta : ℝ) : ℝ :=
  -(gamma * beta + Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1)

lemma waveRootOne_def (b gamma beta : ℝ) :
    waveRootOne b gamma beta =
      -(gamma * beta + Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1) := rfl

/-- Larger asymptotic root `v_2` in Equation `(2.14)` when `b(\gamma^2 + 1) \ge \beta^2`. -/
@[expose] noncomputable def waveRootTwo (b gamma beta : ℝ) : ℝ :=
  -(gamma * beta - Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1)

lemma waveRootTwo_def (b gamma beta : ℝ) :
    waveRootTwo b gamma beta =
      -(gamma * beta - Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1) := rfl

/-- Coefficient `p = -2 \gamma \beta / (\gamma^2 + 1)` in Equation `(2.17)`. -/
@[expose] noncomputable def quadCoeffP (gamma beta : ℝ) : ℝ :=
  -2 * (gamma * beta / (gamma ^ 2 + 1))

lemma quadCoeffP_def (gamma beta : ℝ) :
    quadCoeffP gamma beta = -2 * (gamma * beta / (gamma ^ 2 + 1)) := rfl

/-- Coefficient `q = (\beta^2 - b) / (\gamma^2 + 1)` in Equation `(2.17)`. -/
@[expose] noncomputable def quadCoeffQ (b gamma beta : ℝ) : ℝ :=
  (beta ^ 2 - b) / (gamma ^ 2 + 1)

lemma quadCoeffQ_def (b gamma beta : ℝ) :
    quadCoeffQ b gamma beta = (beta ^ 2 - b) / (gamma ^ 2 + 1) := rfl

/-- Vieta relations and ordering for the asymptotic roots `v_1, v_2` in `(2.14)` and `(2.17)`. -/
theorem waveRoot_vieta {b gamma beta : ℝ} (hdisc : 0 ≤ waveDiscrim b gamma beta) :
    waveRootOne b gamma beta + waveRootTwo b gamma beta = quadCoeffP gamma beta ∧
    waveRootOne b gamma beta * waveRootTwo b gamma beta = quadCoeffQ b gamma beta ∧
    (∀ v : ℝ, (v - waveRootOne b gamma beta) * (v - waveRootTwo b gamma beta) =
      v ^ 2 - quadCoeffP gamma beta * v + quadCoeffQ b gamma beta) ∧
    (0 < waveDiscrim b gamma beta → waveRootOne b gamma beta < waveRootTwo b gamma beta) := by
  have hden : gamma ^ 2 + 1 ≠ 0 := by positivity
  have hsum : waveRootOne b gamma beta + waveRootTwo b gamma beta = quadCoeffP gamma beta := by
    rw [waveRootOne_def, waveRootTwo_def, quadCoeffP_def]
    field_simp
    ring
  have hprod : waveRootOne b gamma beta * waveRootTwo b gamma beta = quadCoeffQ b gamma beta := by
    rw [waveRootOne_def, waveRootTwo_def, quadCoeffQ_def]
    have hsq : Real.sqrt (waveDiscrim b gamma beta) ^ 2 = b * (gamma ^ 2 + 1) - beta ^ 2 := by
      rw [Real.sq_sqrt hdisc, waveDiscrim_def]
    calc (-(gamma * beta + Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1)) *
          (-(gamma * beta - Real.sqrt (waveDiscrim b gamma beta)) / (gamma ^ 2 + 1))
        = (gamma ^ 2 * beta ^ 2 - Real.sqrt (waveDiscrim b gamma beta) ^ 2) /
            (gamma ^ 2 + 1) ^ 2 := by field_simp; ring
      _ = (gamma ^ 2 * beta ^ 2 - (b * (gamma ^ 2 + 1) - beta ^ 2)) / (gamma ^ 2 + 1) ^ 2 := by
          rw [hsq]
      _ = (beta ^ 2 - b) / (gamma ^ 2 + 1) := by field_simp; ring
  refine ⟨hsum, hprod, fun v ↦ ?_, fun hpos ↦ ?_⟩
  · calc (v - waveRootOne b gamma beta) * (v - waveRootTwo b gamma beta)
        = v ^ 2 - (waveRootOne b gamma beta + waveRootTwo b gamma beta) * v +
            waveRootOne b gamma beta * waveRootTwo b gamma beta := by ring
      _ = v ^ 2 - quadCoeffP gamma beta * v + quadCoeffQ b gamma beta := by rw [hsum, hprod]
  · rw [waveRootOne_def, waveRootTwo_def]
    have hden' : 0 < gamma ^ 2 + 1 := by positivity
    rw [div_lt_div_iff_of_pos_right hden']
    have hsqpos : 0 < Real.sqrt (waveDiscrim b gamma beta) := Real.sqrt_pos.mpr hpos
    linarith

/-- First-order Riccati / logistic ODE `dv/dz = \kappa (v - v_1)(v - v_2)` in Equation `(2.16)`. -/
def IsRiccatiWaveODE (kappa v1 v2 : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, deriv V z = kappa * (V z - v1) * (V z - v2)

lemma isRiccatiWaveODE_def (kappa v1 v2 : ℝ) (V : ℝ → ℝ) :
    IsRiccatiWaveODE kappa v1 v2 V ↔ ∀ z : ℝ, deriv V z = kappa * (V z - v1) * (V z - v2) :=
  Iff.rfl

/-- Second-derivative polynomial identity `(2.21)` for any differentiable solution of `(2.16)`. -/
theorem riccatiWaveODE_second_deriv {kappa v1 v2 : ℝ} {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) (hode : IsRiccatiWaveODE kappa v1 v2 V) (z : ℝ) :
    iteratedDeriv 2 V z =
      kappa ^ 2 * (2 * V z ^ 3 - 3 * (v1 + v2) * V z ^ 2 +
        (2 * (v1 * v2) + (v1 + v2) ^ 2) * V z - (v1 + v2) * (v1 * v2)) := by
  have hd_eq : deriv V = fun ζ ↦ kappa * (V ζ - v1) * (V ζ - v2) := by
    ext ζ
    exact hode ζ
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq]
  have hd2 : HasDerivAt (fun ζ ↦ kappa * (V ζ - v1) * (V ζ - v2))
      ((kappa * deriv V z) * (V z - v2) + (kappa * (V z - v1)) * deriv V z) z :=
    (((hV z).hasDerivAt.sub_const v1).const_mul kappa).mul ((hV z).hasDerivAt.sub_const v2)
  rw [hd2.deriv, hode z]
  ring

/-- The five algebraic constraints `(2.24)`–`(2.28)` ensuring the Riccati profile solves the
traveling-wave ODE system `(2.5)`–`(2.6)`. -/
def SatisfiesAlgebraicConstraints
    (alpha eps a b D eta gamma beta kappa : ℝ) : Prop :=
  1 - 2 * eps * kappa ^ 2 = 0 ∧
  3 * eps * kappa ^ 2 * gamma * quadCoeffP gamma beta + beta -
    waveSpeed alpha gamma beta * gamma * eta * kappa = 0 ∧
  -eps * kappa ^ 2 * (2 * quadCoeffQ b gamma beta + quadCoeffP gamma beta ^ 2) +
    a + alpha * gamma / kappa +
    waveSpeed alpha gamma beta * eta * kappa * quadCoeffP gamma beta = 0 ∧
  (gamma ^ 2 + 1) - 2 * D * kappa ^ 2 = 0 ∧
  D * kappa * quadCoeffP gamma beta - waveSpeed alpha gamma beta = 0

lemma satisfiesAlgebraicConstraints_def
    (alpha eps a b D eta gamma beta kappa : ℝ) :
    SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa ↔
      1 - 2 * eps * kappa ^ 2 = 0 ∧
      3 * eps * kappa ^ 2 * gamma * quadCoeffP gamma beta + beta -
        waveSpeed alpha gamma beta * gamma * eta * kappa = 0 ∧
      -eps * kappa ^ 2 * (2 * quadCoeffQ b gamma beta + quadCoeffP gamma beta ^ 2) +
        a + alpha * gamma / kappa +
        waveSpeed alpha gamma beta * eta * kappa * quadCoeffP gamma beta = 0 ∧
      (gamma ^ 2 + 1) - 2 * D * kappa ^ 2 = 0 ∧
      D * kappa * quadCoeffP gamma beta - waveSpeed alpha gamma beta = 0 := Iff.rfl

private lemma hasDerivAt_cubic_comp {V : ℝ → ℝ} {v' z : ℝ}
    (c3 c2 c1 c0 : ℝ) (hV : HasDerivAt V v' z) :
    HasDerivAt (fun ζ ↦ c3 * V ζ ^ 3 + c2 * V ζ ^ 2 + c1 * V ζ + c0)
      ((3 * c3 * V z ^ 2 + 2 * c2 * V z + c1) * v') z := by
  have hv2 : HasDerivAt (fun ζ ↦ V ζ ^ 2) (2 * V z * v') z := by
    convert hV.mul hV using 1
    · ext ζ
      simp [Pi.mul_apply, sq]
    · ring
  have hv3 : HasDerivAt (fun ζ ↦ V ζ ^ 3) (3 * V z ^ 2 * v') z := by
    convert hV.mul (hV.mul hV) using 1
    · ext ζ
      simp [Pi.mul_apply]
      ring
    · simp [Pi.mul_apply]
      ring
  have hsum := (((hv3.const_mul c3).add (hv2.const_mul c2)).add (hV.const_mul c1)).add_const c0
  convert hsum using 1
  ring

/-- Under the algebraic constraints `(2.24)`–`(2.28)` and `b(\gamma^2 + 1) \ge \beta^2`, any
smooth solution `V` of the Riccati ODE `(2.16)` satisfies both the integrated fourth-order
equation `(2.8)` (with `C = q`) and the second-order equation `(2.9)`. -/
theorem riccatiWaveODE_solves_integratedODE
    {alpha eps a b D eta gamma beta kappa : ℝ} {V : ℝ → ℝ}
    (hkappa : kappa ≠ 0) (hdisc : 0 ≤ waveDiscrim b gamma beta)
    (hcon : SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa)
    (hV : ContDiff ℝ ⊤ V)
    (hode : IsRiccatiWaveODE kappa (waveRootOne b gamma beta) (waveRootTwo b gamma beta) V) :
    ∀ z : ℝ,
      -alpha * gamma ^ 2 *
          (V z ^ 2 + (waveSpeed alpha gamma beta + 2 * alpha * beta) / (alpha * gamma) * V z +
            quadCoeffQ b gamma beta) =
        deriv (fun ζ ↦
          -eps * gamma * iteratedDeriv 2 V ζ + gamma * V ζ ^ 3 + beta * V ζ ^ 2 +
            a * gamma * V ζ + beta * a -
            waveSpeed alpha gamma beta * gamma * eta * deriv V ζ) z ∧
      waveSpeed alpha gamma beta * deriv V z =
        -D * iteratedDeriv 2 V z +
          (gamma ^ 2 + 1) *
            (V z ^ 2 + 2 * gamma * beta / (gamma ^ 2 + 1) * V z +
              (beta ^ 2 - b) / (gamma ^ 2 + 1)) * V z := by
  rcases hcon with ⟨hc24, hc25, hc26, hc27, hc28⟩
  rcases waveRoot_vieta hdisc with ⟨hvsum, hvprod, hvquad, _⟩
  set v1 := waveRootOne b gamma beta
  set v2 := waveRootTwo b gamma beta
  set p := quadCoeffP gamma beta
  set q := quadCoeffQ b gamma beta
  set sigma := waveSpeed alpha gamma beta
  have hV_diff : Differentiable ℝ V := hV.differentiable (by decide)
  have hdV : ∀ z : ℝ, deriv V z = kappa * (V z ^ 2 - p * V z + q) := by
    intro z
    rw [hode z, ← hvquad (V z)]
    ring
  have hd2V : ∀ z : ℝ,
      iteratedDeriv 2 V z =
        kappa ^ 2 * (2 * V z ^ 3 - 3 * p * V z ^ 2 + (2 * q + p ^ 2) * V z - p * q) := by
    intro z
    have h2 := riccatiWaveODE_second_deriv hV_diff hode z
    rw [hvsum, hvprod] at h2
    exact h2
  have hd2V_fn : iteratedDeriv 2 V = fun ζ ↦
      kappa ^ 2 * (2 * V ζ ^ 3 - 3 * p * V ζ ^ 2 + (2 * q + p ^ 2) * V ζ - p * q) := by
    ext ζ
    exact hd2V ζ
  have hdV_fn : deriv V = fun ζ ↦ kappa * (V ζ ^ 2 - p * V ζ + q) := by
    ext ζ
    exact hdV ζ
  have hden : gamma ^ 2 + 1 ≠ 0 := by positivity
  intro z
  have hsig_rel : -alpha * gamma ^ 2 *
      (V z ^ 2 + (sigma + 2 * alpha * beta) / (alpha * gamma) * V z + q) =
      -alpha * gamma ^ 2 * (V z ^ 2 - p * V z + q) := by
    by_cases hag : alpha * gamma = 0
    · by_cases ha : alpha = 0
      · subst ha
        simp
      · have hg : gamma = 0 := (mul_eq_zero.mp hag).resolve_left ha
        subst hg
        simp
    · have ha : alpha ≠ 0 := left_ne_zero_of_mul hag
      have hg : gamma ≠ 0 := right_ne_zero_of_mul hag
      have hcoeff : (sigma + 2 * alpha * beta) / (alpha * gamma) = -p := by
        rw [show sigma = waveSpeed alpha gamma beta from rfl, waveSpeed_def,
          show p = quadCoeffP gamma beta from rfl, quadCoeffP_def]
        field_simp
        ring
      rw [hcoeff]
      ring
  constructor
  · rw [hd2V_fn, hdV_fn]
    have hpoly_eq :
        (fun ζ ↦
          -eps * gamma *
            (kappa ^ 2 * (2 * V ζ ^ 3 - 3 * p * V ζ ^ 2 + (2 * q + p ^ 2) * V ζ - p * q)) +
          gamma * V ζ ^ 3 + beta * V ζ ^ 2 + a * gamma * V ζ + beta * a -
          sigma * gamma * eta * (kappa * (V ζ ^ 2 - p * V ζ + q))) =
        (fun ζ ↦
          (gamma * (1 - 2 * eps * kappa ^ 2)) * V ζ ^ 3 +
          (3 * eps * gamma * kappa ^ 2 * p + beta - sigma * gamma * eta * kappa) * V ζ ^ 2 +
          (-eps * gamma * kappa ^ 2 * (2 * q + p ^ 2) + a * gamma +
            sigma * gamma * eta * kappa * p) * V ζ +
          (eps * gamma * kappa ^ 2 * p * q + beta * a - sigma * gamma * eta * kappa * q)) := by
      ext ζ
      ring
    rw [hpoly_eq, (hasDerivAt_cubic_comp _ _ _ _ (hV_diff z).hasDerivAt).deriv, hdV z, hsig_rel]
    have halg :
        (3 * (gamma * (1 - 2 * eps * kappa ^ 2)) * V z ^ 2 +
          2 * (3 * eps * gamma * kappa ^ 2 * p + beta - sigma * gamma * eta * kappa) * V z +
          (-eps * gamma * kappa ^ 2 * (2 * q + p ^ 2) + a * gamma +
            sigma * gamma * eta * kappa * p)) *
          (kappa * (V z ^ 2 - p * V z + q)) +
        alpha * gamma ^ 2 * (V z ^ 2 - p * V z + q) =
        kappa * (V z ^ 2 - p * V z + q) *
          (3 * gamma * V z ^ 2 * (1 - 2 * eps * kappa ^ 2) +
           2 * V z * (3 * eps * kappa ^ 2 * gamma * p + beta - sigma * gamma * eta * kappa) +
           gamma * (-eps * kappa ^ 2 * (2 * q + p ^ 2) + a + alpha * gamma / kappa +
             sigma * eta * kappa * p)) := by
      field_simp
      ring
    have halg' :
        -alpha * gamma ^ 2 * (V z ^ 2 - p * V z + q) -
          (3 * (gamma * (1 - 2 * eps * kappa ^ 2)) * V z ^ 2 +
            2 * (3 * eps * gamma * kappa ^ 2 * p + beta - sigma * gamma * eta * kappa) * V z +
            (-eps * gamma * kappa ^ 2 * (2 * q + p ^ 2) + a * gamma +
              sigma * gamma * eta * kappa * p)) *
            (kappa * (V z ^ 2 - p * V z + q)) =
        -(kappa * (V z ^ 2 - p * V z + q) *
          (3 * gamma * V z ^ 2 * (1 - 2 * eps * kappa ^ 2) +
           2 * V z * (3 * eps * kappa ^ 2 * gamma * p + beta - sigma * gamma * eta * kappa) +
           gamma * (-eps * kappa ^ 2 * (2 * q + p ^ 2) + a + alpha * gamma / kappa +
             sigma * eta * kappa * p))) := by
      linear_combination -halg
    apply eq_of_sub_eq_zero
    rw [halg', hc24, hc25, hc26]
    ring
  · rw [hdV z, hd2V z]
    have hq_eq : (beta ^ 2 - b) / (gamma ^ 2 + 1) = q := (quadCoeffQ_def b gamma beta).symm
    have hp_eq : 2 * gamma * beta / (gamma ^ 2 + 1) = -p := by
      rw [show p = quadCoeffP gamma beta from rfl, quadCoeffP_def]
      ring
    rw [hq_eq, hp_eq]
    have halg2 :
        sigma * (kappa * (V z ^ 2 - p * V z + q)) -
          (-D * (kappa ^ 2 * (2 * V z ^ 3 - 3 * p * V z ^ 2 + (2 * q + p ^ 2) * V z - p * q)) +
            (gamma ^ 2 + 1) * (V z ^ 2 + -p * V z + q) * V z) =
        -(V z ^ 2 - p * V z + q) *
          (((gamma ^ 2 + 1) - 2 * D * kappa ^ 2) * V z + kappa * (D * kappa * p - sigma)) := by
      ring
    apply sub_eq_zero.mp
    rw [halg2, hc27, hc28]
    ring

/-- Any smooth Riccati wave `V` under `(2.24)`–`(2.28)` together with `U = \gamma V + \beta`
solves the full traveling-wave ODE system `(2.5)`–`(2.6)`. -/
theorem riccatiWaveODE_solves_travelingWaveODE
    {alpha eps a b D eta gamma beta kappa : ℝ} {V : ℝ → ℝ}
    (hkappa : kappa ≠ 0) (hdisc : 0 ≤ waveDiscrim b gamma beta)
    (hcon : SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa)
    (hV : ContDiff ℝ ⊤ V)
    (hode : IsRiccatiWaveODE kappa (waveRootOne b gamma beta) (waveRootTwo b gamma beta) V) :
    IsTravelingWaveODE alpha eps a b D eta (waveSpeed alpha gamma beta)
      (linearAnsatzU gamma beta V) V := by
  have hint := riccatiWaveODE_solves_integratedODE hkappa hdisc hcon hV hode
  have hV_diff : Differentiable ℝ V := hV.differentiable (by decide)
  have hU_diff : Differentiable ℝ (linearAnsatzU gamma beta V) := by
    intro z
    exact ((hV_diff z).const_mul gamma).add_const beta
  have hdU : ∀ z : ℝ, deriv (linearAnsatzU gamma beta V) z = gamma * deriv V z := by
    intro z
    have hd : HasDerivAt (fun ζ ↦ gamma * V ζ + beta) (gamma * deriv V z) z := by
      simpa using ((hV_diff z).hasDerivAt.const_mul gamma).add_const beta
    exact hd.deriv
  have hd2U : ∀ z : ℝ, iteratedDeriv 2 (linearAnsatzU gamma beta V) z =
      gamma * iteratedDeriv 2 V z := by
    intro z
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (linearAnsatzU gamma beta V) = fun ζ ↦ gamma * deriv V ζ := by
      ext ζ
      exact hdU ζ
    rw [hd1, deriv_const_mul_field]
  set sigma := waveSpeed alpha gamma beta
  set q := quadCoeffQ b gamma beta
  rw [isTravelingWaveODE_def]
  intro z
  constructor
  · have hfn1 :
        (fun ζ ↦ -alpha * gamma ^ 2 *
          (V ζ ^ 2 + (sigma + 2 * alpha * beta) / (alpha * gamma) * V ζ + q)) =
        (fun ζ ↦ deriv (fun ξ ↦
          -eps * gamma * iteratedDeriv 2 V ξ + gamma * V ξ ^ 3 + beta * V ξ ^ 2 +
            a * gamma * V ξ + beta * a - sigma * gamma * eta * deriv V ξ) ζ) := by
      ext ζ
      exact (hint ζ).1
    have hcongr := congrArg (fun f ↦ deriv f z) hfn1
    have hinner_eq :
        (fun ξ ↦ -eps * iteratedDeriv 2 (linearAnsatzU gamma beta V) ξ +
          (a + V ξ ^ 2) * linearAnsatzU gamma beta V ξ -
          sigma * eta * deriv (linearAnsatzU gamma beta V) ξ) =
        (fun ξ ↦ -eps * gamma * iteratedDeriv 2 V ξ + gamma * V ξ ^ 3 + beta * V ξ ^ 2 +
          a * gamma * V ξ + beta * a - sigma * gamma * eta * deriv V ξ) := by
      ext ξ
      rw [hd2U ξ, hdU ξ, linearAnsatzU_def]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hinner_eq, ← hcongr]
    have hquad_eq :
        (fun ζ ↦ -alpha * gamma ^ 2 *
          (V ζ ^ 2 + (sigma + 2 * alpha * beta) / (alpha * gamma) * V ζ + q)) =
        (fun ζ ↦ 0 * V ζ ^ 3 + (-alpha * gamma ^ 2) * V ζ ^ 2 +
          (-alpha * gamma ^ 2 * ((sigma + 2 * alpha * beta) / (alpha * gamma))) * V ζ +
          (-alpha * gamma ^ 2 * q)) := by
      ext ζ
      ring
    have hlhs_eq :
        (fun ζ ↦ sigma * linearAnsatzU gamma beta V ζ +
          alpha * linearAnsatzU gamma beta V ζ ^ 2) =
        (fun ζ ↦ 0 * linearAnsatzU gamma beta V ζ ^ 3 +
          alpha * linearAnsatzU gamma beta V ζ ^ 2 +
          sigma * linearAnsatzU gamma beta V ζ + 0) := by
      ext ζ
      ring
    rw [hquad_eq, (hasDerivAt_cubic_comp _ _ _ _ (hV_diff z).hasDerivAt).deriv,
      hlhs_eq, (hasDerivAt_cubic_comp _ _ _ _ (hU_diff z).hasDerivAt).deriv,
      hdU z, linearAnsatzU_def]
    by_cases hag : alpha * gamma = 0
    · by_cases ha : alpha = 0
      · subst ha
        simp [sigma, waveSpeed_def]
      · have hg : gamma = 0 := (mul_eq_zero.mp hag).resolve_left ha
        subst hg
        simp
    · have ha : alpha ≠ 0 := left_ne_zero_of_mul hag
      have hg : gamma ≠ 0 := right_ne_zero_of_mul hag
      field_simp
      ring
  · have h2z := (hint z).2
    have hsq_id : (gamma ^ 2 + 1) *
        (V z ^ 2 + 2 * gamma * beta / (gamma ^ 2 + 1) * V z + (beta ^ 2 - b) / (gamma ^ 2 + 1)) *
        V z = (linearAnsatzU gamma beta V z ^ 2 + V z ^ 2 - b) * V z := by
      have hden : gamma ^ 2 + 1 ≠ 0 := by positivity
      rw [linearAnsatzU_def]
      field_simp
      ring
    rw [hsq_id] at h2z
    linarith

/-- Explicit hyperbolic-tangent profile `v(z)` in Equation `(2.29)`. -/
@[expose] noncomputable def tanhWaveProfile (kappa v1 v2 z : ℝ) : ℝ :=
  (v2 + v1) / 2 - (v2 - v1) / 2 * Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z)

lemma tanhWaveProfile_def (kappa v1 v2 z : ℝ) :
    tanhWaveProfile kappa v1 v2 z =
      (v2 + v1) / 2 - (v2 - v1) / 2 * Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) := rfl

/-- The explicit hyperbolic-tangent profile `(2.29)` is `C^∞`. -/
theorem contDiff_tanhWaveProfile (kappa v1 v2 : ℝ) :
    ContDiff ℝ ⊤ (tanhWaveProfile kappa v1 v2) := by
  have hlin : ContDiff ℝ ⊤ (fun z : ℝ ↦ (1 / 2 : ℝ) * kappa * (v2 - v1) * z) :=
    contDiff_const.mul contDiff_id
  have htanh : ContDiff ℝ ⊤ (fun z : ℝ ↦ Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z)) :=
    Real.contDiff_tanh.comp hlin
  exact contDiff_const.sub (contDiff_const.mul htanh)

/-- Explicit derivative formula for `tanhWaveProfile`. -/
theorem hasDerivAt_tanhWaveProfile (kappa v1 v2 z : ℝ) :
    HasDerivAt (tanhWaveProfile kappa v1 v2)
      (-(1 / 4 : ℝ) * kappa * (v2 - v1) ^ 2 *
        (1 - Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) ^ 2)) z := by
  have hlin : HasDerivAt (fun ζ : ℝ ↦ (1 / 2 : ℝ) * kappa * (v2 - v1) * ζ)
      ((1 / 2 : ℝ) * kappa * (v2 - v1)) z := by
    simpa using (hasDerivAt_id z).const_mul ((1 / 2 : ℝ) * kappa * (v2 - v1))
  have htanh : HasDerivAt (fun ζ : ℝ ↦ Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * ζ))
      ((1 / Real.cosh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) ^ 2) *
        ((1 / 2 : ℝ) * kappa * (v2 - v1))) z :=
    (Real.hasDerivAt_tanh _).comp z hlin
  have hfull : HasDerivAt (tanhWaveProfile kappa v1 v2)
      (-((v2 - v1) / 2 *
        ((1 / Real.cosh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) ^ 2) *
          ((1 / 2 : ℝ) * kappa * (v2 - v1))))) z := by
    have hraw := (htanh.const_mul ((v2 - v1) / 2)).const_sub ((v2 + v1) / 2)
    have hfun : (fun x ↦ (v2 + v1) / 2 - (v2 - v1) / 2 *
        Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * x)) =
        tanhWaveProfile kappa v1 v2 := rfl
    rwa [hfun] at hraw
  convert hfull using 1
  rw [← Real.one_sub_tanh_sq]
  ring

/-- The hyperbolic-tangent profile `(2.29)` solves the Riccati ODE `(2.16)`. -/
theorem tanhWaveProfile_solves_riccati (kappa v1 v2 : ℝ) :
    IsRiccatiWaveODE kappa v1 v2 (tanhWaveProfile kappa v1 v2) := by
  rw [isRiccatiWaveODE_def]
  intro z
  rw [(hasDerivAt_tanhWaveProfile kappa v1 v2 z).deriv, tanhWaveProfile_def]
  ring

/-- The derivative magnitude `|dv/dz|` of `(2.29)` attains its global maximum at `z = 0`. -/
theorem tanhWaveProfile_deriv_extremum (kappa v1 v2 z : ℝ) :
    deriv (tanhWaveProfile kappa v1 v2) 0 = -(1 / 4 : ℝ) * kappa * (v2 - v1) ^ 2 ∧
    |deriv (tanhWaveProfile kappa v1 v2) z| ≤ |deriv (tanhWaveProfile kappa v1 v2) 0| := by
  rw [(hasDerivAt_tanhWaveProfile kappa v1 v2 0).deriv,
    (hasDerivAt_tanhWaveProfile kappa v1 v2 z).deriv]
  simp only [mul_zero, Real.tanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, mul_one]
  refine ⟨trivial, ?_⟩
  rw [Real.one_sub_tanh_sq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.cosh _ ^ 2)]
  have hcosh_ge : 1 ≤ Real.cosh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) :=
    Real.one_le_cosh _
  have hcosh_sq : 1 ≤ Real.cosh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) ^ 2 := by nlinarith
  have hinv_le : 1 / Real.cosh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hcosh_sq
  nlinarith [abs_nonneg (-(1 / 4 : ℝ) * kappa * (v2 - v1) ^ 2)]

/-- Asymptotic limits at `±∞`, range `(v_1, v_2)`, and kink / anti-kink monotonicity of `(2.29)`
when `v_1 < v_2`. -/
theorem tanhWaveProfile_asymptotics {kappa v1 v2 : ℝ} (hv : v1 < v2) :
    (∀ z : ℝ, v1 < tanhWaveProfile kappa v1 v2 z ∧ tanhWaveProfile kappa v1 v2 z < v2) ∧
    (0 < kappa →
      Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atTop (nhds v1) ∧
      Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atBot (nhds v2) ∧
      StrictAnti (tanhWaveProfile kappa v1 v2)) ∧
    (kappa < 0 →
      Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atTop (nhds v2) ∧
      Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atBot (nhds v1) ∧
      StrictMono (tanhWaveProfile kappa v1 v2)) := by
  have hspan : 0 < v2 - v1 := sub_pos.mpr hv
  refine ⟨fun z ↦ ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hsq : Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) ^ 2 < 1 := by
      have h1 := Real.one_sub_tanh_sq ((1 / 2 : ℝ) * kappa * (v2 - v1) * z)
      have hpos_cosh : 0 < 1 / Real.cosh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) ^ 2 := by
        positivity
      linarith
    have ht1 : -1 < Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) := by nlinarith
    have ht2 : Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z) < 1 := by nlinarith
    rw [tanhWaveProfile_def]
    constructor <;> nlinarith
  · have hc : 0 < (1 / 2 : ℝ) * kappa * (v2 - v1) := by positivity
    have htop : Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atTop (nhds v1) := by
      have hlin : Filter.Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * kappa * (v2 - v1) * z)
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
      have hcomp := (Real.tendsto_tanh_atTop.comp hlin).const_mul ((v2 - v1) / 2)
      have hsub := hcomp.const_sub ((v2 + v1) / 2)
      convert hsub using 2
      · simp [tanhWaveProfile_def]
      · ring
    have hbot : Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atBot (nhds v2) := by
      have hlin : Filter.Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * kappa * (v2 - v1) * z)
          Filter.atBot Filter.atBot :=
        Filter.Tendsto.const_mul_atBot hc Filter.tendsto_id
      have hcomp := (Real.tendsto_tanh_atBot.comp hlin).const_mul ((v2 - v1) / 2)
      have hsub := hcomp.const_sub ((v2 + v1) / 2)
      convert hsub using 2
      · simp [tanhWaveProfile_def]
      · ring
    refine ⟨htop, hbot, fun z1 z2 hz ↦ ?_⟩
    rw [tanhWaveProfile_def, tanhWaveProfile_def]
    have ht : Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z1) <
        Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z2) :=
      Real.tanh_lt_tanh_iff.mpr (mul_lt_mul_of_pos_left hz hc)
    nlinarith
  · have hc : (1 / 2 : ℝ) * kappa * (v2 - v1) < 0 := by nlinarith
    have htop : Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atTop (nhds v2) := by
      have hlin : Filter.Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * kappa * (v2 - v1) * z)
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg hc Filter.tendsto_id
      have hcomp := (Real.tendsto_tanh_atBot.comp hlin).const_mul ((v2 - v1) / 2)
      have hsub := hcomp.const_sub ((v2 + v1) / 2)
      convert hsub using 2
      · simp [tanhWaveProfile_def]
      · ring
    have hbot : Filter.Tendsto (tanhWaveProfile kappa v1 v2) Filter.atBot (nhds v1) := by
      have hlin : Filter.Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * kappa * (v2 - v1) * z)
          Filter.atBot Filter.atTop :=
        Filter.Tendsto.const_mul_atBot_of_neg hc Filter.tendsto_id
      have hcomp := (Real.tendsto_tanh_atTop.comp hlin).const_mul ((v2 - v1) / 2)
      have hsub := hcomp.const_sub ((v2 + v1) / 2)
      convert hsub using 2
      · simp [tanhWaveProfile_def]
      · ring
    refine ⟨htop, hbot, fun z1 z2 hz ↦ ?_⟩
    rw [tanhWaveProfile_def, tanhWaveProfile_def]
    have ht : Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z2) <
        Real.tanh ((1 / 2 : ℝ) * kappa * (v2 - v1) * z1) :=
      Real.tanh_lt_tanh_iff.mpr (mul_lt_mul_of_neg_left hz hc)
    nlinarith

/-- Main exact traveling-wave theorem for the dimensionless modified EOM system `(2.1)`–`(2.2)`:
under `b(\gamma^2 + 1) \ge \beta^2` and the algebraic constraints `(2.24)`–`(2.28)`, the explicit
hyperbolic-tangent waves `(2.7)` and `(2.29)` solve `(2.1)`–`(2.2)` on `ℝ × ℝ`. -/
theorem tanhWave_solves_dimensionlessPDE
    {alpha eps a b D eta gamma beta kappa : ℝ}
    (hkappa : kappa ≠ 0) (hdisc : 0 ≤ waveDiscrim b gamma beta)
    (hcon : SatisfiesAlgebraicConstraints alpha eps a b D eta gamma beta kappa) :
    let v1 := waveRootOne b gamma beta
    let v2 := waveRootTwo b gamma beta
    let V := tanhWaveProfile kappa v1 v2
    let U := linearAnsatzU gamma beta V
    let sigma := waveSpeed alpha gamma beta
    IsDimensionlessModifiedEOMSolution alpha eps a b D eta
      (fun x t ↦ U (x - sigma * t)) (fun x t ↦ V (x - sigma * t)) := by
  dsimp only
  set v1 := waveRootOne b gamma beta
  set v2 := waveRootTwo b gamma beta
  set V := tanhWaveProfile kappa v1 v2
  set U := linearAnsatzU gamma beta V
  set sigma := waveSpeed alpha gamma beta
  have hV_cinf : ContDiff ℝ ⊤ V := contDiff_tanhWaveProfile kappa v1 v2
  have hU_cinf : ContDiff ℝ ⊤ U := (contDiff_const.mul hV_cinf).add contDiff_const
  have hode := riccatiWaveODE_solves_travelingWaveODE hkappa hdisc hcon hV_cinf
    (tanhWaveProfile_solves_riccati kappa v1 v2)
  exact (travelingWave_pde_iff_ode alpha eps a b D eta sigma hU_cinf).mpr hode

/-- Main exact traveling-wave theorem in dimensional variables `(1.6)`–`(1.7)`. -/
theorem tanhWave_solves_dimPDE
    {M K epsBar xiBar a r s g alphaBar etaBar gamma beta kappa : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hr : 0 < r) (hg : 0 < g) (hkappa : kappa ≠ 0)
    (hdisc : 0 ≤ waveDiscrim (dimB s g r) gamma beta)
    (hcon : SatisfiesAlgebraicConstraints
      (dimAlpha alphaBar g M K) (dimEps epsBar r K g M) a (dimB s g r)
      (dimD K xiBar M) (dimEta etaBar r K g) gamma beta kappa) :
    let v1 := waveRootOne (dimB s g r) gamma beta
    let v2 := waveRootTwo (dimB s g r) gamma beta
    let V := tanhWaveProfile kappa v1 v2
    let U := linearAnsatzU gamma beta V
    let sigma := waveSpeed (dimAlpha alphaBar g M K) gamma beta
    let T := dimTimeScale g r K
    let X := dimLengthScale g r K M
    IsDimModifiedEOMSolution M K epsBar xiBar a r s g alphaBar etaBar
      (fun x' t' ↦ dimConcScale r g * U (x' / X - sigma * (t' / T)))
      (fun x' t' ↦ dimOrderScale g * V (x' / X - sigma * (t' / T))) := by
  dsimp only
  exact (dimPDE_iff_dimensionlessPDE hM hK hr hg _ _).mpr
    (tanhWave_solves_dimensionlessPDE hkappa hdisc hcon)

end

end Papers.arxiv_2511_14690
