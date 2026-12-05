module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ClohessyWiltshire
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Relative Spacecraft Motion: Third-Order CWH and Tschauner–Hempel Dynamics

Formalizes the circular and eccentric spacecraft relative-motion models from `arXiv:2512.18984v1`
(Section 5.1):

* **Circular third-order Clohessy–Wiltshire–Hill (CWH) equations**: $3 \times 3$ blocks
  `cwhXiMat`, `cwhOmegaMat`, quadratic/cubic gravitational corrections `cwhNonlinear2`,
  `cwhNonlinear3`, block-matrix RHS `cwhThirdOrderBlockRHS`, and equivalence with both
  `Dynamics.cwGenerator` / `Dynamics.cwThrustInputMat` and the componentwise equations
  (`cwhThirdOrderBlockRHS_eq_componentwise`).
* **Eccentric Keplerian / Tschauner–Hempel (TH) equations**: orbital radius `keplerRadius`,
  true-anomaly rate `trueAnomalyRate`, **corrected** true-anomaly acceleration `trueAnomalyAccel`
  (supplying the missing $\dot\nu$ chain-rule factor in `eq:r_ddnu`), **corrected**
  anomaly-domain operators `thXiMat`, `thOmegaMat`, `thAnomalyBlockRHS` (correcting the overall
  sign negation in `eq:cwh_Xi_Omega_eccentric_nu` / `eq:cwh_third_order_anomaly` and the
  `3/2` / `ν̇²` typos in `eq:cwh_block_form_third_eccentric_nu`), and the time-domain equations
  `thTimeDomainAccel`.
* **Exact mathematical bridges**: chain-rule proof of `hasDerivAt_trueAnomalyRate`, exact
  anomaly-to-time-domain equivalence `th_anomaly_to_time_domain`, and exact circular limit `e = 0`
  recovering the circular third-order CWH dynamics (`th_time_domain_circular_limit`).

## Main declarations

* `Papers.arxiv_2512_18984.cwhXiMat`, `Papers.arxiv_2512_18984.cwhOmegaMat`,
  `Papers.arxiv_2512_18984.cwhNonlinear2`, `Papers.arxiv_2512_18984.cwhNonlinear3`,
  `Papers.arxiv_2512_18984.cwhThirdOrderBlockRHS`.
* `Papers.arxiv_2512_18984.cwhLinearMat_eq_cwGenerator`,
  `Papers.arxiv_2512_18984.cwhThirdOrderBlockRHS_eq_componentwise`.
* `Papers.arxiv_2512_18984.keplerRadius`, `Papers.arxiv_2512_18984.trueAnomalyRate`,
  `Papers.arxiv_2512_18984.trueAnomalyAccel`,
  `Papers.arxiv_2512_18984.hasDerivAt_trueAnomalyRate`.
* `Papers.arxiv_2512_18984.thXiMat`, `Papers.arxiv_2512_18984.thOmegaMat`,
  `Papers.arxiv_2512_18984.thXiMat_thOmegaMat_zero`,
  `Papers.arxiv_2512_18984.thAnomalyAccel`,
  `Papers.arxiv_2512_18984.thTimeDomainAccel`,
  `Papers.arxiv_2512_18984.mu_div_keplerRadius_cube`,
  `Papers.arxiv_2512_18984.trueAnomalyAccel_eq_mul_sq`,
  `Papers.arxiv_2512_18984.th_anomaly_to_time_domain`,
  `Papers.arxiv_2512_18984.th_time_domain_circular_limit`,
  `Papers.arxiv_2512_18984.table1_initial_separation_sq_eq_one`,
  `Papers.arxiv_2512_18984.table2_periapse_radius_check`,
  `Papers.arxiv_2512_18984.th_paper_negated_xi_counterexample`.

## Source correspondence

* `sections/experimental_results.tex`: Eq. `eq:cwh_block_form_third`–
  `eq:cwh_third_order_dimensional`, Eq. `eq:r_dnu`–`eq:th_time_domain_componentwise_final`,
  Tables 1–2.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 5): `eq:r_ddnu` differentiates $\dot\nu$ with
respect to $\nu$ without multiplying by $\dot\nu$, `eq:cwh_Xi_Omega_eccentric_nu` /
`eq:cwh_third_order_anomaly` negate all entries of $\Xi_e(\nu)$ and $\Omega_e(\nu)$, and
`eq:cwh_block_form_third_eccentric_nu` writes $\bm{u}/\dot\nu^{-2}$ and omits the $3/2$ factor on
$\bm{g}^{(2)}$.
-/

@[expose] public section

namespace Papers.arxiv_2512_18984

open Matrix

section CircularCWH

/-- Linearized CWH gravity-gradient block `Ξ(n) = diag(3 n², 0, -n²)` (`eq:cwh_g1`). -/
def cwhXiMat (n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 3 * n ^ 2
    else if i.1 = 2 ∧ j.1 = 2 then -(n ^ 2)
    else 0

/-- Linearized CWH Coriolis block `Ω(n)` (`eq:cwh_g1`). -/
def cwhOmegaMat (n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then 2 * n
    else if i.1 = 1 ∧ j.1 = 0 then -(2 * n)
    else 0

/-- Entrywise evaluation of `cwhXiMat`. -/
@[simp, grind =]
lemma cwhXiMat_apply (n : ℝ) (i j : Fin 3) :
    cwhXiMat n i j =
      if i.1 = 0 ∧ j.1 = 0 then 3 * n ^ 2
      else if i.1 = 2 ∧ j.1 = 2 then -(n ^ 2)
      else 0 := rfl

/-- Entrywise evaluation of `cwhOmegaMat`. -/
@[simp, grind =]
lemma cwhOmegaMat_apply (n : ℝ) (i j : Fin 3) :
    cwhOmegaMat n i j =
      if i.1 = 0 ∧ j.1 = 1 then 2 * n
      else if i.1 = 1 ∧ j.1 = 0 then -(2 * n)
      else 0 := rfl

/-- Second-order CWH relative-gravity correction `g⁽²⁾(q)` (`eq:cwh_g2_g3`). -/
def cwhNonlinear2 (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦
    if i.1 = 0 then -2 * q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
    else if i.1 = 1 then 2 * q 0 * q 1
    else 2 * q 0 * q 2

/-- Third-order CWH relative-gravity correction `g⁽³⁾(q)` (`eq:cwh_g2_g3`). -/
noncomputable def cwhNonlinear3 (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦
    if i.1 = 0 then 4 * q 0 ^ 3 - 6 * q 0 * q 1 ^ 2 - 6 * q 0 * q 2 ^ 2
    else if i.1 = 1 then -6 * q 0 ^ 2 * q 1 + (3 / 2 : ℝ) * (q 1 ^ 3 + q 1 * q 2 ^ 2)
    else -6 * q 0 ^ 2 * q 2 + (3 / 2 : ℝ) * (q 1 ^ 2 * q 2 + q 2 ^ 3)

@[simp, grind =]
lemma cwhNonlinear2_apply (q : Fin 3 → ℝ) (i : Fin 3) :
    cwhNonlinear2 q i =
      if i.1 = 0 then -2 * q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
      else if i.1 = 1 then 2 * q 0 * q 1
      else 2 * q 0 * q 2 := rfl

@[simp, grind =]
lemma cwhNonlinear3_apply (q : Fin 3 → ℝ) (i : Fin 3) :
    cwhNonlinear3 q i =
      if i.1 = 0 then 4 * q 0 ^ 3 - 6 * q 0 * q 1 ^ 2 - 6 * q 0 * q 2 ^ 2
      else if i.1 = 1 then -6 * q 0 ^ 2 * q 1 + (3 / 2 : ℝ) * (q 1 ^ 3 + q 1 * q 2 ^ 2)
      else -6 * q 0 ^ 2 * q 2 + (3 / 2 : ℝ) * (q 1 ^ 2 * q 2 + q 2 ^ 3) := rfl

/-- Position projection extracting `(x 0, x 1, x 2)` from a 6D relative state `x : Fin 6 → ℝ`. -/
def relPos (x : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ x (Fin.castAdd 3 i)

/-- Velocity projection extracting `(x 3, x 4, x 5)` from a 6D relative state `x : Fin 6 → ℝ`. -/
def relVel (x : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ x (Fin.natAdd 3 i)

/-- Block-matrix linear CWH matrix `[[0, I], [Ξ(n), Ω(n)]]`. -/
def cwhLinearBlockMat (n : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 3 then
      if hj : j.1 < 3 then 0 else if i.1 = j.1 - 3 then 1 else 0
    else
      if hj : j.1 < 3 then cwhXiMat n ⟨i.1 - 3, by omega⟩ ⟨j.1, hj⟩
      else cwhOmegaMat n ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩

/-- The block-matrix linear CWH operator `cwhLinearBlockMat n` equals `Dynamics.cwGenerator n`. -/
theorem cwhLinearMat_eq_cwGenerator (n : ℝ) :
    cwhLinearBlockMat n = Dynamics.cwGenerator n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cwhLinearBlockMat, Dynamics.cwGenerator_apply, cwhXiMat_apply, cwhOmegaMat_apply]

/-- Full third-order circular CWH vector field (`eq:cwh_block_form_third`) built directly from
`Dynamics.cwGenerator n` and `Dynamics.cwThrustInputMat 1`. -/
noncomputable def cwhThirdOrderBlockRHS (n R₀ : ℝ) (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  fun i ↦
    (Dynamics.cwGenerator n *ᵥ x + Dynamics.cwThrustInputMat 1 *ᵥ u) i +
      if hi : i.1 < 3 then 0
      else (3 * n ^ 2 / (2 * R₀)) * cwhNonlinear2 (relPos x) ⟨i.1 - 3, by omega⟩ +
           (n ^ 2 / R₀ ^ 2) * cwhNonlinear3 (relPos x) ⟨i.1 - 3, by omega⟩

/-- Definitional expansion of `cwhThirdOrderBlockRHS`. -/
lemma cwhThirdOrderBlockRHS_def (n R₀ : ℝ) (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) (i : Fin 6) :
    cwhThirdOrderBlockRHS n R₀ u x i =
      (Dynamics.cwGenerator n *ᵥ x + Dynamics.cwThrustInputMat 1 *ᵥ u) i +
        if hi : i.1 < 3 then 0
        else (3 * n ^ 2 / (2 * R₀)) * cwhNonlinear2 (relPos x) ⟨i.1 - 3, by omega⟩ +
             (n ^ 2 / R₀ ^ 2) * cwhNonlinear3 (relPos x) ⟨i.1 - 3, by omega⟩ := rfl

/-- Componentwise equivalence between the block-form third-order circular CWH equations
(`eq:cwh_block_form_third`) and the scalar differential equations
(`eq:cwh_third_order_dimensional`). -/
theorem cwhThirdOrderBlockRHS_eq_componentwise (n R₀ : ℝ) (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) :
    (∀ i : Fin 3, cwhThirdOrderBlockRHS n R₀ u x (Fin.castAdd 3 i) = relVel x i) ∧
    cwhThirdOrderBlockRHS n R₀ u x 3 =
      2 * n * relVel x 1 + 3 * n ^ 2 * relPos x 0 + u 0 +
      (n ^ 2 / R₀) * (-3 * relPos x 0 ^ 2 + (3 / 2 : ℝ) * (relPos x 1 ^ 2 + relPos x 2 ^ 2)) +
      (n ^ 2 / R₀ ^ 2) *
        (4 * relPos x 0 ^ 3 - 6 * relPos x 0 * relPos x 1 ^ 2 - 6 * relPos x 0 * relPos x 2 ^ 2) ∧
    cwhThirdOrderBlockRHS n R₀ u x 4 =
      -(2 * n * relVel x 0) + u 1 +
      (n ^ 2 / R₀) * (3 * relPos x 0 * relPos x 1) +
      (n ^ 2 / R₀ ^ 2) *
        (-6 * relPos x 0 ^ 2 * relPos x 1 +
          (3 / 2 : ℝ) * (relPos x 1 ^ 3 + relPos x 1 * relPos x 2 ^ 2)) ∧
    cwhThirdOrderBlockRHS n R₀ u x 5 =
      -(n ^ 2 * relPos x 2) + u 2 +
      (n ^ 2 / R₀) * (3 * relPos x 0 * relPos x 2) +
      (n ^ 2 / R₀ ^ 2) *
        (-6 * relPos x 0 ^ 2 * relPos x 2 +
          (3 / 2 : ℝ) * (relPos x 1 ^ 2 * relPos x 2 + relPos x 2 ^ 3)) := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [cwhThirdOrderBlockRHS, Dynamics.cwGenerator_apply, Dynamics.cwThrustInputMat_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, relVel]
  · simp [cwhThirdOrderBlockRHS, Dynamics.cwGenerator_apply, Dynamics.cwThrustInputMat_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, relPos, relVel,
      cwhNonlinear2_apply, cwhNonlinear3_apply]
    ring
  · simp [cwhThirdOrderBlockRHS, Dynamics.cwGenerator_apply, Dynamics.cwThrustInputMat_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, relPos, relVel,
      cwhNonlinear2_apply, cwhNonlinear3_apply]
    ring
  · simp [cwhThirdOrderBlockRHS, Dynamics.cwGenerator_apply, Dynamics.cwThrustInputMat_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, relPos,
      cwhNonlinear2_apply, cwhNonlinear3_apply]
    ring

end CircularCWH

section EccentricTschaunerHempel

/-- Instantaneous Keplerian orbital radius `r(ν) = a (1 - e²) / (1 + e cos ν)`. -/
noncomputable def keplerRadius (a e ν : ℝ) : ℝ :=
  a * (1 - e ^ 2) / (1 + e * Real.cos ν)

/-- Definitional formula for `keplerRadius`. -/
lemma keplerRadius_def (a e ν : ℝ) :
    keplerRadius a e ν = a * (1 - e ^ 2) / (1 + e * Real.cos ν) := rfl

/-- True-anomaly angular rate `ν̇(ν) = √(μ / a³) (1 + e cos ν)² / (1 - e²)^(3/2)`
(`eq:r_dnu`). -/
noncomputable def trueAnomalyRate (μ a e ν : ℝ) : ℝ :=
  Real.sqrt (μ / a ^ 3) * (1 + e * Real.cos ν) ^ 2 / (1 - e ^ 2) ^ (3 / 2 : ℝ)

/-- Definitional formula for `trueAnomalyRate`. -/
lemma trueAnomalyRate_def (μ a e ν : ℝ) :
    trueAnomalyRate μ a e ν =
      Real.sqrt (μ / a ^ 3) * (1 + e * Real.cos ν) ^ 2 / (1 - e ^ 2) ^ (3 / 2 : ℝ) := rfl

/-- Corrected true-anomaly angular acceleration
`ν̈(ν) = -2 (μ / a³) e sin ν (1 + e cos ν)³ / (1 - e²)³`, obtained from `d(ν̇)/dt = (dν̇/dν) ν̇`
(correcting `eq:r_ddnu`, which omits the chain-rule factor `ν̇`). -/
noncomputable def trueAnomalyAccel (μ a e ν : ℝ) : ℝ :=
  -2 * (μ / a ^ 3) * e * Real.sin ν * (1 + e * Real.cos ν) ^ 3 / (1 - e ^ 2) ^ 3

/-- Definitional formula for `trueAnomalyAccel`. -/
lemma trueAnomalyAccel_def (μ a e ν : ℝ) :
    trueAnomalyAccel μ a e ν =
      -2 * (μ / a ^ 3) * e * Real.sin ν * (1 + e * Real.cos ν) ^ 3 / (1 - e ^ 2) ^ 3 := rfl

private lemma kepler_rpow_sqrt_sq {μ a e : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (he : e ^ 2 < 1) :
    0 < 1 - e ^ 2 ∧
      ((1 - e ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (1 - e ^ 2) ^ 3 ∧
      Real.sqrt (μ / a ^ 3) ^ 2 = μ / a ^ 3 := by
  have h1e_pos : 0 < 1 - e ^ 2 := sub_pos.mpr he
  have hpow3 : ((1 - e ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (1 - e ^ 2) ^ 3 := by
    rw [← Real.rpow_natCast ((1 - e ^ 2) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul h1e_pos.le]
    norm_num
  have hsqrt : Real.sqrt (μ / a ^ 3) ^ 2 = μ / a ^ 3 :=
    Real.sq_sqrt (div_nonneg hμ (pow_nonneg ha.le 3))
  exact ⟨h1e_pos, hpow3, hsqrt⟩

/-- Chain-rule verification of `trueAnomalyAccel`: whenever `dν/dt = trueAnomalyRate μ a e (ν t)`
on an elliptic orbit (`0 ≤ μ`, `0 < a`, `|e| < 1`), `d(ν̇(ν(t)))/dt = trueAnomalyAccel μ a e (ν t)`.
-/
theorem hasDerivAt_trueAnomalyRate {μ a e : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (he : e ^ 2 < 1)
    {ν : ℝ → ℝ} {t : ℝ} (hν : HasDerivAt ν (trueAnomalyRate μ a e (ν t)) t) :
    HasDerivAt (fun s ↦ trueAnomalyRate μ a e (ν s)) (trueAnomalyAccel μ a e (ν t)) t := by
  obtain ⟨h1e_pos, hpow3, hsqrt⟩ := kepler_rpow_sqrt_sq hμ ha he
  have hcos : HasDerivAt (fun s ↦ 1 + e * Real.cos (ν s))
      (e * (-Real.sin (ν t) * trueAnomalyRate μ a e (ν t))) t :=
    (((Real.hasDerivAt_cos (ν t)).comp t hν).const_mul e).const_add 1
  have hsq : HasDerivAt (fun s ↦ (1 + e * Real.cos (ν s)) ^ 2)
      (2 * (1 + e * Real.cos (ν t)) *
        (e * (-Real.sin (ν t) * trueAnomalyRate μ a e (ν t)))) t := by
    simpa [pow_one] using hcos.fun_pow 2
  have hfull : HasDerivAt (fun s ↦ trueAnomalyRate μ a e (ν s))
      (Real.sqrt (μ / a ^ 3) * (2 * (1 + e * Real.cos (ν t)) *
        (e * (-Real.sin (ν t) * trueAnomalyRate μ a e (ν t)))) /
          (1 - e ^ 2) ^ (3 / 2 : ℝ)) t :=
    (hsq.const_mul (Real.sqrt (μ / a ^ 3))).div_const ((1 - e ^ 2) ^ (3 / 2 : ℝ))
  refine hfull.congr_deriv ?_
  dsimp only [trueAnomalyRate, trueAnomalyAccel]
  have hden1 : (1 - e ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1e_pos _).ne'
  have hden2 : (1 - e ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1e_pos.ne'
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  field_simp [hden1, hden2]
  rw [hsqrt, hpow3]
  field_simp [ha3]

/-- Corrected Tschauner–Hempel anomaly-domain gravity-gradient matrix `Ξ_e(ν)`
(correcting the negated entries in `eq:cwh_Xi_Omega_eccentric_nu`). -/
noncomputable def thXiMat (e ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then (3 + e * Real.cos ν) / (1 + e * Real.cos ν)
    else if i.1 = 0 ∧ j.1 = 1 then -(2 * e * Real.sin ν / (1 + e * Real.cos ν))
    else if i.1 = 1 ∧ j.1 = 0 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
    else if i.1 = 1 ∧ j.1 = 1 then e * Real.cos ν / (1 + e * Real.cos ν)
    else if i.1 = 2 ∧ j.1 = 2 then -(1 / (1 + e * Real.cos ν))
    else 0

/-- Corrected Tschauner–Hempel anomaly-domain velocity coupling matrix `Ω_e(ν)`
(correcting the negated entries in `eq:cwh_Xi_Omega_eccentric_nu`). -/
noncomputable def thOmegaMat (e ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
    else if i.1 = 0 ∧ j.1 = 1 then 2
    else if i.1 = 1 ∧ j.1 = 0 then -2
    else if i.1 = 1 ∧ j.1 = 1 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
    else if i.1 = 2 ∧ j.1 = 2 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
    else 0

/-- Entrywise evaluation of `thXiMat`. -/
@[simp, grind =]
lemma thXiMat_apply (e ν : ℝ) (i j : Fin 3) :
    thXiMat e ν i j =
      if i.1 = 0 ∧ j.1 = 0 then (3 + e * Real.cos ν) / (1 + e * Real.cos ν)
      else if i.1 = 0 ∧ j.1 = 1 then -(2 * e * Real.sin ν / (1 + e * Real.cos ν))
      else if i.1 = 1 ∧ j.1 = 0 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
      else if i.1 = 1 ∧ j.1 = 1 then e * Real.cos ν / (1 + e * Real.cos ν)
      else if i.1 = 2 ∧ j.1 = 2 then -(1 / (1 + e * Real.cos ν))
      else 0 := rfl

/-- Entrywise evaluation of `thOmegaMat`. -/
@[simp, grind =]
lemma thOmegaMat_apply (e ν : ℝ) (i j : Fin 3) :
    thOmegaMat e ν i j =
      if i.1 = 0 ∧ j.1 = 0 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
      else if i.1 = 0 ∧ j.1 = 1 then 2
      else if i.1 = 1 ∧ j.1 = 0 then -2
      else if i.1 = 1 ∧ j.1 = 1 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
      else if i.1 = 2 ∧ j.1 = 2 then 2 * e * Real.sin ν / (1 + e * Real.cos ν)
      else 0 := rfl

/-- At `e = 0`, `thXiMat` and `thOmegaMat` reduce to the unit-rate circular CWH blocks. -/
theorem thXiMat_thOmegaMat_zero (ν : ℝ) :
    thXiMat 0 ν = cwhXiMat 1 ∧ thOmegaMat 0 ν = cwhOmegaMat 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Corrected Tschauner–Hempel anomaly-domain acceleration `q''(ν)`
(`eq:cwh_block_form_third_eccentric_nu` with corrected `thXiMat`, `thOmegaMat`, `u / ν̇²`, and
`3/2` factor on `g⁽²⁾`). -/
noncomputable def thAnomalyAccel (μ a e ν : ℝ) (q q' u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  thXiMat e ν *ᵥ q + thOmegaMat e ν *ᵥ q' +
    (1 / trueAnomalyRate μ a e ν ^ 2) •
      (u + (3 * μ / (2 * keplerRadius a e ν ^ 4)) • cwhNonlinear2 q +
        (μ / keplerRadius a e ν ^ 5) • cwhNonlinear3 q)

/-- Time-domain Tschauner–Hempel relative acceleration `q̈(t)`
(`eq:th_time_domain_componentwise_final`). -/
noncomputable def thTimeDomainAccel (μ a e ν : ℝ) (q qdot u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let νdot := trueAnomalyRate μ a e ν
  let νddot := trueAnomalyAccel μ a e ν
  let r := keplerRadius a e ν
  let nl := (3 * μ / (2 * r ^ 4)) • cwhNonlinear2 q + (μ / r ^ 5) • cwhNonlinear3 q
  fun i ↦
    if i.1 = 0 then 2 * νdot * qdot 1 + νdot ^ 2 * q 0 + νddot * q 1 +
      2 * (μ / r ^ 3) * q 0 + u 0 + nl 0
    else if i.1 = 1 then -(2 * νdot * qdot 0) - νddot * q 0 + νdot ^ 2 * q 1 -
      (μ / r ^ 3) * q 1 + u 1 + nl 1
    else -((μ / r ^ 3) * q 2) + u 2 + nl 2

/-- Definitional expansion of `thTimeDomainAccel`. -/
lemma thTimeDomainAccel_def (μ a e ν : ℝ) (q qdot u : Fin 3 → ℝ) (i : Fin 3) :
    thTimeDomainAccel μ a e ν q qdot u i =
      let νdot := trueAnomalyRate μ a e ν
      let νddot := trueAnomalyAccel μ a e ν
      let r := keplerRadius a e ν
      let nl := (3 * μ / (2 * r ^ 4)) • cwhNonlinear2 q + (μ / r ^ 5) • cwhNonlinear3 q
      if i.1 = 0 then 2 * νdot * qdot 1 + νdot ^ 2 * q 0 + νddot * q 1 +
        2 * (μ / r ^ 3) * q 0 + u 0 + nl 0
      else if i.1 = 1 then -(2 * νdot * qdot 0) - νddot * q 0 + νdot ^ 2 * q 1 -
        (μ / r ^ 3) * q 1 + u 1 + nl 1
      else -((μ / r ^ 3) * q 2) + u 2 + nl 2 := rfl

/-- Keplerian algebraic identity linking `μ / r(ν)³` and `ν̇(ν)²`:
`μ / r(ν)³ = ν̇(ν)² / (1 + e cos ν)` for `0 ≤ μ`, `0 < a`, `|e| < 1`, `1 + e cos ν ≠ 0`. -/
theorem mu_div_keplerRadius_cube {μ a e ν : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (he : e ^ 2 < 1)
    (hcos : 1 + e * Real.cos ν ≠ 0) :
    μ / keplerRadius a e ν ^ 3 = trueAnomalyRate μ a e ν ^ 2 / (1 + e * Real.cos ν) := by
  obtain ⟨h1e_pos, hpow3, hsqrt⟩ := kepler_rpow_sqrt_sq hμ ha he
  dsimp only [keplerRadius, trueAnomalyRate]
  simp only [div_pow, mul_pow, hpow3]
  have ha0 : a ≠ 0 := ha.ne'
  have h1e0 : 1 - e ^ 2 ≠ 0 := h1e_pos.ne'
  field_simp [ha0, h1e0, hcos]
  rw [hsqrt]
  field_simp [ha0]

/-- Keplerian algebraic identity linking `ν̈(ν)` to `ν̇(ν)²`:
`ν̈(ν) = -2 ν̇(ν)² e sin ν / (1 + e cos ν)`. -/
theorem trueAnomalyAccel_eq_mul_sq {μ a e ν : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (he : e ^ 2 < 1)
    (hcos : 1 + e * Real.cos ν ≠ 0) :
    trueAnomalyAccel μ a e ν =
      -(2 * trueAnomalyRate μ a e ν ^ 2 * e * Real.sin ν / (1 + e * Real.cos ν)) := by
  obtain ⟨h1e_pos, hpow3, hsqrt⟩ := kepler_rpow_sqrt_sq hμ ha he
  dsimp only [trueAnomalyAccel, trueAnomalyRate]
  simp only [div_pow, mul_pow, hpow3]
  have ha0 : a ≠ 0 := ha.ne'
  have h1e0 : 1 - e ^ 2 ≠ 0 := h1e_pos.ne'
  field_simp [ha0, h1e0, hcos]
  rw [hsqrt]
  field_simp [ha0]

/-- **Exact equivalence between corrected anomaly-domain and time-domain Tschauner–Hempel
dynamics**: substituting `q' = q̇ / ν̇` into `ν̈ q' + ν̇² q''` produces `thTimeDomainAccel`. -/
theorem th_anomaly_to_time_domain {μ a e ν : ℝ} (hμ : 0 < μ) (ha : 0 < a) (he : e ^ 2 < 1)
    (hcos : 1 + e * Real.cos ν ≠ 0) (q qdot u : Fin 3 → ℝ) :
    let νdot := trueAnomalyRate μ a e ν
    let νddot := trueAnomalyAccel μ a e ν
    let q' : Fin 3 → ℝ := (1 / νdot) • qdot
    (νddot • q' + νdot ^ 2 • thAnomalyAccel μ a e ν q q' u) =
      thTimeDomainAccel μ a e ν q qdot u := by
  intro νdot νddot q'
  have h1e_pos : 0 < 1 - e ^ 2 := sub_pos.mpr he
  have hr_ne : keplerRadius a e ν ≠ 0 := by
    dsimp [keplerRadius]
    exact div_ne_zero (mul_ne_zero ha.ne' h1e_pos.ne') hcos
  have hνdot_ne : νdot ≠ 0 := by
    dsimp [νdot, trueAnomalyRate]
    have hsqrt_pos : 0 < Real.sqrt (μ / a ^ 3) := Real.sqrt_pos.mpr (div_pos hμ (pow_pos ha 3))
    have hpow_ne : (1 + e * Real.cos ν) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    have hrpow_ne : (1 - e ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1e_pos _).ne'
    exact div_ne_zero (mul_ne_zero hsqrt_pos.ne' hpow_ne) hrpow_ne
  have hμr : μ / keplerRadius a e ν ^ 3 = νdot ^ 2 / (1 + e * Real.cos ν) :=
    mu_div_keplerRadius_cube hμ.le ha he hcos
  have hνdd : νddot = -(2 * νdot ^ 2 * e * Real.sin ν / (1 + e * Real.cos ν)) :=
    trueAnomalyAccel_eq_mul_sq hμ.le ha he hcos
  dsimp only [νdot, νddot, q', thAnomalyAccel, thTimeDomainAccel] at hνdd hμr hνdot_ne ⊢
  ext i
  fin_cases i <;>
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, thXiMat_apply, thOmegaMat_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one,
      one_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      true_and, false_and, ↓reduceIte, zero_mul, add_zero, zero_add]
    rw [hνdd, hμr]
    field_simp [hνdot_ne, hcos, hr_ne]
    ring

/-- **Circular-orbit specialization (`e = 0`)**: with `a = R₀`, `μ = n² R₀³`, `0 < R₀`, `0 ≤ n`,
the eccentric time-domain Tschauner–Hempel dynamics `thTimeDomainAccel` reduce identically to the
velocity-derivative block of `cwhThirdOrderBlockRHS` (`eq:cwh_third_order_dimensional`). -/
theorem th_time_domain_circular_limit {n R₀ : ℝ} (hn : 0 ≤ n) (hR₀ : 0 < R₀)
    (ν : ℝ) (q qdot u : Fin 3 → ℝ) :
    let μ := n ^ 2 * R₀ ^ 3
    thTimeDomainAccel μ R₀ 0 ν q qdot u =
      fun i ↦
        cwhThirdOrderBlockRHS n R₀ u (fun j ↦
          if hj : j.1 < 3 then q ⟨j.1, hj⟩ else qdot ⟨j.1 - 3, by omega⟩) (Fin.natAdd 3 i) := by
  intro μ
  have hr : keplerRadius R₀ 0 ν = R₀ := by simp [keplerRadius]
  have hνd : trueAnomalyRate μ R₀ 0 ν = n := by
    dsimp [trueAnomalyRate, μ]
    have hR3 : R₀ ^ 3 ≠ 0 := pow_ne_zero 3 hR₀.ne'
    rw [mul_div_cancel_right₀ (n ^ 2) hR3, Real.sqrt_sq hn]
    simp
  have hνdd : trueAnomalyAccel μ R₀ 0 ν = 0 := by simp [trueAnomalyAccel]
  have hμr3 : μ / R₀ ^ 3 = n ^ 2 := by
    dsimp [μ]; exact mul_div_cancel_right₀ (n ^ 2) (pow_ne_zero 3 hR₀.ne')
  have hμr4 : 3 * μ / (2 * R₀ ^ 4) = 3 * n ^ 2 / (2 * R₀) := by
    dsimp [μ]; field_simp [hR₀.ne']
  have hμr5 : μ / R₀ ^ 5 = n ^ 2 / R₀ ^ 2 := by
    dsimp [μ]; field_simp [hR₀.ne']
  ext i
  fin_cases i <;>
    simp [thTimeDomainAccel, cwhThirdOrderBlockRHS, hr, hνd, hνdd, hμr3, hμr4, hμr5,
      Dynamics.cwGenerator_apply, Dynamics.cwThrustInputMat_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Fin.sum_univ_three, relPos, cwhNonlinear2_apply, cwhNonlinear3_apply]
  ring

/-- Table 1 initial relative state separation check:
`‖[√2 / 2, 0, √2 / 2, 0, 0, 0]‖₂² = 1`. -/
theorem table1_initial_separation_sq_eq_one :
    let q₀ : Fin 6 → ℝ :=
      ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2, 0, 0, 0]
    q₀ ⬝ᵥ q₀ = 1 := by
  intro q₀
  simp [dotProduct, Fin.sum_univ_six, q₀]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Table 2 periapse radius check: for `a = 22903.33` and `e = 0.7`, `r(0) = a (1 - e) = 6870.999`
(`≈ 6871` km, matching the Table 1 circular radius). -/
theorem table2_periapse_radius_check :
    keplerRadius (22903.33 : ℝ) 0.7 0 = 6870.999 := by
  simp [keplerRadius]
  norm_num

/-- Counterexample showing that negating `thXiMat 0 ν` (as in `eq:cwh_Xi_Omega_eccentric_nu`) fails
to recover the circular CWH block `cwhXiMat 1` (`(-thXiMat 0 0) 0 0 = -3 ≠ 3 = cwhXiMat 1 0 0`). -/
theorem th_paper_negated_xi_counterexample :
    (-(thXiMat 0 0)) 0 0 ≠ cwhXiMat 1 0 0 := by
  simp [thXiMat_apply, cwhXiMat_apply]
  norm_num

end EccentricTschaunerHempel

end Papers.arxiv_2512_18984
