module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_02546.WeightsAndDistributions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Thermodynamic Quantities for $\alpha$-Statistics

Formalizes Section 5 of M. H. Naghizadeh Ardabili, Omid Yahyayi Monem,
M. Nattagh Najafi, and H. Mohammadzadeh, *Haldane-Inspired Generalized Statistics*
(`arXiv:2511.02546v1`, `BPT.tex:223-268`).

## Main declarations

* `dispersionEnergy`, `nonRelativisticEnergy`, `ultraRelativisticEnergy`: power-law energy-momentum
  dispersion $\epsilon = a p^\sigma$ and its non-relativistic ($\sigma = 2, a = 1/(2m)$) and
  ultra-relativistic ($\sigma = 1, a = c$) limits (`BPT.tex:226-230`).
* `dosConstant`, `densityOfStates`: $D$-dimensional density of single-particle states
  $\Omega(\epsilon) = A^D \Gamma(D/\sigma)^{-1} \epsilon^{D/\sigma - 1}$ with
  $A = L\sqrt{\pi} / (a^{1/\sigma} h)$ (`BPT.tex:234-238`).
* `wDispersionEq`, `epsOfW`, `dEpsDw`, `hasDerivAt_epsOfW`, `dEpsDw_pos_of_gt`, `dEpsDw_pos`:
  continuum occupation variable $w = u + \alpha$, energy relation
  $\beta(\epsilon - \mu) = (1 - \alpha)\ln(w + 1) + \alpha\ln(w - 1)$,
  and exact derivative $d\epsilon/dw = \beta^{-1}(w + 2\alpha - 1)/(w^2 - 1)$
  (`BPT.tex:243-247`).
* `isLowerLimitW0`, `existsUnique_lowerLimitW0`, `existsUnique_lowerLimitW0_zero`,
  `existsUnique_lowerLimitW0_neg`, `not_exists_lowerLimitW0_neg`: lower integration limit $w_0$ at
  $\epsilon = 0$, existence and uniqueness across interpolating ($0 < \alpha \le 1$), bosonic
  ($\alpha = 0$), and hyperbosonic ($\alpha < 0$, $z < z_c(\alpha)$) regimes, and non-existence
  above $z_c(\alpha)$ (`BPT.tex:262-264,547`).
* `tendsto_epsOfW_atTop`, `epsOfW_image_Ioi`, `epsOfW_image_Ioi_of_neg`, `epsOfW_image_Ioi_zero`,
  `epsOfW_invFunOn_satisfies_alphaOccupEq`: asymptotic divergence, surjectivity onto $(0, \infty)$,
  and connection of the inverse energy map back to `alphaOccupEq`.
* `internalEnergyW`, `particleNumberW`, `internalEnergyEps_eq_internalEnergyW`,
  `particleNumberEps_eq_particleNumberW`, `integrableOn_internalEnergyW`,
  `integrableOn_particleNumberW`, `thermodynamics_nonvacuity_witness`: transformed improper
  integrals for internal energy $U$ and total particle number $N$, unconditional change-of-variables
  equivalences, integrability, and non-vacuity witness (`BPT.tex:251-259`).

## Source correspondence

* Section 5 (`BPT.tex:223-268`): `dispersionEnergy`, `nonRelativisticEnergy`,
  `ultraRelativisticEnergy`, `dosConstant`, `densityOfStates`, `wDispersionEq`, `epsOfW`,
  `dEpsDw`, `hasDerivAt_epsOfW`, `isLowerLimitW0`, `existsUnique_lowerLimitW0`,
  `existsUnique_lowerLimitW0_zero`, `existsUnique_lowerLimitW0_neg`,
  `not_exists_lowerLimitW0_neg`, `internalEnergyW`, `particleNumberW`,
  `internalEnergyEps_eq_internalEnergyW`, `particleNumberEps_eq_particleNumberW`,
  `thermodynamics_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Set

/-! ### Dispersion relation and density of states -/

/-- General power-law energy-momentum dispersion relation $\epsilon = a p^\sigma$
(`BPT.tex:226`). -/
@[expose] noncomputable def dispersionEnergy (a p sigma : ℝ) : ℝ :=
  a * p ^ sigma

/-- Non-relativistic kinetic energy $\epsilon = p^2 / (2m)$ ($\sigma = 2$, $a = 1/(2m)$)
(`BPT.tex:230`). -/
@[expose] noncomputable def nonRelativisticEnergy (m p : ℝ) : ℝ :=
  dispersionEnergy (1 / (2 * m)) p 2

@[simp]
theorem nonRelativisticEnergy_eq (m p : ℝ) : nonRelativisticEnergy m p = p ^ 2 / (2 * m) := by
  simp only [nonRelativisticEnergy, dispersionEnergy, Real.rpow_two]
  ring

/-- Ultra-relativistic kinetic energy $\epsilon = p c$ ($\sigma = 1$, $a = c$)
(`BPT.tex:230`). -/
@[expose] noncomputable def ultraRelativisticEnergy (c p : ℝ) : ℝ :=
  dispersionEnergy c p 1

@[simp]
theorem ultraRelativisticEnergy_eq (c p : ℝ) : ultraRelativisticEnergy c p = p * c := by
  simp [ultraRelativisticEnergy, dispersionEnergy, mul_comm]

/-- Normalization constant $A = \frac{L\sqrt{\pi}}{a^{1/\sigma} h}$ in the $D$-dimensional
density of states (`BPT.tex:238`). -/
@[expose] noncomputable def dosConstant (L a sigma h : ℝ) : ℝ :=
  L * Real.sqrt Real.pi / (a ^ (1 / sigma) * h)

theorem dosConstant_def (L a sigma h : ℝ) :
    dosConstant L a sigma h = L * Real.sqrt Real.pi / (a ^ (1 / sigma) * h) :=
  rfl

/-- Single-particle density of states $\Omega(\epsilon) = \frac{A^D}{\Gamma(D/\sigma)}
\epsilon^{D/\sigma - 1}$ in $D$ dimensions (`BPT.tex:234`). -/
@[expose] noncomputable def densityOfStates (D sigma A eps : ℝ) : ℝ :=
  A ^ D / Real.Gamma (D / sigma) * eps ^ (D / sigma - 1)

/-! ### Change of variable $w = u + \alpha$ and lower integration limit $w_0$ -/

/-- Continuum dispersion-occupation relation
$\beta (\epsilon - \mu) = (1 - \alpha) \ln(w + 1) + \alpha \ln(w - 1)$
with $w = u + \alpha = n^{-1}$ (`BPT.tex:245`). -/
@[expose] noncomputable def wDispersionEq (alpha beta eps mu w : ℝ) : Prop :=
  beta * (eps - mu) = (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1)

/-- Energy $\epsilon(w) = \beta^{-1} \ln\bigl((w + 1)^{1 - \alpha} (w - 1)^\alpha z\bigr)$
expressed as a function of $w = n^{-1}$ (`BPT.tex:245,253`). -/
@[expose] noncomputable def epsOfW (alpha beta z w : ℝ) : ℝ :=
  beta⁻¹ * Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)

theorem epsOfW_def (alpha beta z w : ℝ) :
    epsOfW alpha beta z w = beta⁻¹ * Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) :=
  rfl

/-- Simplified form of $\epsilon(w)$ at $\alpha = 0$: $\epsilon(w) = \beta^{-1} \ln((w + 1) z)$
(`BPT.tex:245`). -/
@[simp]
theorem epsOfW_zero (beta z w : ℝ) :
    epsOfW 0 beta z w = beta⁻¹ * Real.log ((w + 1) * z) := by
  simp [epsOfW]

/-- Equivalence between `wDispersionEq` and $\epsilon = \epsilon(w)$ for $\beta > 0$, $w > 1$,
and $z = e^{\beta\mu}$ (`BPT.tex:245,253`). -/
theorem wDispersionEq_iff_epsOfW {alpha beta eps mu w : ℝ}
    (hbeta : 0 < beta) (hw : 1 < w) :
    wDispersionEq alpha beta eps mu w ↔ eps = epsOfW alpha beta (Real.exp (beta * mu)) w := by
  rw [wDispersionEq, epsOfW]
  have hw1 : 0 < w + 1 := by linarith
  have hwm1 : 0 < w - 1 := by linarith
  have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos hw1 _
  have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos hwm1 _
  have hz : 0 < Real.exp (beta * mu) := Real.exp_pos _
  rw [Real.log_mul (mul_pos hp1 hp2).ne' hz.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_rpow hw1, Real.log_rpow hwm1, Real.log_exp]
  constructor
  · intro h
    rw [eq_inv_mul_iff_mul_eq₀ hbeta.ne']
    linarith
  · intro h
    have hmul : beta * eps =
        (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1) + beta * mu := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hbeta.ne', one_mul]
    linarith

/-- Jacobian factor $d\epsilon / dw = \beta^{-1} \frac{w + 2\alpha - 1}{w^2 - 1}$
(`BPT.tex:246`). -/
@[expose] noncomputable def dEpsDw (alpha beta w : ℝ) : ℝ :=
  beta⁻¹ * ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem dEpsDw_def (alpha beta w : ℝ) :
    dEpsDw alpha beta w = beta⁻¹ * ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

/-- Exact derivative of $\epsilon(w)$ with respect to $w$ for $w > 1$ and $z > 0$
(`BPT.tex:246`). -/
theorem hasDerivAt_epsOfW {alpha beta z w : ℝ} (hw : 1 < w) (hz : 0 < z) :
    HasDerivAt (epsOfW alpha beta z) (dEpsDw alpha beta w) w := by
  have hw1 : 0 < w + 1 := by linarith
  have hwm1 : 0 < w - 1 := by linarith
  have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ (1 - alpha))
      ((1 - alpha) * (w + 1) ^ (1 - alpha - 1)) w := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 w :=
      ((hasDerivAt_id w).add_const 1).congr_deriv (by norm_num)
    exact (hlin.rpow_const (Or.inl hw1.ne')).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ alpha)
      (alpha * (w - 1) ^ (alpha - 1)) w := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x - 1) 1 w :=
      ((hasDerivAt_id w).sub_const 1).congr_deriv (by norm_num)
    exact (hlin.rpow_const (Or.inl hwm1.ne')).congr_deriv (by ring)
  have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos hw1 _
  have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos hwm1 _
  have hprod_pos : 0 < (w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z :=
    mul_pos (mul_pos hp1 hp2) hz
  have hprod_deriv : HasDerivAt
      (fun x : ℝ ↦ (x + 1) ^ (1 - alpha) * (x - 1) ^ alpha * z)
      (((1 - alpha) * (w + 1) ^ (1 - alpha - 1) * (w - 1) ^ alpha +
        (w + 1) ^ (1 - alpha) * (alpha * (w - 1) ^ (alpha - 1))) * z) w :=
    (hd1.mul hd2).mul_const z
  have hlog_deriv : HasDerivAt (epsOfW alpha beta z)
      (beta⁻¹ * ((((1 - alpha) * (w + 1) ^ (1 - alpha - 1) * (w - 1) ^ alpha +
        (w + 1) ^ (1 - alpha) * (alpha * (w - 1) ^ (alpha - 1))) * z) /
        ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z))) w :=
    (hprod_deriv.log hprod_pos.ne').const_mul beta⁻¹
  refine hlog_deriv.congr_deriv ?_
  rw [dEpsDw]
  congr 1
  have hr1 : (w + 1) ^ (1 - alpha - 1) = (w + 1) ^ (1 - alpha) * (w + 1)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hw1, Real.rpow_neg_one]
  have hr2 : (w - 1) ^ (alpha - 1) = (w - 1) ^ alpha * (w - 1)⁻¹ := by
    rw [sub_eq_add_neg alpha 1, Real.rpow_add hwm1, Real.rpow_neg_one]
  rw [hr1, hr2]
  have hcancel :
      (((1 - alpha) * ((w + 1) ^ (1 - alpha) * (w + 1)⁻¹) * (w - 1) ^ alpha +
          (w + 1) ^ (1 - alpha) * (alpha * ((w - 1) ^ alpha * (w - 1)⁻¹))) * z) /
        ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) =
      (1 - alpha) / (w + 1) + alpha / (w - 1) := by
    field_simp [hp1.ne', hp2.ne', hz.ne', hw1.ne', hwm1.ne']
  rw [hcancel]
  field_simp [hw1.ne', hwm1.ne', hw2]
  ring

/-- Exact derivative of $\epsilon(w)$ at $\alpha = 0$ for all $w > 0$ and $z > 0$, removing the
removable singularity of `dEpsDw` at $w = 1$. -/
theorem hasDerivAt_epsOfW_zero {beta z w : ℝ} (hw : 0 < w) (hz : 0 < z) :
    HasDerivAt (epsOfW 0 beta z) (beta⁻¹ / (w + 1)) w := by
  have hfun : epsOfW 0 beta z = fun x ↦ beta⁻¹ * Real.log ((x + 1) * z) := by
    ext x
    exact epsOfW_zero beta z x
  rw [hfun]
  have hw1 : 0 < w + 1 := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ (x + 1) * z) z w := by
    simpa using ((hasDerivAt_id w).add_const 1).mul_const z
  refine ((hlin.log (mul_pos hw1 hz).ne').const_mul beta⁻¹).congr_deriv ?_
  field_simp [hw1.ne', hz.ne']

/-- Outside $w = \pm 1$, `dEpsDw 0 beta w` agrees with $\beta^{-1} / (w + 1)$. -/
theorem dEpsDw_zero_eq {beta w : ℝ} (hw : w ≠ 1) (hw' : w ≠ -1) :
    dEpsDw 0 beta w = beta⁻¹ / (w + 1) := by
  rw [dEpsDw]
  have hw2 : w ^ 2 - 1 ≠ 0 := fun h ↦ by
    have : (w - 1) * (w + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hw (sub_eq_zero.mp h1)
    · exact hw' (add_eq_zero_iff_eq_neg.mp h2)
  have hwp1 : w + 1 ≠ 0 := fun h ↦ hw' (add_eq_zero_iff_eq_neg.mp h)
  field_simp [hw2, hwp1]
  ring

/-- Positivity of $d\epsilon / dw$ for any $\alpha \in \mathbb{R}$, $\beta > 0$, $w > 1$, and
$w > 1 - 2\alpha$ (`BPT.tex:246`). -/
theorem dEpsDw_pos_of_gt {alpha beta w : ℝ} (hbeta : 0 < beta) (hw : 1 < w)
    (hpole : 1 - 2 * alpha < w) :
    0 < dEpsDw alpha beta w := by
  rw [dEpsDw]
  have hnum : 0 < w + 2 * alpha - 1 := by linarith
  have hden : 0 < w ^ 2 - 1 := by nlinarith
  exact mul_pos (inv_pos.mpr hbeta) (div_pos hnum hden)

/-- Positivity of $d\epsilon / dw$ for $\alpha \ge 0$, $\beta > 0$, and $w > 1$. -/
theorem dEpsDw_pos {alpha beta w : ℝ} (halpha0 : 0 ≤ alpha) (hbeta : 0 < beta) (hw : 1 < w) :
    0 < dEpsDw alpha beta w :=
  dEpsDw_pos_of_gt hbeta hw (by linarith)

/-- Equation determining the lower integration limit $w_0$ corresponding to $\epsilon = 0$:
$(1 - \alpha) \ln(w_0 + 1) + \alpha \ln(w_0 - 1) = -\beta \mu$ (`BPT.tex:263`). -/
@[expose] noncomputable def isLowerLimitW0 (alpha beta mu w0 : ℝ) : Prop :=
  (1 - alpha) * Real.log (w0 + 1) + alpha * Real.log (w0 - 1) = -beta * mu

theorem isLowerLimitW0_def (alpha beta mu w0 : ℝ) :
    isLowerLimitW0 alpha beta mu w0 ↔
      (1 - alpha) * Real.log (w0 + 1) + alpha * Real.log (w0 - 1) = -beta * mu :=
  Iff.rfl

/-- At $w_0$ satisfying `isLowerLimitW0`, the energy $\epsilon(w_0)$ with $z = e^{\beta\mu}$
vanishes (`BPT.tex:261-263`). -/
theorem epsOfW_lowerLimitW0 {alpha beta mu w0 : ℝ} (hw0 : 1 < w0)
    (h : isLowerLimitW0 alpha beta mu w0) :
    epsOfW alpha beta (Real.exp (beta * mu)) w0 = 0 := by
  rw [epsOfW]
  have hw1 : 0 < w0 + 1 := by linarith
  have hwm1 : 0 < w0 - 1 := by linarith
  have hp1 : 0 < (w0 + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos hw1 _
  have hp2 : 0 < (w0 - 1) ^ alpha := Real.rpow_pos_of_pos hwm1 _
  rw [Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_pos _).ne',
    Real.log_mul hp1.ne' hp2.ne', Real.log_rpow hw1, Real.log_rpow hwm1, Real.log_exp]
  rw [isLowerLimitW0] at h
  have hsum : (1 - alpha) * Real.log (w0 + 1) + alpha * Real.log (w0 - 1) + beta * mu = 0 := by
    linarith
  rw [hsum, mul_zero]

/-- At $\alpha = 0$ and any $w_0 > 0$ satisfying `isLowerLimitW0 0 beta mu w0`, the energy
$\epsilon(w_0)$ with $z = e^{\beta\mu}$ vanishes (`BPT.tex:183,263`). -/
theorem epsOfW_lowerLimitW0_zero {beta mu w0 : ℝ} (hw0 : 0 < w0)
    (h : isLowerLimitW0 0 beta mu w0) :
    epsOfW 0 beta (Real.exp (beta * mu)) w0 = 0 := by
  rw [epsOfW_zero, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  rw [isLowerLimitW0] at h
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  have hsum : Real.log (w0 + 1) + beta * mu = 0 := by linarith
  rw [hsum, mul_zero]

private theorem continuousOn_epsOfW_Ioi (alpha beta z : ℝ) (hz : 0 < z) :
    ContinuousOn (epsOfW alpha beta z) (Ioi 1) := by
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ ?_)
  · intro x hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    refine ContinuousAt.continuousWithinAt ?_
    exact (((continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by dsimp; linarith))).mul
      ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inl (by dsimp; linarith)))).mul
      continuousAt_const
  · intro x hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by linarith) _)) hz).ne'

private theorem epsOfW_strictMonoOn_Ici_of_pole {alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0) :
    StrictMonoOn (epsOfW alpha beta z) (Ici w0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici w0)
    ((continuousOn_epsOfW_Ioi alpha beta z hz).mono (Ici_subset_Ioi.mpr hw0)) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx_gt : w0 < x := mem_Ioi.mp hx
  have hx1 : 1 < x := lt_trans hw0 hx_gt
  rw [(hasDerivAt_epsOfW hx1 hz).deriv]
  exact dEpsDw_pos_of_gt hbeta hx1 (lt_of_le_of_lt hpole hx_gt)

private theorem epsOfW_one_one_eq {alpha w : ℝ} (hw : 1 < w) :
    epsOfW alpha 1 1 w = (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1) := by
  have hw1 : 0 < w + 1 := by linarith
  have hwm1 : 0 < w - 1 := by linarith
  rw [epsOfW, inv_one, one_mul, mul_one,
    Real.log_mul (Real.rpow_pos_of_pos hw1 _).ne' (Real.rpow_pos_of_pos hwm1 _).ne',
    Real.log_rpow hw1, Real.log_rpow hwm1]

private theorem epsOfW_one_one_crit {alpha : ℝ} (halpha : alpha < 0) :
    epsOfW alpha 1 1 (1 - 2 * alpha) =
      -Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) := by
  have h1 : 0 < 2 - 2 * alpha := by linarith
  have h2 : 0 < -2 * alpha := by linarith
  rw [epsOfW_one_one_eq (by linarith),
    show (1 - 2 * alpha) + 1 = 2 - 2 * alpha by ring,
    show (1 - 2 * alpha) - 1 = -2 * alpha by ring,
    Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1, Real.log_rpow h2]
  ring

private theorem epsOfW_one_one_crit_le {alpha w : ℝ} (halpha : alpha < 0) (hw : 1 < w) :
    epsOfW alpha 1 1 (1 - 2 * alpha) ≤ epsOfW alpha 1 1 w := by
  have hmono : StrictMonoOn (epsOfW alpha 1 1) (Ici (1 - 2 * alpha)) :=
    epsOfW_strictMonoOn_Ici_of_pole zero_lt_one zero_lt_one (by linarith) le_rfl
  have hanti : StrictAntiOn (epsOfW alpha 1 1) (Ioc 1 (1 - 2 * alpha)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 1 (1 - 2 * alpha))
      ((continuousOn_epsOfW_Ioi alpha 1 1 zero_lt_one).mono Ioc_subset_Ioi_self) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [(hasDerivAt_epsOfW hx1 zero_lt_one).deriv, dEpsDw]
    have hnum : x + 2 * alpha - 1 < 0 := by linarith
    have hden : 0 < x ^ 2 - 1 := by nlinarith
    simpa using div_neg_of_neg_of_pos hnum hden
  rcases le_or_gt w (1 - 2 * alpha) with hw_le | hw_gt
  · exact hanti.antitoneOn ⟨hw, hw_le⟩ ⟨by linarith, le_rfl⟩ hw_le
  · exact hmono.monotoneOn self_mem_Ici hw_gt.le hw_gt.le

/-- Existence and uniqueness of the lower integration limit $w_0 > 1$ for every $\alpha \in (0, 1]$
and any real $\beta, \mu$ (`BPT.tex:261-264`). -/
theorem existsUnique_lowerLimitW0 {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    (beta mu : ℝ) :
    ∃! w0 : ℝ, 1 < w0 ∧ isLowerLimitW0 alpha beta mu w0 := by
  by_cases ha1 : alpha = 1
  · subst ha1
    refine ⟨1 + Real.exp (-beta * mu), ⟨by linarith [Real.exp_pos (-beta * mu)], ?_⟩, ?_⟩
    · rw [isLowerLimitW0]
      simp [Real.log_exp]
    · rintro w0 ⟨hw0, h⟩
      rw [isLowerLimitW0] at h
      simp only [sub_self, zero_mul, zero_add, one_mul] at h
      have hexp := congrArg Real.exp h
      rw [Real.exp_log (by linarith)] at hexp
      linarith
  · have hlt1 : alpha < 1 := lt_of_le_of_ne halpha1 ha1
    let phi : ℝ → ℝ := fun w ↦ (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1)
    have hphi_strict : StrictMonoOn phi (Ioi 1) := by
      intro x hx y hy hxy
      dsimp only [phi]
      have hx1 : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
      have hxm1 : 0 < x - 1 := by linarith [mem_Ioi.mp hx]
      have hl1 : Real.log (x + 1) < Real.log (y + 1) := Real.log_lt_log hx1 (by linarith)
      have hl2 : Real.log (x - 1) < Real.log (y - 1) := Real.log_lt_log hxm1 (by linarith)
      nlinarith
    have hphi_cont : ContinuousOn phi (Ioi 1) := by
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.mul
          ((continuous_id.add continuous_const).continuousOn.log
            (fun x hx ↦ by dsimp; linarith [mem_Ioi.mp hx]))
      · exact continuousOn_const.mul
          ((continuous_id.sub continuous_const).continuousOn.log
            (fun x hx ↦ by dsimp; linarith [mem_Ioi.mp hx]))
    let cLow : ℝ := (-beta * mu - (1 - alpha) * Real.log 3) / alpha
    let wLow : ℝ := 1 + min 1 (Real.exp cLow)
    have hwLow_gt1 : 1 < wLow := by
      have : 0 < min 1 (Real.exp cLow) := lt_min zero_lt_one (Real.exp_pos cLow)
      linarith
    have hphi_wLow : phi wLow ≤ -beta * mu := by
      have hmin1 : min 1 (Real.exp cLow) ≤ 1 := min_le_left _ _
      have hmin2 : min 1 (Real.exp cLow) ≤ Real.exp cLow := min_le_right _ _
      have hlog1 : Real.log (wLow + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have hlog2 : Real.log (wLow - 1) ≤ cLow := by
        rw [← Real.log_exp cLow]
        exact Real.log_le_log (by linarith) (by linarith)
      have hmul2 : alpha * Real.log (wLow - 1) ≤ -beta * mu - (1 - alpha) * Real.log 3 := by
        calc alpha * Real.log (wLow - 1) ≤ alpha * cLow :=
          mul_le_mul_of_nonneg_left hlog2 halpha0.le
          _ = -beta * mu - (1 - alpha) * Real.log 3 := by dsimp [cLow]; field_simp [halpha0.ne']
      dsimp [phi]
      nlinarith
    let wHigh : ℝ := max 2 (1 + Real.exp (|beta * mu| + 1))
    have hwLow_le_wHigh : wLow ≤ wHigh := by
      have h1 : min 1 (Real.exp cLow) ≤ 1 := min_le_left _ _
      have h2 : (2 : ℝ) ≤ wHigh := le_max_left _ _
      linarith
    have hphi_wHigh : -beta * mu ≤ phi wHigh := by
      have hmax : 1 + Real.exp (|beta * mu| + 1) ≤ wHigh := le_max_right _ _
      have hlog_ge : |beta * mu| + 1 ≤ Real.log (wHigh - 1) := by
        rw [← Real.log_exp (|beta * mu| + 1)]
        exact Real.log_le_log (Real.exp_pos _) (by linarith)
      have hlog1_ge : |beta * mu| + 1 ≤ Real.log (wHigh + 1) :=
        hlog_ge.trans (Real.log_le_log (by linarith [Real.exp_pos (|beta * mu| + 1)]) (by linarith))
      have habs : -beta * mu ≤ |beta * mu| := by simpa [neg_mul] using neg_le_abs (beta * mu)
      dsimp [phi]
      nlinarith
    have hsub : Icc wLow wHigh ⊆ Ioi 1 := fun x hx ↦ mem_Ioi.mpr (lt_of_lt_of_le hwLow_gt1 hx.1)
    obtain ⟨w0, hw0_mem, hw0_eq⟩ := intermediate_value_Icc hwLow_le_wHigh
      (hphi_cont.mono hsub) ⟨hphi_wLow, hphi_wHigh⟩
    refine ⟨w0, ⟨lt_of_lt_of_le hwLow_gt1 hw0_mem.1, hw0_eq⟩, ?_⟩
    rintro w1 ⟨hw1, h1⟩
    exact hphi_strict.injOn (mem_Ioi.mpr hw1) (mem_Ioi.mpr (lt_of_lt_of_le hwLow_gt1 hw0_mem.1))
      (h1.trans hw0_eq.symm)

/-- At $\alpha = 0$ (ideal Bose gas) and $\beta \mu < 0$ ($z \in (0, 1)$), the unique lower limit
$w_0 > 0$ is $w_0 = e^{-\beta\mu} - 1$ (`BPT.tex:183,263`). -/
theorem existsUnique_lowerLimitW0_zero {beta mu : ℝ} (hbm : beta * mu < 0) :
    ∃! w0 : ℝ, 0 < w0 ∧ isLowerLimitW0 0 beta mu w0 := by
  have hexp_gt1 : 1 < Real.exp (-beta * mu) := Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨Real.exp (-beta * mu) - 1, ⟨by linarith, ?_⟩, ?_⟩
  · rw [isLowerLimitW0]
    simp [Real.log_exp]
  · rintro w0 ⟨hw0, h⟩
    rw [isLowerLimitW0] at h
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h
    have hexp := congrArg Real.exp h
    rw [Real.exp_log (by linarith)] at hexp
    linarith

/-- In the hyperbosonic regime $\alpha < 0$, for every subcritical fugacity
$e^{\beta\mu} < (2 - 2\alpha)^{\alpha - 1} (-2\alpha)^{-\alpha} = z_c(\alpha)$, there is a unique
physical-branch lower integration limit $w_0 > 1 - 2\alpha$ solving `isLowerLimitW0`
(`BPT.tex:263,547`). -/
theorem existsUnique_lowerLimitW0_neg {alpha beta mu : ℝ} (halpha : alpha < 0)
    (hz : Real.exp (beta * mu) < (2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) :
    ∃! w0 : ℝ, 1 - 2 * alpha < w0 ∧ isLowerLimitW0 alpha beta mu w0 := by
  have hlog : beta * mu < Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) := by
    rw [← Real.log_exp (beta * mu)]
    exact Real.log_lt_log (Real.exp_pos _) hz
  have hcrit_lt : epsOfW alpha 1 1 (1 - 2 * alpha) < -beta * mu := by
    rw [epsOfW_one_one_crit halpha]
    linarith
  let wHigh : ℝ := max (2 - 2 * alpha) (1 + Real.exp (-beta * mu))
  have hwLow_le : 1 - 2 * alpha ≤ wHigh := by
    have : 2 - 2 * alpha ≤ wHigh := le_max_left _ _
    linarith
  have hwHigh_gt1 : 1 < wHigh := by
    have : 2 - 2 * alpha ≤ wHigh := le_max_left _ _
    linarith
  have hhigh_ge : -beta * mu ≤ epsOfW alpha 1 1 wHigh := by
    rw [epsOfW_one_one_eq hwHigh_gt1]
    have hwm1_ge : Real.exp (-beta * mu) ≤ wHigh - 1 := by
      have : 1 + Real.exp (-beta * mu) ≤ wHigh := le_max_right _ _
      linarith
    have hlog_wm1 : -beta * mu ≤ Real.log (wHigh - 1) := by
      rw [← Real.log_exp (-beta * mu)]
      exact Real.log_le_log (Real.exp_pos _) hwm1_ge
    have hlog_diff : 0 ≤ Real.log (wHigh + 1) - Real.log (wHigh - 1) :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
    have hcomb :
        Real.log (wHigh - 1) + (1 - alpha) * (Real.log (wHigh + 1) - Real.log (wHigh - 1)) =
          (1 - alpha) * Real.log (wHigh + 1) + alpha * Real.log (wHigh - 1) := by
      ring
    have hnonneg : 0 ≤ (1 - alpha) * (Real.log (wHigh + 1) - Real.log (wHigh - 1)) :=
      mul_nonneg (by linarith) hlog_diff
    linarith
  have hsub : Icc (1 - 2 * alpha) wHigh ⊆ Ioi 1 :=
    fun x hx ↦ mem_Ioi.mpr (lt_of_lt_of_le (by linarith) hx.1)
  obtain ⟨w0, hw0_mem, hw0_eq⟩ := intermediate_value_Icc hwLow_le
    ((continuousOn_epsOfW_Ioi alpha 1 1 zero_lt_one).mono hsub) ⟨hcrit_lt.le, hhigh_ge⟩
  have hw0_gt : 1 - 2 * alpha < w0 := by
    rcases eq_or_lt_of_le hw0_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hmono : StrictMonoOn (epsOfW alpha 1 1) (Ici (1 - 2 * alpha)) :=
    epsOfW_strictMonoOn_Ici_of_pole zero_lt_one zero_lt_one (by linarith) le_rfl
  refine ⟨w0, ⟨hw0_gt, ?_⟩, ?_⟩
  · rw [isLowerLimitW0, ← epsOfW_one_one_eq (by linarith)]
    exact hw0_eq
  · rintro w1 ⟨hw1, h1⟩
    rw [isLowerLimitW0, ← epsOfW_one_one_eq (by linarith)] at h1
    exact hmono.injOn (mem_Ici.mpr hw1.le) (mem_Ici.mpr hw0_gt.le) (h1.trans hw0_eq.symm)

/-- In the hyperbosonic regime $\alpha < 0$, for every supercritical fugacity
$z_c(\alpha) = (2 - 2\alpha)^{\alpha - 1} (-2\alpha)^{-\alpha} < e^{\beta\mu}$, no solution
$w_0 > 1$ to `isLowerLimitW0` exists (`BPT.tex:263,547`). -/
theorem not_exists_lowerLimitW0_neg {alpha beta mu : ℝ} (halpha : alpha < 0)
    (hz : (2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha) < Real.exp (beta * mu)) :
    ¬ ∃ w0 : ℝ, 1 < w0 ∧ isLowerLimitW0 alpha beta mu w0 := by
  have hcrit_pos : 0 < (2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  have hlog : Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) < beta * mu := by
    rw [← Real.log_exp (beta * mu)]
    exact Real.log_lt_log hcrit_pos hz
  rintro ⟨w0, hw0, h⟩
  rw [isLowerLimitW0, ← epsOfW_one_one_eq hw0] at h
  have hle := epsOfW_one_one_crit_le halpha hw0
  rw [epsOfW_one_one_crit halpha] at hle
  linarith

/-! ### Asymptotics, range, and inverse occupation law for $\epsilon(w)$ -/

/-- Asymptotic divergence $\epsilon(w) \to +\infty$ as $w \to +\infty$ for all
$\alpha \in \mathbb{R}$, $\beta > 0$, and $z > 0$ (`BPT.tex:251-254`). -/
theorem tendsto_epsOfW_atTop {alpha beta z : ℝ} (hbeta : 0 < beta) (hz : 0 < z) :
    Filter.Tendsto (epsOfW alpha beta z) Filter.atTop Filter.atTop := by
  have hev : epsOfW alpha beta z =ᶠ[Filter.atTop]
      fun w ↦ beta⁻¹ * (Real.log (w - 1) +
        ((1 - alpha) * Real.log ((w + 1) / (w - 1)) + Real.log z)) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with w hw
    have hw1 : 0 < w + 1 := by linarith
    have hwm1 : 0 < w - 1 := by linarith
    have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos hw1 _
    have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos hwm1 _
    rw [epsOfW, Real.log_mul (mul_pos hp1 hp2).ne' hz.ne', Real.log_mul hp1.ne' hp2.ne',
      Real.log_rpow hw1, Real.log_rpow hwm1, Real.log_div hw1.ne' hwm1.ne']
    congr 1
    ring
  refine Filter.Tendsto.congr' hev.symm ?_
  refine Filter.Tendsto.const_mul_atTop (inv_pos.mpr hbeta) ?_
  have hwm1 : Filter.Tendsto (fun w : ℝ ↦ w - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
  have hlog_wm1 : Filter.Tendsto (fun w : ℝ ↦ Real.log (w - 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hwm1
  have hratio : Filter.Tendsto (fun w : ℝ ↦ (w + 1) / (w - 1)) Filter.atTop (nhds 1) := by
    have hev_r : (fun w : ℝ ↦ (w + 1) / (w - 1)) =ᶠ[Filter.atTop]
        fun w : ℝ ↦ 1 + 2 / (w - 1) := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with w hw
      field_simp [sub_ne_zero.mpr hw.ne']
      ring
    refine Filter.Tendsto.congr' hev_r.symm ?_
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hwm1)
  have hlog_ratio :
      Filter.Tendsto (fun w : ℝ ↦ Real.log ((w + 1) / (w - 1))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  have hrest : Filter.Tendsto
      (fun w : ℝ ↦ (1 - alpha) * Real.log ((w + 1) / (w - 1)) + Real.log z)
      Filter.atTop (nhds (Real.log z)) := by
    simpa using (tendsto_const_nhds.mul hlog_ratio).add tendsto_const_nhds
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M1, hM1⟩ := Filter.tendsto_atTop_atTop.mp hlog_wm1 (b - (Real.log z - 1))
  obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hrest 1 zero_lt_one)
  refine ⟨max M1 M2, fun w hw ↦ ?_⟩
  have h1 := hM1 w (le_trans (le_max_left _ _) hw)
  have h2 := abs_sub_lt_iff.mp (hM2 w (le_trans (le_max_right _ _) hw))
  linarith

/-- Strict monotonicity of $\epsilon(w)$ on $(1, \infty)$ for $\alpha \ge 0$, $\beta > 0$,
and $z > 0$. -/
theorem epsOfW_strictMonoOn {alpha beta z : ℝ} (halpha0 : 0 ≤ alpha) (hbeta : 0 < beta)
    (hz : 0 < z) :
    StrictMonoOn (epsOfW alpha beta z) (Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) (continuousOn_epsOfW_Ioi alpha beta z hz) ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hx1 : 1 < x := mem_Ioi.mp hx
  rw [(hasDerivAt_epsOfW hx1 hz).deriv]
  exact dEpsDw_pos halpha0 hbeta hx1

/-- Strict monotonicity of $\epsilon(w)$ on $(1 - 2\alpha, \infty)$ in the hyperbosonic regime
$\alpha < 0$, $\beta > 0$, $z > 0$. -/
theorem epsOfW_strictMonoOn_of_neg {alpha beta z : ℝ} (halpha : alpha < 0)
    (hbeta : 0 < beta) (hz : 0 < z) :
    StrictMonoOn (epsOfW alpha beta z) (Ioi (1 - 2 * alpha)) :=
  (epsOfW_strictMonoOn_Ici_of_pole hbeta hz (by linarith) le_rfl).mono Ioi_subset_Ici_self

/-- Strict monotonicity of $\epsilon(w)$ on $(0, \infty)$ at $\alpha = 0$ for $\beta > 0$
and $z > 0$. -/
theorem epsOfW_strictMonoOn_zero {beta z : ℝ} (hbeta : 0 < beta) (hz : 0 < z) :
    StrictMonoOn (epsOfW 0 beta z) (Ioi 0) := by
  intro x hx y hy hxy
  rw [epsOfW_zero, epsOfW_zero]
  have hx1 : 0 < (x + 1) * z := mul_pos (by linarith [mem_Ioi.mp hx]) hz
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hx1 (by nlinarith)) (inv_pos.mpr hbeta)

private theorem image_Ioi_eq_Ioi_zero_of_strictMonoOn {f : ℝ → ℝ} {w0 : ℝ}
    (hmono : StrictMonoOn f (Ici w0)) (hcont : ContinuousOn f (Ici w0))
    (hf0 : f w0 = 0) (htop : Filter.Tendsto f Filter.atTop Filter.atTop) :
    f '' Ioi w0 = Ioi 0 := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← hf0]
    exact hmono self_mem_Ici (mem_Ici.mpr hw.le) hw
  · intro hy
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp htop y
    let wHigh : ℝ := max w0 M
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (le_max_left w0 M)
      (hcont.mono Icc_subset_Ici_self) ⟨by linarith [hf0, hy], hM wHigh (le_max_right _ _)⟩
    refine ⟨w, ?_, hw_eq⟩
    rcases eq_or_lt_of_le hw_mem.1 with h_eq | hlt
    · rw [← h_eq, hf0] at hw_eq
      linarith
    · exact hlt

private theorem epsOfW_image_Ioi_of_pole {alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    epsOfW alpha beta z '' Ioi w0 = Ioi 0 :=
  image_Ioi_eq_Ioi_zero_of_strictMonoOn
    (epsOfW_strictMonoOn_Ici_of_pole hbeta hz hw0 hpole)
    ((continuousOn_epsOfW_Ioi alpha beta z hz).mono (Ici_subset_Ioi.mpr hw0))
    heps0 (tendsto_epsOfW_atTop hbeta hz)

/-- Image of $(w_0, \infty)$ under $\epsilon(w)$ equals $(0, \infty)$ for $\alpha \ge 0$,
$\beta > 0$, $z > 0$, and $w_0 > 1$ with $\epsilon(w_0) = 0$ (`BPT.tex:251-264`). -/
theorem epsOfW_image_Ioi {alpha beta z w0 : ℝ} (halpha0 : 0 ≤ alpha) (hbeta : 0 < beta)
    (hz : 0 < z) (hw0 : 1 < w0) (heps0 : epsOfW alpha beta z w0 = 0) :
    epsOfW alpha beta z '' Ioi w0 = Ioi 0 :=
  epsOfW_image_Ioi_of_pole hbeta hz hw0 (by linarith) heps0

/-- Image of $(w_0, \infty)$ under $\epsilon(w)$ equals $(0, \infty)$ in the hyperbosonic regime
$\alpha < 0$ on the physical branch $w_0 \ge 1 - 2\alpha$ (`BPT.tex:251-264,547`). -/
theorem epsOfW_image_Ioi_of_neg {alpha beta z w0 : ℝ} (halpha : alpha < 0)
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    epsOfW alpha beta z '' Ioi w0 = Ioi 0 :=
  epsOfW_image_Ioi_of_pole hbeta hz (by linarith) hw0 heps0

/-- Image of $(w_0, \infty)$ under $\epsilon(w)$ equals $(0, \infty)$ at $\alpha = 0$ for
$\beta > 0$, $z > 0$, and $w_0 > 0$ with $\epsilon(w_0) = 0$ (`BPT.tex:183,251-264`). -/
theorem epsOfW_image_Ioi_zero {beta z w0 : ℝ} (hbeta : 0 < beta) (hz : 0 < z)
    (hw0 : 0 < w0) (heps0 : epsOfW 0 beta z w0 = 0) :
    epsOfW 0 beta z '' Ioi w0 = Ioi 0 := by
  refine image_Ioi_eq_Ioi_zero_of_strictMonoOn
    ((epsOfW_strictMonoOn_zero hbeta hz).mono (Ici_subset_Ioi.mpr hw0)) ?_
    heps0 (tendsto_epsOfW_atTop hbeta hz)
  have hfun : epsOfW 0 beta z = fun x ↦ beta⁻¹ * Real.log ((x + 1) * z) := by
    ext x
    exact epsOfW_zero beta z x
  rw [hfun]
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ ?_)
  · exact ((continuous_id.add continuous_const).mul continuous_const).continuousOn
  · intro x hx
    exact (mul_pos (by linarith [mem_Ici.mp hx]) hz).ne'

private theorem epsOfW_invFunOn_satisfies_alphaOccupEq_of_pole {alpha beta z w0 eps : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) (heps : 0 < eps) :
    (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ ∈ Ioo (0 : ℝ) 1 ∧
      alphaOccupEq alpha (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹
        beta eps (Real.log z) := by
  have himg : eps ∈ epsOfW alpha beta z '' Ioi w0 := by
    rw [epsOfW_image_Ioi_of_pole hbeta hz hw0 hpole heps0]
    exact heps
  set w : ℝ := Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps
  have hw_mem : w ∈ Ioi w0 := Function.invFunOn_mem himg
  have hw_eq : epsOfW alpha beta z w = eps := Function.invFunOn_eq himg
  have hw1 : 1 < w := lt_trans hw0 (mem_Ioi.mp hw_mem)
  have hw_pos : 0 < w := lt_trans zero_lt_one hw1
  refine ⟨⟨inv_pos.mpr hw_pos, inv_lt_one_of_one_lt₀ hw1⟩, ?_⟩
  have hw_eq1 : w⁻¹ = 1 / ((w - alpha) + alpha) := by simp [one_div]
  rw [hw_eq1]
  refine (alphaOccupEq_iff_alphaAuxEq (by linarith) (by linarith) (by linarith)).mpr ?_
  rw [alphaAuxEq_def, sub_add_cancel, Real.exp_log hz]
  have hprod_pos : 0 < (w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by linarith) _)) hz
  have hlog : Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) = beta * eps := by
    rw [epsOfW] at hw_eq; field_simp [hbeta.ne'] at hw_eq ⊢; linarith
  have hexp : (w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z = Real.exp (beta * eps) := by
    rw [← hlog, Real.exp_log hprod_pos]
  field_simp [hz.ne']
  linear_combination hexp

/-- For every energy $\epsilon > 0$, the inverted occupation number
$n(\epsilon) = (\mathrm{invFunOn}\, \epsilon(w)\, (w_0, \infty)\, \epsilon)^{-1} \in (0, 1)$
satisfies `alphaOccupEq` with chemical potential $\gamma = \ln z$ (`BPT.tex:169,245,251`). -/
theorem epsOfW_invFunOn_satisfies_alphaOccupEq {alpha beta z w0 eps : ℝ}
    (halpha0 : 0 ≤ alpha) (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0)
    (heps0 : epsOfW alpha beta z w0 = 0) (heps : 0 < eps) :
    (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ ∈ Ioo (0 : ℝ) 1 ∧
      alphaOccupEq alpha (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹
        beta eps (Real.log z) :=
  epsOfW_invFunOn_satisfies_alphaOccupEq_of_pole hbeta hz hw0 (by linarith) heps0 heps

/-- Hyperbosonic ($\alpha < 0$, $w_0 \ge 1 - 2\alpha$) counterpart of
`epsOfW_invFunOn_satisfies_alphaOccupEq` (`BPT.tex:169,245,547`). -/
theorem epsOfW_invFunOn_satisfies_alphaOccupEq_of_neg {alpha beta z w0 eps : ℝ}
    (halpha : alpha < 0) (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) (heps : 0 < eps) :
    (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ ∈ Ioo (0 : ℝ) 1 ∧
      alphaOccupEq alpha (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹
        beta eps (Real.log z) :=
  epsOfW_invFunOn_satisfies_alphaOccupEq_of_pole hbeta hz (by linarith) hw0 heps0 heps

/-- Bosonic ($\alpha = 0$, $w_0 > 0$) counterpart of `epsOfW_invFunOn_satisfies_alphaOccupEq`
(`BPT.tex:169,173,245`). -/
theorem epsOfW_invFunOn_satisfies_alphaOccupEq_zero {beta z w0 eps : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 0 < w0)
    (heps0 : epsOfW 0 beta z w0 = 0) (heps : 0 < eps) :
    0 < (Function.invFunOn (epsOfW 0 beta z) (Ioi w0) eps)⁻¹ ∧
      alphaOccupEq 0 (Function.invFunOn (epsOfW 0 beta z) (Ioi w0) eps)⁻¹
        beta eps (Real.log z) := by
  have himg : eps ∈ epsOfW 0 beta z '' Ioi w0 := by
    rw [epsOfW_image_Ioi_zero hbeta hz hw0 heps0]; exact heps
  set w : ℝ := Function.invFunOn (epsOfW 0 beta z) (Ioi w0) eps
  have hw_pos : 0 < w := lt_trans hw0 (mem_Ioi.mp (Function.invFunOn_mem himg))
  refine ⟨inv_pos.mpr hw_pos, (alphaOccupEq_zero_iff (inv_pos.mpr hw_pos).ne').mpr ?_⟩
  have hlog : Real.log ((w + 1) * z) = beta * eps := by
    have hw_eq : epsOfW 0 beta z w = eps := Function.invFunOn_eq himg
    rw [epsOfW_zero] at hw_eq; field_simp [hbeta.ne'] at hw_eq ⊢; linarith
  have hexp : (w + 1) * z = Real.exp (beta * eps) := by
    rw [← hlog, Real.exp_log (mul_pos (by linarith) hz)]
  have hw_eq' : w = Real.exp (beta * eps) / z - 1 := by
    rw [eq_sub_iff_add_eq, eq_div_iff hz.ne']
    exact hexp
  rw [Real.exp_sub, Real.exp_log hz, hw_eq']

/-! ### Internal energy $U$ and total particle number $N$ in the $w$-representation -/

/-- Internal energy $U$ in the transformed $w$-variable (`BPT.tex:252-254`):
$$U = \frac{A^D}{\Gamma(D/\sigma)} \beta^{-(D/\sigma + 1)} \int_{w_0}^{\infty} \frac{1}{w}
\left[\ln\bigl((w + 1)^{1 - \alpha}(w - 1)^\alpha z\bigr)\right]^{D/\sigma}
\frac{w + 2\alpha - 1}{w^2 - 1} \, dw.$$ -/
@[expose] noncomputable def internalEnergyW (D sigma A alpha beta z w0 : ℝ) : ℝ :=
  A ^ D / Real.Gamma (D / sigma) * beta ^ (-(D / sigma + 1)) *
    ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem internalEnergyW_def (D sigma A alpha beta z w0 : ℝ) :
    internalEnergyW D sigma A alpha beta z w0 =
      A ^ D / Real.Gamma (D / sigma) * beta ^ (-(D / sigma + 1)) *
        ∫ w in Ioi w0,
          w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

/-- Total particle number $N$ in the transformed $w$-variable (`BPT.tex:256-258`):
$$N = \frac{A^D}{\Gamma(D/\sigma)} \beta^{-D/\sigma} \int_{w_0}^{\infty} \frac{1}{w}
\left[\ln\bigl((w + 1)^{1 - \alpha}(w - 1)^\alpha z\bigr)\right]^{D/\sigma - 1}
\frac{w + 2\alpha - 1}{w^2 - 1} \, dw.$$ -/
@[expose] noncomputable def particleNumberW (D sigma A alpha beta z w0 : ℝ) : ℝ :=
  A ^ D / Real.Gamma (D / sigma) * beta ^ (-(D / sigma)) *
    ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))

theorem particleNumberW_def (D sigma A alpha beta z w0 : ℝ) :
    particleNumberW D sigma A alpha beta z w0 =
      A ^ D / Real.Gamma (D / sigma) * beta ^ (-(D / sigma)) *
        ∫ w in Ioi w0,
          w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
            ((w + 2 * alpha - 1) / (w ^ 2 - 1)) :=
  rfl

private theorem integral_eps_invFunOn_eq_of_pole {alpha beta z w0 p : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ * eps ^ p) =
      beta ^ (-(p + 1)) * ∫ w in Ioi w0,
        w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p *
          ((w + 2 * alpha - 1) / (w ^ 2 - 1)) := by
  have hmono := epsOfW_strictMonoOn_Ici_of_pole hbeta hz hw0 hpole
  have hinj : InjOn (epsOfW alpha beta z) (Ioi w0) := hmono.injOn.mono Ioi_subset_Ici_self
  have hsurj : epsOfW alpha beta z '' Ioi w0 = Ioi 0 :=
    epsOfW_image_Ioi_of_pole hbeta hz hw0 hpole heps0
  have hderiv : ∀ x ∈ Ioi w0,
      HasDerivWithinAt (epsOfW alpha beta z) (dEpsDw alpha beta x) (Ioi w0) x :=
    fun x hx ↦ (hasDerivAt_epsOfW (lt_trans hw0 (mem_Ioi.mp hx)) hz).hasDerivWithinAt
  rw [← hsurj, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw1 : 1 < w := lt_trans hw0 (mem_Ioi.mp hw)
  have hinv : Function.invFunOn (epsOfW alpha beta z) (Ioi w0) (epsOfW alpha beta z w) = w :=
    hinj.leftInvOn_invFunOn hw
  have hd_pos : 0 < dEpsDw alpha beta w :=
    dEpsDw_pos_of_gt hbeta hw1 (lt_of_le_of_lt hpole (mem_Ioi.mp hw))
  rw [hinv, abs_of_pos hd_pos, smul_eq_mul, epsOfW, dEpsDw]
  set L : ℝ := Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)
  have hL_pos : 0 < L := by
    have heps_pos : 0 < epsOfW alpha beta z w := by
      rw [← heps0]
      exact hmono self_mem_Ici (mem_Ici.mpr (mem_Ioi.mp hw).le) (mem_Ioi.mp hw)
    rw [epsOfW] at heps_pos
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hbeta)).mp heps_pos
  rw [Real.mul_rpow (inv_nonneg.mpr hbeta.le) hL_pos.le]
  have hbeta_pow : beta⁻¹ * (beta⁻¹) ^ p = beta ^ (-(p + 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hbeta.le, ← Real.rpow_add hbeta]
    congr 1
    ring
  calc
    beta⁻¹ * ((w + 2 * alpha - 1) / (w ^ 2 - 1)) * (w⁻¹ * ((beta⁻¹) ^ p * L ^ p)) =
      (beta⁻¹ * (beta⁻¹) ^ p) * (w⁻¹ * L ^ p * ((w + 2 * alpha - 1) / (w ^ 2 - 1))) := by ring
    _ = beta ^ (-(p + 1)) * (w⁻¹ * L ^ p * ((w + 2 * alpha - 1) / (w ^ 2 - 1))) := by
      rw [hbeta_pow]

private theorem setIntegral_eps_invFunOn_mul_dos (D sigma A : ℝ) (g : ℝ → ℝ) :
    (∫ eps in Ioi (0 : ℝ), eps * (g eps)⁻¹ * densityOfStates D sigma A eps) =
      (A ^ D / Real.Gamma (D / sigma)) * ∫ eps in Ioi (0 : ℝ), (g eps)⁻¹ * eps ^ (D / sigma) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun eps heps ↦ ?_
  rw [densityOfStates]
  have hpow : eps * eps ^ (D / sigma - 1) = eps ^ (D / sigma) := by
    nth_rw 1 [← Real.rpow_one eps]
    rw [← Real.rpow_add (mem_Ioi.mp heps)]
    congr 1
    ring
  calc eps * (g eps)⁻¹ * (A ^ D / Real.Gamma (D / sigma) * eps ^ (D / sigma - 1)) =
      A ^ D / Real.Gamma (D / sigma) * ((g eps)⁻¹ * (eps * eps ^ (D / sigma - 1))) := by ring
    _ = A ^ D / Real.Gamma (D / sigma) * ((g eps)⁻¹ * eps ^ (D / sigma)) := by rw [hpow]

private theorem setIntegral_invFunOn_mul_dos (D sigma A : ℝ) (g : ℝ → ℝ) :
    (∫ eps in Ioi (0 : ℝ), (g eps)⁻¹ * densityOfStates D sigma A eps) =
      (A ^ D / Real.Gamma (D / sigma)) *
        ∫ eps in Ioi (0 : ℝ), (g eps)⁻¹ * eps ^ (D / sigma - 1) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun eps _ ↦ ?_
  rw [densityOfStates]
  ring

private theorem internalEnergyEps_eq_internalEnergyW_of_pole {D sigma A alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      eps * (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      internalEnergyW D sigma A alpha beta z w0 := by
  rw [setIntegral_eps_invFunOn_mul_dos,
    integral_eps_invFunOn_eq_of_pole hbeta hz hw0 hpole heps0, internalEnergyW]
  ring

private theorem particleNumberEps_eq_particleNumberW_of_pole {D sigma A alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      particleNumberW D sigma A alpha beta z w0 := by
  rw [setIntegral_invFunOn_mul_dos, integral_eps_invFunOn_eq_of_pole hbeta hz hw0 hpole heps0,
    particleNumberW, show -(D / sigma - 1 + 1) = -(D / sigma) by ring]
  ring

/-- Change-of-variables identity equating the energy-space internal energy integral
$\int_0^\infty \epsilon \, n(\epsilon) \, \Omega(\epsilon) \, d\epsilon$ to `internalEnergyW`
for $\alpha \ge 0$, $\beta > 0$, $z > 0$, and $w_0 > 1$ with $\epsilon(w_0) = 0$
(`BPT.tex:251-254`). -/
theorem internalEnergyEps_eq_internalEnergyW {D sigma A alpha beta z w0 : ℝ}
    (halpha0 : 0 ≤ alpha) (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      eps * (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      internalEnergyW D sigma A alpha beta z w0 :=
  internalEnergyEps_eq_internalEnergyW_of_pole hbeta hz hw0 (by linarith) heps0

/-- Change-of-variables identity equating the energy-space particle number integral
$\int_0^\infty n(\epsilon) \, \Omega(\epsilon) \, d\epsilon$ to `particleNumberW`
for $\alpha \ge 0$, $\beta > 0$, $z > 0$, and $w_0 > 1$ with $\epsilon(w_0) = 0$
(`BPT.tex:255-258`). -/
theorem particleNumberEps_eq_particleNumberW {D sigma A alpha beta z w0 : ℝ}
    (halpha0 : 0 ≤ alpha) (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      particleNumberW D sigma A alpha beta z w0 :=
  particleNumberEps_eq_particleNumberW_of_pole hbeta hz hw0 (by linarith) heps0

/-- Hyperbosonic ($\alpha < 0$, $w_0 \ge 1 - 2\alpha$) change-of-variables identity equating the
energy-space internal energy integral to `internalEnergyW` (`BPT.tex:251-254,547`). -/
theorem internalEnergyEps_eq_internalEnergyW_of_neg {D sigma A alpha beta z w0 : ℝ}
    (halpha : alpha < 0) (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      eps * (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      internalEnergyW D sigma A alpha beta z w0 :=
  internalEnergyEps_eq_internalEnergyW_of_pole hbeta hz (by linarith) hw0 heps0

/-- Hyperbosonic ($\alpha < 0$, $w_0 \ge 1 - 2\alpha$) change-of-variables identity equating the
energy-space particle number integral to `particleNumberW` (`BPT.tex:255-258,547`). -/
theorem particleNumberEps_eq_particleNumberW_of_neg {D sigma A alpha beta z w0 : ℝ}
    (halpha : alpha < 0) (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      (Function.invFunOn (epsOfW alpha beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      particleNumberW D sigma A alpha beta z w0 :=
  particleNumberEps_eq_particleNumberW_of_pole hbeta hz (by linarith) hw0 heps0

private theorem integral_eps_invFunOn_eq_zero {beta z w0 p : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 0 < w0) (heps0 : epsOfW 0 beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      (Function.invFunOn (epsOfW 0 beta z) (Ioi w0) eps)⁻¹ * eps ^ p) =
      beta ^ (-(p + 1)) * ∫ w in Ioi w0,
        w⁻¹ * (Real.log ((w + 1) ^ (1 - (0 : ℝ)) * (w - 1) ^ (0 : ℝ) * z)) ^ p *
          ((w + 2 * 0 - 1) / (w ^ 2 - 1)) := by
  have hmono := epsOfW_strictMonoOn_zero hbeta hz
  have hinj : InjOn (epsOfW 0 beta z) (Ioi w0) := hmono.injOn.mono (Ioi_subset_Ioi hw0.le)
  have hsurj : epsOfW 0 beta z '' Ioi w0 = Ioi 0 := epsOfW_image_Ioi_zero hbeta hz hw0 heps0
  have hderiv : ∀ x ∈ Ioi w0,
      HasDerivWithinAt (epsOfW 0 beta z) (beta⁻¹ / (x + 1)) (Ioi w0) x :=
    fun x hx ↦ (hasDerivAt_epsOfW_zero (lt_trans hw0 (mem_Ioi.mp hx)) hz).hasDerivWithinAt
  rw [← hsurj, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hne : ∀ᵐ w ∂volume, w ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with w hw_ne hw
  have hw_pos : 0 < w := lt_trans hw0 (mem_Ioi.mp hw)
  have hinv : Function.invFunOn (epsOfW 0 beta z) (Ioi w0) (epsOfW 0 beta z w) = w :=
    hinj.leftInvOn_invFunOn hw
  have hd_pos : 0 < beta⁻¹ / (w + 1) := div_pos (inv_pos.mpr hbeta) (by linarith)
  have hd_eq : beta⁻¹ / (w + 1) = beta⁻¹ * ((w + 2 * 0 - 1) / (w ^ 2 - 1)) := by
    rw [← dEpsDw_zero_eq hw_ne (by linarith), dEpsDw]
  rw [hinv, abs_of_pos hd_pos, smul_eq_mul, epsOfW]
  set L : ℝ := Real.log ((w + 1) ^ (1 - (0 : ℝ)) * (w - 1) ^ (0 : ℝ) * z)
  have hL_pos : 0 < L := by
    have heps_lt : epsOfW 0 beta z w0 < epsOfW 0 beta z w :=
      hmono (mem_Ioi.mpr hw0) (mem_Ioi.mpr hw_pos) (mem_Ioi.mp hw)
    rw [heps0, epsOfW] at heps_lt
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hbeta)).mp heps_lt
  rw [Real.mul_rpow (inv_nonneg.mpr hbeta.le) hL_pos.le, hd_eq]
  have hbeta_pow : beta⁻¹ * (beta⁻¹) ^ p = beta ^ (-(p + 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hbeta.le, ← Real.rpow_add hbeta]
    congr 1
    ring
  calc
    beta⁻¹ * ((w + 2 * 0 - 1) / (w ^ 2 - 1)) * (w⁻¹ * ((beta⁻¹) ^ p * L ^ p)) =
      (beta⁻¹ * (beta⁻¹) ^ p) * (w⁻¹ * L ^ p * ((w + 2 * 0 - 1) / (w ^ 2 - 1))) := by ring
    _ = beta ^ (-(p + 1)) * (w⁻¹ * L ^ p * ((w + 2 * 0 - 1) / (w ^ 2 - 1))) := by
      rw [hbeta_pow]

/-- Bosonic ($\alpha = 0$, $w_0 > 0$) change-of-variables identity equating the energy-space
internal energy integral to `internalEnergyW` across the full bosonic regime $z \in (0, 1)$
(`BPT.tex:183,251-254`). -/
theorem internalEnergyEps_eq_internalEnergyW_zero {D sigma A beta z w0 : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 0 < w0) (heps0 : epsOfW 0 beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      eps * (Function.invFunOn (epsOfW 0 beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      internalEnergyW D sigma A 0 beta z w0 := by
  rw [setIntegral_eps_invFunOn_mul_dos, integral_eps_invFunOn_eq_zero hbeta hz hw0 heps0,
    internalEnergyW]
  ring

/-- Bosonic ($\alpha = 0$, $w_0 > 0$) change-of-variables identity equating the energy-space
particle number integral to `particleNumberW` across the full bosonic regime $z \in (0, 1)$
(`BPT.tex:183,255-258`). -/
theorem particleNumberEps_eq_particleNumberW_zero {D sigma A beta z w0 : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 0 < w0) (heps0 : epsOfW 0 beta z w0 = 0) :
    (∫ eps in Ioi (0 : ℝ),
      (Function.invFunOn (epsOfW 0 beta z) (Ioi w0) eps)⁻¹ *
        densityOfStates D sigma A eps) =
      particleNumberW D sigma A 0 beta z w0 := by
  rw [setIntegral_invFunOn_mul_dos, integral_eps_invFunOn_eq_zero hbeta hz hw0 heps0,
    particleNumberW, show -(D / sigma - 1 + 1) = -(D / sigma) by ring]
  ring

/-! ### Integrability and positivity of $w$-integrals -/

private theorem integrableOn_Ioc_mul_inv_of_antideriv {L L' : ℝ → ℝ} {w0 M p : ℝ}
    (hw0 : 0 < w0) (hp : -1 < p)
    (hL_cont : ContinuousOn L (Icc w0 M))
    (hL_pos : ∀ w : ℝ, w0 < w → 0 < L w)
    (hL_deriv : ∀ w ∈ Ioo w0 M, HasDerivAt L (L' w) w)
    (hL'_nn : ∀ w ∈ Ioc w0 M, 0 ≤ L' w)
    (hf_cont : ContinuousOn (fun w ↦ w⁻¹ * (L w) ^ p * L' w) (Ioc w0 M)) :
    IntegrableOn (fun w ↦ w⁻¹ * (L w) ^ p * L' w) (Ioc w0 M) := by
  let q : ℝ := p + 1
  have hq : 0 < q := by linarith
  let G : ℝ → ℝ := fun w ↦ q⁻¹ * (L w) ^ q
  let G' : ℝ → ℝ := fun w ↦ (L w) ^ p * L' w
  have hG_cont : ContinuousOn G (Icc w0 M) :=
    continuousOn_const.mul
      ((continuous_iff_continuousAt.mpr
        (fun x ↦ Real.continuousAt_rpow_const x q (Or.inr hq.le))).comp_continuousOn hL_cont)
  have hG_deriv : ∀ w ∈ Ioo w0 M, HasDerivAt G (G' w) w := by
    intro w hw
    have hrpow :=
      ((hL_deriv w hw).rpow_const (p := q) (Or.inl (hL_pos w hw.1).ne')).const_mul q⁻¹
    refine hrpow.congr_deriv ?_
    have hqp : q - 1 = p := by dsimp [q]; ring
    rw [hqp]
    field_simp [hq.ne']
    dsimp [G']
    ring
  have hG'_nonneg : ∀ w ∈ Ioo w0 M, 0 ≤ G' w :=
    fun w hw ↦ mul_nonneg (Real.rpow_nonneg (hL_pos w hw.1).le p) (hL'_nn w ⟨hw.1, hw.2.le⟩)
  have hint_G' : IntegrableOn G' (Ioc w0 M) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hG_cont hG_deriv hG'_nonneg
  refine (hint_G'.const_mul w0⁻¹).mono' (hf_cont.aestronglyMeasurable measurableSet_Ioc) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ ?_
  have hw_pos : 0 < w := lt_trans hw0 hw.1
  have hG'_nn : 0 ≤ G' w := mul_nonneg (Real.rpow_nonneg (hL_pos w hw.1).le p) (hL'_nn w hw)
  have hf_nn : 0 ≤ w⁻¹ * (L w) ^ p * L' w :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hw_pos.le) (Real.rpow_nonneg (hL_pos w hw.1).le p))
      (hL'_nn w hw)
  rw [Real.norm_of_nonneg hf_nn]
  calc
    w⁻¹ * (L w) ^ p * L' w = w⁻¹ * G' w := by dsimp [G']; ring
    _ ≤ w0⁻¹ * G' w := mul_le_mul_of_nonneg_right (inv_anti₀ hw0 hw.1.le) hG'_nn

private theorem log_add_one_le_two_log {w : ℝ} (hw : 2 ≤ w) :
    Real.log (w + 1) ≤ 2 * Real.log w := by
  have hle1 : Real.log (w + 1) ≤ Real.log (2 * w) := Real.log_le_log (by linarith) (by linarith)
  have hle2 : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  rw [Real.log_mul (by norm_num) (by linarith)] at hle1
  linarith

private theorem log_const_le_div_mul_log (z : ℝ) {w : ℝ} (hw : 2 ≤ w) :
    Real.log z ≤ (|Real.log z| / Real.log 2) * Real.log w := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : 1 ≤ Real.log w / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hw)
  calc Real.log z ≤ |Real.log z| * 1 := by rw [mul_one]; exact le_abs_self _
    _ ≤ |Real.log z| * (Real.log w / Real.log 2) := mul_le_mul_of_nonneg_left hone (abs_nonneg _)
    _ = (|Real.log z| / Real.log 2) * Real.log w := by ring

private theorem integrableOn_Ioi_of_log_bound {f L : ℝ → ℝ} {M : ℝ} (p CL Crat : ℝ)
    (hM : 2 ≤ M) (hCL : 0 < CL) (hCrat : 0 ≤ Crat)
    (hf_cont : ContinuousOn f (Ici M))
    (hL_mono : ∀ w : ℝ, M < w → L M ≤ L w)
    (hf_nn : ∀ w : ℝ, M < w → 0 ≤ f w)
    (hL_pos : ∀ w : ℝ, M ≤ w → 0 < L w)
    (hL_bound : ∀ w : ℝ, M < w → L w ≤ CL * Real.log w)
    (hf_bound : ∀ w : ℝ, M < w → f w ≤ (L w) ^ p * (Crat * w ^ (-2 : ℝ))) :
    IntegrableOn f (Ioi M) := by
  rcases le_or_gt p 0 with hp_le | hp_pos
  · have hint_rpow : IntegrableOn (fun w : ℝ ↦ (Crat * (L M) ^ p) * w ^ (-2 : ℝ)) (Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith)).const_mul _
    refine hint_rpow.mono'
      ((hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_
    rw [Real.norm_of_nonneg (hf_nn w hw)]
    calc f w ≤ (L w) ^ p * (Crat * w ^ (-2 : ℝ)) := hf_bound w hw
      _ ≤ (L M) ^ p * (Crat * w ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (hL_pos M le_rfl) (hL_mono w hw) hp_le)
          (mul_nonneg hCrat (Real.rpow_nonneg (by linarith [mem_Ioi.mp hw]) _))
      _ = (Crat * (L M) ^ p) * w ^ (-2 : ℝ) := by ring
  · obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop p (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one)
    let M2 : ℝ := max M M1
    have hM_le_M2 : M ≤ M2 := le_max_left _ _
    have hint_Ioc2 : IntegrableOn f (Ioc M M2) :=
      (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_Ioi2 : IntegrableOn f (Ioi M2) := by
      have hint_rpow :
          IntegrableOn (fun w : ℝ ↦ (Crat * CL ^ p) * w ^ (-(3 : ℝ) / 2)) (Ioi M2) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1)
          (by linarith)).const_mul _
      refine hint_rpow.mono'
        ((hf_cont.mono (Ioi_subset_Ici hM_le_M2)).aestronglyMeasurable measurableSet_Ioi) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_
      have hw_gt_M : M < w := lt_of_le_of_lt hM_le_M2 hw
      have hw_pos : 0 < w := by linarith
      have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
      have hLw_p : (L w) ^ p ≤ CL ^ p * (Real.log w) ^ p := by
        rw [← Real.mul_rpow hCL.le hlog_nn]
        exact Real.rpow_le_rpow (hL_pos w hw_gt_M.le).le (hL_bound w hw_gt_M) hp_pos.le
      have hlog_p : (Real.log w) ^ p ≤ w ^ ((1 : ℝ) / 2) := by
        have hb := hM1 w (le_trans (le_max_right M M1) (mem_Ioi.mp hw).le)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn p),
          Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _), one_mul] at hb
        exact hb
      have hpow_combine : w ^ ((1 : ℝ) / 2) * w ^ (-2 : ℝ) = w ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add hw_pos]; congr 1; ring
      rw [Real.norm_of_nonneg (hf_nn w hw_gt_M)]
      calc f w ≤ (L w) ^ p * (Crat * w ^ (-2 : ℝ)) := hf_bound w hw_gt_M
        _ ≤ (CL ^ p * w ^ ((1 : ℝ) / 2)) * (Crat * w ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_right
            (hLw_p.trans (mul_le_mul_of_nonneg_left hlog_p (Real.rpow_nonneg hCL.le p)))
            (mul_nonneg hCrat (Real.rpow_nonneg hw_pos.le _))
        _ = (Crat * CL ^ p) * (w ^ ((1 : ℝ) / 2) * w ^ (-2 : ℝ)) := by ring
        _ = (Crat * CL ^ p) * w ^ (-(3 : ℝ) / 2) := by rw [hpow_combine]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM_le_M2]
    exact hint_Ioc2.union hint_Ioi2

private theorem integrableOn_logBracket_rpow_mul {alpha z w0 p : ℝ}
    (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha 1 z w0 = 0) (hp : -1 < p) :
    IntegrableOn
      (fun w ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)))
      (Ioi w0) := by
  let L : ℝ → ℝ := fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)
  let L' : ℝ → ℝ := fun w ↦ (w + 2 * alpha - 1) / (w ^ 2 - 1)
  let f : ℝ → ℝ := fun w ↦ w⁻¹ * (L w) ^ p * L' w
  change IntegrableOn f (Ioi w0)
  have hmono : StrictMonoOn (epsOfW alpha 1 z) (Ici w0) :=
    epsOfW_strictMonoOn_Ici_of_pole zero_lt_one hz hw0 hpole
  have hL_eq : L = epsOfW alpha 1 z := funext fun w ↦ by simp [L, epsOfW]
  have hL_pos : ∀ w : ℝ, w0 < w → 0 < L w := fun w hw ↦ by
    rw [hL_eq, ← heps0]; exact hmono self_mem_Ici (mem_Ici.mpr hw.le) hw
  have hL_cont : ContinuousOn L (Ici w0) := by
    rw [hL_eq]; exact (continuousOn_epsOfW_Ioi alpha 1 z hz).mono (Ici_subset_Ioi.mpr hw0)
  have hf_cont : ContinuousOn f (Ioi w0) := by
    refine ((continuousOn_inv₀.mono (fun w hw ↦ ?_)).mul ?_).mul ?_
    · have hw' : w0 < w := mem_Ioi.mp hw; exact ne_of_gt (by linarith)
    · exact ContinuousOn.rpow_const (hL_cont.mono Ioi_subset_Ici_self)
        fun w hw ↦ Or.inl (hL_pos w (mem_Ioi.mp hw)).ne'
    · refine ContinuousOn.div
        ((continuous_id.add continuous_const).sub continuous_const).continuousOn
        ((continuous_id.pow 2).sub continuous_const).continuousOn ?_
      intro w hw; have hw1 : 1 < w := lt_trans hw0 (mem_Ioi.mp hw); nlinarith
  let M : ℝ := max (w0 + 1) 2
  have hw0_lt_M : w0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hint_Ioc : IntegrableOn f (Ioc w0 M) := by
    refine integrableOn_Ioc_mul_inv_of_antideriv (by linarith) hp
      (hL_cont.mono Icc_subset_Ici_self) hL_pos ?_ ?_ (hf_cont.mono Ioc_subset_Ioi_self)
    · intro w hw; rw [hL_eq]
      simpa [L', dEpsDw] using
        hasDerivAt_epsOfW (alpha := alpha) (beta := 1) (z := z) (lt_trans hw0 hw.1) hz
    · intro w hw; have hw1 : 1 < w :=
      lt_trans hw0 hw.1; exact div_nonneg (by linarith [hw.1]) (by nlinarith)
  have hrat_bound : ∀ w : ℝ, M < w → w⁻¹ * L' w ≤ 2 * (1 + |alpha|) * w ^ (-2 : ℝ) := by
    intro w hw
    have hw2 : 2 < w := lt_of_le_of_lt hM_ge2 hw
    have hw_pos : 0 < w := by linarith
    have hnum_le : w + 2 * alpha - 1 ≤ (1 + |alpha|) * w := by
      have h1 : alpha ≤ |alpha| := le_abs_self alpha
      have h2 : 2 * |alpha| ≤ w * |alpha| := mul_le_mul_of_nonneg_right hw2.le (abs_nonneg alpha)
      linarith
    have hdiv_le : L' w ≤ ((1 + |alpha|) * w) / (w ^ 2 / 2) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) (by nlinarith)
    have hpow : w⁻¹ * (((1 + |alpha|) * w) / (w ^ 2 / 2)) = 2 * (1 + |alpha|) * w ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le, Real.rpow_natCast]
      field_simp [hw_pos.ne']
    calc w⁻¹ * L' w ≤ w⁻¹ * (((1 + |alpha|) * w) / (w ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hdiv_le (inv_nonneg.mpr hw_pos.le)
      _ = 2 * (1 + |alpha|) * w ^ (-2 : ℝ) := hpow
  have hf_nn : ∀ w : ℝ, M < w → 0 ≤ f w := fun w hw ↦ by
    have hw1 : 1 < w := lt_trans hw0 (lt_trans hw0_lt_M hw)
    rw [show f w = (L w) ^ p * (w⁻¹ * L' w) by dsimp [f]; ring]
    exact mul_nonneg (Real.rpow_nonneg (hL_pos w (lt_trans hw0_lt_M hw)).le p)
      (mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (by linarith) (by nlinarith)))
  let CL : ℝ := 2 * |1 - alpha| + 2 * |alpha| + |Real.log z| / Real.log 2 + 1
  have hint_Ioi : IntegrableOn f (Ioi M) := by
    refine integrableOn_Ioi_of_log_bound p CL (2 * (1 + |alpha|)) hM_ge2 (by positivity)
      (by positivity) (hf_cont.mono (Ici_subset_Ioi.mpr hw0_lt_M)) ?_ hf_nn
      (fun w hw ↦ hL_pos w (lt_of_lt_of_le hw0_lt_M hw)) ?_ ?_
    · intro w hw; rw [hL_eq]
      exact hmono.monotoneOn (mem_Ici.mpr hw0_lt_M.le)
        (mem_Ici.mpr (lt_trans hw0_lt_M hw).le) hw.le
    · intro w hw
      have hw2 : 2 ≤ w := le_trans hM_ge2 hw.le
      have hw1 : 0 < w + 1 := by linarith
      have hwm1 : 0 < w - 1 := by linarith
      have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos hw1 _
      have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos hwm1 _
      have hLw : L w = (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1) + Real.log z := by
        dsimp [L]
        rw [Real.log_mul (mul_pos hp1 hp2).ne' hz.ne', Real.log_mul hp1.ne' hp2.ne',
          Real.log_rpow hw1, Real.log_rpow hwm1]
      have hlog_w_pos : 0 < Real.log w := Real.log_pos (by linarith)
      have h1 : (1 - alpha) * Real.log (w + 1) ≤ |1 - alpha| * (2 * Real.log w) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))).trans
          (mul_le_mul_of_nonneg_left (log_add_one_le_two_log hw2) (abs_nonneg _))
      have h2 : alpha * Real.log (w - 1) ≤ |alpha| * (2 * Real.log w) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))).trans
          (mul_le_mul_of_nonneg_left
            ((Real.log_le_log hwm1 (by linarith)).trans (log_add_one_le_two_log hw2))
              (abs_nonneg _))
      have h3 := log_const_le_div_mul_log z hw2
      rw [hLw]
      have hsum : |1 - alpha| * (2 * Real.log w) + |alpha| * (2 * Real.log w) +
          (|Real.log z| / Real.log 2) * Real.log w ≤ CL * Real.log w := by dsimp [CL]; nlinarith
      linarith
    · intro w hw
      rw [show f w = (L w) ^ p * (w⁻¹ * L' w) by dsimp [f]; ring]
      exact mul_le_mul_of_nonneg_left (hrat_bound w hw)
        (Real.rpow_nonneg (hL_pos w (lt_trans hw0_lt_M hw)).le p)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hw0_lt_M.le]
  exact hint_Ioc.union hint_Ioi

private theorem integrableOn_logBracket_rpow_mul_zero {z w0 p : ℝ}
    (hz : 0 < z) (hw0 : 0 < w0) (heps0 : epsOfW 0 1 z w0 = 0) (hp : -1 < p) :
    IntegrableOn
      (fun w ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - (0 : ℝ)) * (w - 1) ^ (0 : ℝ) * z)) ^ p *
        ((w + 2 * 0 - 1) / (w ^ 2 - 1)))
      (Ioi w0) := by
  let L0 : ℝ → ℝ := fun w ↦ Real.log ((w + 1) * z)
  let L0' : ℝ → ℝ := fun w ↦ (w + 1)⁻¹
  let f0 : ℝ → ℝ := fun w ↦ w⁻¹ * (L0 w) ^ p * L0' w
  have hmono := epsOfW_strictMonoOn_zero zero_lt_one hz
  have hL0_eq : L0 = epsOfW 0 1 z := funext fun w ↦ by simp [L0, epsOfW_zero]
  have hL0_pos : ∀ w : ℝ, w0 < w → 0 < L0 w := fun w hw ↦ by
    have h0 := hmono (mem_Ioi.mpr hw0) (mem_Ioi.mpr (lt_trans hw0 hw)) hw
    rw [heps0, ← hL0_eq] at h0; exact h0
  have hL0_cont : ContinuousOn L0 (Ici w0) :=
    ContinuousOn.log ((continuous_id.add continuous_const).mul continuous_const).continuousOn
      fun w hw ↦ (mul_pos (by linarith [mem_Ici.mp hw]) hz).ne'
  have hf0_cont : ContinuousOn f0 (Ioi w0) := by
    refine ((continuousOn_inv₀.mono (fun w hw ↦ ?_)).mul ?_).mul ?_
    · exact ne_of_gt (lt_trans hw0 (mem_Ioi.mp hw))
    · exact ContinuousOn.rpow_const (hL0_cont.mono Ioi_subset_Ici_self)
        fun w hw ↦ Or.inl (hL0_pos w (mem_Ioi.mp hw)).ne'
    · exact continuousOn_inv₀.comp (continuous_id.add continuous_const).continuousOn
        (fun w hw ↦ ne_of_gt (by linarith [mem_Ioi.mp hw]))
  let M : ℝ := max (w0 + 1) 2
  have hw0_lt_M : w0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hint_Ioc : IntegrableOn f0 (Ioc w0 M) := by
    refine integrableOn_Ioc_mul_inv_of_antideriv hw0 hp
      (hL0_cont.mono Icc_subset_Ici_self) hL0_pos ?_ ?_ (hf0_cont.mono Ioc_subset_Ioi_self)
    · intro w hw; rw [hL0_eq]
      simpa [L0'] using hasDerivAt_epsOfW_zero (beta := 1) (lt_trans hw0 hw.1) hz
    · intro w hw; exact inv_nonneg.mpr (by linarith [lt_trans hw0 hw.1])
  have hrat_bound : ∀ w : ℝ, M < w → w⁻¹ * L0' w ≤ 1 * w ^ (-2 : ℝ) := fun w hw ↦ by
    have hw_pos : 0 < w := by linarith [lt_trans hw0_lt_M hw]
    rw [one_mul, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le,
      Real.rpow_natCast, ← mul_inv]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hf0_nn : ∀ w : ℝ, M < w → 0 ≤ f0 w := fun w hw ↦ by
    have hw_pos : 0 < w := by linarith [lt_trans hw0_lt_M hw]
    rw [show f0 w = (L0 w) ^ p * (w⁻¹ * L0' w) by dsimp [f0]; ring]
    exact mul_nonneg (Real.rpow_nonneg (hL0_pos w (lt_trans hw0_lt_M hw)).le p)
      (mul_nonneg (inv_nonneg.mpr hw_pos.le) (inv_nonneg.mpr (by linarith)))
  let CL : ℝ := 2 + |Real.log z| / Real.log 2 + 1
  have hint_Ioi : IntegrableOn f0 (Ioi M) := by
    refine integrableOn_Ioi_of_log_bound p CL 1 hM_ge2 (by positivity) zero_le_one
      (hf0_cont.mono (Ici_subset_Ioi.mpr hw0_lt_M)) ?_ hf0_nn
      (fun w hw ↦ hL0_pos w (lt_of_lt_of_le hw0_lt_M hw)) ?_ ?_
    · intro w hw; rw [hL0_eq]
      exact hmono.monotoneOn (mem_Ioi.mpr (lt_trans hw0 hw0_lt_M))
        (mem_Ioi.mpr (lt_trans hw0 (lt_trans hw0_lt_M hw))) hw.le
    · intro w hw
      have hw2 : 2 ≤ w := le_trans hM_ge2 hw.le
      have hlog_w_pos : 0 < Real.log w := Real.log_pos (by linarith)
      have h1 := log_add_one_le_two_log hw2
      have h3 := log_const_le_div_mul_log z hw2
      rw [show L0 w = Real.log (w + 1) + Real.log z from Real.log_mul (by linarith) hz.ne']
      have hsum : 2 * Real.log w + (|Real.log z| / Real.log 2) * Real.log w ≤ CL * Real.log w := by
        dsimp [CL]; nlinarith
      linarith
    · intro w hw
      rw [show f0 w = (L0 w) ^ p * (w⁻¹ * L0' w) by dsimp [f0]; ring]
      exact mul_le_mul_of_nonneg_left (hrat_bound w hw)
        (Real.rpow_nonneg (hL0_pos w (lt_trans hw0_lt_M hw)).le p)
  have hint_f0 : IntegrableOn f0 (Ioi w0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hw0_lt_M.le]
    exact hint_Ioc.union hint_Ioi
  refine hint_f0.congr_fun_ae ?_
  have hne : ∀ᵐ w ∂volume.restrict (Ioi w0), w ≠ (1 : ℝ) :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with w hw_ne hw
  have hw_pos : 0 < w := lt_trans hw0 (mem_Ioi.mp hw)
  have hrat : (w + 2 * 0 - 1) / (w ^ 2 - 1) = (w + 1)⁻¹ := by
    have h1 := dEpsDw_zero_eq (beta := 1) hw_ne (by linarith)
    rw [dEpsDw, inv_one, one_mul, one_div] at h1
    exact h1
  simp only [f0, L0, L0', sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, hrat]

private theorem epsOfW_one_eq_zero_of_epsOfW {alpha beta z w0 : ℝ}
    (hbeta : 0 < beta) (heps0 : epsOfW alpha beta z w0 = 0) :
    epsOfW alpha 1 z w0 = 0 := by
  rw [epsOfW] at heps0 ⊢
  rw [inv_one, one_mul]
  exact (mul_eq_zero.mp heps0).resolve_left (inv_pos.mpr hbeta).ne'

/-- Lebesgue integrability of the `internalEnergyW` integrand on $(w_0, \infty)$ for $D/\sigma > 0$,
$\beta > 0$, $z > 0$, $w_0 > 1$, and $1 - 2\alpha \le w_0$ with $\epsilon(w_0) = 0$
(`BPT.tex:252-254`). -/
theorem integrableOn_internalEnergyW {D sigma alpha beta z w0 : ℝ}
    (hDs : 0 < D / sigma) (hbeta : 0 < beta) (hz : 0 < z)
    (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0) (heps0 : epsOfW alpha beta z w0 = 0) :
    IntegrableOn
      (fun w ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)))
      (Ioi w0) :=
  integrableOn_logBracket_rpow_mul hz hw0 hpole
    (epsOfW_one_eq_zero_of_epsOfW hbeta heps0) (by linarith)

/-- Lebesgue integrability of the `particleNumberW` integrand on $(w_0, \infty)$ for $D/\sigma > 0$,
$\beta > 0$, $z > 0$, $w_0 > 1$, and $1 - 2\alpha \le w_0$ with $\epsilon(w_0) = 0$
(`BPT.tex:256-258`). -/
theorem integrableOn_particleNumberW {D sigma alpha beta z w0 : ℝ}
    (hDs : 0 < D / sigma) (hbeta : 0 < beta) (hz : 0 < z)
    (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0) (heps0 : epsOfW alpha beta z w0 = 0) :
    IntegrableOn
      (fun w ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ (D / sigma - 1) *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)))
      (Ioi w0) :=
  integrableOn_logBracket_rpow_mul hz hw0 hpole
    (epsOfW_one_eq_zero_of_epsOfW hbeta heps0) (by linarith)

/-- Lebesgue integrability of the `internalEnergyW` integrand at $\alpha = 0$ across the full
bosonic regime $w_0 > 0$ (`BPT.tex:183,252-254`). -/
theorem integrableOn_internalEnergyW_zero {D sigma beta z w0 : ℝ}
    (hDs : 0 < D / sigma) (hbeta : 0 < beta) (hz : 0 < z)
    (hw0 : 0 < w0) (heps0 : epsOfW 0 beta z w0 = 0) :
    IntegrableOn
      (fun w ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - (0 : ℝ)) * (w - 1) ^ (0 : ℝ) * z)) ^ (D / sigma) *
        ((w + 2 * 0 - 1) / (w ^ 2 - 1)))
      (Ioi w0) :=
  integrableOn_logBracket_rpow_mul_zero hz hw0
    (epsOfW_one_eq_zero_of_epsOfW hbeta heps0) (by linarith)

/-- Lebesgue integrability of the `particleNumberW` integrand at $\alpha = 0$ across the full
bosonic regime $w_0 > 0$ (`BPT.tex:183,256-258`). -/
theorem integrableOn_particleNumberW_zero {D sigma beta z w0 : ℝ}
    (hDs : 0 < D / sigma) (hbeta : 0 < beta) (hz : 0 < z)
    (hw0 : 0 < w0) (heps0 : epsOfW 0 beta z w0 = 0) :
    IntegrableOn
      (fun w ↦ w⁻¹ *
        (Real.log ((w + 1) ^ (1 - (0 : ℝ)) * (w - 1) ^ (0 : ℝ) * z)) ^ (D / sigma - 1) *
        ((w + 2 * 0 - 1) / (w ^ 2 - 1)))
      (Ioi w0) :=
  integrableOn_logBracket_rpow_mul_zero hz hw0
    (epsOfW_one_eq_zero_of_epsOfW hbeta heps0) (by linarith)

private theorem setIntegral_logBracket_rpow_mul_pos {alpha beta z w0 p : ℝ}
    (hbeta : 0 < beta) (hz : 0 < z) (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0)
    (heps0 : epsOfW alpha beta z w0 = 0)
    (hint : IntegrableOn
      (fun w ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1))) (Ioi w0)) :
    0 < ∫ w in Ioi w0,
      w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)) := by
  have hmono := epsOfW_strictMonoOn_Ici_of_pole hbeta hz hw0 hpole
  have hpos : ∀ w ∈ Ioi w0,
      0 < w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p *
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)) := by
    intro w hw
    have hw_gt : w0 < w := mem_Ioi.mp hw
    have hw1 : 1 < w := lt_trans hw0 hw_gt
    have heps_pos : 0 < epsOfW alpha beta z w := by
      rw [← heps0]
      exact hmono self_mem_Ici (mem_Ici.mpr hw_gt.le) hw_gt
    rw [epsOfW] at heps_pos
    have hL_pos : 0 < Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z) :=
      (mul_pos_iff_of_pos_left (inv_pos.mpr hbeta)).mp heps_pos
    exact mul_pos (mul_pos (inv_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hL_pos _))
      (div_pos (by linarith) (by nlinarith))
  have hsupp :
      Function.support
        (fun w ↦ w⁻¹ * (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)) ^ p *
          ((w + 2 * alpha - 1) / (w ^ 2 - 1))) ∩ Ioi w0 = Ioi w0 := by
    ext w
    simp only [mem_inter_iff, Function.mem_support]
    exact ⟨fun h ↦ h.2, fun hw ↦ ⟨(hpos w hw).ne', hw⟩⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ (hpos w hw).le) hint).mpr ?_
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Strict positivity of internal energy `internalEnergyW` for $D/\sigma > 0$, $A > 0$, $\beta > 0$,
$z > 0$, $w_0 > 1$, and $1 - 2\alpha \le w_0$ with $\epsilon(w_0) = 0$. -/
theorem internalEnergyW_pos {D sigma A alpha beta z w0 : ℝ}
    (hDs : 0 < D / sigma) (hA : 0 < A) (hbeta : 0 < beta) (hz : 0 < z)
    (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0) (heps0 : epsOfW alpha beta z w0 = 0) :
    0 < internalEnergyW D sigma A alpha beta z w0 := by
  rw [internalEnergyW_def]
  have hpre : 0 < A ^ D / Real.Gamma (D / sigma) * beta ^ (-(D / sigma + 1)) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos hA _) (Real.Gamma_pos_of_pos hDs))
      (Real.rpow_pos_of_pos hbeta _)
  exact mul_pos hpre (setIntegral_logBracket_rpow_mul_pos hbeta hz hw0 hpole heps0
    (integrableOn_internalEnergyW hDs hbeta hz hw0 hpole heps0))

/-- Strict positivity of total particle number `particleNumberW` for $D/\sigma > 0$, $A > 0$,
$\beta > 0$, $z > 0$, $w_0 > 1$, and $1 - 2\alpha \le w_0$ with $\epsilon(w_0) = 0$. -/
theorem particleNumberW_pos {D sigma A alpha beta z w0 : ℝ}
    (hDs : 0 < D / sigma) (hA : 0 < A) (hbeta : 0 < beta) (hz : 0 < z)
    (hw0 : 1 < w0) (hpole : 1 - 2 * alpha ≤ w0) (heps0 : epsOfW alpha beta z w0 = 0) :
    0 < particleNumberW D sigma A alpha beta z w0 := by
  rw [particleNumberW_def]
  have hpre : 0 < A ^ D / Real.Gamma (D / sigma) * beta ^ (-(D / sigma)) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos hA _) (Real.Gamma_pos_of_pos hDs))
      (Real.rpow_pos_of_pos hbeta _)
  exact mul_pos hpre (setIntegral_logBracket_rpow_mul_pos hbeta hz hw0 hpole heps0
    (integrableOn_particleNumberW hDs hbeta hz hw0 hpole heps0))

/-- Unconditional non-degenerate joint witness instantiating Section 5 across both interpolating
($0 < \alpha \le 1$) and hyperbosonic ($\alpha < 0$) regimes: `wDispersionEq`, `isLowerLimitW0`,
`epsOfW_lowerLimitW0`, `hasDerivAt_epsOfW`, `dEpsDw_pos`,
`epsOfW_invFunOn_satisfies_alphaOccupEq`, `internalEnergyEps_eq_internalEnergyW`,
`particleNumberEps_eq_particleNumberW`, integrability and strict positivity of `internalEnergyW` and
`particleNumberW`, and hyperbosonic physical-branch root existence (`BPT.tex:226-264,547`). -/
theorem thermodynamics_nonvacuity_witness :
    ∃ (D sigma A alpha beta mu w0 eps alphaNeg muNeg w0Neg : ℝ),
      0 < D / sigma ∧ 0 < A ∧ 0 < beta ∧
      0 < alpha ∧ alpha ≤ 1 ∧ 1 < w0 ∧ 0 < eps ∧
      isLowerLimitW0 alpha beta mu w0 ∧
      epsOfW alpha beta (Real.exp (beta * mu)) w0 = 0 ∧
      wDispersionEq alpha beta eps mu 2 ∧
      HasDerivAt (epsOfW alpha beta (Real.exp (beta * mu))) (dEpsDw alpha beta 2) 2 ∧
      0 < dEpsDw alpha beta 2 ∧
      (Function.invFunOn (epsOfW alpha beta (Real.exp (beta * mu))) (Ioi w0) eps)⁻¹ ∈
        Ioo (0 : ℝ) 1 ∧
      alphaOccupEq alpha
        (Function.invFunOn (epsOfW alpha beta (Real.exp (beta * mu))) (Ioi w0) eps)⁻¹
        beta eps (Real.log (Real.exp (beta * mu))) ∧
      (∫ e in Ioi (0 : ℝ),
        e * (Function.invFunOn (epsOfW alpha beta (Real.exp (beta * mu))) (Ioi w0) e)⁻¹ *
          densityOfStates D sigma A e) =
        internalEnergyW D sigma A alpha beta (Real.exp (beta * mu)) w0 ∧
      (∫ e in Ioi (0 : ℝ),
        (Function.invFunOn (epsOfW alpha beta (Real.exp (beta * mu))) (Ioi w0) e)⁻¹ *
          densityOfStates D sigma A e) =
        particleNumberW D sigma A alpha beta (Real.exp (beta * mu)) w0 ∧
      0 < internalEnergyW D sigma A alpha beta (Real.exp (beta * mu)) w0 ∧
      0 < particleNumberW D sigma A alpha beta (Real.exp (beta * mu)) w0 ∧
      alphaNeg < 0 ∧ 1 - 2 * alphaNeg < w0Neg ∧
      isLowerLimitW0 alphaNeg beta muNeg w0Neg ∧
      0 < particleNumberW D sigma A alphaNeg beta (Real.exp (beta * muNeg)) w0Neg := by
  let mu : ℝ := -Real.log (4 / 3)
  let eps : ℝ := epsOfW (1 / 2) 1 (Real.exp (1 * mu)) 2
  let muNeg : ℝ := -Real.log (25 / 3)
  have hlow : isLowerLimitW0 (1 / 2) 1 mu (5 / 3) := by
    rw [isLowerLimitW0]; dsimp [mu]
    rw [show (5 : ℝ) / 3 + 1 = 8 / 3 by norm_num, show (5 : ℝ) / 3 - 1 = 2 / 3 by norm_num,
      show (1 - (1 : ℝ) / 2) * Real.log (8 / 3) + (1 / 2) * Real.log (2 / 3) =
        (1 / 2) * (Real.log (8 / 3) + Real.log (2 / 3)) by ring,
      ← Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) / 3 * (2 / 3) = (4 / 3) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have heps0 : epsOfW (1 / 2) 1 (Real.exp (1 * mu)) (5 / 3) = 0 :=
    epsOfW_lowerLimitW0 (by norm_num) hlow
  have heps_pos : 0 < eps := by
    dsimp [eps]; rw [← heps0]
    exact epsOfW_strictMonoOn (by norm_num) zero_lt_one (Real.exp_pos _)
      (by norm_num : (5 : ℝ) / 3 ∈ Ioi 1) (by norm_num : (2 : ℝ) ∈ Ioi 1) (by norm_num)
  have hocc := epsOfW_invFunOn_satisfies_alphaOccupEq (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one
    (Real.exp_pos _) (by norm_num : (1 : ℝ) < 5 / 3) heps0 heps_pos
  have hintU := internalEnergyEps_eq_internalEnergyW (D := 3) (sigma := 2) (A := 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one (Real.exp_pos _) (by norm_num) heps0
  have hintN := particleNumberEps_eq_particleNumberW (D := 3) (sigma := 2) (A := 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one (Real.exp_pos _) (by norm_num) heps0
  have hU_pos := internalEnergyW_pos (D := 3) (sigma := 2) (A := 1) (by norm_num) zero_lt_one
    zero_lt_one (Real.exp_pos _) (by norm_num : (1 : ℝ) < 5 / 3) (by norm_num) heps0
  have hN_pos := particleNumberW_pos (D := 3) (sigma := 2) (A := 1) (by norm_num) zero_lt_one
    zero_lt_one (Real.exp_pos _) (by norm_num : (1 : ℝ) < 5 / 3) (by norm_num) heps0
  have hlowNeg : isLowerLimitW0 (-1) 1 muNeg 4 := by
    rw [isLowerLimitW0]; dsimp [muNeg]; norm_num
    rw [show (25 : ℝ) / 3 = 5 ^ 2 * 3⁻¹ by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
    push_cast; ring
  have heps0Neg : epsOfW (-1) 1 (Real.exp (1 * muNeg)) 4 = 0 :=
    epsOfW_lowerLimitW0 (by norm_num) hlowNeg
  have hNNeg_pos := particleNumberW_pos (D := 3) (sigma := 2) (A := 1) (by norm_num) zero_lt_one
    zero_lt_one (Real.exp_pos _) (by norm_num : (1 : ℝ) < 4) (by norm_num) heps0Neg
  exact ⟨3, 2, 1, 1 / 2, 1, mu, 5 / 3, eps, -1, muNeg, 4,
    by norm_num, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, heps_pos,
    hlow, heps0, (wDispersionEq_iff_epsOfW zero_lt_one (by norm_num)).mpr rfl,
    hasDerivAt_epsOfW (by norm_num) (Real.exp_pos _),
    dEpsDw_pos (by norm_num) zero_lt_one (by norm_num),
    hocc.1, hocc.2, hintU, hintN, hU_pos, hN_pos,
    by norm_num, by norm_num, hlowNeg, hNNeg_pos⟩

end Papers.arxiv_2511_02546
